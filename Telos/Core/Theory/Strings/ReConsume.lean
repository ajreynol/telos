import Telos.Core.Theory.Strings.Multiset
import Telos.Core.Theory.Strings.ReComposite
import Telos.Core.Theory.Strings.ReSigma

/-! Consume known string characters against a fixed-width regex or its star. -/

open Eo Smtm

namespace Telos.ReConsume

open Node ReComposite StrMultiset

inductive Token where
  | char (c : Nat)
  | anyChar
  | range (lo hi : Nat)

def tokensInto? (r : Regex) (tail : List Token) : Option (List Token) :=
  match r with
  | .word w => if (w.length : Int) < 4294967296 then some (w.map .char ++ tail) else none
  | .allchar => some (.anyChar :: tail)
  | .range lo hi => some (.range lo hi :: tail)
  | .binary .concat a b => do tokensInto? a (← tokensInto? b tail)
  | _ => none

def Token.matches (c : Nat) : Token → Bool
  | .char a => c == a
  | .anyChar => true
  | .range lo hi => ReAtom.inside lo c hi

def consume : List Atom → List Token → Option (List Atom × List Token)
  | .char c :: cs, p :: ps => if p.matches c then consume cs ps else none
  | cs, ps => some (cs, ps)

inductive Part where
  | word (w : List Nat)
  | node (n : Node)

def prependWord : List Nat → List Part → List Part
  | [], ps => ps
  | w, .word v :: ps => .word (w ++ v) :: ps
  | w, ps => .word w :: ps

def pack : List Atom → List Part
  | [] => []
  | .char c :: cs => prependWord [c] (pack cs)
  | .opaque n :: cs => .node n :: pack cs

def Token.atom : Token → Atom
  | .char c => .char c
  | .anyChar => .opaque (mkNode .REGEXP_ALLCHAR #[])
  | .range lo hi => .opaque (mkNode .REGEXP_RANGE #[.const (.string [lo]), .const (.string [hi])])

def Part.string : Part → Node
  | .word w => .const (.string w)
  | .node n => n

def literal (w : List Nat) : Node := mkNode .STRING_TO_REGEXP #[.const (.string w)]

def Part.regex : Part → Node
  | .word w => literal w
  | .node n => n

def join (k : Kind) (empty : Node) : List Node → Node
  | [] => empty
  | [n] => n
  | ns => mkNode k ns.toArray

def stringResult (s : List Atom) : Node :=
  join .STRING_CONCAT (.const (.string [])) ((pack s).map Part.string)

def result (s : List Atom) (r : List Token) : Node :=
  ReSigma.membership (stringResult s)
    (join .REGEXP_CONCAT (literal []) ((pack (r.map Token.atom)).map Part.regex))

/-- A partial suffix match of a starred body leaves the original input for the prefix pass. -/
def consumeEnds (starred : Bool) (s : List Atom) (r : List Token) : Option (List Atom × List Token) :=
  match consume s.reverse r.reverse with
  | none => none
  | some (ss, rs) =>
    if starred && !rs.isEmpty then consume s r
    else consume ss.reverse rs.reverse

def run (s : List Atom) (r : List Token) : Node :=
  match consumeEnds false s r with
  | none => mkFalse
  | some (s, r) => result s r

def runStar (star : Node) (s : List Atom) (r : List Token) : Option Node :=
  match consumeEnds true s r with
  | none => some mkFalse
  | some (s, []) => some (ReSigma.membership (stringResult s) star)
  | some (_, _ :: _) => none

inductive Pattern where
  | fixed (tokens : List Token)
  | starred (star : Node) (tokens : List Token)

def pattern? (n : Node) : Regex → Option Pattern
  | .star r => (tokensInto? r []).map (.starred n)
  | r => (tokensInto? r []).map .fixed

def input? : Node → Option (List Atom × Pattern)
  | .app (.kind .STRING_IN_REGEXP) ⟨[s, r]⟩ => do
    return (← atoms? false s, ← pattern? r (← decode? r))
  | _ => none

def rhs? (s : List Atom) : Pattern → Option Node
  | .fixed r => some (run s r)
  | .starred star r => runStar star s r

def Ok (n m : Node) : Prop :=
  ∃ input, input? n = some input ∧ rhs? input.1 input.2 = some m ∧ (eqNode n m).smtTypeF = .Bool

def cmds (n m : Node) : CCmdList :=
  .cons (.step .str_in_re_consume (.cons (eqFormula n m) .nil) .nil) .nil

end Telos.ReConsume
