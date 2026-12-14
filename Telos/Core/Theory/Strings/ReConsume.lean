import Telos.Core.Theory.Strings.Multiset
import Telos.Core.Theory.Strings.ReComposite
import Telos.Core.Theory.Strings.ReSigma

/-! Consume known string characters from the ends of a fixed-width regex. -/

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

def result (s : List Atom) (r : List Token) : Node :=
  ReSigma.membership (join .STRING_CONCAT (.const (.string [])) ((pack s).map Part.string))
    (join .REGEXP_CONCAT (literal []) ((pack (r.map Token.atom)).map Part.regex))

def run (s : List Atom) (r : List Token) : Node :=
  match consume s.reverse r.reverse with
  | none => mkFalse
  | some (s, r) =>
    match consume s.reverse r.reverse with
    | none => mkFalse
    | some (s, r) => result s r

def input? : Node → Option (List Atom × List Token)
  | .app (.kind .STRING_IN_REGEXP) ⟨[s, r]⟩ => do
    return (← atoms? false s, ← tokensInto? (← decode? r) [])
  | _ => none

def Ok (n m : Node) : Prop :=
  ∃ input, input? n = some input ∧ run input.1 input.2 = m ∧ (eqNode n m).smtTypeF = .Bool

def cmds (n m : Node) : CCmdList :=
  .cons (.step .str_in_re_consume (.cons (eqFormula n m) .nil) .nil) .nil

end Telos.ReConsume
