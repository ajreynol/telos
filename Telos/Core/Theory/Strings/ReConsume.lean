import Telos.Core.Theory.Strings.Multiset
import Telos.Core.Theory.Strings.ReComposite
import Telos.Core.Theory.Strings.ReSigma

/-! Consume known string characters against fixed-width regexes and repetitions. -/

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

def regexNodes (r : List Token) : List Node := (pack (r.map Token.atom)).map Part.regex

def regexResult (r : List Token) : Node := join .REGEXP_CONCAT (literal []) (regexNodes r)

def result (s : List Atom) (r : List Token) : Node :=
  ReSigma.membership (stringResult s) (regexResult r)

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

inductive Pieces where
  | fixed (tokens : List Token)
  | star (before body after : List Token)

def Pieces.prepend (r : List Token) : Pieces → Pieces
  | .fixed t => .fixed (r ++ t)
  | .star p b q => .star (r ++ p) b q

def Pieces.reverse : Pieces → Pieces
  | .fixed r => .fixed r.reverse
  | .star p b q => .star q.reverse b.reverse p.reverse

def piecesInto? (r : Regex) (tail : Pieces) : Option Pieces :=
  match r with
  | .star body => do
    let .fixed q := tail | none
    return .star [] (← tokensInto? body []) q
  | .binary .concat a b => do piecesInto? a (← piecesInto? b tail)
  | r => (tokensInto? r []).map (tail.prepend ·)

def Pieces.regex : Pieces → Node
  | .fixed r => regexResult r
  | .star p b q =>
    let star := mkNode .REGEXP_STAR #[regexResult b]
    join .REGEXP_CONCAT (literal []) (regexNodes p ++ star :: regexNodes q)

abbrev Pass := Option (List Atom × Pieces)

def fixedPass (p : Option (List Atom × List Token)) : Pass :=
  p.map fun (ss, rs) => (ss, .fixed rs)

/-- A star can consume a full repetition when the trailing pattern already fails.
The probe count caps work spent matching that same trailing pattern at successive positions. -/
def consumeInnerStar (b q : List Token) (s : List Atom) (probes : Nat) : List Atom → Option Pass
  | _ :: fuel =>
    let unchanged := some (some (s, Pieces.star [] b q))
    match s with
    | [] => unchanged
    | _ :: _ =>
      match consume s b with
      | none => some (fixedPass (consume s q))
      | some (ss, []) =>
        if b.isEmpty then unchanged
        else match probes with
          | 0 => none
          | n + 1 => if (consume s q).isNone then consumeInnerStar b q ss n fuel else unchanged
      | some (_, _ :: _) => unchanged
  | [] => some (some (s, .star [] b q))

def consumePieces (s : List Atom) (probes : Nat) (fuel : List Atom) : Pieces → Option Pass
  | .fixed p => some (fixedPass (consume s p))
  | .star p b q =>
    match consume s p with
    | none => some none
    | some (ss, []) => consumeInnerStar b q ss probes fuel
    | some (ss, t :: ts) => some (some (ss, .star (t :: ts) b q))

/-- Match at most a linear number of tail characters per pass. -/
def Pieces.probes (r : Pieces) (s : List Atom) : Nat :=
  match r with
  | .fixed _ => 0
  | .star _ _ q => 1 + s.length / max 1 q.length

def consumePass (s : List Atom) (r : Pieces) : Option Pass := consumePieces s (r.probes s) s r

def consumeBoth (s : List Atom) (r : Pieces) : Option Pass := do
  match ← consumePass s.reverse r.reverse with
  | none => some none
  | some (ss, rs) => consumePass ss.reverse rs.reverse

def runConcat (s : List Atom) (r : Pieces) : Option Node :=
  (consumeBoth s r).map fun
    | none => mkFalse
    | some (ss, rs) => ReSigma.membership (stringResult ss) rs.regex

inductive Pattern where
  | fixed (tokens : List Token)
  | starred (star : Node) (tokens : List Token)
  | concat (pieces : Pieces)

def Pattern.ofPieces : Pieces → Pattern
  | .fixed p => .fixed p
  | .star p b q => .concat (.star p b q)

def pattern? (n : Node) : Regex → Option Pattern
  | .star r => (tokensInto? r []).map (.starred n)
  | r => (piecesInto? r (.fixed [])).map Pattern.ofPieces

def input? : Node → Option (List Atom × Pattern)
  | .app (.kind .STRING_IN_REGEXP) ⟨[s, r]⟩ => do
    return (← atoms? false s, ← pattern? r (← decode? r))
  | _ => none

def rhs? (s : List Atom) : Pattern → Option (Option Node)
  | .fixed r => some (some (run s r))
  | .starred star r => some (runStar star s r)
  | .concat r => (runConcat s r).map some

def Ok (n m : Node) : Prop :=
  ∃ input, input? n = some input ∧ rhs? input.1 input.2 = some (some m) ∧ (eqNode n m).smtTypeF = .Bool

def cmds (n m : Node) : CCmdList :=
  .cons (.step .str_in_re_consume (.cons (eqFormula n m) .nil) .nil) .nil

end Telos.ReConsume
