import Telos.Core.Theory.Strings.Multiset
import Telos.Core.Theory.Strings.ReComposite
import Telos.Core.Theory.Strings.ReSigma

/-! Consume known string characters against fixed-width regexes, repetitions, unions, and intersections. -/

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

inductive SetOp where
  | union
  | inter

def SetOp.binary : SetOp → Binary
  | .union => .union
  | .inter => .inter

def SetOp.kind : SetOp → Kind
  | .union => .REGEXP_UNION
  | .inter => .REGEXP_INTER

mutual

inductive Operand where
  | fixed (tokens : List Token)
  | setOp (op : SetOp) (first : Operand) (rest : Operands)

inductive Operands where
  | last (operand : Operand)
  | next (operand : Operand) (tail : Operands)

end

mutual

def operand? (r : Regex) : Option Operand :=
  match r with
  | .binary .union a b => do return .setOp .union (← operand? a) (← operands? .union b)
  | .binary .inter a b => do return .setOp .inter (← operand? a) (← operands? .inter b)
  | r => (tokensInto? r []).map .fixed
termination_by sizeOf r
decreasing_by all_goals simp_wf; omega

def operands? (op : SetOp) (r : Regex) : Option Operands :=
  match r with
  | .binary k a b => do
    if k != op.binary then none
    else
      let p ← operand? a
      if b == op.binary.nil then some (.last p)
      else return .next p (← operands? op b)
  | _ => none
termination_by sizeOf r
decreasing_by all_goals simp_wf; omega

end

mutual

def Operand.reverse : Operand → Operand
  | .fixed p => .fixed p.reverse
  | .setOp op p q => .setOp op p.reverse q.reverse

def Operands.reverse : Operands → Operands
  | .last p => .last p.reverse
  | .next p q => .next p.reverse q.reverse

end

mutual

def Operand.node : Operand → Node
  | .fixed p => regexResult p
  | .setOp op p q => mkNode op.kind (p.node :: q.nodes).toArray

def Operands.nodes : Operands → List Node
  | .last p => [p.node]
  | .next p q => p.node :: q.nodes

end

mutual

def Operand.width : Operand → Nat
  | .fixed p => p.length
  | .setOp _ p q => p.width + q.width + 1

def Operands.width : Operands → Nat
  | .last p => p.width + 1
  | .next p q => p.width + 1 + q.width

end

def setNode (op : SetOp) (p : Operand) (q : Operands) : Node := (.setOp op p q : Operand).node

inductive Pieces where
  | fixed (tokens : List Token)
  | star (before body : List Token) (after : Pieces)
  | setOp (op : SetOp) (before : List Token) (first : Operand) (rest : Operands) (after : Pieces)

def Pieces.prepend (r : List Token) : Pieces → Pieces
  | .fixed t => .fixed (r ++ t)
  | .star p b q => .star (r ++ p) b q
  | .setOp op p a b q => .setOp op (r ++ p) a b q

def Pieces.reverseInto (r : Pieces) (tail : Pieces) : Pieces :=
  match r with
  | .fixed p => tail.prepend p.reverse
  | .star p b q => q.reverseInto (.star [] b.reverse (tail.prepend p.reverse))
  | .setOp op p a b q => q.reverseInto (.setOp op [] a.reverse b.reverse (tail.prepend p.reverse))

def Pieces.reverse (r : Pieces) : Pieces := r.reverseInto (.fixed [])

def piecesInto? (r : Regex) (tail : Pieces) : Option Pieces :=
  match r with
  | .star body => (tokensInto? body []).map fun b => .star [] b tail
  | .binary .concat a b => do piecesInto? a (← piecesInto? b tail)
  | .binary .union a b => do return .setOp .union [] (← operand? a) (← operands? .union b) tail
  | .binary .inter a b => do return .setOp .inter [] (← operand? a) (← operands? .inter b) tail
  | r => (tokensInto? r []).map (tail.prepend ·)

def Pieces.nodes : Pieces → List Node
  | .fixed r => regexNodes r
  | .star p b q =>
    let star := mkNode .REGEXP_STAR #[regexResult b]
    regexNodes p ++ star :: q.nodes
  | .setOp op p a b q => regexNodes p ++ setNode op a b :: q.nodes

def Pieces.regex (r : Pieces) : Node := join .REGEXP_CONCAT (literal []) r.nodes

abbrev Pass := Option (List Atom × Pieces)

def fixedPass (p : Option (List Atom × List Token)) : Pass :=
  p.map fun (ss, rs) => (ss, .fixed rs)

/-- Use one unit of the shared work budget per character comparison. -/
def consumeMetered : List Atom → List Token → Nat → Option (Option (List Atom × List Token) × Nat)
  | .char c :: cs, p :: ps, budget + 1 =>
    if p.matches c then consumeMetered cs ps budget else some (none, budget)
  | .char _ :: _, _ :: _, 0 => none
  | cs, ps, budget => some (some (cs, ps), budget)

inductive OperandMatch where
  | rejected
  | stalled
  | matched (length : Nat)

def OperandMatch.mergeMatched (op : SetOp) (length : Nat) : OperandMatch → OperandMatch
  | .rejected => match op with | .union => .matched length | .inter => .rejected
  | .matched other => if length == other then .matched length else .stalled
  | .stalled => .stalled

def OperandMatch.isRejected : OperandMatch → Bool
  | .rejected => true
  | _ => false

mutual

def consumeOperand (s : List Atom) (r : Operand) (budget : Nat) : Option (OperandMatch × Nat) := do
  let n + 1 := budget | none
  match r with
  | .fixed p =>
    let (out, left) ← consumeMetered s p n
    match out with
    | none => return (.rejected, left)
    | some (_, []) => return (.matched (n - left), left)
    | some (_, _ :: _) => return (.stalled, left)
  | .setOp op p q =>
    if s.isEmpty then return (.stalled, n)
    else consumeSet op s (.next p q) n
termination_by sizeOf r
decreasing_by cases op <;> simp_wf <;> omega

/-- Advance only when the relevant operands consume the same whole prefix.
Any rejection decides an intersection. Unions skip rejecting operands. -/
def consumeSet (op : SetOp) (s : List Atom) : Operands → Nat → Option (OperandMatch × Nat)
  | .last p, budget => consumeOperand s p budget
  | .next p ps, budget => do
    let (out, left) ← consumeOperand s p budget
    match op, out with
    | .union, .rejected => consumeSet op s ps left
    | .inter, .rejected | .union, .stalled => return (out, left)
    | .inter, .stalled =>
      let (rest, left) ← consumeSet op s ps left
      return (if rest.isRejected then .rejected else .stalled, left)
    | _, .matched length =>
      let (rest, left) ← consumeSet op s ps left
      return (OperandMatch.mergeMatched op length rest, left)
termination_by r _ => sizeOf r
decreasing_by all_goals (simp_wf <;> omega)

end

def Pieces.depth : Pieces → Nat
  | .fixed _ => 0
  | .star _ _ q | .setOp _ _ _ _ q => q.depth + 1

def Pieces.width : Pieces → Nat
  | .fixed r => r.length
  | .star p b q => p.length + b.length + 1 + q.width
  | .setOp _ p a b q => p.length + a.width + 1 + b.width + q.width

mutual

def consumePieces (s : List Atom) (fuel : List Atom) (r : Pieces) (budget : Nat) : Option (Pass × Nat) := do
  let n + 1 := budget | none
  match r with
  | .fixed p =>
    let (out, left) ← consumeMetered s p n
    return (fixedPass out, left)
  | .star p b q =>
    let (out, left) ← consumeMetered s p n
    match out with
    | none => return (none, left)
    | some (ss, []) => consumeInnerStar b q ss fuel left
    | some (ss, t :: ts) => return (some (ss, .star (t :: ts) b q), left)
  | .setOp op p a b q =>
    let (out, left) ← consumeMetered s p n
    match out with
    | none => return (none, left)
    | some (ss, t :: ts) => return (some (ss, .setOp op (t :: ts) a b q), left)
    | some ([], []) => return (some ([], .setOp op [] a b q), left)
    | some (ss@(_ :: _), []) =>
      let (matched, left) ← consumeSet op ss (.next a b) left
      match matched with
      | .rejected => return (none, left)
      | .stalled => return (some (ss, .setOp op [] a b q), left)
      | .matched length => consumePieces (ss.drop length) fuel q left
termination_by (r.depth, fuel.length, 1)
decreasing_by
  · exact .right _ (.right _ (by decide))
  · exact .left _ _ (Nat.lt_succ_self _)

/-- Consume a repetition when the trailing regex fails. Speculative calls on the
tail spend the same budget as the main pass, including their own lookahead. -/
def consumeInnerStar (b : List Token) (q : Pieces) (s fuel : List Atom) (budget : Nat) : Option (Pass × Nat) := do
  let n + 1 := budget | none
  let unchanged : Pass := some (s, .star [] b q)
  match s, fuel with
  | _ :: _, _ :: rest =>
    let (body, left) ← consumeMetered s b n
    match body with
    | none => consumePieces s fuel q left
    | some (ss, []) =>
      if b.isEmpty then return (unchanged, left)
      let (tail, left) ← consumePieces s fuel q left
      if tail.isNone then consumeInnerStar b q ss rest left else return (unchanged, left)
    | some (_, _ :: _) => return (unchanged, left)
  | _, _ => return (unchanged, n)
termination_by (q.depth + 1, fuel.length, 0)
decreasing_by
  all_goals first
    | exact .left _ _ (Nat.lt_succ_self _)
    | exact .right _ (.left _ _ (Nat.lt_succ_self _))

end

def consumePass (s : List Atom) (r : Pieces) : Option Pass :=
  (consumePieces s s r (4 * (s.length + r.width + 1))).map Prod.fst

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
  | p => .concat p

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
