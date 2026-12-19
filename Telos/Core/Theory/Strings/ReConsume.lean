import Telos.Core.Node.EoNe
import Telos.Core.Theory.Strings.Multiset
import Telos.Core.Theory.Strings.ReAtom
import Telos.Core.Theory.Strings.ReSigma

/-! Consume string atoms against regex concatenations, repetitions, unions and intersections. -/

open Eo Smtm

namespace Telos.ReConsume

open Node StrMultiset

/-- A nonliteral string in `str.to_re` stays a single atom, even when its
length is unknown. Use the same admissible nodes as the input string. -/
inductive Letter where
  | char (c : Fin 196608)
  | opaque (n : Node) (ho : opaqueNode false n = true) (ht : isString n = true)
  deriving DecidableEq

def Letter.atom : Letter → Atom
  | .char c => .char c.val
  | .opaque n .. => .opaque n

def letter? : Atom → Option Letter
  | .char c => if h : c < 196608 then some (.char ⟨c, h⟩) else none
  | .opaque n =>
    if h : opaqueNode false n && isString n then
      some (.opaque n (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp h).2)
    else none

/-- Flattening preserves range endpoints. A symbolic endpoint prevents
a character comparison but can remain in an unconsumed suffix. -/
inductive Endpoint where
  | char (c : Nat)
  | symbolic (n : Node) (h : symbolicWord n = true)
  deriving DecidableEq

def endpoint? : Node → Option Endpoint
  | .const (.string [c]) => some (.char c)
  | n => if h : symbolicWord n then some (.symbolic n h) else none

def Endpoint.node : Endpoint → Node
  | .char c => .const (.string [c])
  | .symbolic n _ => n

inductive Token where
  | literal (l : Letter)
  | free (name : String)
  | bound (name : String)
  | call (a : ReAtom.Call)
  | anyChar
  | range (lo hi : Endpoint)
  | complement (body : Node)
  /-- Flattening leaves a conditional intact. Consumption stops at
  this component and preserves both branches in the remainder. -/
  | conditional (cond yes no : Node)
  deriving DecidableEq

inductive Comparison where
  | matched
  | rejected
  | stalled
  | unsupported

/-- Variable names can differ even when their CPC identifiers coincide. -/
def sameOpaque : Node → Node → Bool
  | .var x .string, .var y .string => constId x == constId y
  | .boundVar x .string, .boundVar y .string => x.toList.map Char.toNat == y.toList.map Char.toNat
  | a, b => a == b

def compareAtom : Atom → Token → Comparison
  | .char c, .literal (.char a) => if c == a.val then .matched else .rejected
  | .char _, .anyChar => .matched
  | .char c, .range (.char lo) (.char hi) => if ReAtom.inside lo c hi then .matched else .rejected
  | .opaque a, .literal (.opaque b ..) =>
    if sameOpaque a b then .matched else if a.eoNe b then .stalled else .unsupported
  | _, _ => .stalled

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

def Part.string : Part → Node
  | .word w => .const (.string w)
  | .node n => n

def literal (w : List Nat) : Node := mkNode .STRING_TO_REGEXP #[.const (.string w)]

def join (k : Kind) (empty : Node) : List Node → Node
  | [] => empty
  | [n] => n
  | ns => mkNode k ns.toArray

def stringResult (s : List Atom) : Node :=
  join .STRING_CONCAT (.const (.string [])) ((pack s).map Part.string)

def literalRun (rev : List Letter) : Node :=
  mkNode .STRING_TO_REGEXP #[stringResult (rev.reverse.map Letter.atom)]

/-- CPC groups consecutive string atoms under a single `str.to_re`. -/
def flush (rev : List Letter) (tail : List Node) : List Node :=
  if rev.isEmpty then tail else literalRun rev :: tail

def collectRegex : List Token → List Letter → List Node
  | [], rev => flush rev []
  | .literal a :: rs, rev => collectRegex rs (a :: rev)
  | .free x :: rs, rev => flush rev (.var x .regExp :: collectRegex rs [])
  | .bound x :: rs, rev => flush rev (.boundVar x .regExp :: collectRegex rs [])
  | .call a :: rs, rev => flush rev (a.node :: collectRegex rs [])
  | .anyChar :: rs, rev => flush rev (mkNode .REGEXP_ALLCHAR #[] :: collectRegex rs [])
  | .range lo hi :: rs, rev =>
    flush rev (mkNode .REGEXP_RANGE #[lo.node, hi.node] :: collectRegex rs [])
  | .complement body :: rs, rev => flush rev (mkNode .REGEXP_COMPLEMENT #[body] :: collectRegex rs [])
  | .conditional c a b :: rs, rev => flush rev (iteNode c a b :: collectRegex rs [])

def regexNodes (r : List Token) : List Node := collectRegex r []

inductive SetOp where
  | union
  | inter

def SetOp.kind : SetOp → Kind
  | .union => .REGEXP_UNION
  | .inter => .REGEXP_INTER

mutual

inductive Pieces where
  | fixed (tokens : List Token)
  | star (before : List Token) (body after : Pieces)
  | setOp (op : SetOp) (before : List Token) (first : Pieces) (rest : Operands) (after : Pieces)

inductive Operands where
  | last (operand : Pieces)
  | next (operand : Pieces) (tail : Operands)

end

def Pieces.prepend (r : List Token) : Pieces → Pieces
  | .fixed t => .fixed (r ++ t)
  | .star p b q => .star (r ++ p) b q
  | .setOp op p a b q => .setOp op (r ++ p) a b q

def Pieces.append : Pieces → Pieces → Pieces
  | .fixed p, tail => tail.prepend p
  | .star p b q, tail => .star p b (q.append tail)
  | .setOp op p a b q, tail => .setOp op p a b (q.append tail)

def operands (p : Pieces) : List Pieces → Operands
  | [] => .last p
  | q :: qs => .next p (operands q qs)

def combine? : Kind → List Pieces → Option Pieces
  | .REGEXP_CONCAT, ps => some (ps.foldr Pieces.append (.fixed []))
  | .REGEXP_UNION, a :: b :: bs => some (.setOp .union [] a (operands b bs) (.fixed []))
  | .REGEXP_INTER, a :: b :: bs => some (.setOp .inter [] a (operands b bs) (.fixed []))
  | _, _ => none

/-- Decode directly to consumption pieces. Membership evaluation needs
constant regexes, while consumption can stop at a symbolic component. -/
def pieces? (r : Node) : Option Pieces :=
  match r with
  | .app (.kind .STRING_TO_REGEXP) ⟨[s]⟩ => do
    let ls ← (← atoms? false s).mapM letter?
    return .fixed (ls.map .literal)
  | .app (.kind .REGEXP_ALLCHAR) ⟨[]⟩ => some (.fixed [.anyChar])
  | .app (.kind .REGEXP_RANGE) ⟨[lo, hi]⟩ => do
    return .fixed [.range (← endpoint? lo) (← endpoint? hi)]
  | .app (.kind .REGEXP_COMPLEMENT) ⟨[a]⟩ => some (.fixed [.complement a])
  | .app (.kind .ITE) ⟨[c, a, b]⟩ => some (.fixed [.conditional c a b])
  | .app (.kind .REGEXP_STAR) ⟨[a]⟩ => do return .star [] (← pieces? a) (.fixed [])
  | .var x .regExp => some (.fixed [.free x])
  | .boundVar x .regExp => some (.fixed [.bound x])
  | .app (.kind k) cs => do
    if 2 ≤ cs.size then combine? k (← cs.attach.toList.mapM fun c => pieces? c.1)
    else none
  | n => if h : ReAtom.isCall n then some (.fixed [.call ⟨n, h⟩]) else none
termination_by sizeOf r
decreasing_by
  all_goals first
    | (have hs := Array.sizeOf_lt_of_mem c.2; simp [Node.app.sizeOf_spec]; omega)
    | (simp [Node.app.sizeOf_spec]; omega)

mutual

def Pieces.reverseInto (r : Pieces) (tail : Pieces) : Pieces :=
  match r with
  | .fixed p => tail.prepend p.reverse
  | .star p b q => q.reverseInto (.star [] (b.reverseInto (.fixed [])) (tail.prepend p.reverse))
  | .setOp op p a b q =>
    q.reverseInto (.setOp op [] (a.reverseInto (.fixed [])) b.reverse (tail.prepend p.reverse))

def Operands.reverse : Operands → Operands
  | .last p => .last (p.reverseInto (.fixed []))
  | .next p q => .next (p.reverseInto (.fixed [])) q.reverse

end

def Pieces.reverse (r : Pieces) : Pieces := r.reverseInto (.fixed [])

def setNode (op : SetOp) (first : List Node) (rest : List Node) : Node :=
  mkNode op.kind (join .REGEXP_CONCAT (literal []) first :: rest).toArray

mutual

def Pieces.nodes : Pieces → List Node
  | .fixed r => regexNodes r
  | .star p b q =>
    let star := mkNode .REGEXP_STAR #[join .REGEXP_CONCAT (literal []) b.nodes]
    regexNodes p ++ star :: q.nodes
  | .setOp op p a b q => regexNodes p ++ setNode op a.nodes b.nodes :: q.nodes

def Operands.nodes : Operands → List Node
  | .last p => [join .REGEXP_CONCAT (literal []) p.nodes]
  | .next p q => join .REGEXP_CONCAT (literal []) p.nodes :: q.nodes

end

def Pieces.regex (r : Pieces) : Node := join .REGEXP_CONCAT (literal []) r.nodes

mutual

def Pieces.depth : Pieces → Nat
  | .fixed _ => 0
  | .star _ b q => b.depth + q.depth + 1
  | .setOp _ _ a b q => a.depth + b.depth + q.depth + 2

def Operands.depth : Operands → Nat
  | .last p => p.depth + 1
  | .next p q => p.depth + q.depth + 1

end

mutual

def Pieces.width : Pieces → Nat
  | .fixed r => r.length
  | .star p b q => p.length + b.width + 1 + q.width
  | .setOp _ p a b q => p.length + a.width + 1 + b.width + q.width

def Operands.width : Operands → Nat
  | .last p => p.width + 1
  | .next p q => p.width + 1 + q.width

end

abbrev Pass := Option (List Atom × Pieces)

def fixedPass (p : Option (List Atom × List Token)) : Pass :=
  p.map fun (ss, rs) => (ss, .fixed rs)

/-- Each successful comparison consumes one string atom, including when
the atom represents a string of unknown length. -/
def consumeMetered : List Atom → List Token → Nat → Option (Option (List Atom × List Token) × Nat)
  | a :: cs, p :: ps, budget + 1 =>
    match compareAtom a p with
    | .matched => consumeMetered cs ps budget
    | .rejected => some (none, budget)
    | .stalled => some (some (a :: cs, p :: ps), budget + 1)
    | .unsupported => none
  | _ :: _, _ :: _, 0 => none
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

structure Consumption where
  pass : Pass
  consumed : Nat
  remaining : Nat

def Consumption.advance (r : Consumption) (length : Nat) : Consumption :=
  { r with consumed := length + r.consumed }

def Consumption.operandMatch (r : Consumption) : OperandMatch :=
  match r.pass with
  | none => .rejected
  | some (_, .fixed []) => .matched r.consumed
  | some _ => .stalled

mutual

def consumePieces (s : List Atom) (fuel : List Atom) (r : Pieces) (budget : Nat) : Option Consumption := do
  let n + 1 := budget | none
  match r with
  | .fixed p =>
    let (out, left) ← consumeMetered s p n
    return ⟨fixedPass out, n - left, left⟩
  | .star p b q =>
    let (out, left) ← consumeMetered s p n
    match out with
    | none => return ⟨none, 0, left⟩
    | some (ss, []) => return (← consumeInnerStar b q ss fuel left).advance (n - left)
    | some (ss, t :: ts) => return ⟨some (ss, .star (t :: ts) b q), n - left, left⟩
  | .setOp op p a b q =>
    let (out, left) ← consumeMetered s p n
    let used := n - left
    match out with
    | none => return ⟨none, 0, left⟩
    | some (ss, t :: ts) => return ⟨some (ss, .setOp op (t :: ts) a b q), used, left⟩
    | some ([], []) => return ⟨some ([], .setOp op [] a b q), used, left⟩
    | some (ss@(_ :: _), []) =>
      let (matched, left) ← consumeSet op ss fuel (.next a b) left
      match matched with
      | .rejected => return ⟨none, 0, left⟩
      | .stalled => return ⟨some (ss, .setOp op [] a b q), used, left⟩
      | .matched length => return (← consumePieces (ss.drop length) fuel q left).advance (used + length)
termination_by (r.depth, fuel.length, 1)
decreasing_by
  · exact .right _ (.right _ (by decide))
  · apply Prod.Lex.left
    simp [Pieces.depth, Operands.depth]
    omega
  · apply Prod.Lex.left
    simp [Pieces.depth]
    omega

/-- Consume a repetition when the trailing regex fails. Speculative calls on the
tail spend the same budget as the main pass, including their own lookahead. -/
def consumeInnerStar (b q : Pieces) (s fuel : List Atom) (budget : Nat) : Option Consumption := do
  let n + 1 := budget | none
  let unchanged : Pass := some (s, .star [] b q)
  match s, fuel with
  | _ :: _, _ :: rest =>
    let body ← consumePieces s fuel b n
    match body.operandMatch with
    | .rejected => consumePieces s fuel q body.remaining
    | .matched used =>
      if used == 0 then return ⟨unchanged, 0, body.remaining⟩
      let tail ← consumePieces s fuel q body.remaining
      if tail.pass.isNone then
        return (← consumeInnerStar b q (s.drop used) rest tail.remaining).advance used
      else return ⟨unchanged, 0, tail.remaining⟩
    | .stalled => return ⟨unchanged, 0, body.remaining⟩
  | _, _ => return ⟨unchanged, 0, n⟩
termination_by (b.depth + q.depth + 1, fuel.length, 0)
decreasing_by
  all_goals first
    | exact .right _ (.left _ _ (Nat.lt_succ_self _))
    | (apply Prod.Lex.left; omega)

/-- Advance only when the relevant operands consume the same whole prefix.
Any rejection decides an intersection. Unions skip rejecting operands. -/
def consumeSet (op : SetOp) (s fuel : List Atom) : Operands → Nat → Option (OperandMatch × Nat)
  | .last p, budget => do
    let r ← consumePieces s fuel p budget
    return (r.operandMatch, r.remaining)
  | .next p ps, budget => do
    let r ← consumePieces s fuel p budget
    match op, r.operandMatch with
    | .union, .rejected => consumeSet op s fuel ps r.remaining
    | .inter, .rejected | .union, .stalled => return (r.operandMatch, r.remaining)
    | .inter, .stalled =>
      let (rest, left) ← consumeSet op s fuel ps r.remaining
      return (if rest.isRejected then .rejected else .stalled, left)
    | _, .matched length =>
      let (rest, left) ← consumeSet op s fuel ps r.remaining
      return (OperandMatch.mergeMatched op length rest, left)
termination_by r _ => (r.depth, fuel.length, 1)
decreasing_by
  all_goals apply Prod.Lex.left
  all_goals simp [Operands.depth] <;> omega

end

def consumePass (s : List Atom) (r : Pieces) : Option Pass :=
  (consumePieces s s r (4 * (s.length + r.width + 1))).map Consumption.pass

def Pieces.isEmpty : Pieces → Bool
  | .fixed [] => true
  | _ => false

/-- A partial suffix match of a starred body leaves the original input
for the prefix pass. A complete match restores the original star. -/
def consumeBoth (starred : Bool) (s : List Atom) (r : Pieces) : Option Pass := do
  match ← consumePass s.reverse r.reverse with
  | none => some none
  | some (ss, rs) =>
    if starred && !rs.isEmpty then consumePass s r
    else consumePass ss.reverse rs.reverse

inductive Pattern where
  | plain (pieces : Pieces)
  | starred (star : Node) (body : Pieces)

def pattern? (n : Node) : Option Pattern :=
  match n with
  | .app (.kind .REGEXP_STAR) ⟨[a]⟩ => (pieces? a).map (.starred n)
  | _ => (pieces? n).map .plain

def input? : Node → Option (List Atom × Pattern)
  | .app (.kind .STRING_IN_REGEXP) ⟨[s, r]⟩ => do
    return (← atoms? false s, ← pattern? r)
  | _ => none

def rhs? (s : List Atom) : Pattern → Option (Option Node)
  | .plain r => (consumeBoth false s r).map fun
    | none => some mkFalse
    | some (ss, rs) => some (ReSigma.membership (stringResult ss) rs.regex)
  | .starred star r => (consumeBoth true s r).map fun
    | none => some mkFalse
    | some (ss, rs) => if rs.isEmpty then some (ReSigma.membership (stringResult ss) star) else none

def Ok (n m : Node) : Prop :=
  ∃ input, input? n = some input ∧ rhs? input.1 input.2 = some (some m) ∧ (eqNode n m).smtTypeF = .Bool

def cmds (n m : Node) : CCmdList :=
  .cons (.step .str_in_re_consume (.cons (eqFormula n m) .nil) .nil) .nil

end Telos.ReConsume
