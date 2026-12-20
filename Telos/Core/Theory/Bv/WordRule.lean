import Telos.Core.Theory.Bv.BitNorm

/-!
# Rewrite rules of bit-vector operators

Rules of cvc5's bit-vector rewriter that are one CPC step each:
`BitwiseSlicing`, `ExtractNot`, `ExtractExtract`, `SubEliminate`,
`RepeatEliminate`, negated bitwise operators, `ZeroExtendEliminate`,
`ShlByConst`, `LshrByConst` and `AshrByConst`. CPC's
checker types and compares the whole terms at each step. The two sides of a
`WordRule` are built from its arguments, and the side condition compares them
with the terms of the step, which looks only at their top levels; its soundness
is `WordRule.equiv` (`verification/TelosProofs/Core/Theory/Bv/WordRule.lean`).
-/

namespace Telos

/-- The three CPC ways to split a concatenation under a bitwise operation. -/
inductive PullUp where
  | last | first | three

def PullUp.groups (split : PullUp) (cs : List Node) : List (List Node) :=
  match split with
  | .last => [cs.dropLast, cs.drop (cs.length - 1)]
  | .first => [cs.take 1, cs.drop 1]
  | .three => if cs.length == 3 then cs.map fun c => [c] else []

inductive WordRule where
  /-- Pull a concatenation out of AND, OR or XOR, slicing the other operands
  at the same boundaries. -/
  | pullUp (op : BitOp) (split : PullUp) (before cs after : List Node)
  /-- `(op before… c after…)`, `c` the constant `v` of width `w`, to the
  concatenation of `(op c a)`, sliced into the runs of equal bits of `c`, where
  `a` is the application of `op` to the other terms. -/
  | slicing (op : BitOp) (w v : Nat) (before after : List Node)
  /-- `((_ extract hi lo) (bvnot x))` to `(bvnot ((_ extract hi lo) x))`. -/
  | extractNot (hi lo : Nat) (x : Node)
  /-- `((_ extract l k) ((_ extract j i) x))` to `((_ extract i+l i+k) x)`. -/
  | extractExtract (l k j i : Nat) (x : Node)
  /-- `(bvsub x y)` to `(bvadd x (bvneg y))`. -/
  | subEliminate (x y : Node)
  /-- Concatenate `k` copies of the same word. -/
  | repeatEliminate (k : Nat) (x : Node)
  /-- NAND, NOR or XNOR as the complement of the corresponding operation. -/
  | negated (op : BitOp) (x y : Node)
  /-- XOR with all ones complements the remaining operands. -/
  | xorOnes (w : Nat) (before after : List Node)
  /-- `((_ zero_extend k) x)` to `(concat 0 x)`. -/
  | zeroExtend (k : Nat) (x : Node)
  /-- `(bvshl x a)` to `(concat ((_ extract w-1-a 0) x) 0)`. -/
  | shlConst (x : Node) (a : Nat)
  /-- Replace a factor ±2^a by a shift of the remaining product. -/
  | mulPow2 (negative : Bool) (w a : Nat) (before after : List Node)
  /-- `(bvlshr x a)` to `(concat 0 ((_ extract w-1 a) x))`. -/
  | lshrConst (x : Node) (a : Nat)
  /-- `(bvashr x a)` to the sign of `x` repeated and `((_ extract w-1 a) x)`. -/
  | ashrConst (x : Node) (a : Nat)

namespace WordRule

open ExtractConcat

/-- The bit-vector constant `v` of width `w`. -/
def bv (w v : Nat) : Node := .const (.bitVector w v)

def product : List Node → Node
  | [x] => x
  | xs => .app (.kind .BITVECTOR_MULT) xs.toArray

def signedProduct (negative : Bool) (xs : List Node) : Node :=
  if negative then .app (.kind .BITVECTOR_NEG) #[product xs] else product xs

def factor (negative : Bool) (w a : Nat) : Node :=
  bv w (if negative then 2 ^ w - 2 ^ a else 2 ^ a)

/-- The runs of equal bits of `v`, as `(hi, lo)`, from bit `start` down to bit
`0`, where the bits from `start` down to `e` are equal. -/
def runs (v start : Nat) : Nat → List (Nat × Nat)
  | 0 => [(start, 0)]
  | e + 1 => if v.testBit e = v.testBit (e + 1) then runs v start e else (start, e + 1) :: runs v e e

/-- `op` applied to the terms. -/
def nary (op : BitOp) : List Node → Node
  | [x] => x
  | xs => .app (.kind op.kind) xs.toArray

/-- `op` applied to the bits `r` of `c` and `a`. -/
def slice (op : BitOp) (c a : Node) (r : Nat × Nat) : Node :=
  .app (.kind op.kind) #[extractNode r.1 r.2 c, extractNode r.1 r.2 a]

/-- Process the low groups first. Their combined width is the offset of
the next extract. Each group stays intact on the right-hand side. -/
def pullPieces (op : BitOp) (rest : Node) : List (List Node) → Option (Nat × List Node)
  | [] => some (0, [])
  | g :: gs =>
    match pullPieces op rest gs, join g with
    | some (lo, ps), some p =>
      match width? p with
      | some w =>
        let ext := extractNode (w + lo - 1) lo rest
        if 0 < w ∧ width? ext = some w ∧ ∀ c ∈ g, (width? c).isSome then
          some (w + lo, Node.mkNode op.kind #[ext, p] :: ps)
        else none
      | none => none
    | _, _ => none

def pullSides (op : BitOp) (before after : List Node) (gs : List (List Node)) :
    Option (Node × Node) :=
  let rest := before ++ after
  match join gs.flatten, pullPieces op (nary op rest) gs with
  | some c, some (w, ps) =>
    match join ps with
    | some m =>
      if rest ≠ [] ∧ width? c = some w ∧ width? m = some w ∧ ∀ x ∈ rest, width? x = some w then
        some (nary op (before ++ c :: after), m)
      else none
    | none => none
  | _, _ => none

def negatedKind : BitOp → Kind
  | .and => .BITVECTOR_NAND
  | .or => .BITVECTOR_NOR
  | .xor => .BITVECTOR_XNOR

/-- The two sides of a rule, if it applies. -/
def sides : WordRule → Option (Node × Node)
  | .pullUp op split before cs after => pullSides op before after (split.groups cs)
  | .slicing op w v before after =>
    let c := bv w v
    let rest := before ++ after
    let rs := runs v (w - 1) (w - 1)
    if 0 < w ∧ rest ≠ [] ∧ width? c = some w ∧ (∀ x ∈ rest, width? x = some w) ∧
        ∀ r ∈ rs, width? (extractNode r.1 r.2 c) = some (r.1 + 1 - r.2) then
      (join (rs.map (slice op c (nary op rest)))).map (nary op (before ++ c :: after), ·)
    else none
  | .extractNot hi lo x =>
    match width? x with
    | some w =>
      if lo ≤ hi ∧ hi < w then
        some (extractNode hi lo (.app (.kind .BITVECTOR_NOT) #[x]),
          .app (.kind .BITVECTOR_NOT) #[extractNode hi lo x])
      else none
    | none => none
  | .extractExtract l k j i x =>
    if (width? x).isSome ∧ k ≤ l ∧ i + l ≤ j then
      some (extractNode l k (extractNode j i x), extractNode (i + l) (i + k) x)
    else none
  | .subEliminate x y =>
    if (width? x).isSome ∧ width? y = width? x then
      some (.app (.kind .BITVECTOR_SUB) #[x, y],
        .app (.kind .BITVECTOR_ADD) #[x, .app (.kind .BITVECTOR_NEG) #[y]])
    else none
  | .repeatEliminate k x =>
    if 0 < k ∧ k < 4294967296 ∧ (width? x).isSome then
      (join (List.replicate k x)).map (.app (.indexed .BITVECTOR_REPEAT #[(k : Int)]) #[x], ·)
    else none
  | .negated op x y =>
    if (width? x).isSome ∧ width? y = width? x then
      some (.app (.kind (negatedKind op)) #[x, y],
        .app (.kind .BITVECTOR_NOT) #[.app (.kind op.kind) #[x, y]])
    else none
  | .xorOnes w before after =>
    let c := bv w (2 ^ w - 1)
    let rest := before ++ after
    if w < 4294967296 ∧ rest ≠ [] ∧ width? c = some w ∧ (∀ t ∈ rest, width? t = some w) then
      some (nary .xor (before ++ c :: after), .app (.kind .BITVECTOR_NOT) #[nary .xor rest])
    else none
  | .zeroExtend k x =>
    if (width? x).isSome then
      (join [bv k 0, x]).map (.app (.indexed .BITVECTOR_ZERO_EXTEND #[(k : Int)]) #[x], ·)
    else none
  | .shlConst x a =>
    match width? x with
    | some w =>
      if a < w then
        (join [extractNode (w - (1 + a)) 0 x, bv a 0]).map (.app (.kind .BITVECTOR_SHL) #[x, bv w a], ·)
      else none
    | none => none
  | .mulPow2 neg w a before after =>
    let rest := before ++ after
    let x := signedProduct neg rest
    if a < w ∧ w < 4294967296 ∧ rest ≠ [] ∧ width? (factor neg w a) = some w ∧
        (∀ c ∈ rest, width? c = some w) ∧ width? x = some w then
      (join [extractNode (w - (1 + a)) 0 x, bv a 0]).map
        (.app (.kind .BITVECTOR_MULT) (before ++ factor neg w a :: after).toArray, ·)
    else none
  | .lshrConst x a =>
    match width? x with
    | some w =>
      if a < w then
        (join [bv a 0, extractNode (w - 1) a x]).map (.app (.kind .BITVECTOR_LSHR) #[x, bv w a], ·)
      else none
    | none => none
  | .ashrConst x a =>
    match width? x with
    | some w =>
      if 0 < a ∧ a < w then
        (join [.app (.indexed .BITVECTOR_REPEAT #[(a : Int)]) #[extractNode (w - 1) (w - 1) x],
          extractNode (w - 1) a x]).map (.app (.kind .BITVECTOR_ASHR) #[x, bv w a], ·)
      else none
    | none => none

def Ok (r : WordRule) (n m : Node) : Prop :=
  r.sides = some (n, m) ∧ n.sameCheckedType m = true

instance (r : WordRule) (n m : Node) : Decidable (r.Ok n m) := by unfold Ok; infer_instance

end WordRule

end Telos
