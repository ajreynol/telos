import Telos.Core.Theory.Strings.ReComposite
import Telos.Core.Theory.Strings.ReConsume

/-! Flattened regexes for inclusion. Reuse consumption's tokens, including
symbolic strings. Only a literal membership test needs derivatives. -/

namespace Telos.ReIncl

open ReComposite ReConsume

inductive Flat where
  | epsilon | empty | all
  | atom (t : Token)
  | star (r : Flat)
  | binary (k : Binary) (a b : Flat)
  deriving DecidableEq

def catList (rs : List Flat) : Flat := rs.foldr (.binary .concat) .epsilon

def binary : SetOp → Binary
  | .union => .union
  | .inter => .inter

mutual

/-- Each star body and each operand of a union or intersection is itself
a concatenation, including its empty-word terminator. -/
def flatten : Pieces → List Flat
  | .fixed p => p.map .atom
  | .star p b q => p.map .atom ++ .star (catList (flatten b)) :: flatten q
  | .setOp k p a b q =>
    let set := Flat.binary (binary k) (catList (flatten a)) (flatOperands k b)
    p.map .atom ++ set :: flatten q

def flatOperands (k : SetOp) : Operands → Flat
  | .last p => .binary (binary k) (catList (flatten p)) (match k with | .union => .empty | .inter => .all)
  | .next p ps => .binary (binary k) (catList (flatten p)) (flatOperands k ps)

end

def flat? : Node → Option Flat
  | .app (.kind .REGEXP_NONE) ⟨[]⟩ => some (catList [.empty])
  | .app (.kind .REGEXP_ALL) ⟨[]⟩ => some (catList [.all])
  | n => (pieces? n).map (catList ∘ flatten)

/-- Cache keys use structural equality. CPC equality can also identify
distinct nodes, so only reject a pair of symbols when their terms differ. -/
def sameNode? (a b : Node) : Option Bool :=
  if sameOpaque a b then some true else if a.eoNe b then some false else none

def sameEndpoint? : Endpoint → Endpoint → Option Bool
  | .char a, .char b => some (a == b)
  | .symbolic a _, .symbolic b _ => sameNode? a b
  | _, _ => some false

def sameToken? : Token → Token → Option Bool
  | .free x, .free y => some (constId x == constId y)
  | .bound x, .bound y => some (x.toList.map Char.toNat == y.toList.map Char.toNat)
  | .literal (.opaque a ..), .literal (.opaque b ..)
  | .complement a, .complement b => sameNode? a b
  | .call a, .call b => sameNode? a.node b.node
  | .range l h, .range i j => do
    if !(← sameEndpoint? l i) then return false
    sameEndpoint? h j
  | .conditional c a b, .conditional d x y => do
    if !(← sameNode? c d) then return false
    if !(← sameNode? a x) then return false
    sameNode? b y
  | a, b => some (decide (a = b))

def sameFlat? : Flat → Flat → Option Bool
  | .atom a, .atom b => sameToken? a b
  | .star a, .star b => sameFlat? a b
  | .binary k a b, .binary l c d => do
    if k != l then return false
    if !(← sameFlat? a c) then return false
    sameFlat? b d
  | a, b => some (decide (a = b))

def constant? : Flat → Option Regex
  | .atom (.free _) | .atom (.bound _) | .atom (.conditional ..) | .atom (.call _) => none
  | .epsilon => some (.word [])
  | .empty => some .empty
  | .all => some .all
  | .atom (.literal (.char c)) => some (.word [c.val])
  | .atom (.literal (.opaque ..)) => none
  | .atom .anyChar => some .allchar
  | .atom (.range (.char l) (.char h)) => some (.range l h)
  | .atom (.range ..) => none
  | .atom (.complement n) => (decode? n).map .complement
  | .star a => (constant? a).map .star
  | .binary k a b => do return .binary k (← constant? a) (← constant? b)

/-- A star accepts the empty word without inspecting its body.
CPC needs both operands of a union, intersection or concatenation. -/
def Flat.nullable? : Flat → Option Verdict
  | .epsilon | .all | .star _ => some (.value true)
  | .atom (.free _) | .atom (.bound _) | .atom (.conditional ..) | .atom (.call _) => some .stuck
  | .atom (.literal (.opaque ..)) => some .stuck
  | .atom (.complement n) => (nodeNullable? n).map Verdict.neg
  | .binary k a b => do return Verdict.combine k (← a.nullable?) (← b.nullable?)
  | _ => some (.value false)

/-- A derivative needs both operands of a set operation and the body of
a star. Concatenation also tests whether the head can be skipped. A
blocked test stops CPC even if the head's derivative is known. -/
def Flat.blocked : Flat → Bool
  | .atom (.free _) | .atom (.bound _) | .atom (.conditional ..) | .atom (.call _) => true
  | .atom (.literal (.opaque ..)) => true
  | .atom (.range (.char _) (.char _)) => false
  | .atom (.range ..) => true
  | .atom (.complement n) => blockedTest true n
  | .star a => a.blocked
  | .binary .concat a b =>
    a.blocked || match a.nullable? with
      | some .stuck => true
      | some (.value true) => b.blocked
      | _ => false
  | .binary _ a b => a.blocked || b.blocked
  | _ => false

/-- Appending a suffix to a star derivative requires a concatenation
list with the same empty-word terminator as the derivative. -/
def Flat.terminated : Flat → Bool
  | .epsilon => true
  | .binary .concat _ b => b.terminated
  | _ => false

def Flat.unaryPrefix : Flat → Bool
  | .star _ | .atom (.complement _) => true
  | _ => false

mutual

/-- Flattening wraps each operand of a set operation and each star
body in a concatenation. Check its terminator once for the whole list. -/
def Flat.operand? (c : Nat) (r : Flat) : Option Residual := do
  if let some re := constant? r then return .ofRegex (← derive? c re)
  match r with
  | t@(.binary .concat ..) =>
    if !t.terminated then none
    return (← t.concatResult? c).residual
  | a => a.component? c
termination_by (sizeOf r, 2)
decreasing_by all_goals subst_vars; simp_wf; decreasing_tactic

/-- The last component keeps its derivative when its nullability is
known. Earlier components can consume the character or leave it to
the suffix, just as they do in an unflattened expression. -/
def Flat.concatResult? (c : Nat) : Flat → Option ConcatResult
  | .binary .concat a .epsilon => do
    let .value b ← a.nullable? | none
    return ⟨← a.component? c, some (Verdict.value b)⟩
  | .binary .concat a b@(.binary .concat ..) => do
    let p ← match (constant? a).bind (constantPrefix? c) with
      | some p => some p
      | none => do symbolicPrefix? a.nullable? a.unaryPrefix (← a.component? c)
    concatStep? p b.nullable? (fun _ => b.concatResult? c)
  | _ => none
termination_by r => (sizeOf r, 1)
decreasing_by all_goals subst_vars; simp_wf; decreasing_tactic

/-- Inside a concatenation we also need to know that any union
derivative is a proper list. Use the set fold to establish that. -/
def Flat.component? (c : Nat) : Flat → Option Residual
  | .star a => (a.operand? c).map Residual.star
  | .atom (.complement n) => (residual? c n).map Residual.neg
  | r@(.binary k ..) => if k == .concat then none else r.merged? k c
  | a => do
    let d ← derive? c (← constant? a)
    if hasHead .union d then none
    return .ofRegex d
termination_by r => (sizeOf r, 1)
decreasing_by all_goals subst_vars; simp_wf; decreasing_tactic

def Flat.merged? (k : Binary) (c : Nat) : Flat → Option Residual
  | .empty => if k == .union then some (.identity k) else none
  | .all => if k == .inter then some (.identity k) else none
  | .binary j a b => do
    if k != j then none
    (← a.operand? c).merge? k (← b.merged? k c)
  | _ => none
termination_by r => (sizeOf r, 0)
decreasing_by all_goals subst_vars; simp_wf; decreasing_tactic

end

/-- A blocked derivative stops the search, even inside a star. -/
def Flat.char? (c : Nat) (r : Flat) : Option Verdict :=
  if r.blocked then some .stuck else
  match constant? r with
  | some re => (acceptsChar? c re).map .value
  | none => (r.operand? c).map Residual.test

/-- A prefix of single-character wildcards followed by a universal star. -/
def unbound : Flat → Bool
  | .binary .concat (.star (.binary .concat (.atom .anyChar) .epsilon)) _ => true
  | .binary .concat (.atom .anyChar) r => unbound r
  | _ => false

/-- Compare both endpoints. CPC requires each to be a valid character. -/
def ranges? (l h i j : Nat) : Option Bool :=
  if ReAtom.code l < 0 || ReAtom.code h < 0 || ReAtom.code i < 0 || ReAtom.code j < 0 then none
  else some (ReAtom.inside l i h && ReAtom.inside l j h)

private def hashEndpoint : Endpoint → UInt64
  | .char c => hash c
  | .symbolic n _ => hash n

/-- Bound the cost of hashing shared suffixes. -/
def hashFlat : Nat → Flat → UInt64
  | 0, _ => 0
  | _ + 1, .atom (.free x) => mixHash 8 (hash x)
  | _ + 1, .atom (.bound x) => mixHash 9 (hash x)
  | _ + 1, .atom (.call a) => mixHash 11 (hash a.node)
  | _ + 1, .atom (.conditional c a b) => mixHash 10 (hash (c, a, b))
  | _ + 1, .atom (.literal (.char c)) => mixHash 1 (hash c.val)
  | _ + 1, .atom (.literal (.opaque n ..)) => mixHash 2 (hash n)
  | _ + 1, .atom (.range i j) => mixHash (hashEndpoint i) (hashEndpoint j)
  | _ + 1, .atom (.complement n) => mixHash 3 (hash n)
  | n + 1, .star r => mixHash 4 (hashFlat n r)
  | n + 1, .binary k a b => mixHash (k.ctorIdx.toUInt64 + 5) (mixHash (hashFlat n a) (hashFlat n b))
  | _ + 1, r => r.ctorIdx.toUInt64

end Telos.ReIncl
