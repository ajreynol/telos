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

def sameToken? : Token → Token → Option Bool
  | .free x, .free y => some (constId x == constId y)
  | .bound x, .bound y => some (x.toList.map Char.toNat == y.toList.map Char.toNat)
  | .literal (.opaque a ..), .literal (.opaque b ..)
  | .complement a, .complement b => sameNode? a b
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
  | .atom (.free _) | .atom (.bound _) => none
  | .epsilon => some (.word [])
  | .empty => some .empty
  | .all => some .all
  | .atom (.literal (.char c)) => some (.word [c.val])
  | .atom (.literal (.opaque ..)) => none
  | .atom .anyChar => some .allchar
  | .atom (.range l h) => some (.range l h)
  | .atom (.complement n) => (decode? n).map .complement
  | .star a => (constant? a).map .star
  | .binary k a b => do return .binary k (← constant? a) (← constant? b)

/-- A star accepts the empty word without inspecting its body.
CPC needs both operands of a union, intersection or concatenation. -/
def Flat.nullable? : Flat → Option Verdict
  | .epsilon | .all | .star _ => some (.value true)
  | .atom (.free _) | .atom (.bound _) => some .stuck
  | .atom (.literal (.opaque ..)) => some .stuck
  | .atom (.complement n) => (nodeNullable? n).map Verdict.neg
  | .binary k a b => do return Verdict.combine k (← a.nullable?) (← b.nullable?)
  | _ => some (.value false)

/-- A derivative needs both operands of a set operation, the body of a
star, and every prefix of a concatenation up to the first nonnullable part. -/
def Flat.blocked : Flat → Bool
  | .atom (.free _) | .atom (.bound _) => true
  | .atom (.literal (.opaque ..)) => true
  | .atom (.complement n) => blockedTest true n
  | .star a => a.blocked
  | .binary .concat a b =>
    a.blocked || (if let some (.value true) := a.nullable? then b.blocked else false)
  | .binary _ a b => a.blocked || b.blocked
  | _ => false

/-- A nullable prefix whose derivative is a star can also leave the
character to the next component. If that component consumes it, the
answer is the nullability of the tail. If it rejects it, only the
original suffix can remain. -/
def Flat.afterStar? (b : Flat) (c : Nat) : Option Verdict := do
  let .binary .concat a t@(.binary .concat _ _) := b | none
  let re ← constant? a
  if nullable re then none
  match ← derive? c re with
  | .empty => b.nullable?
  | .word [] => t.nullable?
  | _ => none

/-- For a nullable complement, the character may also belong to the
remaining components. The two derivatives are merged by union. -/
def Flat.complementPrefix? (n : Node) (b : Flat) (c : Nat) : Option Verdict := do
  match ← nodeNullable? n with
  | .stuck => return .stuck
  | .value true => return Verdict.combine .concat (← (partialChar? c n).map Verdict.neg) (← b.nullable?)
  | .value false =>
    let re ← constant? b
    let d ← derive? c re
    let v ← partialChar? c n
    (Residual.ofRegex d).merge? .union (Verdict.combine .concat v.neg (.value (nullable re)))

/-- Each flattened operand is a concatenation with an empty-word terminator. -/
def Flat.operand? (c : Nat) (r : Flat) : Option Residual := do
  if let some re := constant? r then return .ofRegex (← derive? c re)
  let .binary .concat a b@(.binary .concat _ _) := r | none
  let re ← constant? a
  if nullable re then none
  Residual.concat? (← derive? c re) (fun _ => b.nullable?)

def Flat.merged? (k : Binary) (c : Nat) : Flat → Option Verdict
  | .empty => if k == .union then some (.value false) else none
  | .all => if k == .inter then some (.value true) else none
  | .binary j a b => do
    if k != j then none
    (← a.operand? c).merge? k (← b.merged? k c)
  | _ => none

/-- Flattened input words have at most one character. With a nonnullable
constant prefix, a failed derivative rejects the word immediately and an
empty-word derivative only needs the suffix's nullability. -/
def Flat.charBase? (r : Flat) (c : Nat) : Option Verdict := do
  if r.blocked then return .stuck
  if let some re := constant? r then return .value (← accepts? [c] re)
  if let .atom (.complement n) := r then return ← (partialChar? c n).map Verdict.neg
  if let .binary .union .. := r then return ← r.merged? .union c
  if let .binary .inter .. := r then return ← r.merged? .inter c
  let .binary .concat a b := r | none
  if let .atom (.complement n) := a then return ← b.complementPrefix? n c
  let re ← constant? a
  if nullable re then
    let .star _ ← derive? c re | none
    return ← b.afterStar? c
  match ← derive? c re with
  | .empty => return .value false
  | .word [] => b.nullable?
  | _ => none

/-- For a single character, a star and its body give the same answer.
The star appended to the derivative is always nullable. -/
def Flat.char? (c : Nat) : Flat → Option Verdict
  | .star r => r.char? c
  | r => r.charBase? c

/-- A prefix of single-character wildcards followed by a universal star. -/
def unbound : Flat → Bool
  | .binary .concat (.star (.binary .concat (.atom .anyChar) .epsilon)) _ => true
  | .binary .concat (.atom .anyChar) r => unbound r
  | _ => false

/-- Compare both endpoints. CPC requires each to be a valid character. -/
def ranges? (l h i j : Nat) : Option Bool :=
  if ReAtom.code l < 0 || ReAtom.code h < 0 || ReAtom.code i < 0 || ReAtom.code j < 0 then none
  else some (ReAtom.inside l i h && ReAtom.inside l j h)

/-- Bound the cost of hashing shared suffixes. -/
def hashFlat : Nat → Flat → UInt64
  | 0, _ => 0
  | _ + 1, .atom (.free x) => mixHash 8 (hash x)
  | _ + 1, .atom (.bound x) => mixHash 9 (hash x)
  | _ + 1, .atom (.literal (.char c)) => mixHash 1 (hash c.val)
  | _ + 1, .atom (.literal (.opaque n ..)) => mixHash 2 (hash n)
  | _ + 1, .atom (.range i j) => mixHash (hash i) (hash j)
  | _ + 1, .atom (.complement n) => mixHash 3 (hash n)
  | n + 1, .star r => mixHash 4 (hashFlat n r)
  | n + 1, .binary k a b => mixHash (k.ctorIdx.toUInt64 + 5) (mixHash (hashFlat n a) (hashFlat n b))
  | _ + 1, r => r.ctorIdx.toUInt64

end Telos.ReIncl
