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

/-- A derivative needs both operands of a set operation and the body of
a star. Concatenation also tests whether the head can be skipped. A
blocked test stops CPC even if the head's derivative is known. -/
def Flat.blocked : Flat → Bool
  | .atom (.free _) | .atom (.bound _) => true
  | .atom (.literal (.opaque ..)) => true
  | .atom (.complement n) => blockedTest true n
  | .star a => a.blocked
  | .binary .concat a b =>
    a.blocked || match a.nullable? with
      | some .stuck => true
      | some (.value true) => b.blocked
      | _ => false
  | .binary _ a b => a.blocked || b.blocked
  | _ => false

/-- A flattened concatenation ends in an explicit empty word. Keep the
terminator on the suffix when computing its derivative. -/
def Flat.concatResult? (c : Nat) : Flat → Option ConcatResult
  | .binary .concat a b@(.binary .concat _ _) => do
    concatStep? (← constantPrefix? c (← constant? a)) b.nullable? (fun _ => b.concatResult? c)
  | _ => none

mutual

/-- The empty word terminating a flattened operand preserves the
derivative when CPC can decide whether to skip the preceding term. -/
def Flat.operand? (c : Nat) : Flat → Option Residual
  | .binary .concat (.star a) .epsilon => (a.operand? c).map Residual.star
  | r => do
    -- Constant derivatives can also merge two lists with the same head.
    if let some re := constant? r then return .ofRegex (← derive? c re)
    if let .binary .concat a@(.binary k ..) .epsilon := r then
      if k == .concat then none
      let .value _ ← a.nullable? | none
      return ← a.merged? k c
    (r.concatResult? c).map ConcatResult.residual

def Flat.merged? (k : Binary) (c : Nat) : Flat → Option Residual
  | .empty => if k == .union then some (.identity k) else none
  | .all => if k == .inter then some (.identity k) else none
  | .binary j a b => do
    if k != j then none
    (← a.operand? c).merge? k (← b.merged? k c)
  | _ => none

end

/-- A set operation or star can consume the character itself. When
it can be skipped, also consider the derivative of the suffix. -/
def Flat.follow? (b : Flat) (c : Nat) (skip : Bool) (v : Verdict) : Option Verdict := do
  let .value w ← b.nullable? | none
  let left := Verdict.combine .concat v (.value w)
  if skip then return (← (← b.operand? c).merge? .union (.operand .concat left)).test
  return left

def Flat.setPrefix? (k : Binary) (a b : Flat) (c : Nat) : Option Verdict := do
  let .value skip ← a.nullable? | none
  b.follow? c skip (← a.merged? k c).test

/-- A nullable complement can leave the character to the suffix. -/
def Flat.complementPrefix? (n : Node) (b : Flat) (c : Nat) : Option Verdict := do
  match ← nodeNullable? n with
  | .stuck => return .stuck
  | .value true => return Verdict.combine .concat (← (partialChar? c n).map Verdict.neg) (← b.nullable?)
  | .value false => b.follow? c true (← (partialChar? c n).map Verdict.neg)

/-- Appending a suffix to a star derivative requires a concatenation
list with the same empty-word terminator as the derivative. -/
def Flat.terminated : Flat → Bool
  | .epsilon => true
  | .binary .concat _ b => b.terminated
  | _ => false

/-- Flattened input words have at most one character. Symbolic suffixes
use the same derivative and nullability tests as membership. -/
def Flat.charBase? (r : Flat) (c : Nat) : Option Verdict := do
  if r.blocked then return .stuck
  if let some re := constant? r then return .value (← accepts? [c] re)
  if let .atom (.complement n) := r then return ← (partialChar? c n).map Verdict.neg
  if let .binary .union .. := r then return (← r.merged? .union c).test
  if let .binary .inter .. := r then return (← r.merged? .inter c).test
  if let some s := r.concatResult? c then return s.residual.test
  match r with
  | .binary .concat (.atom (.complement n)) b => b.complementPrefix? n c
  | .binary .concat a@(.binary .union ..) b@(.binary .concat ..) => setPrefix? .union a b c
  | .binary .concat a@(.binary .inter ..) b@(.binary .concat ..) => setPrefix? .inter a b c
  | _ => none

/-- A single character matches a star exactly when it matches the body.
A trailing empty word preserves that test only when CPC can decide the
nullability of the preceding expression. -/
def Flat.char? (c : Nat) : Flat → Option Verdict
  | .star r => r.char? c
  | r@(.binary .concat a .epsilon) =>
    match a.nullable? with
    | some .stuck => some .stuck
    | some (.value _) => a.char? c
    | none => r.charBase? c
  | r@(.binary .concat (.star a) b@(.binary .concat ..)) => do
    if let some v := r.charBase? c then return v
    if !b.terminated then none
    b.follow? c true (← a.char? c)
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
