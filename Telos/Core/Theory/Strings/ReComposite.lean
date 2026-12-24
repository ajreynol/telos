import Telos.Core.Theory.Strings.ReAtom
import Telos.Core.Theory.Strings.Multiset
import Telos.Core.Theory.Strings.ReNullable

/-! Regex membership by derivatives on constant expressions. -/

namespace Telos.ReComposite

open Node

inductive Binary where
  | concat | union | inter
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

inductive Regex where
  | empty | all | allchar
  | word (cs : List Nat)
  | range (lo hi : Nat)
  | star (a : Regex)
  | complement (a : Regex)
  | binary (op : Binary) (a b : Regex)
  deriving DecidableEq

instance : BEq Regex := ⟨fun a b => decide (a = b)⟩

instance : LawfulBEq Regex where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

def Binary.nil : Binary → Regex
  | .concat => .word []
  | .union => .empty
  | .inter => .all

def chain (op : Binary) (xs : List Regex) : Regex := xs.foldr (.binary op) op.nil

def components? (op : Binary) : Regex → Option (List Regex)
  | .binary k a b => if k == op then (components? op b).map (a :: ·) else none
  | r => if r == op.nil then some [] else none

def hasHead (op : Binary) : Regex → Bool
  | .binary k _ _ => k == op
  | _ => false

def append? (op : Binary) (a b : Regex) : Option Regex := do
  let xs ← components? op a
  let _ ← components? op b
  return xs.foldr (.binary op) b

def minus {α : Type} [BEq α] : List α → List α → List α
  | [], _ => []
  | a :: as, bs =>
    if bs.contains a then minus as (bs.erase a) else a :: minus as bs

def insert? (op : Binary) (elem list : Regex) : Option Regex := do
  let xs ← components? op list
  return if xs.contains elem then list else .binary op elem list

def mergeAC? (op : Binary) (a b : Regex) : Option Regex :=
  if a == .empty then
    some (if op == .union then b else .empty)
  else if a == b then some a
  else if hasHead op a then
    if hasHead op b then do
      let xs ← components? op a
      let ys ← components? op b
      return (minus xs ys).foldr (.binary op) b
    else insert? op b a
  else if hasHead op b then insert? op a b
  else some (chain op [a, b])

def mergeConcat? (a b : Regex) : Option Regex :=
  if hasHead .concat b then
    if hasHead .concat a then append? .concat a b
    else if a == .empty then some .empty else some (.binary .concat a b)
  else
    if a == .empty then some .empty
    else if a == .word [] then some b
    else if b == .word [] then some a
    else some (chain .concat [a, b])

def nullable : Regex → Bool
  | .empty | .allchar | .range .. => false
  | .all | .star _ => true
  | .word w => w.isEmpty
  | .complement a => !nullable a
  | .binary .union a b => nullable a || nullable b
  | .binary _ a b => nullable a && nullable b

def derive? (c : Nat) : Regex → Option Regex
  | .empty | .word [] => some .empty
  | .all => some .all
  | .allchar => some (.word [])
  | .word (x :: xs) => some (if c == x then .word xs else .empty)
  | .range lo hi => some (if ReAtom.inside lo c hi then .word [] else .empty)
  | .star a => do mergeConcat? (← derive? c a) (.star a)
  | .complement a => (derive? c a).map .complement
  | .binary .concat a b => do
    let left ← mergeConcat? (← derive? c a) b
    if nullable a then mergeAC? .union (← derive? c b) left else some left
  | .binary k a b => do mergeAC? k (← derive? c a) (← derive? c b)

/-- Whether a regex accepts the word of one character: the nullability of its
derivative, without building the derivative (`acceptsChar?`). -/
def acceptsChar (c : Nat) : Regex → Bool
  | .empty | .word [] => false
  | .all | .allchar => true
  | .word (x :: xs) => c == x && xs.isEmpty
  | .range lo hi => ReAtom.inside lo c hi
  | .star a => acceptsChar c a
  | .complement a => !acceptsChar c a
  | .binary .concat a b => (acceptsChar c a && nullable b) || (nullable a && acceptsChar c b)
  | .binary .union a b => acceptsChar c a || acceptsChar c b
  | .binary .inter a b => acceptsChar c a && acceptsChar c b

/-- The operands of each operator form a list with its terminator, so the regex
has a derivative. -/
def proper : Regex → Bool
  | .star a | .complement a => proper a
  | .binary op a b => proper a && proper b && (hasHead op b || b == op.nil)
  | _ => true

/-- `(derive? c r).map nullable`, for a proper list by one pass over the regex. -/
def acceptsChar? (c : Nat) (r : Regex) : Option Bool :=
  if proper r then some (acceptsChar c r) else (derive? c r).map nullable

def accepts? : List Nat → Regex → Option Bool
  | [], r => some (nullable r)
  | _ :: _, .empty => some false
  | c :: cs, r => do accepts? cs (← derive? c r)

def Binary.ofKind? : Kind → Option Binary
  | .REGEXP_CONCAT => some .concat
  | .REGEXP_UNION => some .union
  | .REGEXP_INTER => some .inter
  | _ => none

def decode? (n : Node) : Option Regex :=
  match n with
  | .app (.kind .REGEXP_NONE) ⟨[]⟩ => some .empty
  | .app (.kind .REGEXP_ALL) ⟨[]⟩ => some .all
  | .app (.kind .REGEXP_ALLCHAR) ⟨[]⟩ => some .allchar
  | .app (.kind .STRING_TO_REGEXP) ⟨[.const (.string w)]⟩ => some (.word w)
  | .app (.kind .REGEXP_RANGE) ⟨[.const (.string [lo]), .const (.string [hi])]⟩ => some (.range lo hi)
  | .app (.kind .REGEXP_STAR) ⟨[a]⟩ => (decode? a).map .star
  | .app (.kind .REGEXP_COMPLEMENT) ⟨[a]⟩ => (decode? a).map .complement
  | .app (.kind k) cs => do
    let op ← Binary.ofKind? k
    if 2 ≤ cs.size then
      return chain op (← cs.attach.toList.mapM fun c => decode? c.1)
    else none
  | _ => none
termination_by sizeOf n
decreasing_by
  all_goals first
    | (have hs := Array.sizeOf_lt_of_mem c.2; simp [Node.app.sizeOf_spec]; omega)
    | (simp [Node.app.sizeOf_spec]; omega)

/-- A derivative only inspects the suffix after a nullable prefix. -/
def prefixBlocked {α : Type} (blocked nullable : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => blocked x || (nullable x && prefixBlocked blocked nullable xs)

/-- CPC needs both operands of union and intersection for either test.
Nullability also needs every concatenand, but ignores the body of a star. -/
def blockedTest (deriv : Bool) : Node → Bool
  | .var .. | .boundVar .. => true
  | .app (.kind .ITE) ⟨[_, _, _]⟩ => true
  | .app (.kind .STRING_TO_REGEXP) ⟨[s]⟩ => StrMultiset.symbolicWord s
  | .app (.kind .REGEXP_RANGE) ⟨[lo, hi]⟩ =>
    deriv && (StrMultiset.symbolicWord lo || StrMultiset.symbolicWord hi)
  | .app (.kind .REGEXP_COMPLEMENT) ⟨[r]⟩ => blockedTest deriv r
  | .app (.kind .REGEXP_STAR) ⟨[r]⟩ => deriv && blockedTest deriv r
  | .app (.kind k) cs =>
    if deriv && k == .REGEXP_CONCAT then
      2 ≤ cs.size && prefixBlocked
        (fun c : { x // x ∈ cs } => blockedTest deriv c.1 || blockedTest false c.1)
        (fun c => ReNullable.nullable? c.1 == some true) cs.attach.toList
    else
      2 ≤ cs.size && (k == .REGEXP_UNION || k == .REGEXP_INTER || k == .REGEXP_CONCAT) &&
        cs.attach.toList.any (fun c => blockedTest deriv c.1)
  | n => ReAtom.isCall n
termination_by n => sizeOf n
decreasing_by
  all_goals first
    | (have hs := Array.sizeOf_lt_of_mem c.2; simp [Node.app.sizeOf_spec]; omega)
    | (simp [Node.app.sizeOf_spec]; omega)

/-- A blocked CPC test propagates through the search. Only an actual
negative answer allows a different alternative. -/
inductive Verdict where
  | value (b : Bool)
  | stuck

def Verdict.accepted : Verdict → Bool
  | .value b => b
  | .stuck => false

def Verdict.combine (k : Binary) : Verdict → Verdict → Verdict
  | .value a, .value b => .value (if k == .union then a || b else a && b)
  | _, _ => .stuck

def Verdict.neg : Verdict → Verdict
  | .value b => .value (!b)
  | .stuck => .stuck

def nodeNullable? (n : Node) : Option Verdict :=
  match ReNullable.nullable? n with
  | some b => some (.value b)
  | none => if blockedTest false n then some .stuck else none

def suffixNullable? : List Node → Option Verdict
  | [] => some (.value true)
  | x :: xs => do return Verdict.combine .concat (← nodeNullable? x) (← suffixNullable? xs)

/-- CPC treats an empty derivative specially on the left of a merge.
An operand records which list operator can head it. Skipping a
nullable prefix leaves a choice, either one operand or a nonempty
union list. Both have the same test after duplicate removal. -/
inductive Residual where
  | empty
  | operand (head : Binary) (v : Verdict)
  | choice (v : Verdict)

def Residual.test : Residual → Verdict
  | .empty => .value false
  | .operand _ v | .choice v => v

def Residual.neg (d : Residual) : Residual := .operand .concat d.test.neg

def Residual.star : Residual → Residual
  | .empty => .empty
  | .operand _ v | .choice v => .operand .concat v

def Residual.ofRegex (d : Regex) : Residual :=
  match d with
  | .empty => .empty
  | .binary k .. => .operand k (.value (nullable d))
  | _ => .operand .concat (.value (nullable d))

def Residual.identity (k : Binary) : Residual :=
  if k == .union then .empty else .operand .concat (.value true)

def Residual.merge? (k : Binary) (d tail : Residual) : Option Residual :=
  match d with
  | .empty => some (if k == .union then tail else .empty)
  | .operand j v =>
    if k == j then none else some (.operand k (Verdict.combine k v tail.test))
  | .choice v => some (.operand k (Verdict.combine k v tail.test))

/-- All derivatives must be available before an empty left operand of
an intersection can discard the tail. -/
def mergeTests? (k : Binary) : List Residual → Option Residual
  | [] => some (.identity k)
  | d :: ds => do d.merge? k (← mergeTests? k ds)

/-- A prefix derivative that can be followed by another concatenation.
An empty derivative discards the suffix without testing it. -/
inductive Prefix where
  | empty
  | live (test : Verdict)

def Prefix.append? (d : Prefix) (tail : Thunk (Option Verdict)) : Option Residual := do
  match d with
  | .empty => return .empty
  | .live v => return .operand .concat (Verdict.combine .concat v (← tail.get))

def constantPrefix? (c : Nat) (a : Regex) : Option (Bool × Prefix) := do
  let d ← derive? c a
  if hasHead .concat d then none
  return (nullable a, if d == .empty then .empty else .live (.value (nullable d)))

/-- A complement derivative has one argument. A star can also produce a
two-element concatenation with the same terminator as the suffix. -/
def unaryPrefix : Node → Bool
  | .app (.kind .REGEXP_STAR) ⟨[_]⟩ | .app (.kind .REGEXP_COMPLEMENT) ⟨[_]⟩ => true
  | _ => false

def symbolicPrefix? (nullable : Option Verdict) (unary : Bool) (d : Residual) : Option (Bool × Prefix) := do
  let .value skip ← nullable | none
  match d with
  | .empty => return (skip, .empty)
  | .operand j v =>
    if j == .concat && !unary then none
    return (skip, .live v)
  | .choice _ => none

/-- Keep the empty-word test lazy. Several nullable prefixes can share
it, and a failed derivative may never need it. -/
structure ConcatResult where
  residual : Residual
  nullable : Thunk (Option Verdict)

/-- When the head accepts the empty word, CPC first takes the derivative
of the suffix, then merges in the result of consuming the head. -/
def concatStep? (p : Bool × Prefix) (tail : Thunk (Option Verdict))
    (skip : Unit → Option ConcatResult) : Option ConcatResult := do
  if p.1 then
    let r ← skip ()
    let left ← p.2.append? r.nullable
    let merged := match r.residual with
      | .empty => left
      | other => Residual.choice (Verdict.combine .union other.test left.test)
    return ⟨merged, r.nullable⟩
  return ⟨← p.2.append? tail, tail.get.map (Verdict.combine .concat (.value false))⟩

/-- A nullable prefix can leave the character to the final operand.
Its trailing empty word preserves the derivative when CPC can decide
the operand's nullability. -/
def concatResult? {cs : Array Node} (c : Nat) (derive : { x // x ∈ cs } → Option Residual) :
    List { x // x ∈ cs } → Option ConcatResult
  | [] => none
  | [x] => do
    let .value b ← nodeNullable? x.1 | none
    return ⟨← derive x, some (Verdict.value b)⟩
  | x :: rest@(_ :: _) => do
    let p ← match (decode? x.1).bind (constantPrefix? c) with
      | some p => some p
      | none => do symbolicPrefix? (nodeNullable? x.1) (unaryPrefix x.1) (← derive x)
    concatStep? p (suffixNullable? rest.unattach) (fun _ => concatResult? c derive rest)

/-- Summarize the derivative without constructing a regex for a symbolic
suffix. A nonnullable head can reject the entire concatenation. -/
def residual? (c : Nat) : Node → Option Residual
  | .app (.kind .REGEXP_COMPLEMENT) ⟨[r]⟩ => (residual? c r).map Residual.neg
  | .app (.kind .REGEXP_STAR) ⟨[r]⟩ => (residual? c r).map Residual.star
  | .app (.kind .REGEXP_CONCAT) cs => do
    if cs.size < 2 then none
    (concatResult? c (cs := cs) (fun x => residual? c x.1) cs.attach.toList).map ConcatResult.residual
  | n@(.app (.kind .REGEXP_UNION) cs) | n@(.app (.kind .REGEXP_INTER) cs) => do
    if cs.size < 2 then none
    let ds ← cs.attach.toList.mapM fun x => residual? c x.1
    mergeTests? (if n.getKind == .REGEXP_UNION then .union else .inter) ds
  | n => do return .ofRegex (← derive? c (← decode? n))
termination_by n => sizeOf n
decreasing_by
  all_goals first
    | (have hs := Array.sizeOf_lt_of_mem x.2; simp [Node.app.sizeOf_spec]; omega)
    | (simp [Node.app.sizeOf_spec]; omega)

def partialChar? (c : Nat) (n : Node) : Option Verdict :=
  (residual? c n).map Residual.test

def single? : Node → Option Verdict
  | .app (.kind .STRING_IN_REGEXP) ⟨[.const (.string [c]), r]⟩ => partialChar? c r
  | _ => none

/-- Only a nonempty word needs a first derivative. -/
def blocked : Node → Bool
  | .app (.kind .STRING_IN_REGEXP) ⟨[.const (.string (c :: cs)), r]⟩ =>
    ((c :: cs).length : Int) < 4294967296 && blockedTest true r
  | _ => false

def input? : Node → Option (List Nat × Regex)
  | .app (.kind .STRING_IN_REGEXP) ⟨[.const (.string w), r]⟩ => (decode? r).map (w, ·)
  | _ => none

def check (input : List Nat × Regex) (n m : Node) : Bool :=
  (input.1.length : Int) < 4294967296 && (eqNode n m).checkedBool &&
    (accepts? input.1 input.2).map mkBool == some m

def Ok (n m : Node) : Prop :=
  (∃ input, input? n = some input ∧ check input n m = true) ∨
  (∃ b, single? n = some (.value b) ∧ mkBool b = m ∧ (eqNode n m).checkedBool = true)

end Telos.ReComposite
