import Telos.Core.Theory.Strings.ReInclNodes
import Std.Data.HashMap
import Cpc.Logos

/-!
# Inclusion of regular expressions

CPC's `re-inter-inclusion` and `re-union-inclusion` hold when one regular
expression includes another by `$str_re_includes`, a search over the components
of the two, which is exponential for Logos: a pair is searched each time it is
reached. `ReIncl.recF` is the same search with a cache of the pairs decided, as
cvc5's `RegExpEntail::regExpIncludes` has. The step is then `StaticProc.reIncl`
(`Telos/Core/Step/Static.lean`), and `verification/TelosProofs/Core/Theory/Strings/ReIncl.lean`
proves the result of each decided comparison, including a blocked test.

Flattening keeps each symbolic string as a single token. An unsupported
comparison or a blocked test cannot establish inclusion.
-/

open Eo

namespace Telos.ReIncl

open ReComposite

inductive Leaf where
  | done (result : Option Bool)
  | blocked
  | search

def Leaf.ofResult : Option Verdict → Leaf
  | some .stuck => .blocked
  | some (.value b) => .done (some b)
  | none => .done none

/-- A symbolic endpoint blocks CPC's comparison of the four codes. -/
def rangeLeaf (l h i j : ReConsume.Endpoint) : Leaf :=
  match l, h, i, j with
  | .char l, .char h, .char i, .char j => .done (ranges? l h i j)
  | _, _, _, _ => .blocked

/-- Operations needed by the inclusion search on a flattened expression. -/
class Ops (α : Type) where
  key : α → UInt64
  same : α → α → Bool
  same_iff : ∀ a b, same a b = true ↔ a = b
  equal? : α → α → Option Bool
  valid : α → Bool
  epsilon : α
  single : α
  universal : α
  link : α → α → α
  split? : Binary → α → Option (α × α)
  body? : α → Option α
  wild : α → Option Bool
  leaf : α → α → Leaf

/-- Use pointer equality for shared suffixes before comparing them structurally. -/
def eqFlat (a b : Flat) : Bool :=
  @decide (a = b) (withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => inferInstance)

instance flatOps : Ops Flat where
  key := hashFlat 8
  same := eqFlat
  same_iff := by simp [eqFlat]
  equal? a b := if eqFlat a b then some true else sameFlat? a b
  valid := fun _ => true
  epsilon := .epsilon
  single := .binary .concat (.atom .anyChar) .epsilon
  universal := .star (.binary .concat (.atom .anyChar) .epsilon)
  link := .binary .concat
  split? k r := match r with
    | .binary op a b => if op == k then some (a, b) else none
    | _ => none
  body? r := match r with
    | .star b => some b
    | _ => none
  wild r := some (unbound r)
  leaf a b := match a, b with
    | _, .atom (.literal (.opaque ..)) => .blocked
    | r, .epsilon => .ofResult (r.nullable?)
    | r, .atom (.literal (.char c)) => .ofResult (r.char? c.val)
    | .epsilon, _ | .atom (.literal _), _ => .done (some false)
    | .atom (.range l h), .atom (.range i j) => rangeLeaf l h i j
    | _, _ => .search

open Ops

structure Pair (α : Type) where
  fst : α
  snd : α

variable {α : Type} [Ops α]

instance : BEq (Pair α) := ⟨fun p q => same p.fst q.fst && same p.snd q.snd⟩
instance : Hashable (Pair α) := ⟨fun p => mixHash (key p.fst) (key p.snd)⟩

instance : LawfulBEq (Pair α) where
  eq_of_beq {p q} h := by
    cases p; cases q
    simp only [BEq.beq, Bool.and_eq_true, same_iff] at h
    rw [h.1, h.2]
  rfl {p} := by simp [BEq.beq, same_iff]

instance : LawfulHashable (Pair α) where
  hash_eq {p q} h := by rw [eq_of_beq h]

abbrev Cache (α : Type) [Ops α] := Std.HashMap (Pair α) Verdict
abbrev M (α : Type) [Ops α] := Cache α → Option Verdict × Cache α

def answer (v : Option Bool) : M α := fun c => (v.map Verdict.value, c)
def ret (b : Bool) : M α := answer (some b)

/-- `x`, or `y` if it is false. -/
@[inline] def orElse (x y : M α) : M α := fun c =>
  match x c with
  | (some (.value true), c) => (some (.value true), c)
  | (some (.value false), c) => y c
  | r => r

/-- `x`, and `y` if it is true. -/
@[inline] def andThen (x y : M α) : M α := fun c =>
  match x c with
  | (some (.value true), c) => y c
  | (some (.value false), c) => (some (.value false), c)
  | r => r

@[inline] def nonStuck (a : α) (x : M α) : M α :=
  if valid a then x else answer none

def eqv (a b : α) : M α := nonStuck a (nonStuck b (answer (equal? a b)))

mutual

/-- `__str_re_includes_rec`, by the cache. -/
def recF : Nat → α → α → M α
  | 0, _, _ => fun c => (none, c)
  | n + 1, a, b => fun c =>
    match c[(⟨a, b⟩ : Pair α)]? with
    | some r => (some r, c)
    | none =>
      match recBody n a b c with
      | (some r, c) => (some r, c.insert ⟨a, b⟩ r)
      | r => r

/-- The step of `__str_re_includes_rec`. -/
def recBody : Nat → α → α → M α
  | 0, _, _ => fun c => (none, c)
  | n + 1, a, b =>
    nonStuck a <| nonStuck b <|
    match split? .concat a, split? .concat b with
    | some (r1, r2), some (r3, r4) =>
      if same r2 epsilon then
        if same r4 epsilon then orElse (eqv r1 r3) (baseF n r1 r3)
        else orElse (eqv r1 b) (baseF n r1 b)
      else if same r4 epsilon then
        orElse (orElse (eqv a r3) (baseF n a r3)) (concatF n r1 r2 r3 epsilon)
      else concatF n r1 r2 r3 r4
    | some (r1, r2), none =>
      if same r2 epsilon then orElse (eqv r1 b) (baseF n r1 b)
      else nonStuck r1 (nonStuck r2 (ret false))
    | none, some (r3, r4) =>
      if same r4 epsilon then orElse (eqv a r3) (baseF n a r3) else ret false
    | none, none => ret false

/-- `__str_re_includes_concat`. -/
def concatF : Nat → α → α → α → α → M α
  | 0, _, _, _, _ => fun c => (none, c)
  | n + 1, r1, r2, r3, r4 => nonStuck r1 <| nonStuck r2 <| nonStuck r3 <| nonStuck r4 <|
    orElse (andThen (orElse (eqv r1 r3) (baseF n r1 r3)) (orElse (eqv r2 r4) (recF n r2 r4)))
      (orElse (andThen (answer (wild (link r1 r2)))
          (orElse (eqv (link r1 r2) r4) (recF n (link r1 r2) r4)))
        (andThen (eqv r1 (universal)) (orElse (eqv r2 (link r3 r4)) (recF n r2 (link r3 r4)))))

/-- `__str_re_includes_base_rec`. -/
def baseF : Nat → α → α → M α
  | 0, _, _ => fun c => (none, c)
  | n + 1, a, b => nonStuck a <| nonStuck b <|
    match leaf a b with
    | .done v => answer v
    | .blocked => fun c => (some .stuck, c)
    | .search => orElse (unionF n a b) (orElse (interF n a b) (starF n a b))

/-- `__str_re_includes_lhs_union`. -/
def unionF : Nat → α → α → M α
  | 0, _, _ => fun c => (none, c)
  | n + 1, a, b => nonStuck a <| nonStuck b <|
    match split? .union a with
    | some (r1, r2) => orElse (orElse (eqv r1 b) (recF n r1 b)) (unionF n r2 b)
    | _ => ret false

/-- `__str_re_includes_rhs_inter`. -/
def interF : Nat → α → α → M α
  | 0, _, _ => fun c => (none, c)
  | n + 1, a, b => nonStuck a <| nonStuck b <|
    match split? .inter b with
    | some (r3, r2) => orElse (orElse (eqv a r3) (recF n a r3)) (interF n a r2)
    | _ => ret false

/-- `__str_re_includes_lhs_star`. -/
def starF : Nat → α → α → M α
  | 0, _, _ => fun c => (none, c)
  | n + 1, a, b => nonStuck a <| nonStuck b <|
    match body? a with
    | some r1 =>
      if same r1 single then ret true else
      match body? b with
      | some r2 => orElse (eqv r1 r2) (recF n r1 r2)
      | none => orElse (eqv r1 b) (recF n r1 b)
    | _ => ret false

end

/-- The bound on the depth of the search (which a search does not reach). -/
def fuel : Nat := 1000000000

def search (a b : α) : Option Bool := (orElse (eqv a b) (recF fuel a b) {}).1.map Verdict.accepted

def nodeSearch (a b : Node) : Option Bool := do
  search (← flat? a) (← flat? b)

/-- Only an affirmative result of the node search certifies inclusion. -/
def includes (a b : Node) : Bool :=
  nodeSearch a b == some true

/-- The rule, the node and the result of the inclusion of `s` in `r`. -/
def rule (inter : Bool) : CRule := if inter then .re_inter_inclusion else .re_union_inclusion

/-- `(re.inter r (re.comp s))`, or `(re.union r (re.comp s))`. -/
def node (inter : Bool) (r s : Node) : Node :=
  Node.mkNode (if inter then .REGEXP_INTER else .REGEXP_UNION) #[r, Node.mkNode .REGEXP_COMPLEMENT #[s]]

/-- `re.none`, or `(re.* re.allchar)`. -/
def result (inter : Bool) : Node :=
  if inter then Node.mkNode .REGEXP_NONE #[]
  else Node.mkNode .REGEXP_STAR #[Node.mkNode .REGEXP_ALLCHAR #[]]

/-- The side condition of a step from `n` to `m`: `r` is included in `s`, resp.
includes it. -/
def Ok (inter : Bool) (r s n m : Node) : Prop :=
  n = node inter r s ∧ m = result inter ∧ (Node.eqNode n m).checkedBool = true ∧
    (if inter then includes s r else includes r s) = true

instance (inter : Bool) (r s n m : Node) : Decidable (Ok inter r s n m) := by
  unfold Ok; infer_instance

end Telos.ReIncl
