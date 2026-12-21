import Telos.Core.Node.ToEo
import Telos.Core.Theory.Quantifiers.Rewrite

/-! Identifying the head of a binary application from its node. -/

open Eo

namespace Telos.QuantRewrite

open Node

def binderOp (k : Kind) : UserOp := if k == .FORALL then .forall else .exists

private def binaryOp (k : Kind) : UserOp := if k == .AND then .and else binderOp k

private def PrefixFree (q : UserOp) (t : Term) : Prop :=
  t ≠ .UOp q ∧ ∀ x, t ≠ .Apply (.UOp q) x

private def HeadOk (q : UserOp) (bound : Prop) (t : Term) : Prop :=
  PrefixFree q t ∧ ∀ x y, t = eoApp2 q x y → bound

private theorem HeadOk.imp {q : UserOp} {p p' : Prop} {t : Term}
    (h : HeadOk q p t) (hp : p → p') : HeadOk q p' t :=
  ⟨h.1, fun x y he => hp (h.2 x y he)⟩

private theorem applyHead {q : UserOp} {p : Prop} {f a : Term} (h : PrefixFree q f) :
    HeadOk q p (.Apply f a) := by
  simp only [HeadOk, PrefixFree, eoApp2, reduceCtorEq, ne_eq, not_false_eq_true,
    true_and, Term.Apply.injEq]
  exact ⟨fun _ he => h.1 he.1, fun x _ he => (h.2 x he.1).elim⟩

private theorem foldHead {q : UserOp} {p : Prop} {f : Term}
    (h : HeadOk q p f) (xs : List Term) : HeadOk q p (xs.foldl Term.Apply f) := by
  induction xs generalizing f with
  | nil => exact h
  | cons x xs ih => exact ih (applyHead h.1)

private def ShapeOk (q : UserOp) (p : Prop) : AppShape → Prop
  | .spine f _ => HeadOk q p f
  | .binder op | .rightAssocNil op _ => op = q → p
  | .typedList op => op ≠ q
  | .binderList | .none => True

private theorem stuckHead (q : UserOp) (p : Prop) : HeadOk q p .Stuck := by
  simp [HeadOk, PrefixFree, eoApp2]

private theorem binaryHead {q op : UserOp} {p : Prop} (h : op = q → p) (a b : Term) :
    HeadOk q p (eoApp2 op a b) := by
  refine ⟨by simp [PrefixFree, eoApp2], fun x y he => ?_⟩
  simp only [eoApp2, Term.Apply.injEq, Term.UOp.injEq] at he
  exact h he.1.1

private theorem shapeHead {q : UserOp} {p : Prop} {s : AppShape} (h : ShapeOk q p s)
    (xs : List Term) : HeadOk q p (s.toEo xs) := by
  cases s with
  | spine f arity =>
    simp only [AppShape.toEo]
    split
    · exact foldHead h xs
    · exact stuckHead q p
  | rightAssocNil op nil =>
    simp only [AppShape.toEo]
    split
    · cases xs with
      | nil => simp at *
      | cons x xs => exact binaryHead h _ _
    · exact stuckHead q p
  | typedList op =>
    simp only [AppShape.toEo]
    split
    · change op ≠ q at h
      simp [HeadOk, PrefixFree, eoApp1, eoApp2, h]
    · exact stuckHead q p
  | binderList =>
    cases xs <;> simp [AppShape.toEo, eoList, HeadOk, PrefixFree, eoApp2]
  | binder op =>
    match xs with
    | [a, b] | [a, b, _] => exact binaryHead h a b
    | [] | [_] | _ :: _ :: _ :: _ :: _ => exact stuckHead q p
  | none => exact stuckHead q p

private theorem kindHead {k : Kind} (hk : k = .FORALL ∨ k = .EXISTS ∨ k = .AND) (j : Kind) (xs : List Term) :
    HeadOk (binaryOp k) (j = k) (j.eoShape.toEo xs) := by
  apply shapeHead
  rcases hk with rfl | rfl | rfl <;> cases j <;>
    simp [binaryOp, binderOp, Kind.eoShape, ShapeOk, HeadOk, PrefixFree, eoApp2]

private theorem indexedHead {q : UserOp} {p : Prop} (j : Kind) (is : List Int) (xs : List Term) :
    HeadOk q p ((indexedEoShape j is).toEo xs) := by
  apply shapeHead
  unfold indexedEoShape
  split <;> simp [ShapeOk, HeadOk, PrefixFree, eoApp2]

private theorem skolemHead {k : Kind} (hk : k = .FORALL ∨ k = .EXISTS ∨ k = .AND) (id : SkolemId)
    (xs : List Term) : HeadOk (binaryOp k) False (id.toEo xs) := by
  unfold SkolemId.toEo
  split
  · simp [HeadOk, PrefixFree, eoApp2]
  · simp [HeadOk, PrefixFree, eoApp2]
  · apply shapeHead
    rcases hk with rfl | rfl | rfl <;> cases id <;>
      simp [binaryOp, binderOp, SkolemId.eoShape, ShapeOk, HeadOk, PrefixFree, eoApp2]

private theorem appliedHead {q : UserOp} {p : Prop} {f : Term} {cs : Array Node}
    (h : PrefixFree q f) (arity : Arity)
    (he : cs.isEmpty = true → arity.accepts 0 = true → HeadOk q p f) :
    HeadOk q p ((AppShape.spine f arity).toEo (cs.toList.map Node.toEo)) := by
  simp only [AppShape.toEo]
  split
  next hn =>
    cases hs : cs.toList with
    | nil =>
      have hz : cs = #[] := Array.toList_inj.mp hs
      exact he (by rw [hz]; rfl) (by simpa [hs] using hn)
    | cons x xs => exact foldHead (applyHead h) _
  next => exact stuckHead q p

private theorem nodeOpHead {q : UserOp} {p : Prop} {f : Term}
    (h : PrefixFree q f) (j : Kind) (cs : Array Node)
    (he : j = .APPLY_CONSTRUCTOR → cs.isEmpty = true → HeadOk q p f) :
    HeadOk q p ((nodeEoShape j f).toEo (cs.toList.map Node.toEo)) := by
  unfold nodeEoShape
  split
  · apply appliedHead h
    intro _ h0
    split at h0 <;> contradiction
  · exact appliedHead h _ (fun hc _ => he rfl hc)
  · exact appliedHead h _ (fun _ h0 => by contradiction)
  · apply shapeHead
    simp [ShapeOk, HeadOk, PrefixFree, eoApp2]
  · apply shapeHead
    simp [ShapeOk, HeadOk, PrefixFree, eoApp2]
  · exact stuckHead q p

private theorem constHead {q : UserOp} {p : Prop} (c : Const) : HeadOk q p c.toEo := by
  unfold Const.toEo
  split <;> simp [HeadOk, PrefixFree, eoApp2]

private theorem nodeHead {k : Kind} (hk : k = .FORALL ∨ k = .EXISTS ∨ k = .AND) (n : Node) :
    HeadOk (binaryOp k) (hasBinaryHead k n = true) n.toEo := by
  cases n with
  | const c =>
    rw [Node.toEo]
    exact constHead c
  | var | boundVar =>
    rw [Node.toEo]
    simp [HeadOk, PrefixFree, eoApp2]
  | skolem id cs =>
    rw [Node.toEo]
    exact (skolemHead hk id _).imp False.elim
  | app op cs =>
    rw [Node.toEo_app]
    cases op with
    | kind j =>
      exact (kindHead hk j _).imp fun he => by subst j; simp [hasBinaryHead]
    | indexed j is =>
      exact indexedHead j _ _
    | node j f =>
      have h := nodeHead hk f
      apply nodeOpHead h.1
      intro hj hempty
      subst j
      exact h.imp fun he => by simp [hasBinaryHead, hempty, he]
termination_by sizeOf n
decreasing_by simp; omega

private theorem not_binaryHead {k : Kind} (hk : k = .FORALL ∨ k = .EXISTS ∨ k = .AND) {n : Node}
    (h : hasBinaryHead k n = false) (x y : Term) :
    n.toEo ≠ eoApp2 (binaryOp k) x y := by
  intro he
  have := (nodeHead hk n).2 x y he
  simp [h] at this

theorem not_binderHead {k : Kind} (hk : k = .FORALL ∨ k = .EXISTS) {n : Node}
    (h : hasBinaryHead k n = false) (x y : Term) :
    n.toEo ≠ eoApp2 (binderOp k) x y := by
  rcases hk with rfl | rfl
  · exact not_binaryHead (Or.inl rfl) h x y
  · exact not_binaryHead (Or.inr (Or.inl rfl)) h x y

theorem not_andHead {n : Node} (h : hasBinaryHead .AND n = false) (x y : Term) :
    n.toEo ≠ eoApp2 .and x y :=
  not_binaryHead (Or.inr (Or.inr rfl)) h x y

theorem binderEo {k : Kind} (hk : k = .FORALL ∨ k = .EXISTS)
    (vs : Array Node) (body : Node) (rest : List Node) (hlen : rest.length ≤ 1) :
    (Node.app (.kind k) ⟨Node.app (.kind .BOUND_VAR_LIST) vs :: body :: rest⟩).toEo =
      eoApp2 (binderOp k) (eoList (vs.toList.map Node.toEo)) body.toEo := by
  rcases rest with _ | ⟨pat, _ | ⟨other, rest⟩⟩
  all_goals rcases hk with rfl | rfl <;>
    simp_all [binderOp, toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo]

end Telos.QuantRewrite
