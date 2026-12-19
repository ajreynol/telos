import Telos.Core.Theory.Sets.Eval
import TelosProofs.Core.Theory.Datatypes.Shape

/-! Comparison of literal elements and recursively nested sets. -/

open Eo Smtm SmtEval

namespace Telos.SetEval

open Node Template AciProof

def Values (T : TypeNode) (xs : List Node) : Prop := ∀ x ∈ xs, value T x = true

theorem valueTyped {T : TypeNode} {x : Node} (h : value T x = true) :
    DtRewrite.typedAs x T = true := by
  rw [value.eq_def] at h
  exact (Bool.and_eq_true_iff.mp h).1

theorem valueAlive {T : TypeNode} {x : Node} (h : value T x = true) : x.toEo ≠ .Stuck :=
  toEo_ne_stuck (by rw [Node.smtTypeF_eq]; exact DtRewrite.typedAs_wellTyped (valueTyped h))

theorem valueType [LogosFacts] {T : TypeNode} {x : Node} (h : value T x = true) :
    __eo_typeof x.toEo = T.toEo :=
  DtRewrite.typeOf (n := x) (T := T) (beq_iff_eq.mp (valueTyped h))

def one (x : Node) := mkNode .SET_SINGLETON #[x]
def joinSet (x s : Node) := mkNode .SET_UNION #[one x, s]

theorem oneEo (x : Node) : (one x).toEo = .Apply (.UOp .set_singleton) x.toEo :=
  toEo_spine1 rfl _

theorem joinEo (x s : Node) :
    (joinSet x s).toEo = .Apply (.Apply (.UOp .set_union) (one x).toEo) s.toEo :=
  toEo_spine2 rfl _ _

theorem emptyEo (T : TypeNode) :
    (Node.const (.emptySet T)).toEo = .UOp1 .set_empty (.Apply (.UOp .Set) T.toEo) := by
  simp [Node.toEo, Const.toEo, TypeNode.toEo]

inductive Spine (T : TypeNode) (P : Node → Prop) : Node → List Node → Prop
  | empty : Spine T P (.const (.emptySet T)) []
  | single {x} (hx : P x) : Spine T P (one x) [x]
  | cons {x s xs} (hx : P x) (tail : Spine T P s xs) : Spine T P (joinSet x s) (x :: xs)

theorem spineOf {T s xs} {P : Node → Prop} (he : elems T s = some xs) (h : ∀ x ∈ xs, P x) : Spine T P s xs := by
  rw [elems.eq_def] at he
  split at he
  · split at he
    · rename_i ht
      cases beq_iff_eq.mp ht
      cases he
      exact .empty
    · contradiction
  · cases he
    exact .single (h _ (by simp))
  · obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp he
    exact .cons (h _ (by simp)) (spineOf hy (fun y hm => h y (List.mem_cons_of_mem _ hm)))
  · contradiction
termination_by sizeOf s
decreasing_by subst_vars; simp <;> omega

abbrev Chain (T : TypeNode) := Spine T (fun x => value T x = true)

theorem chainOf {T s xs} (he : elems T s = some xs) (h : Values T xs) : Chain T s xs :=
  spineOf he h

private theorem nested {T x} (h : value (.set T) x = true) :
    ∃ xs, elems T x = some xs ∧ Chain T x xs := by
  rw [value] at h
  obtain ⟨xs, he, hv⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp h).2
  exact ⟨xs, he, chainOf he (List.all_eq_true.mp hv)⟩

theorem Spine.alive {T P s xs} (h : Spine T P s xs) : s.toEo ≠ .Stuck := by
  cases h <;> simp [emptyEo, oneEo, joinEo]

def Inj (T : TypeNode) : Prop :=
  ∀ {x y}, value T x = true → value T y = true → x.toEo = y.toEo → x = y

private theorem Chain.inj {T a b xs ys} (hi : Inj T) (l : Chain T a xs) (r : Chain T b ys) :
    a.toEo = b.toEo → a = b := by
  induction l generalizing b ys <;> cases r <;> simp [emptyEo, joinEo, oneEo]
  · rename_i hx _ hy
    intro he
    rw [hi hx hy he]
  · rename_i hx _ ih _ _ _ hy tail
    intro h1 h2
    rw [hi hx hy h1, ih tail h2]

def cmp (T : TypeNode) (x y : Node) :=
  __eo_ite (__eo_eq x.toEo y.toEo) (.Boolean false)
    (__are_distinct_terms_type x.toEo y.toEo T.toEo)

def Compares (T : TypeNode) : Prop :=
  ∀ {x y}, value T x = true → value T y = true → cmp T x y = .Boolean (apart T x y)

private theorem singletonMissing {T x b ys} (hc : Compares T) (hx : value T x = true)
    (r : Chain T b ys) :
    __set_is_not_subset (one x).toEo b.toEo T.toEo = .Boolean (ys.all (apart T x)) := by
  have ht := DtRewrite.sortNotStuck T
  rw [oneEo]
  induction r with
  | empty => rw [emptyEo, __set_is_not_subset.eq_4 _ _ _ ht]; rfl
  | @single y hy =>
    rw [oneEo, __set_is_not_subset.eq_5 _ _ _ ht]
    simpa [cmp] using hc hx hy
  | @cons y s ys hy _ ih =>
    have he := hc hx hy
    unfold cmp at he
    rw [joinEo, oneEo, __set_is_not_subset.eq_6 _ _ _ _ ht, he, ih, List.all_cons]
    cases apart T x y <;> rfl

private theorem missingOk {T a b xs ys} (hc : Compares T) (l : Chain T a xs) (r : Chain T b ys) :
    __set_is_not_subset a.toEo b.toEo T.toEo = .Boolean (missing (apart T) xs ys) := by
  have ht := DtRewrite.sortNotStuck T
  unfold missing
  induction l with
  | empty => rw [emptyEo, __set_is_not_subset.eq_3 _ _ _ r.alive ht]; rfl
  | single hx => simpa using singletonMissing hc hx r
  | @cons x s xs hx _ ih =>
    have he := singletonMissing hc hx r
    rw [oneEo] at he
    rw [joinEo, oneEo, __set_is_not_subset.eq_7 _ _ _ _ r.alive ht, he, ih, List.any_cons]
    cases ys.all (apart T x) <;> rfl

private theorem literalFacts {T x y} (hx : literal T x = true) (hy : literal T y = true) :
    (x.toEo = y.toEo → x = y) ∧
    (x ≠ y → __are_distinct_terms_type x.toEo y.toEo T.toEo = .Boolean true) := by
  unfold literal at hx hy
  split at hx <;> try contradiction
  all_goals split at hy <;> try contradiction
  all_goals
    simp only [beq_iff_eq, TypeNode.sequence.injEq, TypeNode.bitVector.injEq] at *
    subst_vars
    simp [Node.toEo, Const.toEo, TypeNode.toEo]
  all_goals intros; rw [__are_distinct_terms_type] <;> first | rfl | simp

private theorem compareSelf {T x} (hx : value T x = true) :
    cmp T x x = .Boolean (apart T x x) := by
  rw [cmp, eo_eq (valueAlive hx) (valueAlive hx), decide_eq_true rfl, eo_ite_true]
  simp [apart.eq_def]

theorem valueFacts (T : TypeNode) : Inj T ∧ Compares T := by
  by_cases hs : ∃ E, T = .set E
  · obtain ⟨E, rfl⟩ := hs
    obtain ⟨hi, hc⟩ := valueFacts E
    have hinj : Inj (.set E) := by
      intro x y hx hy
      obtain ⟨_, _, l⟩ := nested hx
      obtain ⟨_, _, r⟩ := nested hy
      exact Chain.inj hi l r
    refine ⟨hinj, ?_⟩
    intro x y hx hy
    by_cases he : x = y
    · subst y; exact compareSelf hx
    obtain ⟨xs, hxs, l⟩ := nested hx
    obtain ⟨ys, hys, r⟩ := nested hy
    have hn : y.toEo ≠ x.toEo := fun h => he (hinj hx hy h.symm)
    rw [cmp, eo_eq (valueAlive hx) (valueAlive hy), decide_eq_false hn, eo_ite_false,
      show (TypeNode.set E).toEo = .Apply (.UOp .Set) E.toEo by simp [TypeNode.toEo],
      __are_distinct_terms_type.eq_9 _ _ _ (valueAlive hx) (valueAlive hy),
      missingOk hc l r, missingOk hc r l, apart, hxs, hys]
    simp only [Option.getD_some, bne_iff_ne.mpr he, Bool.true_and]
    cases missing (apart E) xs ys <;> cases missing (apart E) ys xs <;> rfl
  · have lit {x} (h : value T x = true) : literal T x = true := by
      rw [value.eq_def] at h
      have hh := (Bool.and_eq_true_iff.mp h).2
      split at hh
      · exact False.elim (hs ⟨_, rfl⟩)
      · exact hh
    refine ⟨fun hx hy => (literalFacts (lit hx) (lit hy)).1, ?_⟩
    intro x y hx hy
    by_cases he : x = y
    · subst y; exact compareSelf hx
    obtain ⟨hi, hd⟩ := literalFacts (lit hx) (lit hy)
    have hn : y.toEo ≠ x.toEo := fun h => he (hi h.symm)
    rw [cmp, eo_eq (valueAlive hx) (valueAlive hy), decide_eq_false hn, eo_ite_false,
      hd he, apart.eq_def, bne_iff_ne.mpr he, Bool.true_and]
    split
    · exact False.elim (hs ⟨_, rfl⟩)
    · rfl
termination_by sizeOf T

end Telos.SetEval
