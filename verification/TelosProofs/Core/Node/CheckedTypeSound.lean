import Telos.Core.Node.SmtTypeFast
import TelosProofs.Core.Node.CheckedRules

/-!
# Checked node sorts agree with the specification

Relate the information for each native check to the existing typing lemmas
on the node. Only successful checks make claims about the translation.
-/

open Smtm SmtEval
namespace Telos.Node.Checked

def Matches : Checked → KeptTy → Prop
  | .invalid, _ => True
  | .term t, k => k.ty? = some t.asTy
  | .symbol t, k => k = .uf t.asTy
  | .bound t, k => k = .bvar t.asTy
  | .binder ts, k => k = .binder (ts.map TypeNode.asTy)
  | .universal ts, k => k = .quant (ts.map TypeNode.asTy)
  | .numeral i, k => k = .num i
  | .reConcat n, k => k = .recat n
  | .skolemFn a r, k => k = .fn a.asTy r.asTy

theorem Matches.type {c k t} (h : Matches c k) (ht : c.type? = some t) :
    k.ty? = some t.asTy := by
  cases c <;> simp only [Checked.type?, Option.some.injEq, reduceCtorEq] at ht <;>
    subst t <;> simp only [Matches] at h <;> first | exact h | rw [h]; rfl

private theorem Matches.bound {c k t} (h : Matches c k) (ht : c.bound? = some t) :
    k.bvar? = some t.asTy := by
  cases c <;> try contradiction
  simp [Checked.bound?] at ht
  subst t
  rw [show k = _ from h]
  rfl

private inductive Children : List Checked → List KeptTy → Prop where
  | nil : Children [] []
  | cons {c k cs ks} : Matches c k → Children cs ks → Children (c :: cs) (k :: ks)

private theorem Children.types {cs ks ts} (h : Children cs ks) (ht : cs.mapM type? = some ts) :
    KeptTy.tys ks = some (ts.map TypeNode.asTy) := by
  induction h generalizing ts with
  | nil => simp at ht; subst ts; rfl
  | cons hm _ ih =>
    simp [Option.bind_eq_some_iff] at ht
    obtain ⟨t, ht, us, hu, rfl⟩ := ht
    rw [KeptTy.tys_cons, ih hu, hm.type ht]; rfl

private theorem Children.bounds {cs ks ts} (h : Children cs ks) (ht : cs.mapM bound? = some ts) :
    KeptTy.bvars ks = some (ts.map TypeNode.asTy) := by
  induction h generalizing ts with
  | nil => simp at ht; subst ts; rfl
  | cons hm _ ih =>
    simp [Option.bind_eq_some_iff] at ht
    obtain ⟨t, ht, us, hu, rfl⟩ := ht
    rw [KeptTy.bvars_cons, ih hu, hm.bound ht]; rfl

theorem checkedVar {t : TypeNode} (h : t.valid = true) : varTy t = some t.asTy := by
  have hv := t.valid_sound h
  simp [varTy, TypeNode.sortTyping_eq, SortTyping.atomic, hv.translation, hv.wf]

private theorem constant_matches (c : Const) : Matches (constant c) (Node.const c).kept := by
  unfold constant
  split <;> try exact True.intro
  all_goals simp only [kept]
  · rfl
  · rfl
  · rfl
  · rename_i xs
    split <;> try exact True.intro
    rename_i hv
    have he : native_string_valid xs = true := by
      simp [native_string_valid, List.all_eq_true, native_char_valid, native_z_max_code_point]
      simp [List.all_eq_true] at hv
      intro x hx
      apply decide_eq_true
      exact Int.ofNat_le.mpr (hv x hx)
    simp [Matches, Const.ty, he, KeptTy.ofOption, KeptTy.ty?, native_ite, TypeNode.asTy]
  · rename_i w v
    split <;> try exact True.intro
    rename_i h
    have he := Int.emod_eq_of_lt h.2.1 h.2.2
    have hn : ¬ w < 0 := by omega
    simp [Matches, Const.ty, KeptTy.ofOption, KeptTy.ty?, TypeNode.asTy, native_and,
      native_ite, native_zleq, h.1, native_zeq, native_mod_total, native_int_pow2,
      native_zexp_total, hn, he, native_int_to_nat]
  · split <;> try exact True.intro
    rename_i hv
    have h := TypeNode.valid_sound _ hv
    simp [Matches, Const.ty, KeptTy.ofOption, KeptTy.ty?, TypeNode.sortTyping_eq,
      SortTyping.atomic, h.translation]
    change setEmptyTy _ = _
    rw [TypeNode.asTy, setEmptyTy, __smtx_typeof_guard_wf]
    exact ite_eq_left h.wf
  · split <;> try exact True.intro
    rename_i hv
    have h := TypeNode.valid_sound _ hv
    simp [Matches, Const.ty, KeptTy.ofOption, KeptTy.ty?, TypeNode.sortTyping_eq,
      SortTyping.atomic, h.translation]
    change seqEmptyTy _ = _
    rw [TypeNode.asTy, seqEmptyTy, __smtx_typeof_guard_wf]
    exact ite_eq_left h.wf
  · split <;> try exact True.intro
    rename_i hv
    simp only [Bool.and_eq_true, beq_iff_eq] at hv
    exact congrArg some (constructor_apply hv.1 hv.2)


private theorem regular_app {k : Kind} {ks : List KeptTy} {ts : List TypeNode} {t : TypeNode}
    (ht : KeptTy.tys ks = some (ts.map TypeNode.asTy)) (h : checkKind k ts = some t) :
    Matches (if k == .REGEXP_CONCAT && t == .regExp then .reConcat ts.length else .term t)
      (appKept k ks) := by
  have hk := checkKind_sound h
  generalize he : (if k == .REGEXP_CONCAT && t == .regExp then reConcat ts.length else term t) = c
  unfold appKept
  split <;> try contradiction
  subst c
  rw [ht]
  simp only [hk, List.length_map]
  split
  · rename_i he
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨rfl, rfl⟩ := he
    rfl
  · split
    · rename_i he
      simp at he
      exact congrArg some he.2.symm
    · rfl

private theorem app_matches {cs ks} (k : Kind) (hc : Children cs ks) :
    Matches (app k cs) (appKept k ks) := by
  unfold app
  split
  · split <;> try exact True.intro
    rename_i ts ht
    simp [appKept, hc.bounds ht, Matches]
  case h_2 | h_3 | h_4 | h_5 =>
    split <;> try exact True.intro
    rename_i hb
    cases hc with
    | cons h1 hr =>
      cases hr with
      | cons h2 hr =>
        cases hr
        all_goals
          try cases ‹Children [] _›
          simp [Matches, appKept, show _ = _ from h1, h2.type (eq_of_beq hb), TypeNode.asTy] <;> rfl
  · split <;> try exact True.intro
    rename_i ts ht
    split <;> try exact True.intro
    rename_i t h
    exact regular_app (hc.types ht) h

private theorem indexed_matches {cs ks} (k : Kind) (is : Array Int) (hc : Children cs ks) :
    Matches (indexed k is cs) (indexedKept k is ks) := by
  unfold indexed indexedKept
  cases ht : cs.mapM type? with
  | none => exact True.intro
  | some ts =>
    rw [hc.types ht]
    simp only [Option.bind_some]
    cases h : checkIndexed k is.toList ts with
    | none => exact True.intro
    | some t => rw [checkIndexed_sound h]; rfl


private theorem args_matches (id : SkolemId) (ts : List TypeNode) :
    Matches (skolemArgs id ts) (skolemTy id (ts.map TypeNode.asTy)) := by
  unfold skolemArgs
  split <;> try exact True.intro
  all_goals try rfl
  all_goals
    split <;> try exact True.intro
    rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    first | obtain ⟨rfl, rfl⟩ := h | subst h
    simp [Matches, skolemTy, KeptTy.ty?, TypeNode.asTy, setDeqTy, arrDeqTy, __smtx_typeof_map_diff,
      __smtx_typeof_seq_diff, native_ite, native_Teq, native_and]

private theorem skolem_matches {cs ks} (id : SkolemId) (hc : Children cs ks) :
    Matches (skolem id cs) (skolemKept id ks) := by
  unfold skolem
  split
  · rename_i ts i
    cases hc with
    | cons h1 hr =>
      cases hr with
      | cons h2 hr =>
        cases hr
        rw [show _ = _ from h1, show _ = _ from h2, skolemKept]
        split <;> try exact True.intro
        rw [List.getElem?_map]
        cases ts[i.toNat]? <;> first | exact True.intro | rfl
  · split <;> try exact True.intro
    rename_i he
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
    cases hc with
    | cons h1 hr =>
      cases hr with
      | cons h2 hr =>
        cases hr with
        | cons h3 hr =>
          cases hr
          rw [show _ = _ from h2, show _ = _ from h3, skolemKept]
          rw [h1.type he.1.1]
          simp [he.1.2, he.2, TypeNode.asTy, Matches, KeptTy.ty?]
  · split <;> try exact True.intro
    rename_i ts ht
    have hy := hc.types ht
    have ha := args_matches id ts
    unfold skolemKept
    split
    · simp [skolemArgs, Matches]
    · simp [skolemArgs, Matches]
    · rw [hy]; exact ha


private theorem applyArgs_ok {f res : TypeNode} {ts : List TypeNode}
    (h : applyArgs f ts = some res) :
    (ts.map TypeNode.asTy).foldl __smtx_typeof_apply f.asTy = res.asTy := by
  induction ts generalizing f with
  | nil => simp [applyArgs] at h; subst f; rfl
  | cons t ts ih =>
    cases f <;> try contradiction
    rename_i a r
    rw [applyArgs] at h
    split at h <;> try contradiction
    rename_i he
    have := eq_of_beq he
    subst t
    simp [TypeNode.asTy, __smtx_typeof_apply, __smtx_typeof_guard, native_Teq, native_ite,
      TypeNode.asTy_ne, ih h]

private theorem first_type {ks : List KeptTy} {t : SmtType} {ts : List SmtType}
    (h : KeptTy.tys ks = some (t :: ts)) :
    ∃ k rest, ks = k :: rest ∧ k.ty? = some t ∧ KeptTy.tys rest = some ts := by
  cases ks with
  | nil => simp at h
  | cons k ks =>
    simp [KeptTy.tys_cons, Option.bind_eq_some_iff] at h
    obtain ⟨ts', ht, t', he, rfl, rfl⟩ := h
    exact ⟨k, ks, rfl, he, ht⟩

private theorem nil_types {ks : List KeptTy} (h : KeptTy.tys ks = some []) : ks = [] := by
  cases ks with
  | nil => rfl
  | cons k ks => simp [KeptTy.tys_cons, Option.bind_eq_some_iff] at h

private theorem apply_symbol_matches {op fk ks ts} (hf : Matches op fk)
    (ht : KeptTy.tys ks = some (ts.map TypeNode.asTy)) :
    Matches (applySymbol op ts) (fk.apply ks) := by
  unfold applySymbol
  split <;> try exact True.intro
  rotate_left 2
  · split <;> try exact True.intro
    rename_i he
    have he' := eq_of_beq he
    subst he'
    obtain ⟨k, ks, rfl, hk, hn⟩ := first_type ht
    rw [show _ = _ from hf, nil_types hn, KeptTy.apply, hk]
    simp [Matches, KeptTy.ty?]
  all_goals
    rename_i f t ts
    cases he : applyArgs f (t :: ts) with
    | none => exact True.intro
    | some u =>
      obtain ⟨k, ks, rfl, _, _⟩ := first_type ht
      rw [show _ = _ from hf, KeptTy.apply, ht]
      exact congrArg some (applyArgs_ok he)

private theorem datatype_matches {k c ks ts} (ht : KeptTy.tys ks = some (ts.map TypeNode.asTy)) :
    Matches (datatypeApp k c ts) (termKept k (.const c) (Node.const c).kept ks) := by
  unfold datatypeApp
  split <;> try exact True.intro
  · split <;> try exact True.intro
    rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp [termKept, ht, kept, Const.ty, KeptTy.ofOption, Matches, KeptTy.ty?, constructor_apply h.1 h.2]
  · split <;> try exact True.intro
    rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h
    obtain ⟨⟨rfl, hv⟩, ts, hs⟩ := h
    obtain ⟨k, ks, rfl, hk, hn⟩ := first_type ht
    simp [termKept, nil_types hn, hk, dt_tester hv hs, Matches]
    rfl
  · split <;> try exact True.intro
    rename_i j u h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hv⟩ := h
    obtain ⟨k, ks, rfl, hk, hn⟩ := first_type ht
    unfold ofType
    split <;> try exact True.intro
    rename_i hu
    obtain ⟨ts, hs, hu⟩ := Option.bind_eq_some_iff.mp hu
    simp [termKept, nil_types hn, hk, dt_selector hv hs hu, Matches]
    rfl
  · split <;> try exact True.intro
    rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, Option.bind_eq_some_iff] at h
    obtain ⟨⟨rfl, hv⟩, ts, hs, hu⟩ := h
    obtain ⟨k, ks, rfl, hk, ht⟩ := first_type ht
    obtain ⟨k', ks, rfl, hk', hn⟩ := first_type ht
    simp [termKept, nil_types hn, hk, hk', dt_updater hv hs hu, Matches]
    rfl

private theorem term_matches {cs ks} (k : Kind) {f : Node} {sym : Option Const}
    (hs : ∀ c, sym = some c → f = .const c) (hf : Matches f.checkType f.kept) (hc : Children cs ks) :
    Matches (termApp k f.checkType sym cs) (termKept k f f.kept ks) := by
  unfold termApp
  split <;> try exact True.intro
  rename_i ts ht
  split
  · rename_i he
    unfold termKept
    rw [ite_eq_left he]
    exact apply_symbol_matches hf (hc.types ht)
  · split <;> try exact True.intro
    rename_i c
    rw [hs c rfl]
    exact datatype_matches (hc.types ht)


private theorem children_matches (ns : List Node) (h : ∀ n ∈ ns, Matches n.checkType n.kept) :
    Children (ns.map checkType) (ns.map kept) := by
  induction ns with
  | nil => exact .nil
  | cons n ns ih =>
    simp only [List.forall_mem_cons] at h
    exact .cons h.1 (ih h.2)

theorem matches_kept : ∀ n : Node, Matches n.checkType n.kept
  | .const c => by rw [checkType]; exact constant_matches c
  | .var _ t => by
    rw [checkType, kept]
    split <;> try exact True.intro
    rename_i h
    rw [checkedVar h]; rfl
  | .boundVar _ t => by
    rw [checkType, kept]
    split <;> try exact True.intro
    rename_i h
    rw [checkedVar h]; rfl
  | .skolem id cs => by
    simp [checkType, kept]
    exact skolem_matches id (children_matches cs.toList (fun n _ => matches_kept n))
  | .app (.kind k) cs => by
    simp [checkType, kept]
    exact app_matches k (children_matches cs.toList (fun n _ => matches_kept n))
  | .app (.indexed k is) cs => by
    simp [checkType, kept]
    exact indexed_matches k is (children_matches cs.toList (fun n _ => matches_kept n))
  | .app (.node k f) cs => by
    rw [checkType.eq_def]
    simp [kept]
    refine term_matches k ?_ (matches_kept f) (children_matches cs.toList (fun n _ => matches_kept n))
    cases f <;> simp
termination_by n => sizeOf n
decreasing_by
  all_goals first
    | (have := Array.sizeOf_lt_of_mem (Array.mem_def.mpr ‹_ ∈ _›); simp_all; omega)
    | (simp_all; omega)

end Telos.Node.Checked

namespace Telos.Node

theorem checkedType_sound {n : Node} {t : TypeNode} (h : n.checkedType = some t) :
    n.smtType = t.asTy :=
  fastTy_sound _ _ ((Checked.matches_kept n).type h)

theorem checkedType_wellTyped {n : Node} (h : n.checkedType.isSome = true) : n.WellTyped := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
  change n.smtType ≠ .None
  rw [checkedType_sound ht]
  exact t.asTy_ne

theorem sameCheckedType_sound {n m : Node} (h : n.sameCheckedType m = true) :
    n.smtType = m.smtType := by
  simp only [sameCheckedType, Option.any_eq_true, beq_iff_eq] at h
  obtain ⟨t, hn, hm⟩ := h
  exact (checkedType_sound hn).trans (checkedType_sound hm).symm

theorem checkedBool_sound {n : Node} (h : n.checkedBool = true) : n.smtType = .Bool :=
  checkedType_sound (t := .boolean) (eq_of_beq h)

theorem checked_smtTypeF {n : Node} {t : TypeNode} (h : n.checkedType = some t) :
    n.smtTypeF = t.asTy := by rw [smtTypeF_eq, checkedType_sound h]

theorem checked_varTy {n : Node} {t : TypeNode} (hv : t.valid = true)
    (ht : n.checkedType = some t) : varTy t = some n.smtTypeF := by
  rw [checked_smtTypeF ht, Checked.checkedVar hv]

theorem typedAs_sound {n : Node} {t : TypeNode} (h : n.typedAs t = true) :
    varTy t = some n.smtTypeF := by
  simp only [typedAs, Bool.and_eq_true, beq_iff_eq] at h
  exact checked_varTy h.2 h.1

theorem typedAs_wellTyped {n : Node} {t : TypeNode} (h : n.typedAs t = true) : n.WellTyped := by
  simp only [typedAs, Bool.and_eq_true, beq_iff_eq] at h
  exact checkedType_wellTyped (by rw [h.1]; rfl)

theorem checked_ne_none {n : Node} (h : n.checkedType.isSome = true) : n.smtTypeF ≠ .None := by
  rw [smtTypeF_eq]
  exact checkedType_wellTyped h

theorem checked_bool {n : Node} (h : n.checkedBool = true) : n.smtTypeF = .Bool := by
  rw [smtTypeF_eq, checkedBool_sound h]

theorem checkedWidth_sound {n : Node} {w : Nat} (h : n.checkedWidth = some w) :
    n.smtTypeF = .BitVec w := by
  unfold checkedWidth at h
  split at h <;> try contradiction
  rename_i i ht
  cases h
  exact checked_smtTypeF ht

theorem allCheckedAs_sound {t : TypeNode} {ns : List Node} (h : allCheckedAs t ns = true) :
    ∀ n ∈ ns, n.smtTypeF = t.asTy := by
  rw [allCheckedAs_eq, List.all_eq_true] at h
  exact fun n hn => checked_smtTypeF (eq_of_beq (h n hn))

theorem allChecked_sound {ns : List Node} (h : allChecked ns = true) :
    ∀ n ∈ ns, n.WellTyped := by
  rw [allChecked_eq, List.all_eq_true] at h
  exact fun n hn => checkedType_wellTyped (h n hn)

end Telos.Node
