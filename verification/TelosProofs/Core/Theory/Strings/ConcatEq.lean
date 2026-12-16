import TelosProofs.Core.Node.EoNe
import TelosProofs.Core.Step.Lemma
import TelosProofs.Core.Theory.Strings.WordChain

/-!
# `concat_eq` steps are CPC steps

`provesEq`: under `StaticProc.Ok`, the step `concatEq` stands for the CPC
commands that assume `(= s t)`, apply `concat_eq`, and close the scope
(`provesEq_scoped`).

The proof follows the program. Each side is a list of `str.++` whose nil is
that of the sides' type (`nilFacts`): the side itself when it is an
application of `str.++` or that nil, the list of the side alone otherwise
(`intro`, `not_list`); reversed for `rev` (`rev_chain`); the common prefix
stripped (`strip_chain`), where the first elements that differ have different
terms (`EoNeProof.eoNe_sound`); and each rest is a term again
(`AciProof.singleton_elim`), that of the node `mkList` makes (`mkList_toEo`).
-/

open Eo Smtm SmtEval

-- (the proofs are about Logos's own list constructors)
set_option linter.internalConstructors false

namespace Telos.ConcatEq

open Node Template AciProof EoNeProof

/-! ## Logos's list programs on `str.++` -/

section Lists
variable {e : Term}

theorem intro_list (h : ListOp .str_concat e) (l : List Term) :
    __eo_list_singleton_intro (.UOp .str_concat) (chain .str_concat e l) = chain .str_concat e l := by
  show __eo_ite (__eo_is_list (.UOp .str_concat) (chain .str_concat e l)) _ _ = _
  rw [is_list h l, eo_ite_true]

theorem intro_other (h : ListOp .str_concat e) {x : Term}
    (hl : __eo_is_list (.UOp .str_concat) x = .Boolean false)
    (hn : __eo_nil (.UOp .str_concat) (__eo_typeof x) = e) :
    __eo_list_singleton_intro (.UOp .str_concat) x = chain .str_concat e [x] := by
  show __eo_ite (__eo_is_list (.UOp .str_concat) x) x
    (__eo_requires (__eo_is_list (.UOp .str_concat) (__eo_nil (.UOp .str_concat) (__eo_typeof x)))
      (.Boolean true) (__eo_mk_apply (.Apply (.UOp .str_concat) x) (__eo_nil (.UOp .str_concat) (__eo_typeof x)))) = _
  rw [hl, eo_ite_false, hn, show __eo_is_list (.UOp .str_concat) e = .Boolean true from is_list h [],
    requires_true, mk_apply (by simp) h.ne]
  rfl

theorem rev_rec (h : ListOp .str_concat e) : ∀ (l acc : List Term),
    __eo_list_rev_rec (chain .str_concat e l) (chain .str_concat e acc) =
      chain .str_concat e (l.reverse ++ acc)
  | [], acc =>
    __eo_list_rev_rec.eq_4 _ _ (fun he => h.ne he) (fun f x y he => h.notApp f x y he)
      (fun he => chain_ne h acc he)
  | x :: l, acc => by
    rw [chain_cons, __eo_list_rev_rec.eq_3 _ _ _ _ (chain_ne h acc), ← chain_cons, rev_rec h l (x :: acc)]
    simp

theorem rev_chain (h : ListOp .str_concat e) (l : List Term) :
    __eo_list_rev (.UOp .str_concat) (chain .str_concat e l) = chain .str_concat e l.reverse := by
  rw [__eo_list_rev, is_list h l, get_nil h l, requires_true]
  exact (rev_rec h l []).trans (by rw [List.append_nil])

/-- `l`, reversed when `rev`, as `__eo_ite rev (__eo_list_rev …)` computes it. -/
theorem ite_rev (h : ListOp .str_concat e) (rev : Bool) (l : List Node) :
    __eo_ite (.Boolean rev) (__eo_list_rev (.UOp .str_concat) (chain .str_concat e (l.map toEo)))
      (chain .str_concat e (l.map toEo)) = chain .str_concat e ((revIf rev l).map toEo) := by
  cases rev
  · rw [eo_ite_false]; rfl
  · rw [eo_ite_true, rev_chain h]
    simp [revIf, List.map_reverse]

end Lists

/-- Logos's pair. -/
abbrev pair (a b : Term) : Term := .Apply (.Apply (.UOp ._at__at_pair) a) b

/-- **`__str_strip_prefix` strips what `strip` does.** -/
theorem strip_chain {e₁ e₂ : Term} (h₁ : ListOp .str_concat e₁) (h₂ : ListOp .str_concat e₂) :
    ∀ {xs ys xs' ys' : List Node}, strip xs ys = some (xs', ys') →
      (∀ x ∈ xs, x.toEo ≠ .Stuck) → (∀ y ∈ ys, y.toEo ≠ .Stuck) →
      __str_strip_prefix (chain .str_concat e₁ (xs.map toEo)) (chain .str_concat e₂ (ys.map toEo)) =
        pair (chain .str_concat e₁ (xs'.map toEo)) (chain .str_concat e₂ (ys'.map toEo))
  | x :: xs, y :: ys, xs', ys', hs, hx, hy => by
    simp only [List.map_cons, chain_cons]
    rw [__str_strip_prefix.eq_3, eo_eq (hx x (by simp)) (hy y (by simp))]
    unfold strip at hs
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte] at hs
      rw [decide_eq_true rfl, eo_ite_true]
      exact strip_chain h₁ h₂ hs (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz]))
    · simp only [hxy, ↓reduceIte] at hs
      split at hs
      · rename_i hne
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs).symm
        rw [decide_eq_false (Ne.symm (eoNe_sound hne)), eo_ite_false,
          __eo_l_1___str_strip_prefix.eq_3 _ _ (by simp) (by simp)]
        rfl
      · cases hs
  | [], ys, xs', ys', hs, _, _ => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs).symm
    show __str_strip_prefix e₁ _ = pair e₁ _
    rw [__str_strip_prefix.eq_4 e₁ _ h₁.ne (chain_ne h₂ _)
      (fun _ _ _ _ he _ => h₁.notApp _ _ _ he),
      __eo_l_1___str_strip_prefix.eq_3 _ _ h₁.ne (chain_ne h₂ _)]
  | x :: xs, [], xs', ys', hs, _, _ => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs).symm
    show __str_strip_prefix _ e₂ = pair _ e₂
    rw [__str_strip_prefix.eq_4 _ e₂ (chain_ne h₁ _) h₂.ne
      (fun _ _ _ _ _ he => h₂.notApp _ _ _ he),
      __eo_l_1___str_strip_prefix.eq_3 _ _ (chain_ne h₁ _) h₂.ne]

/-- What `strip` leaves of a list is a part of it. -/
theorem strip_sub : ∀ {xs ys xs' ys' : List Node}, strip xs ys = some (xs', ys') →
    (∀ x ∈ xs', x ∈ xs) ∧ (∀ y ∈ ys', y ∈ ys)
  | x :: xs, y :: ys, xs', ys', hs => by
    unfold strip at hs
    split at hs
    · have := strip_sub hs
      exact ⟨fun z hz => List.mem_cons_of_mem _ (this.1 z hz), fun z hz => List.mem_cons_of_mem _ (this.2 z hz)⟩
    · split at hs
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs).symm
        exact ⟨fun _ h => h, fun _ h => h⟩
      · cases hs
  | [], ys, xs', ys', hs => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs).symm
    exact ⟨fun _ h => h, fun _ h => h⟩
  | x :: xs, [], xs', ys', hs => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs).symm
    exact ⟨fun _ h => h, fun _ h => h⟩

/-! ## The sides as lists -/

theorem isNil_sc {x : Term} (hx : x ≠ .Stuck) :
    __eo_is_list_nil (.UOp .str_concat) x = __eo_is_list_nil_str_concat x := by
  rw [__eo_is_list_nil.eq_def]
  split <;> simp_all

/-- A term whose head is no list of `str.++` is no list. -/
theorem not_list {x : Term} {k : EoKey} (hx : x ≠ .Stuck) (hk : keyOf (headOf x) = some k)
    (h1 : k ≠ .kind .STRING_CONCAT) (h2 : k ≠ .str []) (h3 : k ≠ .emptySeq) :
    __eo_is_list (.UOp .str_concat) x = .Boolean false := by
  have hg : __eo_get_nil_rec (.UOp .str_concat) x = .Stuck := by
    by_cases ha : ∃ g a b, x = .Apply (.Apply g a) b
    · obtain ⟨g, a, b, rfl⟩ := ha
      rw [__eo_get_nil_rec.eq_3 _ _ _ _ (by simp)]
      have hg : g ≠ .UOp .str_concat := by
        rintro rfl
        exact h1 (Option.some.inj (hk.symm.trans rfl))
      have hg' : Term.UOp .str_concat ≠ g := fun he => hg he.symm
      unfold __eo_requires
      split <;> simp_all [native_ite, native_teq]
    · have hn : ∀ g a b, x = .Apply (.Apply g a) b → False := fun g a b he => ha ⟨g, a, b, he⟩
      rw [__eo_get_nil_rec.eq_4 _ _ (by simp) hx hn, isNil_sc hx]
      have hl : __eo_is_list_nil_str_concat x = .Boolean false := by
        unfold __eo_is_list_nil_str_concat
        split
        · exact absurd rfl hx
        · simp [headOf, keyOf] at hk; exact absurd hk.symm h3
        · rw [eo_eq (by assumption) (by simp)]
          simp only [Term.Boolean.injEq, decide_eq_false_iff_not]
          rintro rfl
          simp [headOf, keyOf] at hk; exact h2 hk.symm
      rw [hl]
      simp [__eo_requires, native_ite, native_teq]
  rw [__eo_is_list.eq_def]
  split
  · simp at *
  · exact absurd rfl hx
  · rw [hg]; rfl

/-- What the proof needs of the sides' type `T` and its nil `N`. -/
structure NilFacts (T : SmtType) (N : Node) : Prop where
  toEo : N.toEo = typedNilOfType .str_concat T
  list : ListOp .str_concat (typedNilOfType .str_concat T)
  nil : ∀ t, termTy t = T → __eo_nil (.UOp .str_concat) (__eo_typeof t) = typedNilOfType .str_concat T

theorem ofSmt_seq {E : SmtType} (hC : E ≠ .Char) :
    TypeNode.ofSmt (.Seq E) = TypeNode.sequence <$> TypeNode.ofSmt E := by
  cases E <;> first | exact absurd rfl hC | simp [TypeNode.ofSmt]

theorem nilFacts [LogosFacts] {T : SmtType} {N : Node} (hN : nilOf T = some N) (hT : N.smtType = T) :
    NilFacts T N := by
  unfold nilOf at hN
  split at hN
  · obtain rfl := Option.some.inj hN
    refine ⟨by rw [Node.toEo]; rfl, WordChain.listOp, fun t ht => ?_⟩
    rw [typeof_str ht]; rfl
  · rename_i E hC
    have hC : E ≠ .Char := fun h => hC (h ▸ rfl)
    obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.mp hN
    have hE : TypeNode.eoOfSmt (.Seq E) = (TypeNode.sequence U).toEo := by
      rw [TypeNode.eoOfSmt, ofSmt_seq hC, hU]; rfl
    have he : (Node.const (.emptySeq U)).toEo = typedNilOfType .str_concat (.Seq E) := by
      rw [typedNil_seq hC, hE, Node.toEo]; rfl
    have hrt : __eo_to_smt_type (TypeNode.eoOfSmt (.Seq E)) = .Seq E := by
      have h1 : termTy (Node.const (.emptySeq U)).toEo = .Seq E := by rw [termTy_toEo]; exact hT
      rw [he, typedNil_seq hC, termTy_seq_empty] at h1
      exact seqEmpty_inv h1
    refine ⟨he, ?_, fun t ht => ?_⟩
    · rw [typedNil_seq hC]
      exact re_list _ rfl (fun _ _ _ => rfl) (by simp) (by simp)
    · rw [typeof_seq ht hrt, nil_str_seq hC hrt, typedNil_seq hC]
  · cases hN

/-- **A side as Logos's list**: `__eo_list_singleton_intro` of its term is the
list of the terms of its elements, each of type `T`. -/
theorem intro [LogosFacts] {T : SmtType} {N s : Node} {xs : List Node} (F : NilFacts T N)
    (he : elems T N s = some xs) (hT : s.smtType = T) (hs : s.toEo ≠ .Stuck) :
    __eo_list_singleton_intro (.UOp .str_concat) s.toEo =
      chain .str_concat (typedNilOfType .str_concat T) (xs.map toEo) ∧
    ∀ x ∈ xs, termTy x.toEo = T := by
  unfold elems at he
  split at he
  · rename_i hsN
    obtain rfl := Option.some.inj he.symm
    subst hsN
    rw [F.toEo]
    exact ⟨intro_list F.list [], by simp⟩
  · rename_i hsN
    split at he
    · rename_i cs
      split at he
      · rename_i hc
        obtain rfl := Option.some.inj he.symm
        obtain ⟨hsz, hall⟩ := hc
        have hty : ∀ x ∈ cs.toList, termTy x.toEo = T := by
          intro x hx
          rw [termTy_toEo, ← smtTypeF_eq]
          exact of_decide_eq_true ((Array.all_eq_true_iff_forall_mem.mp hall) x (by simpa using hx))
        refine ⟨?_, hty⟩
        rw [toEo_ra (k := .STRING_CONCAT) rfl hsz]
        obtain ⟨c, rest, hcs⟩ : ∃ c rest, cs.toList = c :: rest := by
          match h : cs.toList with
          | [] => have := hsz; rw [← Array.length_toList, h] at this; simp at this
          | c :: rest => exact ⟨c, rest, rfl⟩
        rw [hcs]
        have hc : termTy c.toEo = T := hty c (by simp [hcs])
        simp only [List.map_cons, List.headD_cons, Nil.eval, typedNil]
        change __eo_list_singleton_intro _ (chain .str_concat (typedNilOfType .str_concat (termTy c.toEo)) _) = _
        rw [hc]
        exact intro_list F.list _
      · cases he
    · split at he
      · rename_i k _ hv
        split at he
        · cases he
        · rename_i hk
          obtain rfl := Option.some.inj he.symm
          simp only [not_or] at hk
          obtain ⟨h1, h2, h3⟩ := hk
          have hkey := (view_spec hv hs).1
          have hTs : termTy s.toEo = T := by rw [termTy_toEo]; exact hT
          refine ⟨?_, by simpa using hTs⟩
          exact intro_other F.list (not_list hs hkey h1 h2 h3) (F.nil _ hTs)
      · cases he

/-- **The term of a rest**: `mkList` makes the node of `form`. -/
theorem mkList_toEo {T : SmtType} {N : Node} (hN : N.toEo = typedNilOfType .str_concat T) :
    ∀ {l : List Node}, (∀ x ∈ l, termTy x.toEo = T) →
      (mkList N l).toEo = form .str_concat (typedNilOfType .str_concat T) (l.map toEo)
  | [], _ => hN
  | [_], _ => rfl
  | x :: y :: l, hl => by
    show (Node.app (.kind .STRING_CONCAT) (x :: y :: l).toArray).toEo = _
    rw [toEo_ra (k := .STRING_CONCAT) rfl (by simp)]
    simp only [List.map_cons, List.headD_cons, Nil.eval, typedNil]
    change chain .str_concat (typedNilOfType .str_concat (termTy x.toEo)) _ = _
    rw [hl x (by simp)]
    rfl

theorem form_ne {T : SmtType} {l : List Term} (h : ListOp .str_concat (typedNilOfType .str_concat T))
    (hl : ∀ x ∈ l, termTy x ≠ .None) : form .str_concat (typedNilOfType .str_concat T) l ≠ .Stuck :=
  AciProof.form_ne h fun x hx => ne_of_ty (hl x hx)

/-! ## The step -/

theorem typeof_eq_inv' {T U : SmtType} (h : __smtx_typeof_eq T U = .Bool) : T ≠ .None ∧ T = U := by
  unfold __smtx_typeof_eq __smtx_typeof_guard at h
  by_cases h1 : T = .None <;> by_cases h2 : T = U <;> simp_all [native_ite, native_Teq]

/-- **The program of `concat_eq` computes the conclusion of `conc?`.** -/
theorem prog [LogosFacts] {rev : Bool} {s t C : Node} (hc : conc? rev s t = some C)
    (hh : (hyp s t).smtType = .Bool) :
    __eo_prog_concat_eq (.Boolean rev) (Proof.pf (hyp s t).toEo) = C.toEo := by
  have hEq : __smtx_typeof_eq s.smtType t.smtType = .Bool := by
    rw [← typeof_eqFormula, ← toEo_eq]; exact hh
  obtain ⟨hs0, hst⟩ := typeof_eq_inv' hEq
  unfold conc? at hc
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨N, hN, hc⟩ := hc
  split at hc
  · cases hc
  rename_i hty
  simp only [not_or, Decidable.not_not] at hty
  obtain ⟨hNT, htT⟩ := hty
  simp only [Option.pure_def, Option.bind_eq_some_iff] at hc
  obtain ⟨xs, hxs, ys, hys, ⟨xs', ys'⟩, hstrip, hC⟩ := hc
  dsimp only at hC
  obtain rfl := (Option.some.inj hC).symm
  simp only [smtTypeF_eq] at hN hNT htT hxs hys
  have F := nilFacts hN hNT
  have hsS : s.toEo ≠ .Stuck := ne_of_ty (by rw [termTy_toEo]; exact hs0)
  have htS : t.toEo ≠ .Stuck := ne_of_ty (by rw [termTy_toEo, ← hst]; exact hs0)
  obtain ⟨hIs, hxT⟩ := intro F hxs rfl hsS
  obtain ⟨hIt, hyT⟩ := intro F hys htT htS
  have hxT' : ∀ x ∈ revIf rev xs, termTy x.toEo = s.smtType := by
    intro x hx; apply hxT; unfold revIf at hx; split at hx <;> simpa using hx
  have hyT' : ∀ y ∈ revIf rev ys, termTy y.toEo = s.smtType := by
    intro y hy; apply hyT; unfold revIf at hy; split at hy <;> simpa using hy
  have hne : s.smtType ≠ .None := hs0
  have hS := strip_chain F.list F.list hstrip (fun x hx => ne_of_ty (by rw [hxT' x hx]; exact hne))
    (fun y hy => ne_of_ty (by rw [hyT' y hy]; exact hne))
  have hsub := strip_sub hstrip
  have hx'T : ∀ x ∈ revIf rev xs', termTy x.toEo = s.smtType := by
    intro x hx; apply hxT' x; apply hsub.1; unfold revIf at hx; split at hx <;> simpa using hx
  have hy'T : ∀ y ∈ revIf rev ys', termTy y.toEo = s.smtType := by
    intro y hy; apply hyT' y; apply hsub.2; unfold revIf at hy; split at hy <;> simpa using hy
  rw [show (hyp s t).toEo = .Apply (.Apply (.UOp .eq) s.toEo) t.toEo from toEo_eq s t,
    __eo_prog_concat_eq.eq_2 _ _ _ (by simp), hIs, hIt, ite_rev F.list, ite_rev F.list, hS]
  change __eo_mk_apply (__eo_mk_apply (.UOp .eq) (__eo_list_singleton_elim (.UOp .str_concat)
      (__eo_ite (.Boolean rev) (__eo_list_rev (.UOp .str_concat) (chain .str_concat _ (xs'.map toEo)))
        (chain .str_concat _ (xs'.map toEo)))))
    (__eo_list_singleton_elim (.UOp .str_concat)
      (__eo_ite (.Boolean rev) (__eo_list_rev (.UOp .str_concat) (chain .str_concat _ (ys'.map toEo)))
        (chain .str_concat _ (ys'.map toEo)))) = _
  rw [ite_rev F.list, ite_rev F.list, singleton_elim F.list, singleton_elim F.list, toEo_eq]
  have hfx := form_ne F.list (l := (revIf rev xs').map toEo) (by
    intro z hz; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz; rw [hx'T x hx]; exact hne)
  have hfy := form_ne F.list (l := (revIf rev ys').map toEo) (by
    intro z hz; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz; rw [hy'T y hy]; exact hne)
  rw [mk_apply (by simp) hfx, mk_apply (by simp) hfy, eqFormula, eoApp2, mkList_toEo F.toEo hx'T,
    mkList_toEo F.toEo hy'T]

/-- **A `concat_eq` step is a CPC step.** -/
theorem provesEq [LogosFacts] {rev : Bool} {s t C n m : Node}
    (h : (StaticProc.concatEq rev s t C).Ok n m) :
    ProvesEq ((StaticProc.concatEq rev s t C).cmds n m) n m := by
  obtain ⟨rfl, rfl, hc, hok⟩ := h
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hh, hC⟩, hcl⟩ := hok
  rw [smtTypeF_eq] at hh hC
  have hb : termTy (.Boolean rev) ≠ .None := by rw [termTy_boolean]; simp
  refine provesEq_scoped (cmdTranslationOk_of_args ⟨hb, trivial⟩) hh hcl ?_ hC
  show __eo_prog_concat_eq (.Boolean rev) (Proof.pf _) = _
  exact prog hc hh

/-! ## `concat_unify` -/

theorem nth_zero {e : Term} (h : ListOp .str_concat e) (y : Term) (l : List Term) :
    __eo_list_nth (.UOp .str_concat) (chain .str_concat e (y :: l)) (.Numeral 0) = y := by
  rw [__eo_list_nth, is_list h _, requires_true, chain_cons]
  rfl

/-- **The first element of a side**, as `__eo_list_nth` finds it in its list. -/
theorem head_spec [LogosFacts] {rev : Bool} {s s₁ : Node} (hh : head? rev s = some s₁)
    (hs : s.smtType ≠ .None) :
    __eo_list_nth (.UOp .str_concat)
      (__eo_ite (.Boolean rev)
        (__eo_list_rev (.UOp .str_concat) (__eo_list_singleton_intro (.UOp .str_concat) s.toEo))
        (__eo_list_singleton_intro (.UOp .str_concat) s.toEo)) (.Numeral 0) = s₁.toEo := by
  unfold head? at hh
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hh
  obtain ⟨N, hN, hh⟩ := hh
  split at hh
  · cases hh
  rename_i hT
  simp only [Decidable.not_not] at hT
  simp only [Option.bind_eq_some_iff] at hh
  obtain ⟨xs, hxs, hh⟩ := hh
  simp only [smtTypeF_eq] at hN hT hxs
  have F := nilFacts hN hT
  obtain ⟨hI, -⟩ := intro F hxs rfl (ne_of_ty (by rw [termTy_toEo]; exact hs))
  rw [hI, ite_rev F.list]
  cases hl : revIf rev xs with
  | nil => rw [hl] at hh; cases hh
  | cons y l =>
    rw [hl] at hh
    obtain rfl := Option.some.inj hh
    exact nth_zero F.list _ _

theorem len_toEo' (a : Node) :
    (Node.mkNode .STRING_LENGTH #[a]).toEo = .Apply (.UOp .str_len) a.toEo := toEo_spine1 rfl _

/-- **A `concat_unify` step is a CPC step.** -/
theorem unify_provesEq [LogosFacts] {rev : Bool} {s t s₁ t₁ n m : Node}
    (h : (StaticProc.concatUnify rev s t s₁ t₁).Ok n m) :
    ProvesEq ((StaticProc.concatUnify rev s t s₁ t₁).cmds n m) n m := by
  obtain ⟨rfl, rfl, hok⟩ := h
  simp only [unifyOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hs, ht⟩, hH⟩, hL⟩, hC⟩, hc₁⟩, hc₂⟩ := hok
  rw [smtTypeF_eq] at hH hL hC
  have hb : termTy (.Boolean rev) ≠ .None := by rw [termTy_boolean]; simp
  refine provesEq_scoped2 (cmdTranslationOk_of_args ⟨hb, trivial⟩) hH hc₁ hL hc₂ ?_ hC
  show __eo_prog_concat_unify (.Boolean rev) (Proof.pf (hyp s t).toEo) (Proof.pf (lenEq s₁ t₁).toEo) = _
  have hEq : __smtx_typeof_eq s.smtType t.smtType = .Bool := by
    rw [← typeof_eqFormula, ← toEo_eq]; exact hH
  obtain ⟨hs0, hst⟩ := typeof_eq_inv' hEq
  have hL' : __smtx_typeof_eq (Node.mkNode .STRING_LENGTH #[s₁]).smtType
      (Node.mkNode .STRING_LENGTH #[t₁]).smtType = .Bool := by
    rw [← typeof_eqFormula, ← toEo_eq]; exact hL
  have hC' : __smtx_typeof_eq s₁.smtType t₁.smtType = .Bool := by
    rw [← typeof_eqFormula, ← toEo_eq]; exact hC
  obtain ⟨h₁0, h₁₂⟩ := typeof_eq_inv' hC'
  have hs₁ : s₁.toEo ≠ .Stuck := ne_of_ty (by rw [termTy_toEo]; exact h₁0)
  have ht₁ : t₁.toEo ≠ .Stuck := ne_of_ty (by rw [termTy_toEo, ← h₁₂]; exact h₁0)
  rw [show (hyp s t).toEo = .Apply (.Apply (.UOp .eq) s.toEo) t.toEo from toEo_eq s t,
    show (lenEq s₁ t₁).toEo = .Apply (.Apply (.UOp .eq) (.Apply (.UOp .str_len) s₁.toEo))
      (.Apply (.UOp .str_len) t₁.toEo) by rw [lenEq, toEo_eq, eqFormula, eoApp2, len_toEo', len_toEo'],
    __eo_prog_concat_unify.eq_2 _ _ _ _ _ (by simp)]
  rw [head_spec hs hs0, head_spec ht (hst ▸ hs0), QuantBinderProof.requires_self hs₁,
    QuantBinderProof.requires_self ht₁]
  exact (toEo_eq s₁ t₁).symm

end Telos.ConcatEq
