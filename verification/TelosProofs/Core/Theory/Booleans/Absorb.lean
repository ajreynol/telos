import TelosProofs.Core.Theory.Booleans.AciNorm
import Telos.Core.Theory.Booleans.Absorb

/-!
# `absorb` is a CPC step

`Absorb.check n z` (`Telos/Core/Theory/Booleans/Absorb.lean`) gives Logos's
`__eo_prog_absorb (= n z)`:

* `__get_zero` of the translation of `n` is `z`'s (`zero_data`, for each of the
  seven operators);
* `__is_absorb_rec` is membership among the operands `A` of the translation,
  as `__get_a_norm` lists them (`absorb_rec`); those are the operands of the
  leaves of `n` (`AciProof.A_leaves`), and `z` is one of the leaves (`occurs_leaves`).
-/

open Eo Smtm SmtEval

namespace Telos

namespace AbsorbProof

open AciProof

set_option linter.unusedSectionVars false

variable {op : UserOp} {e : Term}

theorem requires_self {a : Term} (ha : a ≠ .Stuck) (b : Term) : __eo_requires a a b = b := by
  simp [__eo_requires, native_ite, native_teq, native_not, ha]

/-- **Logos's `__is_absorb_rec` is membership among the operands.** -/
theorem absorb_rec (h : ListOp op e) {z : Term} (hz : z ≠ .Stuck) (hze : z ≠ e)
    (hzapp : ∀ g x y, z ≠ .Apply (.Apply g x) y) :
    ∀ {t : Term}, Good op t → __is_absorb_rec (.UOp op) t z = .Boolean (decide (z ∈ A op e t)) := by
  intro t
  fun_induction A op e t with
  | case1 x y ihx ihy =>
    intro hg
    obtain ⟨hx, hy⟩ := hg.2 rfl
    rw [__is_absorb_rec.eq_4 _ _ _ (by simp) (by simp) hz, eo_eq (by simp) hz,
      decide_eq_false (hzapp _ _ _), eo_ite_false,
      __eo_l_1___is_absorb_rec.eq_4 _ _ _ _ _ (by simp) hz, eo_eq (by simp) (by simp),
      decide_eq_true rfl, eo_ite_true, ihx hx]
    by_cases hzx : z ∈ A op e x
    · rw [decide_eq_true hzx, eo_ite_true]; simp [hzx]
    · rw [decide_eq_false hzx, eo_ite_false, ihy hy]; simp [hzx]
  | case2 g x y hg' =>
    intro hg
    have hgs : g ≠ .Stuck := hg.1
    rw [__is_absorb_rec.eq_4 _ _ _ (by simp) (by simp) hz, eo_eq (by simp) hz,
      decide_eq_false (hzapp _ _ _), eo_ite_false,
      __eo_l_1___is_absorb_rec.eq_4 _ _ _ _ _ (by simp) hz, eo_eq (by simp) hgs,
      decide_eq_false hg', eo_ite_false,
      __eo_l_2___is_absorb_rec.eq_4 _ _ _ (by simp) (by simp) hz]
    simp [hzapp g x y]
  | case3 hn =>
    intro _
    rw [__is_absorb_rec.eq_4 _ _ _ (by simp) h.ne hz, eo_eq h.ne hz, decide_eq_false hze, eo_ite_false,
      __eo_l_1___is_absorb_rec.eq_5 _ _ _ (by simp) h.ne hn hz,
      __eo_l_2___is_absorb_rec.eq_4 _ _ _ (by simp) h.ne hz]
    simp
  | case4 t hn he =>
    intro hg
    have ht : t ≠ .Stuck := by rintro rfl; exact hg rfl
    rw [__is_absorb_rec.eq_4 _ _ _ (by simp) ht hz, eo_eq ht hz]
    by_cases hzt : z = t
    · subst hzt
      rw [decide_eq_true rfl, eo_ite_true]
      simp
    · rw [decide_eq_false hzt, eo_ite_false, __eo_l_1___is_absorb_rec.eq_5 _ _ _ (by simp) ht hn hz,
        __eo_l_2___is_absorb_rec.eq_4 _ _ _ (by simp) ht hz]
      simp [hzt]

/-- **The zero, when one of the leaves of `n`, is an operand of its translation.** -/
theorem occurs_leaves {k : Kind} {isNil : Node → Bool} {z : Node} (hz : isNil z = false) (n : Node)
    (h : Absorb.occurs k z n = true) : z ∈ Aci.leaves k isNil n := by
  by_cases happ : ∃ k' cs, n = .app (.kind k') cs
  · obtain ⟨k', cs, rfl⟩ := happ
    rw [Absorb.occurs] at h
    rw [Aci.leaves]
    by_cases hk : k' = k ∧ 2 ≤ cs.size
    · rw [ite_eq_left hk] at h ⊢
      obtain ⟨i, hi, hc'⟩ : ∃ i, ∃ _ : i < cs.size, Absorb.occurs k z cs[i] = true := by simpa using h
      exact List.mem_flatMap.2 ⟨⟨cs[i], Array.getElem_mem hi⟩, Array.mem_toList_iff.2 (Array.mem_attach _ _),
        occurs_leaves hz cs[i] hc'⟩
    · rw [ite_eq_right hk] at h ⊢
      have he : Node.app (.kind k') cs = z := of_decide_eq_true h
      subst he
      simp [hz]
  · rw [leaves_other (fun k' cs he => happ ⟨k', cs, he⟩)]
    rw [Absorb.occurs.eq_def] at h
    split at h
    · rename_i k' cs; exact (happ ⟨k', cs, rfl⟩).elim
    · have he : n = z := of_decide_eq_true h
      subst he
      simp [hz]
termination_by sizeOf n
decreasing_by
  have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi)
  subst_vars
  simp only [Node.app.sizeOf_spec, Op.kind.sizeOf_spec]
  omega

theorem bv_ones' {v : Int} (h0 : 0 ≤ v) (hw : v < 4294967296) :
    __eo_to_bin (.Numeral v) (__eo_add (__eo_ite (__eo_is_z (.Numeral v))
      (__eo_ite (__eo_is_neg (.Numeral v)) (.Numeral 0) (__eo_pow (.Numeral 2) (.Numeral v)))
      (__eo_mk_apply (.UOp .int_pow2) (.Numeral v))) (.Numeral (-1))) =
      .Binary v (native_mod_total (native_zplus (native_zexp_total 2 v) (-1)) (native_int_pow2 v)) := by
  simp [__eo_to_bin, __eo_mk_binary, __eo_add, __eo_ite, __eo_is_z, __eo_is_z_internal, __eo_is_neg,
    __eo_pow, native_ite, native_and, native_zleq, native_zlt, native_teq, native_not, h0, hw,
    show ¬ v < 0 by omega]

theorem bv_ones {w : Nat} (hw : w < 4294967296) :
    __eo_to_bin (.Numeral (w : Int)) (__eo_add (__eo_ite (__eo_is_z (.Numeral (w : Int)))
      (__eo_ite (__eo_is_neg (.Numeral (w : Int))) (.Numeral 0) (__eo_pow (.Numeral 2) (.Numeral (w : Int))))
      (__eo_mk_apply (.UOp .int_pow2) (.Numeral (w : Int)))) (.Numeral (-1))) = .Binary w (2 ^ w - 1) := by
  rw [bv_ones' (by omega) (by omega)]
  have hp := pow2_pos w
  have hz : native_zexp_total 2 (w : Int) = 2 ^ w := by simp [native_zexp_total]
  simp only [native_mod_total, native_zplus, pow2_eq, hz]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  congr 1

/-- What the proof needs of the zero of a kind, on operands of type `T`. -/
theorem zero_data [LogosFacts] {k : Kind} {T : SmtType} {z : Node} {isNil : Node → Bool} {op : UserOp}
    {nil : Nil} (hz : Absorb.zero? k T = some z) (hnil : Aci.nil? k T = some isNil)
    (hshape : k.eoShape = .rightAssocNil op nil) :
    (∀ x y, ROf op T x → __get_zero (.Apply (.Apply (.UOp op) x) y) = z.toEo) ∧
      (∀ g x y, z.toEo ≠ .Apply (.Apply g x) y) ∧ z.toEo ≠ eOf op T ∧ z.toEo ≠ .Stuck ∧
      isNil z = false ∧ ∀ E, T ≠ .Seq E := by
  unfold Absorb.zero? at hz
  split at hz
  · obtain rfl := Option.some.inj hz
    have hs : Kind.AND.eoShape = .rightAssocNil .and (.const (.Boolean true)) := rfl
    rw [hs] at hshape; cases hshape
    simp only [Aci.nil?] at hnil; obtain rfl := Option.some.inj hnil
    have h0 : (Node.const (.boolean false)).toEo = .Boolean false := by rw [Node.toEo]; rfl
    refine ⟨fun _ _ _ => by rw [h0]; rfl, fun _ _ _ => by rw [h0]; nofun, by rw [h0]; simp [eOf],
      by rw [h0]; simp, by simp, (fun _ h => by cases h)⟩
  · obtain rfl := Option.some.inj hz
    have hs : Kind.OR.eoShape = .rightAssocNil .or (.const (.Boolean false)) := rfl
    rw [hs] at hshape; cases hshape
    simp only [Aci.nil?] at hnil; obtain rfl := Option.some.inj hnil
    have h0 : (Node.const (.boolean true)).toEo = .Boolean true := by rw [Node.toEo]; rfl
    refine ⟨fun _ _ _ => by rw [h0]; rfl, fun _ _ _ => by rw [h0]; nofun, by rw [h0]; simp [eOf],
      by rw [h0]; simp, by simp, (fun _ h => by cases h)⟩
  · obtain rfl := Option.some.inj hz
    have hs : Kind.REGEXP_UNION.eoShape = .rightAssocNil .re_union (.const (.UOp .re_none)) := rfl
    rw [hs] at hshape; cases hshape
    simp only [Aci.nil?] at hnil; obtain rfl := Option.some.inj hnil
    have h0 : (Node.app (.kind .REGEXP_ALL) #[]).toEo = .UOp .re_all := by rw [Node.toEo_app]; rfl
    refine ⟨fun _ _ _ => by rw [h0]; rfl, fun _ _ _ => by rw [h0]; nofun, by rw [h0]; simp [eOf],
      by rw [h0]; simp, by simp, (fun _ h => by cases h)⟩
  · obtain rfl := Option.some.inj hz
    have hs : Kind.REGEXP_INTER.eoShape = .rightAssocNil .re_inter (.const (.UOp .re_all)) := rfl
    rw [hs] at hshape; cases hshape
    simp only [Aci.nil?] at hnil; obtain rfl := Option.some.inj hnil
    have h0 : (Node.app (.kind .REGEXP_NONE) #[]).toEo = .UOp .re_none := by rw [Node.toEo_app]; rfl
    refine ⟨fun _ _ _ => by rw [h0]; rfl, fun _ _ _ => by rw [h0]; nofun, by rw [h0]; simp [eOf],
      by rw [h0]; simp, by simp, (fun _ h => by cases h)⟩
  · obtain rfl := Option.some.inj hz
    have hs : Kind.REGEXP_CONCAT.eoShape =
        .rightAssocNil .re_concat (.const (.Apply (.UOp .str_to_re) (.String []))) := rfl
    rw [hs] at hshape; cases hshape
    simp only [Aci.nil?] at hnil; obtain rfl := Option.some.inj hnil
    have h0 : (Node.app (.kind .REGEXP_NONE) #[]).toEo = .UOp .re_none := by rw [Node.toEo_app]; rfl
    refine ⟨fun _ _ _ => by rw [h0]; rfl, fun _ _ _ => by rw [h0]; nofun, by rw [h0]; simp [eOf],
      by rw [h0]; simp, by simp, (fun _ h => by cases h)⟩
  · rename_i w
    split at hz
    · rename_i hw
      obtain rfl := Option.some.inj hz
      have hs : Kind.BITVECTOR_OR.eoShape = .rightAssocNil .bvor .typed := rfl
      rw [hs] at hshape; cases hshape
      simp only [Aci.nil?, hw.2, ite_true] at hnil; obtain rfl := Option.some.inj hnil
      have hne : (2 : Int) ^ w - 1 ≠ 0 := by
        cases w with
        | zero => exact absurd hw.1 (Nat.lt_irrefl 0)
        | succ v => have := pow2_pos v; rw [pow_succ]; omega
      have h0 : (Node.const (.bitVector w (2 ^ w - 1))).toEo = .Binary w (2 ^ w - 1) := by rw [Node.toEo]; rfl
      refine ⟨fun x y hx => ?_, fun _ _ _ => by rw [h0]; nofun,
        by rw [h0]; simp [eOf, typedNilOfType, hne], by rw [h0]; simp, by simp [hne], (fun _ h => by cases h)⟩
      have hx' : Node.termTy x = .BitVec w := hx
      rw [h0]; simp only [__get_zero, typeof_bv hx', __bv_bitwidth]; exact bv_ones hw.2
    · cases hz
  · rename_i w
    split at hz
    · rename_i hw
      obtain rfl := Option.some.inj hz
      have hs : Kind.BITVECTOR_AND.eoShape = .rightAssocNil .bvand .typed := rfl
      rw [hs] at hshape; cases hshape
      simp only [Aci.nil?, hw.2, ite_true] at hnil; obtain rfl := Option.some.inj hnil
      have hne : (2 : Int) ^ w - 1 ≠ 0 := by
        cases w with
        | zero => exact absurd hw.1 (Nat.lt_irrefl 0)
        | succ v => have := pow2_pos v; rw [pow_succ]; omega
      have h0 : (Node.const (.bitVector w 0)).toEo = .Binary w 0 := by rw [Node.toEo]; rfl
      refine ⟨fun x y hx => ?_, fun _ _ _ => by rw [h0]; nofun,
        by rw [h0]; simp [eOf, typedNilOfType, Ne.symm hne], by rw [h0]; simp, by simp [Ne.symm hne],
        (fun _ h => by cases h)⟩
      have hx' : Node.termTy x = .BitVec w := hx
      rw [h0]; simp only [__get_zero, typeof_bv hx', __bv_bitwidth]; exact bv_zero hw.2
    · cases hz
  · cases hz

/-- **`Absorb.check` gives Logos's `absorb`**, on a well-typed equation. -/
theorem check_prog [LogosFacts] {a z : Node} (hd : Absorb.check a z = true) :
    __eo_prog_absorb (eqFormula a z) = eqFormula a z ∧
      __smtx_typeof (__eo_to_smt (eqFormula a z)) = .Bool := by
  obtain ⟨k, cs, rfl⟩ : ∃ k cs, a = .app (.kind k) cs := by
    unfold Absorb.check at hd
    split at hd
    · exact ⟨_, _, rfl⟩
    · cases hd
  obtain ⟨md, hmd⟩ : ∃ md, Aci.mode? k = some md := by
    cases h : Aci.mode? k
    · simp [Absorb.check, h] at hd
    · exact ⟨_, rfl⟩
  obtain ⟨isNil, hnil⟩ : ∃ f, Aci.nil? k (Node.app (.kind k) cs).smtTypeF = some f := by
    cases h : Aci.nil? k (Node.app (.kind k) cs).smtTypeF
    · simp [Absorb.check, hmd, h] at hd
    · exact ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z', Absorb.zero? k (Node.app (.kind k) cs).smtTypeF = some z' := by
    cases h : Absorb.zero? k (Node.app (.kind k) cs).smtTypeF
    · simp [Absorb.check, hmd, hnil, h] at hd
    · exact ⟨_, rfl⟩
  simp only [Absorb.check, hmd, hnil, hz', Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨hs, hzz⟩, hocc⟩, hty⟩ := hd
  obtain rfl : z = z' := of_decide_eq_true hzz
  have hty' : __smtx_typeof (__eo_to_smt (eqFormula (.app (.kind k) cs) z)) = .Bool := by
    rw [Node.smtTypeF_eq] at hty
    rw [← Template.toEo_eq]; exact hty
  have hEq := hty'
  rw [Node.typeof_eqFormula] at hEq
  obtain ⟨hne, -⟩ := typeof_eq_inv hEq
  rw [Node.smtTypeF_eq] at hnil hz'
  generalize hT : (Node.app (.kind k) cs).smtType = T at hnil hz' hne
  obtain ⟨op, nil, hop, -, hshape, hnilE, hnilC, hR, hbw, -⟩ := kind_data hmd hnil
  obtain ⟨hget, hzapp, hze, hzs, hzn, hnseq⟩ := zero_data hz' hnil hshape
  have inv := invOf hop hne
  have hTa : Node.termTy (Node.app (.kind k) cs).toEo = T := by rw [Node.termTy_toEo]; exact hT
  obtain ⟨hc, hRc, -⟩ := toEo_chain hshape hnilE inv hs (hR _ hTa)
  obtain ⟨c0, rest, hcs⟩ : ∃ c0 rest, cs.toList = c0 :: rest := by
    match h : cs.toList with
    | [] => have := hs; rw [← Array.length_toList, h] at this; simp at this
    | c :: rest => exact ⟨c, rest, rfl⟩
  have hxy : (Node.app (.kind k) cs).toEo =
      .Apply (.Apply (.UOp op) c0.toEo) (chain op (eOf op T) (rest.map Node.toEo)) := by
    rw [hc, hcs]; rfl
  have hG : GoodTy T := ⟨hbw, fun E hE _ => absurd hE (hnseq E)⟩
  have I := opInst hop hne hG (hxy ▸ hTa)
  have hA := A_leaves I.list inv hshape hnilE hnilC _ (hR _ hTa)
  have hmem : z.toEo ∈ A op (eOf op T) (Node.app (.kind k) cs).toEo := by
    rw [hA, List.mem_flatMap]
    refine ⟨z, occurs_leaves hzn _ hocc, ?_⟩
    rw [A.eq_2 _ _ _ hzapp, ite_eq_right hze]
    simp
  have hgood := I.good _ (hR _ hTa)
  rw [hxy] at hmem hgood
  refine ⟨?_, hty'⟩
  rw [eqFormula, eoApp2, __eo_prog_absorb.eq_1, hxy, hget _ _ (hRc c0 (by rw [hcs]; simp)),
    requires_self hzs, __is_absorb.eq_2 _ _ _ _ hzs, absorb_rec I.list hzs hze hzapp hgood,
    decide_eq_true hmem, requires_true]

end AbsorbProof

open AbsorbProof in
/-- **An `absorb` step is a CPC step.** -/
theorem absorb_provesEq [LogosFacts] {n m : Node} (h : Absorb.Ok n m) :
    ProvesEq (StaticProc.absorbCmds n m) n m := by
  unfold StaticProc.absorbCmds
  by_cases hc : Absorb.check n m = true
  · rw [ite_eq_left hc]
    obtain ⟨hp, hty⟩ := check_prog hc
    exact Template.provesEq_one
      (Telos.cmdTranslationOk_of_args ⟨by rw [eoHasSmtTranslation, hty]; simp, trivial⟩) hp hty
  · have hc' : Absorb.check m n = true := by
      have : (Absorb.check n m || Absorb.check m n) = true := h
      simpa [hc] using this
    rw [ite_eq_right hc]
    obtain ⟨hp, hty⟩ := check_prog hc'
    exact Template.provesEq_one_symm
      (Telos.cmdTranslationOk_of_args ⟨by rw [eoHasSmtTranslation, hty]; simp, trivial⟩) hp hty

end Telos
