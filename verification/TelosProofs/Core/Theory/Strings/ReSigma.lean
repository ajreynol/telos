import TelosProofs.Core.Node.CheckedTypeSound
import Telos.Core.Theory.Strings.ReSigma
import TelosProofs.Core.Theory.Strings.ReLoop
import TelosProofs.Core.Theory.Arith.ArithRed
import TelosProofs.Core.Theory.Strings.LenConcat

/-! Logos accepts the native length constraints for single-character regexes. -/

open Eo Smtm SmtEval

namespace Telos.ReSigma

open Node AciProof Template ArithRedProof QuantBinderProof

private abbrev emp : Term := .Apply (.UOp .str_to_re) (.String [])

private theorem allcharEo : allchar.toEo = .UOp .re_allchar := by
  simp [allchar, mkNode, toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]

private theorem starEo (r : Node) : (star r).toEo = .Apply (.UOp .re_mult) r.toEo :=
  toEo_k1 rfl r

private theorem concatEo {r : Node} {rs : List Node} (h : concatArgs? r = some rs) :
    r.toEo = chain .re_concat emp (rs.map Node.toEo) := by
  unfold concatArgs? at h
  split at h
  · cases h
    exact toEo_chain_const rfl (by simp)
  · split at h
    next he =>
      cases h
      rw [beq_iff_eq.mp he]
      simp [ReLoop.epsilon, mkNode, toEo_app, toEo, Const.toEo, Op.eoShape, Kind.eoShape,
        AppShape.toEo, Arity.accepts, chain, eoRightAssocNil]
    next => cases h

private def lenTerm (s : Term) : Term := .Apply (.UOp .str_len) s

private def sigmaTerm (s : Term) (i : Int) (extra : Bool) : Term :=
  eoApp2 (if extra then .geq else .eq) (lenTerm s) (.Numeral i)

private def starTerm (s : Term) (i : Int) : Term :=
  eoApp2 .eq (eoApp2 .mod (lenTerm s) (.Numeral i)) (.Numeral 0)

private theorem sigmaEval {s : Term} (hs : s ≠ .Stuck) {rs : List Node} {k : Nat} {extra : Bool}
    (h : bounds true rs = some (k, extra)) (i : Int) (seen : Bool) :
    __str_mk_str_in_re_sigma_rec s (chain .re_concat emp (rs.map Node.toEo))
      (.Numeral i) (.Boolean (!seen)) = sigmaTerm s (i + k) (seen || extra) := by
  induction rs generalizing k extra i seen with
  | nil =>
    cases h
    change __str_mk_str_in_re_sigma_rec s emp _ _ = _
    rw [__str_mk_str_in_re_sigma_rec.eq_4 _ _ _ hs (by simp) (by simp)]
    cases seen <;> simp [sigmaTerm, lenTerm, eoApp2, __eo_ite, native_ite, native_teq]
  | cons a rs ih =>
    cases ht : bounds true rs with
    | none => simp [bounds, ht] at h
    | some pair =>
      obtain ⟨n, e⟩ := pair
      simp only [bounds, ht] at h
      split at h
      next ha =>
        cases h
        rw [beq_iff_eq.mp ha, List.map_cons, chain_cons, allcharEo]
        rw [__str_mk_str_in_re_sigma_rec.eq_5 _ _ _ _ hs (by simp) (by simp)]
        change __str_mk_str_in_re_sigma_rec s _ (.Numeral (i + 1)) (.Boolean (!seen)) = _
        rw [ih ht]
        congr 1
        omega
      next =>
        split at h
        next ha =>
          cases h
          have he : a = star allchar := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ha).2
          rw [he, List.map_cons, chain_cons, starEo, allcharEo]
          rw [__str_mk_str_in_re_sigma_rec.eq_6 _ _ _ _ hs (by simp) (by simp)]
          exact (ih ht i true).trans (by simp)
        next => cases h

private theorem starEval {s : Term} (hs : s ≠ .Stuck) {rs : List Node} {k : Nat} {extra : Bool}
    (h : bounds false rs = some (k, extra)) (i : Int) (hk : i + (k : Int) ≠ 0) :
    __str_mk_str_in_re_sigma_star_rec s (chain .re_concat emp (rs.map Node.toEo)) (.Numeral i) =
      starTerm s (i + k) := by
  induction rs generalizing k extra i with
  | nil =>
    cases h
    change __str_mk_str_in_re_sigma_star_rec s emp _ = _
    rw [__str_mk_str_in_re_sigma_star_rec.eq_3 _ _ hs (by simp)]
    have hi : i ≠ 0 := by simpa using hk
    rw [eo_eq (by simp) (by simp), decide_eq_false (fun h => hi (Term.Numeral.inj h).symm), requires_self (by simp)]
    simp [starTerm, lenTerm, eoApp2]
  | cons a rs ih =>
    cases ht : bounds false rs with
    | none => simp [bounds, ht] at h
    | some pair =>
      obtain ⟨n, e⟩ := pair
      simp only [bounds, ht, Bool.false_and, Bool.false_eq_true, ite_false] at h
      split at h
      next ha =>
        cases h
        rw [beq_iff_eq.mp ha, List.map_cons, chain_cons, allcharEo]
        rw [__str_mk_str_in_re_sigma_star_rec.eq_4 _ _ _ hs (by simp)]
        change __str_mk_str_in_re_sigma_star_rec s _ (.Numeral (i + 1)) = _
        rw [ih ht (i + 1) (by omega)]
        congr 1
        omega
      next => cases h

private theorem membershipEo (s r : Node) : (membership s r).toEo = eoApp2 .str_in_re s.toEo r.toEo :=
  toEo_k2 rfl s r

private theorem resultEo (starred : Bool) (s : Node) (k : Nat) (e : Bool) :
    (result starred s k e).toEo = if starred then starTerm s.toEo k else sigmaTerm s.toEo k e := by
  have hl : (len s).toEo = lenTerm s.toEo := toEo_k1 rfl s
  have hInt (i : Int) : (Node.const (.integer i)).toEo = .Numeral i := toEo_intC i
  cases starred
  · cases e
    · change (mkNode .EQUAL #[len s, .const (.integer k)]).toEo = sigmaTerm s.toEo k false
      rw [toEo_k2 (op := .eq) rfl, hl, hInt]
      rfl
    · change (mkNode .GEQ #[len s, .const (.integer k)]).toEo = sigmaTerm s.toEo k true
      rw [toEo_k2 (op := .geq) rfl, hl, hInt]
      rfl
  · change (eqNode (mkNode .INTS_MODULUS #[len s, .const (.integer k)]) (.const (.integer 0))).toEo =
      starTerm s.toEo k
    rw [toEo_eq, eqFormula, eoApp2, toEo_k2 (op := .mod) rfl, hl, hInt, hInt]
    rfl

private theorem rhsEval {starred : Bool} {n m : Node} (h : rhs? starred n = some m)
    (hn : n.smtType ≠ .None) (hm : m.toEo ≠ .Stuck) :
    (if starred then __eo_prog_str_in_re_sigma_star else __eo_prog_str_in_re_sigma) (eqFormula n m) =
      eqFormula n m := by
  unfold rhs? at h
  split at h
  · rename_i s r
    have hs : s.toEo ≠ .Stuck := by
      intro hStuck
      apply hn
      change termTy (membership s r).toEo = _
      rw [membershipEo, eoApp2, termTy_str_in_re, hStuck]
      rfl
    cases hb : body? starred r with
    | none => simp [hb] at h
    | some b =>
      cases hc : concatArgs? b with
      | none => simp [hb, hc] at h
      | some rs =>
        cases ht : bounds (!starred) rs with
        | none => simp [hb, hc, ht] at h
        | some pair =>
          obtain ⟨k, e⟩ := pair
          simp only [hb] at h
          change ((concatArgs? b).bind fun rs => (bounds (!starred) rs).bind fun pair =>
            if starred && pair.1 == 0 then none else some (result starred s pair.1 pair.2)) = some m at h
          rw [hc] at h
          change ((bounds (!starred) rs).bind fun pair =>
            if starred && pair.1 == 0 then none else some (result starred s pair.1 pair.2)) = some m at h
          rw [ht] at h
          change (if starred && k == 0 then none else some (result starred s k e)) = some m at h
          split at h
          · cases h
          next hk =>
            cases h
            change (if starred then __eo_prog_str_in_re_sigma_star else __eo_prog_str_in_re_sigma)
              (eqFormula (membership s r) (result starred s k e)) =
              eqFormula (membership s r) (result starred s k e)
            rw [eqFormula, membershipEo, resultEo]
            have hc := concatEo hc
            cases starred
            · simp only [body?, Bool.false_eq_true, ite_false, Option.some.injEq] at hb
              subst b
              rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, eoApp2, eoApp2,
                __eo_prog_str_in_re_sigma.eq_1, hc]
              have he := sigmaEval hs ht 0 false
              simp only [Bool.not_false, Int.zero_add, Bool.false_or] at he
              rw [he, requires_self (by simpa [resultEo] using hm)]
            · have hr : r = star b := by
                unfold body? at hb
                simp only [ite_true] at hb
                split at hb <;> cases hb <;> rfl
              have h0 : k ≠ 0 := by simpa using hk
              subst r
              rw [ite_eq_left rfl, ite_eq_left rfl, eoApp2, eoApp2, starEo,
                __eo_prog_str_in_re_sigma_star.eq_1, hc]
              have he := starEval hs ht 0 (by omega)
              simp only [Int.zero_add] at he
              rw [he, requires_self (by simpa [resultEo] using hm)]
  · cases h

theorem provesEq [LogosFacts] {starred : Bool} {n m : Node} (h : Ok starred n m) :
    ProvesEq (cmds starred n m) n m := by
  obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp h
  have hb : HasBoolType (eqFormula n m) := by
    rw [← toEo_eq]
    exact checkedBool_sound ht
  have ⟨hn, he⟩ : n.smtType ≠ .None ∧ n.smtType = m.smtType := by
    have hb' := hb
    rw [HasBoolType, typeof_eqFormula, typeof_eq_eq_bool_iff] at hb'
    exact hb'
  have hm := toEo_ne_stuck (a := m) (by rw [smtTypeF_eq, ← he]; exact hn)
  refine provesEq_one (cmdTranslationOk_of_args ⟨?_, trivial⟩ (hr := by cases starred <;> rfl)) ?_ hb
  · rw [eoHasSmtTranslation, hb]; simp
  · have he := rhsEval (beq_iff_eq.mp hs) hn hm
    cases starred <;> exact he

private theorem sumLength {xs : List Term} {ns : List Nat}
    (h : List.Forall₂ (fun x (n : Nat) => __str_fixed_len_re x = .Numeral n) xs ns) :
    __str_fixed_len_re (chain .re_concat emp xs) = .Numeral ns.sum := by
  induction h with
  | nil => rfl
  | cons hx _ ih =>
    rw [chain_cons, __str_fixed_len_re.eq_1, hx, ih]
    simp [__eo_add, native_zplus]

private theorem sharedChainLength (inter : Bool) (k : Nat) {xs : List Term} (hne : xs ≠ [])
    (h : ∀ x ∈ xs, __str_fixed_len_re x = .Numeral k) :
    __str_fixed_len_re (chain (if inter then .re_inter else .re_union)
      (.UOp (if inter then .re_all else .re_none)) xs) = .Numeral k := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    have hx := h x (by simp)
    cases xs with
    | nil =>
      cases inter
      · change __str_fixed_len_re (eoApp2 .re_union x (.UOp .re_none)) = _
        rw [eoApp2, __str_fixed_len_re.eq_5, eo_eq_self (by simp), eo_ite_true, hx]
      · change __str_fixed_len_re (eoApp2 .re_inter x (.UOp .re_all)) = _
        rw [eoApp2, __str_fixed_len_re.eq_6, eo_eq_self (by simp), eo_ite_true, hx]
    | cons y ys =>
      have ht := ih (by simp) (fun t ht => h t (by simp [ht]))
      cases inter <;>
        simp [chain_cons, __str_fixed_len_re.eq_5, __str_fixed_len_re.eq_6, eo_eq, eo_ite_false,
          hx, chain_cons] at ht ⊢ <;>
        rw [ht, requires_self (by simp)]

private theorem lengthsOf {xs : List Node} {ns : List Nat} (h : xs.mapM fixedLength? = some ns)
    (ih : ∀ x ∈ xs, ∀ k, fixedLength? x = some k → __str_fixed_len_re x.toEo = .Numeral k) :
    List.Forall₂ (fun x (n : Nat) => __str_fixed_len_re x = .Numeral n) (xs.map Node.toEo) ns := by
  induction xs generalizing ns with
  | nil => cases h; exact .nil
  | cons x xs next =>
    cases hx : fixedLength? x with
    | none => simp [List.mapM_cons, hx] at h
    | some k =>
      cases hs : xs.mapM fixedLength? with
      | none => simp [List.mapM_cons, hx, hs] at h
      | some ks =>
        have ht : some (k :: ks) = some ns := by simpa [List.mapM_cons, hx, hs] using h
        cases ht
        exact .cons (ih x (by simp) k hx) (next hs fun y hy => ih y (by simp [hy]))

private theorem lengthsShared {xs : List Term} {ns : List Nat} {k : Nat}
    (h : List.Forall₂ (fun x (n : Nat) => __str_fixed_len_re x = .Numeral n) xs ns)
    (hk : sharedLength ns = some k) : ∀ x ∈ xs, __str_fixed_len_re x = .Numeral k := by
  have hh : ∀ n ∈ ns, n = k := by
    cases ns with
    | nil => cases hk
    | cons n ns =>
      change (if ns.all (· == n) then some n else none) = some k at hk
      split at hk
      next hns =>
        cases hk
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · rfl
        · exact beq_iff_eq.mp (List.all_eq_true.mp hns _ hm)
      next => contradiction
  clear hk
  induction h with
  | nil => simp
  | @cons y n ys ns hx _ ih =>
    intro x hx'
    rcases List.mem_cons.mp hx' with rfl | ht
    · rw [hx, hh n (by simp)]
    · exact ih (fun n hn => hh n (by simp [hn])) x ht

theorem fixedLength_sound (r : Node) (k : Nat) (h : fixedLength? r = some k) :
    __str_fixed_len_re r.toEo = .Numeral k := by
  revert k
  apply (measure sizeOf).wf.induction r
  intro current ih k h
  all_goals
    rw [fixedLength?.eq_def] at h
    split at h
    · cases h
      change __str_fixed_len_re allchar.toEo = _
      rw [allcharEo]
      rfl
    · rename_i a b
      cases h
      change __str_fixed_len_re (mkNode .REGEXP_RANGE #[a, b]).toEo = _
      rw [toEo_k2 (op := .re_range) rfl]
      rfl
    · rename_i s
      cases h
      change __str_fixed_len_re (mkNode .STRING_TO_REGEXP #[.const (.string s)]).toEo = _
      rw [toEo_k1 (op := .str_to_re) rfl, Node.toEo, Const.toEo]
      rfl
    · rename_i kind cs _ _ _
      split at h
      next hs =>
        have hmap : (cs.attach.toList.mapM fun c => fixedLength? c.1) = cs.toList.mapM fixedLength? := by
          calc
            _ = cs.attach.toList.unattach.mapM fixedLength? := (List.mapM_unattach (f := fixedLength?)).symm
            _ = _ := by simp [Array.toList_attach]
        rw [hmap] at h
        cases hn : cs.toList.mapM fixedLength? with
        | none => simp [hn] at h
        | some ns =>
          have hf := lengthsOf hn fun c hc i hi =>
            ih c (by
              have hmem : c ∈ cs := by simpa using hc
              have hsz := Array.sizeOf_lt_of_mem hmem
              change sizeOf c < sizeOf (Node.app (.kind kind) cs)
              simp [Node.app.sizeOf_spec]
              omega) i hi
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hs
          obtain ⟨hsz, hkind⟩ := hs
          have hne : cs.toList.map Node.toEo ≠ [] := by
            intro hnil
            have hzero := congrArg List.length hnil
            simp only [List.length_map, Array.length_toList, List.length_nil] at hzero
            omega
          change ((cs.toList.mapM fixedLength?).bind fun ns =>
            if kind == .REGEXP_CONCAT then some ns.sum else sharedLength ns) = some k at h
          rw [hn] at h
          rcases hkind with (rfl | rfl) | rfl
          · have hsum : ns.sum = k := by simpa using h
            rw [toEo_chain_const (op := .re_concat) (e := emp) rfl hsz, ← hsum]
            exact sumLength hf
          · have hk : sharedLength ns = some k := by exact h
            rw [toEo_chain_const (op := .re_union) (e := .UOp .re_none) rfl hsz]
            exact sharedChainLength false k hne (lengthsShared hf hk)
          · have hk : sharedLength ns = some k := by exact h
            rw [toEo_chain_const (op := .re_inter) (e := .UOp .re_all) rfl hsz]
            exact sharedChainLength true k hne (lengthsShared hf hk)
      next => cases h
    · cases h

private theorem concatStarChain (r : Term) (xs : List Term) (hr : r ≠ .Stuck) :
    __str_mk_str_in_re_concat_star_char (chain .str_concat (.String []) xs) r =
      chain .and (.Boolean true) (xs.map fun x => eoApp2 .str_in_re x r) := by
  have hne (ys : List Term) : chain .and (.Boolean true) ys ≠ .Stuck := by
    cases ys <;> simp [chain, eoRightAssocNil, eoApp2]
  induction xs with
  | nil => exact __str_mk_str_in_re_concat_star_char.eq_3 _ hr
  | cons x xs ih =>
    rw [List.map_cons, chain_cons, chain_cons, __str_mk_str_in_re_concat_star_char.eq_2 _ _ _ hr,
      ih, mk_apply (by simp) (hne _)]
    rfl

private theorem concatStarEval {n m : Node} (h : concatStarRhs? n = some m) (hm : m.toEo ≠ .Stuck) :
    __eo_prog_str_in_re_concat_star_char (eqFormula n m) = eqFormula n m := by
  unfold concatStarRhs? at h
  split at h
  · rename_i a b cs body
    split at h
    next hh =>
      cases h
      obtain ⟨ha, hl⟩ := Bool.and_eq_true_iff.mp hh
      let s := mkNode .STRING_CONCAT (a :: b :: cs).toArray
      let r := star body
      let rhs := mkNode .AND ((a :: b :: cs).map (membership · r)).toArray
      change __eo_prog_str_in_re_concat_star_char (eqFormula (membership s r) rhs) =
        eqFormula (membership s r) rhs
      have hs := LenConcat.toEo_concat (a := a) (b := b) (cs := cs) (checkedType_sound (t := .string) (beq_iff_eq.mp ha))
      have hr : r.toEo ≠ .Stuck := by rw [starEo]; simp
      have hout : rhs.toEo = chain .and (.Boolean true) ((a :: b :: cs).map fun x =>
          eoApp2 .str_in_re x.toEo r.toEo) := by
        change (mkNode .AND ((a :: b :: cs).map (membership · r)).toArray).toEo = _
        rw [mkNode, toEo_chain_const rfl (by simp)]
        simp only [List.map_map, Function.comp_def, membershipEo]
      rw [eqFormula, membershipEo, show s.toEo = _ from hs, starEo, eoApp2, eoApp2]
      rw [show LenConcat.tail (a :: b :: cs) = chain .str_concat (.String [])
        ((a :: b :: cs).map Node.toEo) from rfl, List.map_cons, chain_cons,
        __eo_prog_str_in_re_concat_star_char.eq_1, fixedLength_sound _ _ (beq_iff_eq.mp hl)]
      rw [show ((1 : Nat) : Int) = 1 by rfl, requires_self (by simp)]
      rw [← starEo body]
      change __eo_requires (__str_mk_str_in_re_concat_star_char (chain .str_concat (.String [])
        ((a :: b :: cs).map Node.toEo)) r.toEo) rhs.toEo _ = _
      rw [concatStarChain _ _ hr, List.map_map, Function.comp_def, ← hout]
      exact requires_self (show rhs.toEo ≠ .Stuck from hm) _
    next => cases h
  · cases h

theorem concatStar_provesEq [LogosFacts] {n m : Node} (h : concatStarOk n m) :
    ProvesEq (concatStarCmds n m) n m := by
  obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp h
  have hb : HasBoolType (eqFormula n m) := by
    rw [← toEo_eq]
    exact checkedBool_sound ht
  have hm : m.toEo ≠ .Stuck := by
    have hb' := hb
    rw [HasBoolType, typeof_eqFormula, typeof_eq_eq_bool_iff] at hb'
    exact toEo_ne_stuck (by rw [smtTypeF_eq, ← hb'.2]; exact hb'.1)
  refine provesEq_one (cmdTranslationOk_of_args ⟨?_, trivial⟩) (concatStarEval (beq_iff_eq.mp hs) hm) hb
  rw [eoHasSmtTranslation, hb]; simp

end Telos.ReSigma
