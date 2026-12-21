import Telos.Core.Step.StaticCommands
import TelosProofs.Core.Node.CheckedTypeSound
import TelosProofs.Core.LogosFacts
import Telos.Core.Step.Certified
import TelosProofs.Core.Template.Rules
import TelosProofs.Core.Theory.Bv.Nil
import TelosProofs.Core.Theory.Strings.Nil

/-!
# Template rule steps are CPC steps

`TRule.provesEq`: under `TRule.Ok`, the command list of a template step
(`Telos/Core/Template.lean`) is accepted by Logos's checker, read left to right,
or right to left by a `symm` step. The generic part (`provesEq_one`,
`provesEq_one_symm`) needs only that the rule's step yields `(= n m)` from the
empty state (`TRule.step_eq`), one case per rule.
-/

open Eo Smtm SmtEval

namespace Telos

namespace Template

/-- `__eo_is_bool_type` of a formula of SMT type `Bool`. -/
theorem is_bool_type_of [LogosFacts] {F : Term} (hF : F ≠ .Stuck)
    (h : __smtx_typeof (__eo_to_smt F) = SmtType.Bool) : __eo_is_bool_type F = .Boolean true := by
  unfold __eo_is_bool_type
  split
  · exact absurd rfl hF
  · rw [LogosFacts.eo_typeof_bool _ h]; simp [__eo_eq, native_teq]

theorem eqFormula_ne_stuck (a b : Node) : eqFormula a b ≠ .Stuck := by simp [eqFormula, eoApp2]

/-- One step, whose rule yields `(= n m)` from the empty state. -/
theorem provesEq_one [LogosFacts] {r : CRule} {args : CArgList} {n m : Node}
    (hT : cmdTranslationOk (.step r args .nil))
    (hstep : __eo_cmd_step_proven CState.nil r args .nil = eqFormula n m)
    (hty : __smtx_typeof (__eo_to_smt (eqFormula n m)) = SmtType.Bool) :
    ProvesEq (.cons (.step r args .nil) .nil) n m := by
  have hrun : runFromEmpty (.cons (.step r args .nil) .nil) =
      CState.cons (CStateObj.proven (eqFormula n m)) CState.nil := by
    show __eo_invoke_cmd_list CState.nil (.cons (.step r args .nil) .nil) = _
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd_list, __eo_invoke_cmd] <;> try simp
    rw [hstep, __eo_push_proven, is_bool_type_of (eqFormula_ne_stuck n m) hty, __eo_push_proven_check]
  refine ⟨CmdListTranslationOk.cons _ _ hT CmdListTranslationOk.nil, ?_, ?_⟩
  · rw [hrun]; rfl
  · rw [hrun]; rfl

theorem typeof_eq_comm {T U : SmtType} (h : __smtx_typeof_eq T U = SmtType.Bool) :
    __smtx_typeof_eq U T = SmtType.Bool := by
  unfold __smtx_typeof_eq __smtx_typeof_guard at *
  cases T <;> cases U <;> simp_all [native_ite, native_Teq]

/-- One step, whose rule yields `(= m n)` from the empty state, then `symm`. -/
theorem provesEq_one_symm [LogosFacts] {r : CRule} {args : CArgList} {n m : Node}
    (hT : cmdTranslationOk (.step r args .nil))
    (hstep : __eo_cmd_step_proven CState.nil r args .nil = eqFormula m n)
    (hty : __smtx_typeof (__eo_to_smt (eqFormula m n)) = SmtType.Bool) :
    ProvesEq (.cons (.step r args .nil) (.cons (.step .symm .nil (.cons 0 .nil)) .nil)) n m := by
  have hty' : __smtx_typeof (__eo_to_smt (eqFormula n m)) = SmtType.Bool := by
    rw [Node.typeof_eqFormula] at *; exact typeof_eq_comm hty
  have hrun : runFromEmpty (.cons (.step r args .nil) (.cons (.step .symm .nil (.cons 0 .nil)) .nil)) =
      CState.cons (CStateObj.proven (eqFormula n m))
        (CState.cons (CStateObj.proven (eqFormula m n)) CState.nil) := by
    show __eo_invoke_cmd_list CState.nil (.cons (.step r args .nil) (.cons (.step .symm .nil (.cons 0 .nil)) .nil)) = _
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd] <;> try simp
    rw [hstep, __eo_push_proven, is_bool_type_of (eqFormula_ne_stuck m n) hty, __eo_push_proven_check]
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd_list, __eo_invoke_cmd] <;> try simp
    rw [show __eo_cmd_step_proven (CState.cons (CStateObj.proven (eqFormula m n)) CState.nil) CRule.symm .nil
        (.cons 0 .nil) = eqFormula n m from rfl]
    rw [__eo_push_proven, is_bool_type_of (eqFormula_ne_stuck n m) hty', __eo_push_proven_check]
  refine ⟨CmdListTranslationOk.cons _ _ hT (CmdListTranslationOk.cons _ _ rfl CmdListTranslationOk.nil), ?_, ?_⟩
  · rw [hrun]; rfl
  · rw [hrun]; rfl

/-! ## Each rule's step -/

theorem toEo_spine1 {k : Kind} {op : UserOp} (hk : k.eoShape = .spine (Term.UOp op) (.exactly 1)) (a : Node) :
    (Node.app (.kind k) #[a]).toEo = Term.Apply (Term.UOp op) a.toEo := by
  rw [Node.toEo_app]; simp [Op.eoShape, hk, AppShape.toEo, Arity.accepts]

theorem toEo_spine2 {k : Kind} {op : UserOp} (hk : k.eoShape = .spine (Term.UOp op) (.exactly 2)) (a b : Node) :
    (Node.app (.kind k) #[a, b]).toEo = Term.Apply (Term.Apply (Term.UOp op) a.toEo) b.toEo := by
  rw [Node.toEo_app]; simp [Op.eoShape, hk, AppShape.toEo, Arity.accepts]

theorem toEo_not (a : Node) : (Node.notNode a).toEo = Term.Apply (Term.UOp .not) a.toEo :=
  toEo_spine1 rfl a
theorem toEo_eq (a b : Node) : (Node.eqNode a b).toEo = eqFormula a b :=
  toEo_spine2 rfl a b
theorem toEo_leq (a b : Node) : (Node.mkNode .LEQ #[a, b]).toEo = Term.Apply (Term.Apply (Term.UOp .leq) a.toEo) b.toEo :=
  toEo_spine2 rfl a b
theorem toEo_lt (a b : Node) : (Node.mkNode .LT #[a, b]).toEo = Term.Apply (Term.Apply (Term.UOp .lt) a.toEo) b.toEo :=
  toEo_spine2 rfl a b
theorem toEo_gt (a b : Node) : (Node.mkNode .GT #[a, b]).toEo = Term.Apply (Term.Apply (Term.UOp .gt) a.toEo) b.toEo :=
  toEo_spine2 rfl a b
theorem toEo_geq (a b : Node) : (Node.mkNode .GEQ #[a, b]).toEo = Term.Apply (Term.Apply (Term.UOp .geq) a.toEo) b.toEo :=
  toEo_spine2 rfl a b

/-- `(+ s 1)` for an integer `s` is `(+ s (+ 1 0))`. -/
theorem toEo_succ {s : Node} (hs : s.smtType = SmtType.Int) :
    (Node.mkNode .ADD #[s, .const (.integer 1)]).toEo =
      Term.Apply (Term.Apply (Term.UOp .plus) s.toEo)
        (Term.Apply (Term.Apply (Term.UOp .plus) (Term.Numeral 1)) (Term.Numeral 0)) := by
  rw [Node.mkNode, Node.toEo_app]
  have : __smtx_typeof (__eo_to_smt s.toEo) = SmtType.Int := hs
  simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Nil.eval, typedNil, this, typedNilOfType, eoRightAssocNil,
    eoApp2, Node.toEo, Const.toEo]

theorem toEo_ne_stuck {a : Node} (h : a.smtTypeF ≠ SmtType.None) : a.toEo ≠ .Stuck := by
  intro he
  rw [Node.smtTypeF_eq] at h
  apply h
  show __smtx_typeof (__eo_to_smt a.toEo) = _
  rw [he, show __eo_to_smt Term.Stuck = SmtTerm.None from rfl, __smtx_typeof.eq_def]

open Node in
theorem typeof_bv [LogosFacts] {t : Term} {w : Nat} (h : termTy t = .BitVec w) :
    __eo_typeof t = .Apply (.UOp .BitVec) (.Numeral (w : Int)) := by
  have hne : __smtx_typeof (__eo_to_smt t) ≠ .None := by change termTy t ≠ _; rw [h]; simp
  have hwidth : __eo_to_smt_type (.Apply (.UOp .BitVec) (.Numeral (w : Int))) = .BitVec w := by
    simp [__eo_to_smt_type, native_zleq, SmtEval.native_zleq, native_ite, native_int_to_nat]
  exact LogosFacts.eo_typeof_of_smt _ _ hne
    (by rw [hwidth]; simp [__smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec, SmtEval.native_and])
    (by rw [hwidth]; exact h)

theorem to_bin (w v : Int) (hw : 0 ≤ w) (hb : w < 4294967296) :
    __eo_to_bin (.Numeral w) (.Numeral v) = .Binary w (v % 2 ^ w.toNat) := by
  simp [__eo_to_bin, __eo_mk_binary, native_ite, native_and, native_zleq, native_zlt,
    hw, hb, not_lt.mpr hw, native_int_pow2, native_zexp_total, native_mod_total]

end Template

open Template

namespace EvalConst

theorem ints_eq : ∀ {cs : List Node} {is : List Int}, ints cs = some is →
    cs = is.map fun i => Node.const (.integer i)
  | [], is, h => by simp [ints] at h; subst h; rfl
  | c :: cs, is, h => by
    unfold ints at h
    split at h
    next heq => simp at heq
    next heq =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨is', h', rfl⟩ := h
      rw [ints_eq h']; rfl
    next => simp at h

end EvalConst

private theorem TPat.indexedShape_eq (k : Kind) (is : List Int) :
    indexedShape k (is.map Term.Numeral) = indexedEoShape k is := by
  match is with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ => cases k <;> rfl

mutual

/-- The translation of a pattern's node is the pattern's term for the
translated arguments. -/
theorem TPat.toEo_inst {xs : List Node} : ∀ {p : TPat} {n : Node},
    p.inst xs = some n → n.toEo = p.term (xs.map Node.toEo)
  | .var i, n, h => by
    simp only [TPat.inst] at h
    simp [TPat.term, List.getD, h]
  | .const c, n, h => by
    simp only [TPat.inst, Option.some.injEq] at h
    subst h; simp [TPat.term, Node.toEo]
  | .indexed k is ps, n, h => by
    simp only [TPat.inst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ns, hn, js, hj, cs, hc, rfl⟩ := h
    rw [Node.toEo_app, TPat.term, ← TPat.toEo_instList hn, ← TPat.toEo_instList hc, EvalConst.ints_eq hj]
    simp [Op.eoShape, Node.toEo, Const.toEo, Function.comp_def, TPat.indexedShape_eq]
  | .bvConcat ps, n, h => by
    simp only [TPat.inst, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨cs, hc, h⟩ := h
    cases cs with
    | nil => cases h
    | cons c cs =>
      simp only [List.head?_cons] at h
      split at h
      · rename_i w hw
        obtain rfl := Option.some.inj h
        have hw := Node.checkedWidth_sound hw
        rw [Node.smtTypeF_eq] at hw
        change __smtx_typeof (__eo_to_smt c.toEo) = .BitVec w at hw
        rw [Node.toEo_app, TPat.term, ← TPat.toEo_instList hc]
        simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Nil.eval, typedNil, hw, typedNilOfType]
      · cases h
  | .app k ps, n, h => by
    simp only [TPat.inst, Option.map_eq_some_iff] at h
    obtain ⟨cs, hcs, rfl⟩ := h
    rw [Node.toEo_app]
    simp only [Op.eoShape, TPat.term]
    rw [TPat.toEo_instList hcs]

theorem TPat.toEo_instList {xs : List Node} : ∀ {ps : List TPat} {cs : List Node},
    TPat.instList xs ps = some cs → cs.map Node.toEo = TPat.termList (xs.map Node.toEo) ps
  | [], cs, h => by
    simp only [TPat.instList, Option.some.injEq] at h
    subst h; rfl
  | p :: ps, cs, h => by
    simp only [TPat.instList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨n, hn, ns, hns, rfl⟩ := h
    simp only [List.map_cons, TPat.termList, TPat.toEo_inst hn, TPat.toEo_instList hns]

end

theorem tysOkT_of : ∀ {tys : List (Option TypeNode)} {args : List Node},
    tysOk tys args = true → TysOkT tys (args.map Node.toEo)
  | [], _, _ => by simp [TysOkT]
  | some _ :: _, [], _ => by simp [TysOkT]
  | none :: _, [], _ => by simp [TysOkT]
  | some T :: ts, a :: as, h => by
    simp only [tysOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨ha, h⟩ := h
    exact ⟨Node.checkedType_sound ha, tysOkT_of (tys := ts) (args := as) h⟩
  | none :: ts, a :: as, h => by
    simp only [tysOk] at h
    show TysOkT ts (as.map Node.toEo)
    exact tysOkT_of (tys := ts) (args := as) h
termination_by tys => tys.length

theorem wfOkT_of : ∀ {ws : List Bool} {args : List Node},
    wfOk ws args = true → WfOkT ws (args.map Node.toEo)
  | [], _, _ => by simp [WfOkT]
  | true :: _, [], _ => by simp [WfOkT]
  | false :: _, [], _ => by simp [WfOkT]
  | true :: ws, a :: as, h => by
    simp only [wfOk, Bool.and_eq_true] at h
    obtain ⟨ha, h⟩ := h
    rw [Option.any_eq_true] at ha
    obtain ⟨t, ht, hv⟩ := ha
    obtain ⟨hk, hv⟩ := Bool.and_eq_true_iff.mp hv
    have hw := (t.valid_sound hv).component hk
    rw [← Node.checkedType_sound ht] at hw
    exact ⟨hw, wfOkT_of (ws := ws) (args := as) h⟩
  | false :: ws, a :: as, h => by
    simp only [wfOk] at h
    show WfOkT ws (as.map Node.toEo)
    exact wfOkT_of (ws := ws) (args := as) h
termination_by ws => ws.length

private theorem listNil_bv (w : Nat) :
    __eo_nil (.UOp ._at__at_TypedList_cons) (.Apply (.UOp .BitVec) (.Numeral (w : Int))) =
      .Apply (.UOp ._at__at_TypedList_nil) (TypeNode.eoOfSmt (.BitVec w)) := by
  simp [TypeNode.eoOfSmt, TypeNode.ofSmt, TypeNode.toEo, __eo_nil, __eo_nil__at__at_TypedList_cons]

theorem mulNil_bv (w : Nat) (hw : w < 4294967296) :
    __eo_nil (.UOp .bvmul) (.Apply (.UOp .BitVec) (.Numeral (w : Int))) = .Binary w (1 % (2 : Int) ^ w) := by
  change __eo_to_bin (.Numeral (w : Int)) (.Numeral 1) = _
  rw [to_bin _ _ (by omega) (by omega)]
  rfl

/-- Each terminator follows from the SMT type of its first operand. -/
private theorem TRule.bvHeadOkT_of [LogosFacts] {r : TRule} {args : List Node}
    (h : r.bvHeadOk args = true) : r.BvHeadOkT (args.map Node.toEo) := by
  intro p hp
  have h := List.all_eq_true.mp h p hp
  split at h
  next w he =>
    change Nat at w
    obtain ⟨c, hc, ht⟩ := Option.bind_eq_some_iff.1 he
    have ht := Node.checkedWidth_sound ht
    rw [Node.smtTypeF_eq] at ht
    rw [← TPat.toEo_inst hc]
    refine ⟨w, ht, ?_⟩
    rw [typeof_bv (t := c.toEo) (w := w) ht]
    have hw := of_decide_eq_true h
    exact ⟨listNil_bv w, mulNil_bv w hw, AciProof.bvadd_nil hw, AciProof.bvxor_nil hw,
      AciProof.bvor_nil hw, AciProof.bvand_nil hw⟩
  next => contradiction

private theorem TRule.strHeadsOkT_of [LogosFacts] {r : TRule} {args : List Node}
    (h : r.strHeadsOk args = true) : r.StrHeadsOkT (args.map Node.toEo) := by
  rintro ⟨k, p⟩ hp
  have hh := List.all_eq_true.mp h (k, p) hp
  dsimp only at hh ⊢
  split at hh
  · next he =>
    obtain ⟨c, hc, ht⟩ := Option.bind_eq_some_iff.1 he
    rw [← TPat.toEo_inst hc]
    have ht : __smtx_typeof (__eo_to_smt c.toEo) = .Seq .Char := Node.checkedType_sound ht
    simp only [StrHeadOkT, typedNil, ht]
    exact AciProof.concatNil (a := c.toEo) ht rfl
  · next e he =>
    obtain ⟨c, hc, ht⟩ := Option.bind_eq_some_iff.1 he
    rw [← TPat.toEo_inst hc]
    have ht : __smtx_typeof (__eo_to_smt c.toEo) = .Seq e.asTy := Node.checkedType_sound ht
    simp only [StrHeadOkT, typedNil, ht]
    exact AciProof.concatNil (a := c.toEo) ht (TypeNode.valid_sound _ hh).simple
  · next he =>
    obtain ⟨c, hc, ht⟩ := Option.bind_eq_some_iff.1 he
    rw [← TPat.toEo_inst hc]
    exact Node.checkedType_sound ht
  · contradiction

/-- The rule's step, from its premises for the arguments, is the equation of
its sides. -/
theorem TRule.sides_step [LogosFacts] {r : TRule} {args : List Node} {n m : Node} (h : r.SidesOk args n m) :
    cmdTranslationOk (.step r.rule.toCpc (r.argList args) (idxList r.premPats.length)) ∧
      __eo_cmd_step_proven (provenState (r.premTerms (args.map Node.toEo))) r.rule.toCpc (r.argList args)
        (idxList r.premPats.length) = eqFormula n m := by
  obtain ⟨hl, hr, -, ha, hi, hwf, hb, hc⟩ := h
  have ha := Node.allChecked_sound ha
  unfold TRule.lhs at hl
  unfold TRule.rhs at hr
  split at hl
  next hlen =>
    simp only [hlen, ↓reduceIte] at hr
    have hs : ∀ x ∈ args.map Node.toEo, x ≠ .Stuck := by
      simp only [List.mem_map]
      rintro _ ⟨a, hm, rfl⟩; exact toEo_ne_stuck (by rw [Node.smtTypeF_eq]; exact ha a hm)
    have hT : ∀ x ∈ args.map Node.toEo, eoHasSmtTranslation x := by
      simp only [List.mem_map]
      rintro _ ⟨a, hm, rfl⟩
      exact ha a hm
    have := TRule.prog_eq r (args.map Node.toEo) (by simp [hlen]) hs (tysOkT_of hi) (wfOkT_of hwf) hT
      (TRule.bvHeadOkT_of hb) (TRule.strHeadsOkT_of hc)
    refine ⟨this.1, ?_⟩
    rw [TRule.argList, this.2, eqFormula, TPat.toEo_inst hl, TPat.toEo_inst hr]
  · exact absurd hl (by simp)

theorem TRule.step_eq [LogosFacts] {r : TRule} {args : List Node} {n m : Node} (h : r.Ok args n m) :
    cmdTranslationOk (.step r.rule.toCpc (r.argList args) .nil) ∧
      __eo_cmd_step_proven CState.nil r.rule.toCpc (r.argList args) .nil = eqFormula n m := by
  have := TRule.sides_step h.2
  simp only [TRule.premTerms, h.1, List.map_nil, List.length_nil] at this
  exact this

theorem TRule.typeof_of_ok {r : TRule} {args : List Node} {n m : Node} (h : r.Ok args n m) :
    __smtx_typeof (__eo_to_smt (eqFormula n m)) = SmtType.Bool := by
  rw [← toEo_eq]; exact Node.checkedBool_sound h.2.2.2.1

/-- The premises' formulas are the equations of their instances. -/
theorem TRule.premTerms_of {args : List Node} :
    ∀ {pats : List (TPat × TPat)} {ps : List (Node × Node)},
      pats.mapM (fun (a, b) => do return (← a.inst args, ← b.inst args)) = some ps →
      pats.map (fun (a, b) => eoApp2 UserOp.eq (a.term (args.map Node.toEo)) (b.term (args.map Node.toEo))) =
        ps.map fun p => eqFormula p.1 p.2
  | [], ps, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | (a, b) :: pats, ps, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨p, ⟨x, hx, y, hy, rfl⟩, qs, hqs, rfl⟩ := h
    simp only [List.map_cons, eqFormula, TPat.toEo_inst hx, TPat.toEo_inst hy,
      TRule.premTerms_of hqs]

/-- **A template step is a CPC step**, read left to right. -/
theorem TRule.provesEq [LogosFacts] {r : TRule} {args : List Node} {n m : Node} (h : r.Ok args n m) :
    ProvesEq (r.cmds args false) n m := by
  obtain ⟨hT, hs⟩ := TRule.step_eq h
  exact provesEq_one hT hs (TRule.typeof_of_ok h)

/-- **A template step is a CPC step**, read right to left (then `symm`). -/
theorem TRule.provesEq_rev [LogosFacts] {r : TRule} {args : List Node} {n m : Node} (h : r.Ok args m n) :
    ProvesEq (r.cmds args true) n m := by
  obtain ⟨hT, hs⟩ := TRule.step_eq h
  exact provesEq_one_symm hT hs (TRule.typeof_of_ok h)

end Telos
