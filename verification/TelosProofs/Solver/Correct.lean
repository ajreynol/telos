import Telos.Frontend.Run
import TelosProofs.Solver.Frontend
import TelosProofs.Solver.Theory.Quantifiers.FiniteModel
import TelosProofs.Solver.Theory.Quantifiers.Mbqi

/-!
# The solver's answers, in Logos's semantics

The statements of the solver's correctness: some well-formed model of Logos
makes every assertion of a script true (`Script.Sat`), or none does
(`Script.Unsat`). An assertion's meaning is the composition of
1. telos's reading of the script's assertions as nodes
   (`Frontend.inputAssertions`; not part of the theorems, `TRUSTED.md`);
2. telos's translation of nodes to Logos terms (`Node.toEo`, part of the
   specification, `TRUSTED.md`);
3. Logos's semantics: `TrueIn M t` says that the SMT term of `t`
   (`__eo_to_smt t`) has the value true in the model `M`.

This is Logos's own notion of satisfiability, `eo_satisfiability`
(`Cpc/Spec.lean`), of the conjunction of the assertions
(`Script.satisfiability_true_iff`, `Script.satisfiability_false_iff`).

The theorems take Logos's theorems as the hypothesis `[LogosFacts]`, as the
others of `TelosProofs` do; `TelosFull/Main.lean` discharges it.
-/

open Eo Smtm SmtEval

namespace Telos

namespace Frontend

/-- **A satisfiable script**: some model makes every assertion true. -/
def Script.Sat (sc : Script) : Prop :=
  ∃ as, inputAssertions sc = .ok as ∧ ∃ M, model_wf M ∧ ∀ a ∈ as, TrueIn M a.toEo

/-- **An unsatisfiable script**: its assertions were read, and no model makes them all
true. -/
def Script.Unsat (sc : Script) : Prop :=
  ∃ as, inputAssertions sc = .ok as ∧ ¬ ∃ M, model_wf M ∧ ∀ a ∈ as, TrueIn M a.toEo

/-- **`N` is a model of the script**: well formed, and it makes every assertion true. -/
def Script.HasModel (sc : Script) (N : SmtModel) : Prop :=
  ∃ as, inputAssertions sc = .ok as ∧ model_wf N ∧ ∀ a ∈ as, TrueIn N a.toEo

/-- What a script prints shows the model `M`: a model is `M`, as `printModel`
writes it, and the value of a term is its value in the interpretation of `M`
(equal in Logos's sense, `SmtValueRel`). -/
def Response.Shows (sc : Script) (M : Solver.Model) (c : Response) : Prop :=
  match c with
  | .model M' s => M' = M ∧ s = printModel sc (PrintCtx.of sc M)
  | .values vs s => s = printValues (PrintCtx.of sc M) vs ∧
      ∀ v ∈ vs, SmtValueRel (__smtx_model_eval M.interp v.term.toSmt) (Solver.toVal v.value)
  | _ => True

/-- **No assertion is left out**: a script has an answer only if every assertion
was read. telos keeps the error of one that was not, and goes on with the script,
whose other assertions may be contradictory. For Noesis, which compares the
assertions with the text (`verification/README.md`). -/
theorem readScript_assertions_read {text : String} {cvc5Output : Bool} {sc : Script} {as : List Node}
    (_ : readScript text cvc5Output = .ok sc) (h : inputAssertions sc = .ok as) :
    ∀ a ∈ sc.assertions, ∃ n, a.node = .ok n := by
  intro a ha
  cases he : a.node with
  | ok n => exact ⟨n, rfl⟩
  | error e =>
    obtain ⟨xs, ys, hx⟩ := List.append_of_mem ha
    unfold inputAssertions at h
    simp only [hx, List.mapM_append, List.mapM_cons, he, bind_assoc] at h
    simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    split at h <;> contradiction

end Frontend

set_option linter.unusedSectionVars false

variable [LogosFacts]

namespace Frontend

open Preprocess

/-- The assertions of a script are formulas in Logos's typing. -/
theorem inputAssertions_bool {sc : Script} {as : List Node} (h : inputAssertions sc = .ok as) :
    ∀ a ∈ as, HasBoolType a.toEo := by
  unfold inputAssertions at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp at h
  · rename_i as' _
    split at h
    · rename_i hall
      simp only [Except.ok.injEq] at h
      subst h
      intro a ha
      rw [Node.allCheckedBool_eq] at hall
      exact Node.checkedBool_sound (List.all_eq_true.1 hall a ha)
    · simp at h

/-- `ppInput` reads the assertions by `inputAssertions`. -/
theorem ppInput_assertions {sc : Script} {u : UserOptions} {opts : PPOptions} {as : List Node}
    (h : ppInput sc u = .ok (opts, as)) : inputAssertions sc = .ok as := by
  unfold ppInput at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i as' has
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact has

/-- The conjunction of formulas is a formula. -/
theorem inputNode_bool {as : List Node} (hb : ∀ a ∈ as, HasBoolType a.toEo) :
    HasBoolType (inputNode as).toEo := by
  have hsize : 2 ≤ (as ++ [Node.mkTrue, Node.mkTrue]).toArray.size := by simp
  have hall : ∀ x ∈ as ++ [Node.mkTrue, Node.mkTrue], HasBoolType x.toEo := by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact hb x hx
    · exact (good_true (default : SmtModel)).1
    · exact (good_true (default : SmtModel)).1
  unfold inputNode Node.mkNode
  rw [and_bool_iff _ hsize]
  intro i hi
  exact hall _ (by simp)

/-- A model that is accepted is a model of the assertions: it satisfies them, or
their preprocessing, which is equivalent to them. -/
theorem accepts_sound {M : Solver.Model} {as : List Node} {opts : PPOptions} {pp : Bool} {o : NodeOrder}
    (hb : ∀ a ∈ as, HasBoolType a.toEo) (h : accepts M as opts pp o = true) :
    model_wf (Solver.toSmtModel M) ∧ TrueIn (Solver.toSmtModel M) (inputNode as).toEo := by
  unfold accepts at h
  rw [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨-, h⟩
  · exact Solver.satisfies_sound h
  · have hwf := (Solver.satisfies_sound h).1
    refine ⟨hwf, ?_⟩
    have hP := Solver.satisfies_mem h (preprocessCert as opts o).1 (by simp)
    have hIb : HasBoolType (inputNode as).toEo := inputNode_bool hb
    have heq := preprocess_correct_of_logos as (Solver.wellTyped_of_bool hIb) opts o
    obtain ⟨-, -, hval⟩ := (Node.equiv_iff _ _).1 heq
    have hrel := hval _ hwf
    obtain ⟨c, hc⟩ := LogosFacts.eval_bool _ _ hwf hIb
    have hc' : __smtx_model_eval (Solver.toSmtModel M) (inputNode as).toSmt = SmtValue.Boolean c := hc
    rw [hc', hP] at hrel
    have := valueRel_bool hrel
    unfold TrueIn
    show __smtx_model_eval _ (inputNode as).toSmt = _
    rw [hc', this]

/-- The assertions of a true conjunction are true. -/
theorem inputNode_true {N : SmtModel} {as : List Node} (hwf : model_wf N) (hb : HasBoolType (inputNode as).toEo)
    (h : TrueIn N (inputNode as).toEo) : ∀ a ∈ as, TrueIn N a.toEo := by
  intro a ha
  have hsize : 2 ≤ (as ++ [Node.mkTrue, Node.mkTrue]).toArray.size := by simp
  exact (and_good hwf hsize ⟨hb, h⟩ a (by simp [ha])).2

/-- A conjunction of formulas is true just if each of them is. -/
theorem inputNode_true_iff {N : SmtModel} {as : List Node} (hwf : model_wf N)
    (hb : ∀ a ∈ as, HasBoolType a.toEo) :
    TrueIn N (inputNode as).toEo ↔ ∀ a ∈ as, TrueIn N a.toEo := by
  refine ⟨inputNode_true hwf (inputNode_bool hb), fun h => ?_⟩
  have hsize : 2 ≤ (as ++ [Node.mkTrue, Node.mkTrue]).toArray.size := by simp
  have hall : ∀ x ∈ as ++ [Node.mkTrue, Node.mkTrue], HasBoolType x.toEo ∧ TrueIn N x.toEo := by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact ⟨hb x hx, h x hx⟩
    · exact good_true N
    · exact good_true N
  unfold inputNode Node.mkNode
  rw [and_true_iff _ hsize N hwf (fun i hi => (hall _ (by simp)).1)]
  exact fun i hi => (hall _ (by simp)).2

/-! ### Logos's own notion of satisfiability -/

omit [LogosFacts] in
/-- **Logos's satisfiability of a script**: the conjunction of its assertions
(`Preprocess.inputNode`, with `true`), translated (`Node.toEo`), is
satisfiable (`b = true`) or unsatisfiable (`b = false`) in Logos's semantics
(`eo_satisfiability`). The theorems use `Script.Sat` and `Script.Unsat`, which say
the same without the conjunction. -/
def Script.satisfiability (sc : Script) (b : Bool) : Prop :=
  ∃ as, inputAssertions sc = .ok as ∧ eo_satisfiability (inputNode as).toEo b

theorem Script.satisfiability_true_iff {sc : Script} : sc.satisfiability true ↔ sc.Sat := by
  constructor
  · rintro ⟨as, h, hs⟩
    cases hs with
    | intro_true hM =>
      obtain ⟨M, hM, hv⟩ := hM
      exact ⟨as, h, M, hM, (inputNode_true_iff hM (inputAssertions_bool h)).1 hv⟩
  · rintro ⟨as, h, M, hM, hv⟩
    exact ⟨as, h, .intro_true _ ⟨M, hM, (inputNode_true_iff hM (inputAssertions_bool h)).2 hv⟩⟩

theorem Script.satisfiability_false_iff {sc : Script} : sc.satisfiability false ↔ sc.Unsat := by
  constructor
  · rintro ⟨as, h, hs⟩
    cases hs with
    | intro_false hF =>
      refine ⟨as, h, fun ⟨M, hM, hv⟩ => ?_⟩
      have ht : __smtx_model_eval M (__eo_to_smt (inputNode as).toEo) = .Boolean true :=
        (inputNode_true_iff hM (inputAssertions_bool h)).2 hv
      rw [hF M hM] at ht
      cases ht
  · rintro ⟨as, h, hno⟩
    refine ⟨as, h, .intro_false _ fun M hM => ?_⟩
    obtain ⟨b, hv⟩ := LogosFacts.eval_bool M _ hM (inputNode_bool (inputAssertions_bool h))
    cases b
    · exact hv
    · exact absurd ⟨M, hM, (inputNode_true_iff hM (inputAssertions_bool h)).1 hv⟩ hno

/-- A model of the form of the assertions for evaluation is a model of them. -/
theorem evalAssertions_sound {N : SmtModel} {as : List Node} (hb : ∀ a ∈ as, HasBoolType a.toEo)
    (hwf : model_wf N) (h : TrueIn N (evalForm (inputNode as)).1.toEo) :
    TrueIn N (inputNode as).toEo := by
  have hIb : HasBoolType (inputNode as).toEo := inputNode_bool hb
  have heq := (evalForm (inputNode as)).2.equiv (Solver.wellTyped_of_bool hIb)
  obtain ⟨-, -, hval⟩ := (Node.equiv_iff _ _).1 heq
  have hrel := hval _ hwf
  obtain ⟨c, hc⟩ := LogosFacts.eval_bool _ _ hwf hIb
  have hc' : __smtx_model_eval N (inputNode as).toSmt = SmtValue.Boolean c := hc
  have hP : __smtx_model_eval N (evalForm (inputNode as)).1.toSmt = SmtValue.Boolean true := h
  rw [hc', hP] at hrel
  have := valueRel_bool hrel
  show __smtx_model_eval _ (inputNode as).toSmt = _
  rw [hc', this]

/-- A model that the solver accepts for its input is a model of it. The saved
conjunction used by the solver is the result of preprocessing the input. -/
theorem acceptModel?_sound {M M' : Solver.Model} {as : List Node} {opts : PPOptions} {pp : Bool} {o : NodeOrder}
    {keepProof : Bool} (hb : ∀ a ∈ as, HasBoolType a.toEo)
    (h : acceptModel? M as (prepareAssertions as opts pp o keepProof) = some M') :
    model_wf M'.interp ∧ TrueIn M'.interp (inputNode as).toEo := by
  -- the models that are read with infinite sorts
  have inf {I : Solver.Model} (hI : I.finite = false)
      (h : model_wf (Solver.toSmtModel I) ∧ TrueIn (Solver.toSmtModel I) (inputNode as).toEo) :
      model_wf I.interp ∧ TrueIn I.interp (inputNode as).toEo := by
    simpa only [Solver.Model.interp, hI, Bool.false_eq_true, ↓reduceIte] using h
  unfold acceptModel? at h
  dsimp only at h
  split at h
  · rename_i hs
    cases h
    exact inf rfl (Solver.satisfies_sound hs)
  · split at h
    · rename_i hs
      cases h
      rw [Bool.and_eq_true] at hs
      simpa only [Solver.Model.interp, hs.1, ↓reduceIte] using Solver.satisfiesFinite_sound hs.2
    · split at h
      · rename_i hs
        cases h
        refine inf rfl ?_
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hs
        rcases hs with (⟨-, hs⟩ | hs) | hs
        · refine accepts_sound (opts := opts) (pp := pp) (o := o) hb ?_
          simp only [prepareAssertions] at hs
          split at hs
          · simp at hs
          · rename_i hpre
            have hpp : pp = true := by cases pp <;> simp_all
            simpa [accepts, preprocessCert, hpp] using Or.inr hs
        · exact Solver.Quantifiers.Mbqi.satisfiesMbqi_sound hs
        · simp only [acceptsEvalForm, Bool.or_eq_true] at hs
          have hmem : (evalForm (inputNode as)).1 ∈ evalAssertions as := by simp [evalAssertions]
          rcases hs with hs | hs
          · have hwf := (Solver.satisfies_sound hs).1
            exact ⟨hwf, evalAssertions_sound hb hwf (Solver.satisfies_mem hs _ hmem)⟩
          · have hm := Solver.Quantifiers.Mbqi.satisfiesMbqi_sound hs
            have hbool : HasBoolType (inputNode (evalAssertions as)).toEo := by
              simp only [Solver.satisfiesMbqi, Bool.and_eq_true] at hs
              exact Node.checkedBool_sound hs.1.2
            exact ⟨hm.1, evalAssertions_sound hb hm.1 (inputNode_true hm.1 hbool hm.2 _ hmem)⟩
      · cases h

/-- Whichever part of the solver gave the result `r0`, the answer is `sat` only
with a model that was accepted. -/
private theorem sat_model {sc : Script} {u : UserOptions} {as : List Node} {opts : PPOptions} {pp : Bool}
    {o : NodeOrder} {wp : Bool} (hb : ∀ a ∈ as, HasBoolType a.toEo) {pre : PreparedAssertions}
    (hpre : pre = prepareAssertions as opts pp o wp) {r r0 : Solver.Result} {w : Solver.Unknown}
    {alt : Option Solver.Model}
    (h : r = if r0.answer != .sat then
        (if u.modelVerify then verifyUnknownModel sc r0 as pre u.finiteModelFind else r0)
      else match (acceptModel? (answerModel sc r0 as pre u.finiteModelFind) as pre).orElse fun _ =>
          alt.bind (acceptModel? · as pre) with
        | some M' => { r0 with model := some M' }
        | none => rejectModel r0 w)
    (hs : r.answer = .sat) :
    ∃ M, r.model = some M ∧ model_wf M.interp ∧ TrueIn M.interp (inputNode as).toEo := by
  subst hpre
  have ok (M) (hr : r.model = some M)
      (hM : ∃ M0, acceptModel? M0 as (prepareAssertions as opts pp o wp) = some M) :
      ∃ M, r.model = some M ∧ model_wf M.interp ∧ TrueIn M.interp (inputNode as).toEo :=
    have ⟨_, hM⟩ := hM
    ⟨M, hr, acceptModel?_sound hb hM⟩
  split at h
  · rename_i hne
    have hne : r0.answer ≠ .sat := by simpa using hne
    split at h
    · unfold verifyUnknownModel at h
      split at h
      · exact absurd (h ▸ hs) hne
      · split at h
        · rename_i M hM
          exact ok M (by rw [h]) ⟨_, hM⟩
        · exact absurd (h ▸ hs) hne
    · exact absurd (h ▸ hs) hne
  · split at h
    · rename_i M hM
      refine ok M (by rw [h]) ?_
      rcases (Option.orElse_eq_some _ _ _).1 hM with hM | ⟨-, hM⟩
      · exact ⟨_, hM⟩
      · obtain ⟨M0, -, hM⟩ := Option.bind_eq_some_iff.1 hM
        exact ⟨M0, hM⟩
    · rw [h, rejectModel_answer] at hs
      cases hs

/-- **`solveScript`'s `sat` answers are correct**: the model that it returns is a
model of the assertions. -/
theorem solveScript_sat (sc : Script) (u : UserOptions) (ee pp wp co vs te ev : Bool) (mo : Option Bool)
    {out : List Node} {r : Solver.Result} (h : solveScript sc u ee pp wp co vs te ev mo = .ok (out, r))
    (hs : r.answer = .sat) {opts : PPOptions} {as : List Node}
    (hin : ppInput sc u = .ok (opts, as)) (hb : ∀ a ∈ as, HasBoolType a.toEo) :
    ∃ M, r.model = some M ∧ model_wf M.interp ∧ TrueIn M.interp (inputNode as).toEo := by
  obtain ⟨m, used, pre, h', rfl⟩ := solveScript_once h
  replace h := h'
  simp only [solveScriptOnce, hin, bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp at h
  · split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact sat_model hb rfl h.2.symm hs
    · split at h
      · simp at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        exact sat_model hb rfl h.2.symm hs

/-- `solve` is `solveScript`'s answer, with no events. -/
theorem solve_ok {sc : Script} {u : UserOptions} {vs : Bool} {a : Solver.Answer}
    (h : solve sc u vs = .ok a) :
    ∃ out r, solveScript sc u (viaSat := vs) (events := false) = .ok (out, r) ∧ r.answer = a := by
  unfold solve solveAnswer at h
  cases hq : sc.checkQueries with
  | error e => simp [hq, bind, Except.bind, Except.map] at h
  | ok =>
    cases hs : solveScript sc u (viaSat := vs) (events := false) with
    | error e => simp [hq, hs, bind, Except.bind, Except.map] at h
    | ok v => exact ⟨v.1, v.2, rfl, by simpa [hq, hs, bind, Except.bind, Except.map, pure, Except.pure] using h⟩

/-- `solveScript` succeeds only once it has read the script. -/
theorem solveScript_ppInput {sc : Script} {u : UserOptions} {ee pp wp co vs te ev : Bool} {mo : Option Bool}
    {out : List Node} {r : Solver.Result} (h : solveScript sc u ee pp wp co vs te ev mo = .ok (out, r)) :
    ∃ opts as, ppInput sc u = .ok (opts, as) := by
  obtain ⟨m, used, pre, h', rfl⟩ := solveScript_once h
  replace h := h'
  simp only [solveScriptOnce, bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i v hv
      exact ⟨v.1, v.2, hv⟩

/-- An `unsat` of `solveScript` means that the script is unsatisfiable. -/
theorem answer_unsat {sc : Script} {u : UserOptions} {ee pp wp co vs te ev : Bool} {mo : Option Bool}
    {out : List Node} {r : Solver.Result} (h : solveScript sc u ee pp wp co vs te ev mo = .ok (out, r))
    (ha : r.answer = .unsat) : sc.Unsat := by
  obtain ⟨opts, as, hin⟩ := solveScript_ppInput h
  have hia := ppInput_assertions hin
  have hb := inputAssertions_bool hia
  exact ⟨as, hia, fun ⟨M, hM, hv⟩ =>
    solveScript_unsat sc u ee pp wp co vs te ev mo h ha hin hb M hM ((inputNode_true_iff hM hb).2 hv)⟩

/-- A `sat` of `solveScript` comes with a model of the script. -/
theorem answer_model {sc : Script} {u : UserOptions} {ee pp wp co vs te ev : Bool} {mo : Option Bool}
    {out : List Node} {r : Solver.Result} (h : solveScript sc u ee pp wp co vs te ev mo = .ok (out, r))
    (ha : r.answer = .sat) : ∃ M, r.model = some M ∧ sc.HasModel M.interp := by
  obtain ⟨opts, as, hin⟩ := solveScript_ppInput h
  have hia := ppInput_assertions hin
  have hb := inputAssertions_bool hia
  obtain ⟨M, hr, hM, hv⟩ := solveScript_sat sc u ee pp wp co vs te ev mo h ha hin hb
  exact ⟨M, hr, as, hia, hM, (inputNode_true_iff hM hb).1 hv⟩

omit [LogosFacts] in
/-- A script with a model is satisfiable. -/
theorem Script.HasModel.sat {sc : Script} {N : SmtModel} : sc.HasModel N → sc.Sat
  | ⟨as, h, hM, hv⟩ => ⟨as, h, N, hM, hv⟩

/-- A `sat` of `solveScript` means that the script is satisfiable. -/
theorem answer_sat {sc : Script} {u : UserOptions} {ee pp wp co vs te ev : Bool} {mo : Option Bool}
    {out : List Node} {r : Solver.Result} (h : solveScript sc u ee pp wp co vs te ev mo = .ok (out, r))
    (ha : r.answer = .sat) : sc.Sat :=
  have ⟨_, _, h⟩ := answer_model h ha
  h.sat

/-- **`unsat` is correct**, in Logos's semantics. -/
theorem solve_unsat {sc : Script} {u : UserOptions} {vs : Bool} (h : solve sc u vs = .ok .unsat) :
    sc.Unsat :=
  have ⟨_, _, hs, ha⟩ := solve_ok h
  answer_unsat hs ha

/-- **`sat` is correct**, in Logos's semantics. -/
theorem solve_sat {sc : Script} {u : UserOptions} {vs : Bool} (h : solve sc u vs = .ok .sat) :
    sc.Sat :=
  have ⟨_, _, hs, ha⟩ := solve_ok h
  answer_sat hs ha

/-! ## Running a script

Each answer that `runScript` prints is the solver's, on the assertions of the
script, and each model and value comes from the model of a `sat`. -/

section Run

/-- Where a response comes from, if `solve ()` is the result of solving the
script: an answer is the solver's, and a model and values show the solver's model,
the values as `queryValues` gives them. -/
private def FromSolver (sc : Script) (solve : Unit → Except String (PreparedAssertions × Solver.Result)) :
    Response → Prop
  | .answer a => ∃ pre r, solve () = .ok (pre, r) ∧ r.answer = a
  | .model M text => (∃ pre r, solve () = .ok (pre, r) ∧ r.answer = .sat ∧ r.model = some M) ∧
      text = printModel sc (PrintCtx.of sc M)
  | .values vs text => ∃ pre r M ts, solve () = .ok (pre, r) ∧ r.answer = .sat ∧ r.model = some M ∧
      queryValues (PrintCtx.of sc M) ts = .ok vs ∧ text = printValues (PrintCtx.of sc M) vs
  | _ => True

/-- The responses of a run come from the solver, and so does the model kept for
printing. -/
private def RunOk (sc : Script) {solve : Unit → Except String (PreparedAssertions × Solver.Result)}
    (st : RunState solve) : Prop :=
  (∀ c ∈ st.res.out, FromSolver sc solve c) ∧
    ∀ ctx, st.view = some ctx → ∃ pre r M, solve () = .ok (pre, r) ∧ r.answer = .sat ∧ r.model = some M ∧
      ctx.get = PrintCtx.of sc M

variable {sc : Script} {solve : Unit → Except String (PreparedAssertions × Solver.Result)}

omit [LogosFacts] in
/-- A result printed as text or as a proof comes from the solver, if what was
printed before it does. -/
private theorem result_ok {o : RunOutput} (h : ∀ c ∈ o.out, FromSolver sc solve c) (e : Except String String) :
    (∀ c ∈ (o.result .text e).out, FromSolver sc solve c) ∧ ∀ c ∈ (o.result .proof e).out, FromSolver sc solve c := by
  cases e <;> simp only [RunOutput.result, RunOutput.error, RunOutput.text, RunOutput.proof, Array.mem_push] <;>
    exact ⟨fun c hc => hc.elim (h c) (· ▸ trivial), fun c hc => hc.elim (h c) (· ▸ trivial)⟩

omit [LogosFacts] in
/-- Values printed from the solver's model come from it. -/
private theorem values_ok {o : RunOutput} (h : ∀ c ∈ o.out, FromSolver sc solve c) {pre r M}
    (hs : solve () = .ok (pre, r)) (ha : r.answer = .sat) (hM : r.model = some M) (ts : List Query) :
    ∀ c ∈ (o.values (PrintCtx.of sc M) ts).out, FromSolver sc solve c := by
  unfold RunOutput.values
  split <;> rename_i hv <;> simp only [Array.mem_push] <;> rintro c (hc | rfl)
  · exact h c hc
  · exact ⟨pre, r, M, ts, hs, ha, hM, hv, rfl⟩
  · exact h c hc
  · trivial

omit [LogosFacts] in
/-- The solver's model comes from it. -/
private theorem model_ok {o : RunOutput} (h : ∀ c ∈ o.out, FromSolver sc solve c) {pre r M}
    (hs : solve () = .ok (pre, r)) (ha : r.answer = .sat) (hM : r.model = some M) :
    ∀ c ∈ (o.model sc (PrintCtx.of sc M)).out, FromSolver sc solve c := by
  simp only [RunOutput.model, Array.mem_push]
  rintro c (hc | rfl)
  · exact h c hc
  · exact ⟨⟨pre, r, hs, ha, hM⟩, rfl⟩

omit [LogosFacts] in
/-- So does the model that `--dump-models` prints after a `sat`. -/
private theorem dumpModel_ok {out : RunOutput} (h : ∀ c ∈ out.out, FromSolver sc solve c)
    {view : Option (Thunk PrintCtx)}
    (hview : ∀ ctx, view = some ctx → ∃ pre r M, solve () = .ok (pre, r) ∧ r.answer = .sat ∧ r.model = some M ∧
      ctx.get = PrintCtx.of sc M) (dump : Bool) :
    ∀ c ∈ (if dump = true then
      match (generalizing := false) view with
      | some ctx => out.model sc ctx.get
      | none => out.error "no model"
      else out).out, FromSolver sc solve c := by
  split
  · cases view with
    | some ctx =>
      obtain ⟨pre, r, M, hs, ha, hM, hc⟩ := hview _ rfl
      simp only [hc]
      exact model_ok h hs ha hM
    | none =>
      simp only [RunOutput.error, Array.mem_push]
      rintro c (hc | rfl)
      · exact h c hc
      · trivial
  · exact h

omit [LogosFacts] in
private theorem runCommand_ok {o : RunOptions} {st : RunState solve} (h : RunOk sc st) (c : Command) :
    RunOk sc (runCommand sc o solve st c) := by
  obtain ⟨hres, hview⟩ := h
  -- a response other than an answer, a model or values
  have push {c : Response} (hc : FromSolver sc solve c) :
      ∀ d ∈ st.res.out.push c, FromSolver sc solve d := fun d hd =>
    (Array.mem_push.1 hd).elim (hres d) (· ▸ hc)
  cases c with
  | checkSat =>
    simp only [runCommand]
    split
    · exact ⟨push (c := .error _) trivial, fun _ h => nomatch h⟩
    · rename_i pre r hs
      -- (what the state keeps is `solve ()`)
      replace hs : solve () = .ok (pre, r) := (Subtype.property (p := (· = solve ())) _).symm.trans hs
      have hview' : ∀ ctx, (if (o.produceModels && r.answer == .sat) = true then
            r.model.map fun m => Thunk.mk fun _ => PrintCtx.of sc m else none) = some ctx →
          ∃ pre r M, solve () = .ok (pre, r) ∧ r.answer = .sat ∧ r.model = some M ∧ ctx.get = PrintCtx.of sc M := by
        intro ctx hc
        split at hc
        · rename_i ha
          obtain ⟨M, hM, rfl⟩ := Option.map_eq_some_iff.1 hc
          simp only [Bool.and_eq_true, beq_iff_eq] at ha
          exact ⟨pre, r, M, hs, ha.2, hM, rfl⟩
        · cases hc
      refine ⟨?_, hview'⟩
      -- the note goes to standard error
      have hnote : ∀ c ∈ (match unknownReason r with
          | some w => (st.res.answer r.answer).note s!"telos: {w}"
          | none => st.res.answer r.answer).out, FromSolver sc solve c := by
        split <;> exact push (c := .answer r.answer) ⟨pre, r, hs, rfl⟩
      dsimp only
      split
      · exact (result_ok (dumpModel_ok hnote hview' _) _).2
      · exact dumpModel_ok hnote hview' _
  | getModel =>
    simp only [runCommand]
    split
    · exact ⟨push trivial, hview⟩
    · split
      · rename_i hc
        obtain ⟨pre, r, M, hs, ha, hM, hc⟩ := hview _ hc
        refine ⟨?_, hview⟩
        dsimp only
        rw [hc]
        exact model_ok hres hs ha hM
      · exact ⟨push trivial, hview⟩
  | getValue ts =>
    simp only [runCommand]
    split
    · exact ⟨push trivial, hview⟩
    · split
      · rename_i hc
        obtain ⟨pre, r, M, hs, ha, hM, hc⟩ := hview _ hc
        refine ⟨?_, hview⟩
        dsimp only
        rw [hc]
        exact values_ok hres hs ha hM ts
      · exact ⟨push trivial, hview⟩
  | getProof =>
    simp only [runCommand]
    repeat' split
    all_goals first
      | exact ⟨push trivial, hview⟩
      | exact ⟨(result_ok hres _).2, hview⟩
  | simplify q =>
    simp only [runCommand]
    have ht := (result_ok (solve := solve) (sc := sc) hres
      ((simplify sc q o.simplifyProofs o.pp.strictUserPatterns).output.mapError (s!"{·}: {q.source}"))).1
    split
    · refine ⟨?_, hview⟩
      simp only [RunOutput.proof, Array.mem_push]
      rintro c (hc | rfl)
      · exact ht c hc
      · trivial
    · exact ⟨ht, hview⟩
    · exact ⟨ht, hview⟩
  | getInfo key => exact ⟨(result_ok hres _).1, hview⟩
  | echo s | checkSatAssuming s | unsupported s => exact ⟨push trivial, hview⟩

/-- Each response of a script comes from the solver. -/
private theorem runScript_ok {o : RunOptions} :
    ∃ wp, ∀ c ∈ (runScript sc o).out, FromSolver sc (fun _ =>
      solveScriptPrepared sc o.pp (wantProof := wp) (viaSat := o.viaSat) (events := false)) c := by
  refine ⟨o.produceProofs || o.dumpProofs || sc.produceProofs, ?_⟩
  have key : ∀ (solve : Unit → Except String (PreparedAssertions × Solver.Result)) (o' : RunOptions)
      (cs : List Command) (st : RunState solve), RunOk sc st → RunOk sc (cs.foldl (runCommand sc o' solve) st) := by
    intro solve o' cs
    induction cs with
    | nil => exact fun _ h => h
    | cons c cs ih => exact fun st h => ih _ (runCommand_ok h c)
  exact (key _ _ _ _ ⟨by simp, by simp⟩).1

omit [LogosFacts] in
private theorem solveScript_ok {u : UserOptions} {ee pp wp co vs te ev : Bool} {mo : Option Bool}
    {pre : PreparedAssertions} {r : Solver.Result}
    (h : solveScriptPrepared sc u ee pp wp co vs te ev mo = .ok (pre, r)) :
    solveScript sc u ee pp wp co vs te ev mo = .ok (pre.assertions, r) := by
  unfold solveScript
  rw [h]; rfl

/-- An answer that a script prints is the solver's. -/
theorem runScript_answer {o : RunOptions} {a : Solver.Answer} (h : .answer a ∈ (runScript sc o).out) :
    ∃ wp out r, solveScript sc o.pp (wantProof := wp) (viaSat := o.viaSat) (events := false) = .ok (out, r) ∧
      r.answer = a := by
  obtain ⟨wp, hok⟩ := runScript_ok (sc := sc) (o := o)
  obtain ⟨pre, r, hr, ha⟩ := hok _ h
  exact ⟨wp, pre.assertions, r, solveScript_ok hr, ha⟩

/-- **A printed `unsat` is correct**: if `telos FILE` answers `unsat`, the assertions
of the script are unsatisfiable. -/
theorem runScript_unsat {sc : Script} {o : RunOptions} (h : .answer .unsat ∈ (runScript sc o).out) :
    sc.Unsat :=
  have ⟨_, _, _, hs, ha⟩ := runScript_answer h
  answer_unsat hs ha

/-- **A printed `sat` is correct**: if `telos FILE` answers `sat`, the assertions of
the script are satisfiable. -/
theorem runScript_sat {sc : Script} {o : RunOptions} (h : .answer .sat ∈ (runScript sc o).out) :
    sc.Sat :=
  have ⟨_, _, _, hs, ha⟩ := runScript_answer h
  answer_sat hs ha

omit [LogosFacts] in
/-- Each result of a map comes from an element. -/
private theorem mapM_ok {α β ε : Type _} {f : α → Except ε β} : ∀ {l : List α} {l' : List β},
    l.mapM f = .ok l' → ∀ b ∈ l', ∃ a, f a = .ok b
  | [], l', h => by
    rw [List.mapM_nil] at h
    cases h
    simp
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i b hb
      split at h
      · cases h
      · rename_i bs hbs
        cases h
        intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨a, hb⟩
        · exact mapM_ok hbs c hc

/-- The values of terms in a model are those of its interpretation. -/
private theorem queryValues_sound {M : Solver.Model} (hM : model_wf M.interp) {ts : List Query}
    {vs : List PrintedValue} (h : queryValues (PrintCtx.of sc M) ts = .ok vs) :
    ∀ v ∈ vs, SmtValueRel (__smtx_model_eval M.interp v.term.toSmt) (Solver.toVal v.value) := by
  intro v hv
  obtain ⟨q, hq⟩ := mapM_ok h v hv
  -- the value comes from `queryValue`
  have key : ∃ n, queryValue M n = some (v.term, v.type, some v.value) := by
    cases hn : q.node with
    | error e => simp [hn, bind, Except.bind] at hq
    | ok n =>
      simp only [hn, bind, Except.bind] at hq
      split at hq
      · rename_i t T w hw _
        split at hq
        · cases hq
          exact ⟨n, hw⟩
        · cases hq
      · cases hq
  obtain ⟨n, hn⟩ := key
  obtain ⟨T, hT, he⟩ := Option.map_eq_some_iff.1 hn
  simp only [Prod.mk.injEq] at he
  obtain ⟨ht, -, hv⟩ := he
  rw [ht] at hT hv
  rcases (Option.orElse_eq_some _ _ _).1 hv with hv | ⟨-, hv⟩
  · rw [Solver.value_sound hv]
    exact LogosFacts.value_rel_refl _
  · have heq := (evalForm v.term).2.equiv (Node.checkedType_wellTyped (by simp [hT]))
    have hrel := ((Node.equiv_iff _ _).1 heq).2.2 _ hM
    rwa [Solver.value_sound hv] at hrel

/-- **The model that goes with a printed `sat` is a model of the script**: if
`telos FILE` answers `sat`, there is one model `M`, whose interpretation makes the
assertions of the script true, such that every model that telos prints is `M` and
every value that it prints is the value of the term in `M`. -/
theorem runScript_model {o : RunOptions} (h : .answer .sat ∈ (runScript sc o).out) :
    ∃ M : Solver.Model, sc.HasModel M.interp ∧ ∀ c ∈ (runScript sc o).out, c.Shows sc M := by
  obtain ⟨wp, hok⟩ := runScript_ok (sc := sc) (o := o)
  obtain ⟨pre, r, hr, ha⟩ := hok _ h
  have hs : solveScript sc o.pp (wantProof := wp) (viaSat := o.viaSat) (events := false) = .ok (pre.assertions, r) := solveScript_ok hr
  obtain ⟨M, hrM, hM⟩ := answer_model hs ha
  refine ⟨M, hM, fun c hc => ?_⟩
  -- the solver has one result
  have same {pre' r' M'} (hr' : solveScriptPrepared sc o.pp (wantProof := wp) (viaSat := o.viaSat) (events := false)
      = .ok (pre', r')) (hM' : r'.model = some M') : M' = M := by
    cases hr.symm.trans hr'
    exact Option.some.inj (hM'.symm.trans hrM)
  have hf := hok c hc
  cases c with
  | model M' text =>
    obtain ⟨⟨pre', r', hr', -, hM'⟩, ht⟩ := hf
    cases same hr' hM'
    exact ⟨rfl, ht⟩
  | values vs text =>
    obtain ⟨pre', r', M', ts, hr', -, hM', hv, ht⟩ := hf
    cases same hr' hM'
    obtain ⟨_, _, hwf, _⟩ := hM
    exact ⟨ht, queryValues_sound hwf hv⟩
  | answer _ | proof _ | error _ | text _ => trivial

end Run

end Frontend

end Telos
