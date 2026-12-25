import Telos.Frontend.Run
import TelosProofs.Solver.Frontend
import TelosProofs.Solver.Theory.Quantifiers.FiniteModel
import TelosProofs.Solver.Theory.Quantifiers.Mbqi

/-!
# The solver's answers, in Logos's semantics

The statements of the solver's correctness, in Logos's own notion of
satisfiability, `eo_satisfiability t b` (`Cpc/Spec.lean`), for the input of a
script: the conjunction of its assertions, as a Logos term by telos's
translation. The input's meaning is the composition of
1. the front end: Logos's SMT-LIB parser, then telos's reading of the script's
   assertions as nodes (`Frontend.inputAssertions`; not verified);
2. telos's translation of nodes to Logos terms (`Node.toEo`, part of the
   specification, `TRUSTED.md`);
3. Logos's semantics: `eo_satisfiability t b` is `smt_satisfiability
   (__eo_to_smt t) b`, Logos's translation of the term to an SMT term, which
   is satisfiable (`b = true`: true in some well-formed model) or
   unsatisfiable (`b = false`: false in every well-formed model).

The theorems take Logos's theorems as the hypothesis `[LogosFacts]`, as the
others of `TelosProofs` do; `TelosFull/Main.lean` discharges it.
-/

open Eo Smtm SmtEval

namespace Telos

namespace Frontend

/-- **Logos's satisfiability of a script**: the conjunction of its assertions
(`Preprocess.inputNode`, with `true`), translated (`Node.toEo`), is
satisfiable (`b = true`) or unsatisfiable (`b = false`) in Logos's semantics
(`eo_satisfiability`). -/
def Script.satisfiability (sc : Script) (b : Bool) : Prop :=
  ∃ as, inputAssertions sc = .ok as ∧ eo_satisfiability (Preprocess.inputNode as).toEo b

/-- An invariant of a loop over a list holds of its result. -/
private theorem forIn_inv {α β : Type _} (P : β → Prop) (f : α → β → Id (ForInStep β))
    (hf : ∀ a b, P b → P (f a b).run.value) (l : List α) (b : β) (hb : P b) :
    P (forIn l b f).run := by
  induction l generalizing b with
  | nil => simpa using hb
  | cons a l ih =>
    have hs := hf a b hb
    rw [List.forIn_cons]
    change P (Id.run (match (f a b).run with
      | .done c => pure c
      | .yield c => forIn l c f))
    cases h : (f a b).run with
    | done c => rw [h] at hs; exact hs
    | yield c => rw [h] at hs; exact ih c hs

/-- An assertion is read if its casts are made. -/
private theorem build_read {p : Prepared} {reads : Array (Except String Node)} {st : Elab.State} :
    ∀ a ∈ (p.build reads st).assertions, ∀ n, a.cast = .ok n → ∃ m, a.node = .ok m := by
  unfold Prepared.build
  intro a ha
  refine forIn_inv (fun s : Nat × List Query × List Assertion × Std.HashMap Nat Query ×
      List (String × Node) => ∀ a ∈ s.2.2.1, ∀ n, a.cast = .ok n → ∃ m, a.node = .ok m)
    _ ?_ _ _ (by simp) a (List.mem_reverse.mp ha)
  intro x s hs
  dsimp only
  split
  · split <;> exact hs
  · split <;> exact hs
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · intro n h
      generalize (reads[x.2]?.getD (.error "internal error: a lost item")) = r at h ⊢
      cases r with
      | error e => simp [Assertion.ofRead] at h
      | ok m => exact ⟨m, rfl⟩
    · exact hs a ha
  · split <;> exact hs

/-- **No assertion is left out**: a script has an answer only if every assertion
was read. telos keeps the error of one that was not, and goes on with the script,
whose other assertions may be contradictory. For Noesis, which compares the
assertions with the text (`verification/README.md`). -/
theorem readScript_assertions_read {text : String} {cvc5Output : Bool} {sc : Script} {as : List Node}
    (hr : readScript text cvc5Output = .ok sc) (h : inputAssertions sc = .ok as) :
    ∀ a ∈ sc.assertions, ∃ n, a.node = .ok n := by
  intro a ha
  obtain ⟨n, hc⟩ : ∃ n, a.cast = .ok n := by
    cases he : a.cast with
    | ok n => exact ⟨n, rfl⟩
    | error e =>
      obtain ⟨xs, ys, hx⟩ := List.append_of_mem ha
      unfold inputAssertions at h
      simp only [hx, List.mapM_append, List.mapM_cons, he, bind_assoc] at h
      simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
      split at h <;> contradiction
  unfold readScript at hr
  simp only [bind, Except.bind] at hr
  split at hr
  · contradiction
  split at hr
  · cases hr
    exact build_read a ha n hc
  · contradiction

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

/-- The saved conjunction used by the solver is the result of preprocessing
the input assertions. -/
theorem acceptsPrepared_sound {M : Solver.Model} {as : List Node} {opts : PPOptions} {pp : Bool} {o : NodeOrder}
    {keepProof finiteModelFind : Bool}
    (hb : ∀ a ∈ as, HasBoolType a.toEo)
    (h : acceptsPrepared M as (prepareAssertions as opts pp o keepProof) finiteModelFind = true) :
    ∃ N, model_wf N ∧ TrueIn N (inputNode as).toEo := by
  cases finiteModelFind
  · refine ⟨Solver.toSmtModel M, accepts_sound (opts := opts) (pp := pp) (o := o) hb ?_⟩
    simp only [acceptsPrepared, Bool.false_eq_true, ↓reduceIte, prepareAssertions] at h
    split at h
    · have ha : M.satisfies as = true := by simpa using h
      simp [accepts, ha]
    · rename_i hpre
      have hpp : pp = true := by cases pp <;> simp_all
      simpa [accepts, preprocessCert, hpp] using h
  · have hm : M.satisfies as = true ∨ M.satisfiesFinite as = true := by
      simpa only [acceptsPrepared, ↓reduceIte, Bool.or_eq_true] using h
    rcases hm with hm | hm
    · exact ⟨Solver.toSmtModel M, accepts_sound (opts := opts) (pp := pp) (o := o) hb (by simp [accepts, hm])⟩
    · exact ⟨Solver.finiteSmtModel M, Solver.satisfiesFinite_sound hm⟩

/-- The assertions of a true conjunction are true. -/
theorem inputNode_true {N : SmtModel} {as : List Node} (hwf : model_wf N) (hb : HasBoolType (inputNode as).toEo)
    (h : TrueIn N (inputNode as).toEo) : ∀ a ∈ as, TrueIn N a.toEo := by
  intro a ha
  have hsize : 2 ≤ (as ++ [Node.mkTrue, Node.mkTrue]).toArray.size := by simp
  exact (and_good hwf hsize ⟨hb, h⟩ a (by simp [ha])).2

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

/-- A model that the solver accepts for its input shows that it is satisfiable. -/
theorem acceptsInput_sound {M : Solver.Model} {as : List Node} {opts : PPOptions} {pp : Bool} {o : NodeOrder}
    {keepProof finiteModelFind : Bool} (hb : ∀ a ∈ as, HasBoolType a.toEo)
    (h : acceptsInput M as (prepareAssertions as opts pp o keepProof) finiteModelFind = true) :
    ∃ N, model_wf N ∧ TrueIn N (inputNode as).toEo := by
  simp only [acceptsInput, Bool.or_eq_true] at h
  rcases h with (h | h) | h | h
  · exact acceptsPrepared_sound hb h
  · exact ⟨_, Solver.Quantifiers.Mbqi.satisfiesMbqi_sound h⟩
  · have hwf := (Solver.satisfies_sound h).1
    exact ⟨_, hwf, evalAssertions_sound hb hwf (Solver.satisfies_mem h _ (by simp [evalAssertions]))⟩
  · have hs := Solver.Quantifiers.Mbqi.satisfiesMbqi_sound h
    have hbool : HasBoolType (inputNode (evalAssertions as)).toEo := by
      simp only [Solver.satisfiesMbqi, Bool.and_eq_true] at h
      exact Node.checkedBool_sound h.1.2
    have hmem : (evalForm (inputNode as)).1 ∈ evalAssertions as := by simp [evalAssertions]
    exact ⟨_, hs.1, evalAssertions_sound hb hs.1 (inputNode_true hs.1 hbool hs.2 _ hmem)⟩

/-- **`solveScript`'s `sat` answers are correct**: the assertions are
satisfiable, in the Logos model of the model found. -/
theorem solveScript_sat (sc : Script) (u : UserOptions) (ee pp wp co vs te ev : Bool) (mo : Option Bool)
    {out : List Node} {r : Solver.Result} (h : solveScript sc u ee pp wp co vs te ev mo = .ok (out, r))
    (hs : r.answer = .sat) {opts : PPOptions} {as : List Node}
    (hin : ppInput sc u = .ok (opts, as)) (hb : ∀ a ∈ as, HasBoolType a.toEo) :
    ∃ M, model_wf M ∧ TrueIn M (inputNode as).toEo := by
  obtain ⟨m, used, pre, h', rfl⟩ := solveScript_once h
  replace h := h'
  simp only [solveScriptOnce, hin, bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp at h
  · -- whichever solved it, the answer is `sat` only if the model satisfies the
    -- input
    have key (o : NodeOrder) (r0 : Solver.Result) (w : Solver.Unknown) (alt : Option Solver.Model) :
        let pre := prepareAssertions as opts pp o wp
        let M := answerModel r0 as pre u.finiteModelFind
        (if r0.answer != .sat then
          (if u.modelVerify then verifyUnknownModel r0 as pre u.finiteModelFind else r0) else
          if acceptsInput M as pre u.finiteModelFind then
            { r0 with model := some M } else
          match alt with
          | some M' => if acceptsInput M' as pre u.finiteModelFind then
              { r0 with model := some M' } else rejectModel r0 w
          | none => rejectModel r0 w).answer = .sat →
          ∃ M, model_wf M ∧ TrueIn M (inputNode as).toEo := by
      dsimp only
      intro hs
      split at hs
      · rename_i hne
        split at hs
        · unfold verifyUnknownModel at hs
          dsimp only at hs
          split at hs
          · simp [hs] at hne
          · split at hs
            · rename_i hsat
              exact acceptsInput_sound hb hsat
            · simp [hs] at hne
        · simp [hs] at hne
      · split at hs
        · rename_i hsat
          exact acceptsInput_sound hb hsat
        · split at hs
          · split at hs
            · rename_i hsat
              exact acceptsInput_sound hb hsat
            · rw [rejectModel_answer] at hs
              cases hs
          · rw [rejectModel_answer] at hs
            cases hs
    split at h
    · try simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact key _ _ _ _ hs
    · split at h
      · simp at h
      · try simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact key _ _ _ _ hs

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
    (ha : r.answer = .unsat) : sc.satisfiability false := by
  obtain ⟨opts, as, hin⟩ := solveScript_ppInput h
  have hia := ppInput_assertions hin
  have hb := inputAssertions_bool hia
  refine ⟨as, hia, smt_satisfiability.intro_false _ ?_⟩
  intro M hM
  have hno := solveScript_unsat sc u ee pp wp co vs te ev mo h ha hin hb M hM
  obtain ⟨b, hv⟩ := LogosFacts.eval_bool M _ hM (inputNode_bool hb)
  cases b
  · exact hv
  · exact absurd hv hno

/-- A `sat` of `solveScript` means that the script is satisfiable. -/
theorem answer_sat {sc : Script} {u : UserOptions} {ee pp wp co vs te ev : Bool} {mo : Option Bool}
    {out : List Node} {r : Solver.Result} (h : solveScript sc u ee pp wp co vs te ev mo = .ok (out, r))
    (ha : r.answer = .sat) : sc.satisfiability true := by
  obtain ⟨opts, as, hin⟩ := solveScript_ppInput h
  have hb := inputAssertions_bool (ppInput_assertions hin)
  obtain ⟨M, hM, hv⟩ := solveScript_sat sc u ee pp wp co vs te ev mo h ha hin hb
  exact ⟨as, ppInput_assertions hin, smt_satisfiability.intro_true _ ⟨M, hM, hv⟩⟩

/-- **`unsat` is correct**, in Logos's semantics. -/
theorem solve_unsat {sc : Script} {u : UserOptions} {vs : Bool} (h : solve sc u vs = .ok .unsat) :
    sc.satisfiability false :=
  have ⟨_, _, hs, ha⟩ := solve_ok h
  answer_unsat hs ha

/-- **`sat` is correct**, in Logos's semantics. -/
theorem solve_sat {sc : Script} {u : UserOptions} {vs : Bool} (h : solve sc u vs = .ok .sat) :
    sc.satisfiability true :=
  have ⟨_, _, hs, ha⟩ := solve_ok h
  answer_sat hs ha

/-! ## Running a script

Each answer that `runScript` prints is the solver's, on the assertions of the
script. -/

section Run

variable {a : Solver.Answer} {o : RunOutput}

@[simp] private theorem mem_answer {b : Solver.Answer} :
    .answer a ∈ (o.answer b).out ↔ .answer a ∈ o.out ∨ a = b := by simp [RunOutput.answer]
@[simp] private theorem mem_proof {s : String} : .answer a ∈ (o.proof s).out ↔ .answer a ∈ o.out := by
  simp [RunOutput.proof]
@[simp] private theorem mem_text {s : String} : .answer a ∈ (o.text s).out ↔ .answer a ∈ o.out := by
  simp [RunOutput.text]
@[simp] private theorem mem_error {s : String} : .answer a ∈ (o.error s).out ↔ .answer a ∈ o.out := by
  simp [RunOutput.error]
@[simp] private theorem mem_note {s : String} : .answer a ∈ (o.note s).out ↔ .answer a ∈ o.out := Iff.rfl
@[simp] private theorem mem_resultText {e : Except String String} :
    .answer a ∈ (o.result .text e).out ↔ .answer a ∈ o.out := by cases e <;> simp [RunOutput.result]
@[simp] private theorem mem_resultProof {e : Except String String} :
    .answer a ∈ (o.result .proof e).out ↔ .answer a ∈ o.out := by cases e <;> simp [RunOutput.result]

/-- A command prints no answer but the solver's. -/
private theorem runCommand_answer {sc : Script} {o : RunOptions}
    {solve : Unit → Except String (PreparedAssertions × Solver.Result)} {st : RunState solve} {c : Command}
    (h : .answer a ∈ (runCommand sc o solve st c).res.out) :
    .answer a ∈ st.res.out ∨ ∃ pre r, solve () = .ok (pre, r) ∧ r.answer = a := by
  cases c <;> simp only [runCommand] at h
  case checkSat =>
    split at h
    · exact .inl (by simpa using h)
    · rename_i pre r hs
      have : .answer a ∈ st.res.out ∨ a = r.answer := by
        repeat' split at h
        all_goals simpa using h
      -- (what the state keeps is `solve ()`)
      exact this.imp_right fun ha => ⟨pre, r, (Subtype.property (p := (· = solve ())) _).symm.trans hs, ha.symm⟩
  all_goals
    refine .inl ?_
    repeat' split at h
    all_goals simpa using h

/-- An answer that a script prints is the solver's. -/
theorem runScript_answer {sc : Script} {o : RunOptions} (h : .answer a ∈ (runScript sc o).out) :
    ∃ wp out r, solveScript sc o.pp (wantProof := wp) (viaSat := o.viaSat) (events := false) = .ok (out, r) ∧
      r.answer = a := by
  unfold runScript at h
  dsimp only at h
  have key : ∀ (solve : Unit → Except String (PreparedAssertions × Solver.Result)) (o' : RunOptions)
      (cs : List Command) (st : RunState solve),
      .answer a ∈ (cs.foldl (runCommand sc o' solve) st).res.out →
        .answer a ∈ st.res.out ∨ ∃ pre r, solve () = .ok (pre, r) ∧ r.answer = a := by
    intro solve o' cs
    induction cs with
    | nil => exact fun _ h => .inl h
    | cons c cs ih =>
      intro st h
      rcases ih _ h with h | h
      · exact runCommand_answer h
      · exact .inr h
  rcases key _ _ _ _ h with h | ⟨pre, r, hr, ha⟩
  · simp at h
  · refine ⟨o.produceProofs || o.dumpProofs || sc.produceProofs, pre.assertions, r, ?_, ha⟩
    unfold solveScript
    rw [hr]; rfl

/-- **A printed `unsat` is correct**: if `telos FILE` answers `unsat`, the assertions
of the script are unsatisfiable. -/
theorem runScript_unsat {sc : Script} {o : RunOptions} (h : .answer .unsat ∈ (runScript sc o).out) :
    sc.satisfiability false :=
  have ⟨_, _, _, hs, ha⟩ := runScript_answer h
  answer_unsat hs ha

/-- **A printed `sat` is correct**: if `telos FILE` answers `sat`, the assertions of
the script are satisfiable. -/
theorem runScript_sat {sc : Script} {o : RunOptions} (h : .answer .sat ∈ (runScript sc o).out) :
    sc.satisfiability true :=
  have ⟨_, _, _, hs, ha⟩ := runScript_answer h
  answer_sat hs ha

end Run

end Frontend

end Telos
