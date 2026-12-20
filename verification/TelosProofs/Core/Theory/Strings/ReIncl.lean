import Telos.Core.Node.CheckedTypeSound
import TelosProofs.Core.Theory.Strings.ReInclNodes
import TelosProofs.Core.Template
import TelosProofs.Core.Theory.Strings.LenConcat
import Telos.Core.Step.Static

/-!
# Inclusions of regular expressions are CPC steps

`reIncl_provesEq`: under `ReIncl.Ok`, Logos's checker accepts
`[re_inter_inclusion (= n m)]`, resp. `re_union_inclusion`. A search (`ReIncl.M`)
is sound for a term `t` (`Sound`) when its result records the exact Boolean or stuck value of `t`,
from any cache whose entries are Logos's values; each search of
`Telos/Core/Theory/Strings/ReIncl.lean` is sound for the Logos program it ports.
-/

open Eo Smtm SmtEval

namespace Telos

namespace ReIncl

open Ops Correct ReComposite

variable {α : Type} [Ops α] [Correct α]

/-- The entries of a cache are Logos's values. -/
def Good (c : Cache α) : Prop :=
  ∀ a b r, c[(⟨a, b⟩ : Pair α)]? = some r → __str_re_includes_rec (eo a) (eo b) = r.eo

/-- A result of `x` is the value of `t`. -/
def Sound (x : M α) (t : Term) : Prop :=
  ∀ c, Good c → (∀ b, (x c).1 = some b → t = b.eo) ∧ Good (x c).2

theorem good_empty : Good (α := α) {} := by intro a b r h; simp at h

theorem sound_none (t : Term) : Sound (α := α) (fun c => (none, c)) t := fun _ hc => ⟨by simp, hc⟩

theorem sound_ret (b : Bool) : Sound (α := α) (ret b) (.Boolean b) := fun _ hc => ⟨by simp [ret, answer, Verdict.eo], hc⟩

theorem sound_answer {t : Term} {v : Option Bool} (h : CorrectAnswer t v) :
    Sound (α := α) (answer v) t := by
  intro c hc
  refine ⟨fun b hb => ?_, hc⟩
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hb
  exact h r hr

theorem sound_nonStuck {a : α} {t : Term} {x : M α} (h : eo a ≠ .Stuck → Sound x t) :
    Sound (nonStuck a x) t := by
  unfold nonStuck
  split
  · rename_i hv; exact h ((good a).mp hv)
  · exact sound_none t

theorem sound_eqv (a b : α) : Sound (eqv a b) (__eo_eq (eo a) (eo b)) := by
  refine sound_nonStuck fun ha => sound_nonStuck fun hb => ?_
  apply sound_answer
  intro v hv
  rw [AciProof.eo_eq ha hb]
  congr 1
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, Correct.equal hv, eq_comm])

theorem ite_true (u v : Term) : __eo_ite (.Boolean true) u v = u := by simp [__eo_ite, native_ite, native_teq]
theorem ite_false (u v : Term) : __eo_ite (.Boolean false) u v = v := by simp [__eo_ite, native_ite, native_teq]

theorem sound_orElse {x y : M α} {t u : Term} (hx : Sound x t) (hy : Sound y u) :
    Sound (orElse x y) (__eo_ite t (.Boolean true) u) := by
  intro c hc
  obtain ⟨h1, h2⟩ := hx c hc
  rcases hxc : x c with ⟨_ | (_ | _) | _, c'⟩ <;> rw [hxc] at h1 h2
  · have e : orElse x y c = (none, c') := by simp [orElse, hxc]
    rw [e]; exact ⟨by simp, h2⟩
  · have e : orElse x y c = y c' := by simp [orElse, hxc]
    rw [e, h1 (.value false) rfl, Verdict.eo, ite_false]; exact hy c' h2
  · have e : orElse x y c = (some (.value true), c') := by simp [orElse, hxc]
    rw [e, h1 (.value true) rfl, Verdict.eo, ite_true]; exact ⟨by simp [Verdict.eo], h2⟩
  · simp only [orElse, hxc, h1 .stuck rfl]
    exact ⟨by rintro _ h; cases h; rfl, h2⟩

theorem sound_andThen {x y : M α} {t u : Term} (hx : Sound x t) (hy : Sound y u) :
    Sound (andThen x y) (__eo_ite t u (.Boolean false)) := by
  intro c hc
  obtain ⟨h1, h2⟩ := hx c hc
  rcases hxc : x c with ⟨_ | (_ | _) | _, c'⟩ <;> rw [hxc] at h1 h2
  · have e : andThen x y c = (none, c') := by simp [andThen, hxc]
    rw [e]; exact ⟨by simp, h2⟩
  · have e : andThen x y c = (some (.value false), c') := by simp [andThen, hxc]
    rw [e, h1 (.value false) rfl, Verdict.eo, ite_false]; exact ⟨by simp [Verdict.eo], h2⟩
  · have e : andThen x y c = y c' := by simp [andThen, hxc]
    rw [e, h1 (.value true) rfl, Verdict.eo, ite_true]; exact hy c' h2
  · simp only [andThen, hxc, h1 .stuck rfl]
    exact ⟨by rintro _ h; cases h; rfl, h2⟩

/-- A value that decides another. -/
theorem Sound.map {x : M α} {t u : Term} (h : Sound x t) (e : ∀ b : Verdict, t = b.eo → u = b.eo) : Sound x u :=
  fun c hc => ⟨fun b hb => e b ((h c hc).1 b hb), (h c hc).2⟩

theorem sound_tf {x : M α} {t : Term} (h : Sound x t) : Sound x (__eo_ite t (.Boolean true) (.Boolean false)) :=
  h.map fun b hb => by rcases b with (_ | _) | _ <;> subst t <;> rfl

theorem sound_eqTrue {x : M α} {t : Term} (h : Sound x t) : Sound x (__eo_eq t (.Boolean true)) :=
  h.map fun b hb => by rcases b with (_ | _) | _ <;> subst t <;> rfl

theorem Sound.eq {x : M α} {t u : Term} (h : Sound x u) (e : t = u) : Sound x t := e ▸ h

/-! ## The equations of Logos's programs -/

theorem rec_emp_emp (r1 r3 : Term) : __str_re_includes_rec (cat r1 emp) (cat r3 emp) =
    __eo_ite (__eo_eq r1 r3) (.Boolean true) (__str_re_includes_base_rec r1 r3) := by
  simp only [cat, emp]; rw [__str_re_includes_rec]

theorem rec_emp {r1 b : Term} (hb : b ≠ .Stuck) (h : ∀ r3, b ≠ cat r3 emp) : __str_re_includes_rec (cat r1 emp) b =
    __eo_ite (__eo_eq r1 b) (.Boolean true) (__str_re_includes_base_rec r1 b) := by
  simp only [cat, emp] at *; rw [__str_re_includes_rec] <;> simp_all

theorem rec_cat_emp {r1 r2 r3 : Term} (h : r2 ≠ emp) : __str_re_includes_rec (cat r1 r2) (cat r3 emp) =
    __eo_ite (__eo_ite (__eo_eq (cat r1 r2) r3) (.Boolean true) (__str_re_includes_base_rec (cat r1 r2) r3))
      (.Boolean true) (__str_re_includes_concat r1 r2 r3 emp) := by
  simp only [cat, emp] at *; rw [__str_re_includes_rec]; simp_all

theorem rec_any_emp {a r3 : Term} (ha : a ≠ .Stuck) (h : ∀ x y, a ≠ cat x y) : __str_re_includes_rec a (cat r3 emp) =
    __eo_ite (__eo_eq a r3) (.Boolean true) (__str_re_includes_base_rec a r3) := by
  simp only [cat, emp] at *; rw [__str_re_includes_rec] <;> simp_all

theorem rec_cat_cat {r1 r2 r3 r4 : Term} (h2 : r2 ≠ emp) (h4 : r4 ≠ emp) :
    __str_re_includes_rec (cat r1 r2) (cat r3 r4) = __str_re_includes_concat r1 r2 r3 r4 := by
  simp only [cat, emp] at *; rw [__str_re_includes_rec] <;> simp_all

theorem concat_eq {r1 r2 r3 r4 : Term} (h1 : r1 ≠ .Stuck) (h2 : r2 ≠ .Stuck) (h3 : r3 ≠ .Stuck) (h4 : r4 ≠ .Stuck) :
    __str_re_includes_concat r1 r2 r3 r4 =
    __eo_ite (__eo_ite (__eo_ite (__eo_eq r1 r3) (.Boolean true) (__str_re_includes_base_rec r1 r3))
        (__eo_ite (__eo_eq r2 r4) (.Boolean true) (__str_re_includes_rec r2 r4)) (.Boolean false)) (.Boolean true)
      (__eo_ite (__eo_ite (__re_is_unbound_wildcard (cat r1 r2))
          (__eo_ite (__eo_eq (cat r1 r2) r4) (.Boolean true)
            (__eo_ite (__eo_eq (cat r1 r2) r4) (.Boolean true) (__str_re_includes_rec (cat r1 r2) r4))) (.Boolean false))
        (.Boolean true)
        (__eo_ite (__eo_ite (__eo_eq r1 sigmaStar)
          (__eo_ite (__eo_eq r2 (cat r3 r4)) (.Boolean true) (__str_re_includes_rec r2 (cat r3 r4))) (.Boolean false))
          (.Boolean true) (.Boolean false))) := by
  rw [__str_re_includes_concat] <;> first | rfl | assumption

/-- If neither operand is a singleton, the only recursive case left
needs concatenations on both sides. -/
theorem rec_false {a b : Term} (ha : a ≠ .Stuck) (hb : b ≠ .Stuck)
    (h1 : ∀ x, a ≠ cat x emp) (h2 : ∀ x, b ≠ cat x emp)
    (h3 : ∀ x y z w, a = cat x y → b = cat z w → False)
    (h4 : ∀ x y, a = cat x y → b = emp → False) :
    __str_re_includes_rec a b = .Boolean false := by
  rw [__str_re_includes_rec.eq_9]
  all_goals simp only [emp, cat] at *
  all_goals first | assumption | solve_by_elim

private theorem rec_long_false {x y b : Term} (hx : x ≠ .Stuck) (hy : y ≠ .Stuck)
    (hb : b ≠ .Stuck) (hn : y ≠ emp) (h : ∀ a t, b ≠ cat a t) :
    __str_re_includes_rec (cat x y) b = .Boolean false := by
  by_cases he : b = emp
  · subst b
    unfold emp at hn
    rw [cat, emp, __str_re_includes_rec.eq_8 _ _ hn, AciProof.eo_eq hx (by simp), AciProof.eo_eq hy (by simp),
      decide_eq_false (Ne.symm hn)]
    change Term.Boolean (_ && false) = _
    simp
  · apply rec_false (by simp [cat]) hb _ (fun a => h a _) (fun _ _ z w _ => h z w)
      (fun _ _ _ => he)
    simp [cat, hn]

/-! ## The searches are sound -/

/-- The searches with the bound `n`. -/
def AllSound (α : Type) [Ops α] [Correct α] (n : Nat) : Prop :=
  (∀ a b : α, Sound (recF n a b) (__str_re_includes_rec (eo a) (eo b))) ∧
  (∀ a b : α, Sound (recBody n a b) (__str_re_includes_rec (eo a) (eo b))) ∧
  (∀ a b c d : α, Sound (concatF n a b c d) (__str_re_includes_concat (eo a) (eo b) (eo c) (eo d))) ∧
  (∀ a b : α, Sound (baseF n a b) (__str_re_includes_base_rec (eo a) (eo b))) ∧
  (∀ a b : α, Sound (unionF n a b) (__str_re_includes_lhs_union (eo a) (eo b))) ∧
  (∀ a b : α, Sound (interF n a b) (__str_re_includes_rhs_inter (eo a) (eo b))) ∧
  (∀ a b : α, Sound (starF n a b) (__str_re_includes_lhs_star (eo a) (eo b)))

theorem sound_memo {n : Nat} {a b : α} (h : Sound (recBody n a b) (__str_re_includes_rec (eo a) (eo b))) :
    Sound (recF (n + 1) a b) (__str_re_includes_rec (eo a) (eo b)) := by
  intro c hc
  rcases hg : c[(⟨a, b⟩ : Pair α)]? with _ | r
  · obtain ⟨h1, h2⟩ := h c hc
    rcases hb : recBody n a b c with ⟨_ | r, c'⟩ <;> rw [hb] at h1 h2
    · have e : recF (n + 1) a b c = (none, c') := by simp [recF, hg, hb]
      rw [e]; exact ⟨by simp, h2⟩
    · have e : recF (n + 1) a b c = (some r, c'.insert ⟨a, b⟩ r) := by simp [recF, hg, hb]
      rw [e]
      refine ⟨fun b' hb' => h1 b' hb', ?_⟩
      intro x y r' hr'
      simp only [Std.HashMap.getElem?_insert] at hr'
      split at hr'
      · rename_i hk
        have := eq_of_beq hk
        simp only [Pair.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        exact h1 r' hr'
      · exact h2 x y r' hr'
  · have e : recF (n + 1) a b c = (some r, c) := by simp [recF, hg]
    rw [e]
    exact ⟨fun b' hb' => by simp at hb'; subst hb'; exact hc a b r hg, hc⟩

theorem sound_body {n : Nat} (hn : AllSound α n) (a b : α) :
    Sound (recBody (n + 1) a b) (__str_re_includes_rec (eo a) (eo b)) := by
  obtain ⟨-, -, hC, hB, -⟩ := hn
  rw [recBody]
  refine sound_nonStuck fun ha => sound_nonStuck fun hb => ?_
  have ea := Correct.split .concat a
  have eb := Correct.split .concat b
  split
  · rename_i r1 r2 r3 r4 hx hy
    rw [hx] at ea
    rw [hy] at eb
    change eo a = cat (eo r1) (eo r2) at ea
    change eo b = cat (eo r3) (eo r4) at eb
    classical
    simp only [Ops.same_iff]
    split
    · rename_i h2; subst r2
      rw [ea, eps]
      split
      · rename_i h4; subst r4
        rw [eb, eps, rec_emp_emp]
        exact sound_orElse (sound_eqv _ _) (hB _ _)
      · rename_i h4
        rw [rec_emp hb]
        · exact sound_orElse (sound_eqv _ _) (hB _ _)
        · intro x hx
          rw [eb] at hx
          simp only [cat, Term.Apply.injEq] at hx
          exact h4 (Correct.eps_inj hx.2)
    · rename_i h2
      have n2 : eo r2 ≠ emp := fun h => h2 (Correct.eps_inj h)
      split
      · rename_i h4; subst r4
        rw [eb, eps]
        have hh := rec_cat_emp (r1 := eo r1) (r3 := eo r3) n2
        rw [← ea, ← eps (α := α)] at hh
        rw [← eps (α := α), hh]
        exact sound_orElse (sound_orElse (sound_eqv _ _) (hB _ _)) (hC _ _ _ _)
      · rename_i h4
        rw [ea, eb, rec_cat_cat n2 (fun h => h4 (Correct.eps_inj h))]
        exact hC _ _ _ _
  · rename_i r1 r2 hx hy
    rw [hx] at ea
    rw [hy] at eb
    change eo a = cat (eo r1) (eo r2) at ea
    change ∀ x y, eo b ≠ cat x y at eb
    rw [ea]
    classical
    simp only [Ops.same_iff]
    split
    · rename_i h2; subst r2
      rw [eps, rec_emp hb (fun x => eb x _)]
      exact sound_orElse (sound_eqv _ _) (hB _ _)
    · rename_i h2'
      refine sound_nonStuck fun h1 => sound_nonStuck fun h2 => ?_
      rw [rec_long_false h1 h2 hb (fun e => h2' (Correct.eps_inj e)) eb]
      exact sound_ret _
  · rename_i r3 r4 hx hy
    rw [hx] at ea
    rw [hy] at eb
    change ∀ x y, eo a ≠ cat x y at ea
    change eo b = cat (eo r3) (eo r4) at eb
    rw [eb]
    classical
    simp only [Ops.same_iff]
    split
    · rename_i h4; subst r4
      rw [eps, rec_any_emp ha ea]
      exact sound_orElse (sound_eqv _ _) (hB _ _)
    · rename_i h4
      rw [rec_false ha (by simp [cat]) (fun x => ea x _) _ (fun x y _ _ h => (ea x y h).elim)
        (fun x y h => (ea x y h).elim)]
      · exact sound_ret _
      · intro x hx
        simp only [cat, Term.Apply.injEq] at hx
        exact h4 (Correct.eps_inj hx.2)
  · rename_i hx hy
    rw [hx] at ea
    rw [hy] at eb
    change ∀ x y, eo a ≠ cat x y at ea
    change ∀ x y, eo b ≠ cat x y at eb
    rw [rec_false ha hb (fun x => ea x _) (fun x => eb x _) (fun x y _ _ h => (ea x y h).elim)
        (fun x y h => (ea x y h).elim)]
    exact sound_ret _

theorem sound_twice {x : M α} {t u : Term} (h : Sound x (__eo_ite t (.Boolean true) u)) :
    Sound x (__eo_ite t (.Boolean true) (__eo_ite t (.Boolean true) u)) := by
  refine h.eq ?_
  by_cases h1 : t = .Boolean true
  · subst h1; simp [ite_true]
  · by_cases h2 : t = .Boolean false
    · subst h2; simp [ite_false]
    · simp [__eo_ite, native_ite, native_teq, h1, h2]

theorem sound_concat {n : Nat} (hn : AllSound α n) (r1 r2 r3 r4 : α) :
    Sound (concatF (n + 1) r1 r2 r3 r4) (__str_re_includes_concat (eo r1) (eo r2) (eo r3) (eo r4)) := by
  obtain ⟨hR, -, -, hB, -⟩ := hn
  rw [concatF]
  refine sound_nonStuck fun h1 => sound_nonStuck fun h2 => sound_nonStuck fun h3 => sound_nonStuck fun h4 => ?_
  rw [concat_eq h1 h2 h3 h4, ← Correct.concat, ← Correct.concat, ← Correct.all (α := α)]
  exact sound_orElse (sound_andThen (sound_orElse (sound_eqv _ _) (hB _ _)) (sound_orElse (sound_eqv _ _) (hR _ _)))
    (sound_orElse (sound_andThen (sound_answer (wildcard _)) (sound_twice (sound_orElse (sound_eqv _ _) (hR _ _))))
      (sound_tf (sound_andThen (sound_eqv _ _) (sound_orElse (sound_eqv _ _) (hR _ _)))))

theorem sound_base {n : Nat} (hn : AllSound α n) (a b : α) :
    Sound (baseF (n + 1) a b) (__str_re_includes_base_rec (eo a) (eo b)) := by
  obtain ⟨-, -, -, -, hU, hI, hS⟩ := hn
  rw [baseF]
  refine sound_nonStuck fun ha => sound_nonStuck fun hb => ?_
  have e := Correct.base a b ha hb
  cases h : leaf a b <;> rw [h, LeafOk] at e
  · exact sound_answer e
  · rw [e]; exact fun _ hc => ⟨by rintro _ h; cases h; rfl, hc⟩
  · rw [e]
    exact sound_orElse (sound_eqTrue (hU _ _)) (sound_orElse (sound_eqTrue (hI _ _)) (sound_tf (sound_eqTrue (hS _ _))))

theorem sound_union {n : Nat} (hn : AllSound α n) (a b : α) :
    Sound (unionF (n + 1) a b) (__str_re_includes_lhs_union (eo a) (eo b)) := by
  obtain ⟨hR, -, -, -, hU, -⟩ := hn
  rw [unionF]
  refine sound_nonStuck fun ha => sound_nonStuck fun hb => ?_
  have e := Correct.split .union a
  split
  · rename_i l r h
    rw [h] at e
    change eo a = .Apply (.Apply (.UOp .re_union) (eo l)) (eo r) at e
    rw [e, __str_re_includes_lhs_union.eq_3 _ _ _ hb]
    exact sound_orElse (sound_orElse (sound_eqv _ _) (hR _ _)) (hU _ _)
  · rename_i h
    cases hx : split? .union a with
    | some p => exact (h p.1 p.2 hx).elim
    | none =>
      rw [hx] at e
      rw [__str_re_includes_lhs_union.eq_4 _ _ ha e hb]
      exact sound_ret _

theorem sound_inter {n : Nat} (hn : AllSound α n) (a b : α) :
    Sound (interF (n + 1) a b) (__str_re_includes_rhs_inter (eo a) (eo b)) := by
  obtain ⟨hR, -, -, -, -, hI, -⟩ := hn
  rw [interF]
  refine sound_nonStuck fun ha => sound_nonStuck fun hb => ?_
  have e := Correct.split .inter b
  split
  · rename_i l r h
    rw [h] at e
    change eo b = .Apply (.Apply (.UOp .re_inter) (eo l)) (eo r) at e
    rw [e, __str_re_includes_rhs_inter.eq_3 _ _ _ ha]
    exact sound_orElse (sound_orElse (sound_eqv _ _) (hR _ _)) (hI _ _)
  · rename_i h
    cases hx : split? .inter b with
    | some p => exact (h p.1 p.2 hx).elim
    | none =>
      rw [hx] at e
      rw [__str_re_includes_rhs_inter.eq_4 _ _ ha hb e]
      exact sound_ret _

theorem sound_star {n : Nat} (hn : AllSound α n) (a b : α) :
    Sound (starF (n + 1) a b) (__str_re_includes_lhs_star (eo a) (eo b)) := by
  obtain ⟨hR, -⟩ := hn
  rw [starF]
  refine sound_nonStuck fun ha => sound_nonStuck fun hb => ?_
  have e := Correct.body a
  split
  · rename_i r h
    rw [h] at e
    change eo a = .Apply (.UOp .re_mult) (eo r) at e
    rw [e]
    classical
    simp only [Ops.same_iff]
    split
    · rename_i hr
      rw [hr, Correct.one, cat, emp, __str_re_includes_lhs_star.eq_3 _ hb]
      exact sound_ret _
    · rename_i hr
      have hn : eo r ≠ cat (.UOp .re_allchar) emp := fun h => hr (Correct.one_inj h)
      have e' := Correct.body b
      split
      · rename_i s hs
        rw [hs] at e'
        change eo b = .Apply (.UOp .re_mult) (eo s) at e'
        rw [e', __str_re_includes_lhs_star.eq_4 _ _ hn]
        exact sound_orElse (sound_eqv _ _) (hR _ _)
      · rename_i hs
        rw [hs] at e'
        rw [__str_re_includes_lhs_star.eq_5 _ _ hn hb e']
        exact sound_orElse (sound_eqv _ _) (hR _ _)
  · rename_i h
    cases hx : body? a with
    | some p => exact (h p hx).elim
    | none =>
      rw [hx] at e
      rw [__str_re_includes_lhs_star.eq_6 _ _ ha (e _) e hb (fun x _ h => (e x h).elim)]
      exact sound_ret _

theorem allSound (α : Type) [Ops α] [Correct α] : ∀ n, AllSound α n
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> first
      | (rw [recF]; exact sound_none _)
      | (rw [recBody]; exact sound_none _)
      | (rw [concatF]; exact sound_none _)
      | (rw [baseF]; exact sound_none _)
      | (rw [unionF]; exact sound_none _)
      | (rw [interF]; exact sound_none _)
      | (rw [starF]; exact sound_none _)
  | n + 1 =>
    have hn := allSound α n
    ⟨fun a b => sound_memo (hn.2.1 a b), sound_body hn, sound_concat hn, sound_base hn, sound_union hn,
      sound_inter hn, sound_star hn⟩

theorem search_sound {a b : α} (h : search a b = some true) :
    __eo_ite (__eo_eq (eo a) (eo b)) (.Boolean true) (__str_re_includes_rec (eo a) (eo b)) = .Boolean true := by
  obtain ⟨v, hv, he⟩ := Option.map_eq_some_iff.mp h
  have e := (sound_orElse (sound_eqv _ _) ((allSound α fuel).1 a b) {} good_empty).1 v hv
  rcases v with (_ | _) | _ <;> first | exact e | contradiction

theorem includes_sound [LogosFacts] {a b : Node} (h : includes a b = true) :
    __eo_ite (__eo_eq (__re_flatten (.Boolean true) a.toEo) (__re_flatten (.Boolean true) b.toEo)) (.Boolean true)
      (__str_re_includes_rec (__re_flatten (.Boolean true) a.toEo) (__re_flatten (.Boolean true) b.toEo)) =
        .Boolean true := by
  unfold includes at h
  split at h
  · rename_i v hv
    subst v
    simp only [nodeSearch, bind, Option.bind_eq_some_iff] at hv
    obtain ⟨r, hr, s, hs, h⟩ := hv
    rw [flatSound hr, flatSound hs]
    exact search_sound h
  · simp only [Profile.time, beq_iff_eq] at h
    exact search_sound h

/-! ## The steps -/

open Template LenConcat

/-- The rules' programs, on an inclusion. -/
theorem prog_inter [LogosFacts] {r s : Node} (h : includes s r = true) :
    let F := eoApp2 .eq (eoApp2 .re_inter r.toEo (eoApp2 .re_inter (.Apply (.UOp .re_comp) s.toEo) (.UOp .re_all))) (.UOp .re_none)
    __eo_prog_re_inter_inclusion F = F := by
  have := includes_sound h
  simp only [eoApp2, __eo_prog_re_inter_inclusion]
  rw [this, requires_true]

theorem prog_union [LogosFacts] {r s : Node} (h : includes r s = true) :
    let F := eoApp2 .eq (eoApp2 .re_union r.toEo (eoApp2 .re_union (.Apply (.UOp .re_comp) s.toEo) (.UOp .re_none)))
      (.Apply (.UOp .re_mult) (.UOp .re_allchar))
    __eo_prog_re_union_inclusion F = F := by
  have := includes_sound h
  simp only [eoApp2, __eo_prog_re_union_inclusion]
  rw [this, requires_true]

theorem toEo_comp (a : Node) : (Node.mkNode .REGEXP_COMPLEMENT #[a]).toEo = .Apply (.UOp .re_comp) a.toEo :=
  toEo_spine1 rfl a

theorem toEo_inter (r s : Node) : (node true r s).toEo =
    eoApp2 .re_inter r.toEo (eoApp2 .re_inter (.Apply (.UOp .re_comp) s.toEo) (.UOp .re_all)) := by
  show (Node.app (.kind .REGEXP_INTER) _).toEo = _
  rw [Node.toEo_app, ← toEo_comp]; rfl

theorem toEo_union (r s : Node) : (node false r s).toEo =
    eoApp2 .re_union r.toEo (eoApp2 .re_union (.Apply (.UOp .re_comp) s.toEo) (.UOp .re_none)) := by
  show (Node.app (.kind .REGEXP_UNION) _).toEo = _
  rw [Node.toEo_app, ← toEo_comp]; rfl

theorem toEo_result (inter : Bool) : (result inter).toEo =
    if inter then .UOp .re_none else .Apply (.UOp .re_mult) (.UOp .re_allchar) := by
  cases inter
  · show (Node.mkNode .REGEXP_STAR #[Node.mkNode .REGEXP_ALLCHAR #[]]).toEo = _
    rw [show (Node.mkNode .REGEXP_STAR #[Node.mkNode .REGEXP_ALLCHAR #[]]).toEo =
      .Apply (.UOp .re_mult) (Node.mkNode .REGEXP_ALLCHAR #[]).toEo from toEo_spine1 rfl _]
    rw [Node.mkNode, Node.toEo_app]; rfl
  · show (Node.mkNode .REGEXP_NONE #[]).toEo = _
    rw [Node.mkNode, Node.toEo_app]; rfl

end ReIncl

open ReIncl Template in
/-- **An inclusion step is a CPC step.** -/
theorem reIncl_provesEq [LogosFacts] {inter : Bool} {r s n m : Node} (h : ReIncl.Ok inter r s n m) :
    ProvesEq ((StaticProc.reIncl inter r s).cmds n m) n m := by
  obtain ⟨rfl, rfl, hty, hi⟩ := h
  have hty' : __smtx_typeof (__eo_to_smt (eqFormula (node inter r s) (result inter))) = SmtType.Bool := by
    rw [← toEo_eq]; exact Node.checkedBool_sound hty
  have ht : eoHasSmtTranslation (eqFormula (node inter r s) (result inter)) := by
    rw [eoHasSmtTranslation, hty']; simp
  cases inter
  · refine provesEq_one (r := .re_union_inclusion) (Telos.cmdTranslationOk_of_args ⟨ht, trivial⟩) ?_ hty'
    show __eo_prog_re_union_inclusion (eqFormula _ _) = _
    rw [eqFormula, toEo_union, toEo_result]
    exact prog_union (r := r) (s := s) hi
  · refine provesEq_one (r := .re_inter_inclusion) (Telos.cmdTranslationOk_of_args ⟨ht, trivial⟩) ?_ hty'
    show __eo_prog_re_inter_inclusion (eqFormula _ _) = _
    rw [eqFormula, toEo_inter, toEo_result]
    exact prog_inter (r := r) (s := s) hi

end Telos
