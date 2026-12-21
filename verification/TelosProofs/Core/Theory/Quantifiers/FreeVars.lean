import TelosProofs.Core.Node.CheckedTypeSound
import Telos.Core.Theory.Quantifiers.FreeVars
import TelosProofs.Core.Theory.Quantifiers.BinderList

/-! A successful node scan gives Logos's negative occurrence result, and in the
empty scope, Logos's closedness (`closed_sound`). -/

open Eo Smtm SmtEval

namespace Telos.QuantFreeVars

open Node AciProof QuantBinderProof

/-- The proof interprets a native key as a CPC sort. -/
def keySort : Option TypeNode → Term
  | none => .Stuck
  | some T => T.toEo

/-- The CPC variables that the scanner is checking for. -/
def Targets (vars : Std.HashSet BinderKey) (vs : List Term) : Prop :=
  ∀ v ∈ vs, ∃ x : String, ∃ T : Option TypeNode,
    vars.contains ⟨x, T⟩ = true ∧ v = .Var (.String (native_string_lit x)) (keySort T)

def TargetsExcept (vars localVars : Std.HashSet BinderKey) (vs : List Term) : Prop :=
  ∀ v ∈ vs, ∃ x : String, ∃ T : Option TypeNode, vars.contains ⟨x, T⟩ = true ∧
    localVars.contains ⟨x, T⟩ = false ∧ v = .Var (.String (native_string_lit x)) (keySort T)

private theorem Targets.withoutExceptions {vars vs} (h : Targets vars vs) :
    TargetsExcept vars {} vs := by
  intro v hv
  obtain ⟨x, T, hx, rfl⟩ := h v hv
  exact ⟨x, T, hx, by simp, rfl⟩

structure Atom (t : Term) : Prop where
  head : t ≠ .__eo_List_cons
  app : ∀ f a, t ≠ .Apply f a
  var : ∀ s T, t ≠ .Var s T
  closed : ∀ bs : List Term, (∀ v ∈ bs, v ≠ .Stuck) → __is_closed_rec t (eoList bs) = .Boolean true

/-- Not the operator of a binder that Logos's `__eo_is_closed_rec` knows. -/
def NotBinder (q : UserOp) : Prop := q ≠ .lambda ∧ q ≠ .forall ∧ q ≠ .exists

/-- What Logos's closedness (`__eo_is_closed_rec`) needs of an atom: it is
closed in any scope, and no binder's operator. -/
structure EoAtom (t : Term) : Prop where
  eoClosed : ∀ bs : List Term, (∀ v ∈ bs, v ≠ .Stuck) →
    __eo_is_closed_rec t (eoList bs) = .Boolean true
  notBinder : ∀ q, t = .UOp q → NotBinder q

/-- The translated forms which the node scan visits. A binder carries a list
directly, so the scan has no need to descend into its declarations. The
arguments of a `UOp2` or a `UOp3` term (a quantifier skolem's, a regular
expression unfolding's, the indices of an indexed operator) are closed. -/
inductive Clean : Scope → Term → Prop
  | atom {names t} (h : Atom t) (he : EoAtom t) : Clean names t
  | var {names} (x : String) (T : Option TypeNode) (h : names.accepts ⟨x, T⟩ = true) :
      Clean names (.Var (.String (native_string_lit x)) (keySort T))
  | app {names f a} (hf : Clean names f) (ha : Clean names a) : Clean names (.Apply f a)
  | binder {names} (q : UserOp) (hq : q = .forall ∨ q = .exists) (vs : List Node)
      (hv : ∀ v ∈ vs, isBoundVar v = true)
      {body : Term} (hb : Clean (names.bind vs) body) :
      Clean names (eoApp2 q (eoList (vs.map Node.toEo)) body)
  | uop1 {names x} (u : UserOp1) (hx : Clean names x) : Clean names (.UOp1 u x)
  | uop2 {names x y} (u : UserOp2) (hx : Clean (.bound {}) x) (hy : Clean (.bound {}) y) :
      Clean names (.UOp2 u x y)
  | uop3 {names x y z} (u : UserOp3) (hx : Clean (.bound {}) x) (hy : Clean (.bound {}) y)
      (hz : Clean (.bound {}) z) : Clean names (.UOp3 u x y z)

/-- Logos's closedness of a term that is no variable, application, `UOp1/2/3`
term or `Stuck`: its default case. -/
private theorem eoClosedLeaf {t : Term} (hs : t ≠ .Stuck) (ha : ∀ f a, t ≠ .Apply f a)
    (hv : ∀ s T, t ≠ .Var s T) (h1 : ∀ u x, t ≠ .UOp1 u x) (h2 : ∀ u x y, t ≠ .UOp2 u x y)
    (h3 : ∀ u x y z, t ≠ .UOp3 u x y z) (bs : List Term) :
    __eo_is_closed_rec t (eoList bs) = .Boolean true :=
  __eo_is_closed_rec.eq_12 _ _ hs (fun _ _ he => ha _ _ he) (fun _ _ he => ha _ _ he)
    (fun _ _ he => ha _ _ he) (fun _ _ he => ha _ _ he) (fun _ _ he => h1 _ _ he)
    (fun _ _ _ he => h2 _ _ _ he) (fun _ _ _ _ he => h3 _ _ _ _ he) (eoList_ne _)
    (fun _ _ he _ => hv _ _ he) (fun _ _ _ _ he _ => hv _ _ he)

/-- A leaf term, closed for both checks by their default cases. -/
local macro "leaf" : tactic =>
  `(tactic| exact Clean.atom ⟨by simp; done, by simp; done, by simp; done,
      by intro bs _; cases bs <;> rfl⟩
    ⟨by intro bs _; (apply eoClosedLeaf <;> simp); done, by simp [NotBinder]; done⟩)

private theorem Clean.uop {names} (op : UserOp) (h : NotBinder op) : Clean names (.UOp op) :=
  .atom ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩
    ⟨by intro bs _; apply eoClosedLeaf <;> simp, fun q he => by cases he; exact h⟩

structure Shape (t : Term) : Prop where
  head : t ≠ .__eo_List_cons
  consHead : ∀ a, t ≠ .Apply .__eo_List_cons a
  list : ∀ a as, t ≠ .Apply (.Apply .__eo_List_cons a) as
  binder : ∀ q a as, t ≠ .Apply q (.Apply (.Apply .__eo_List_cons a) as)

theorem Atom.shape {t} (h : Atom t) : Shape t :=
  ⟨h.head, h.app _, fun _ _ => h.app _ _, fun _ _ _ => h.app _ _⟩

theorem Atom.neStuck {t} (h : Atom t) : t ≠ .Stuck := by
  intro he
  have hc := h.closed [] (by simp)
  rw [he] at hc
  cases hc

theorem Clean.shape {names t} (h : Clean names t) : Shape t := by
  induction h with
  | atom h => exact h.shape
  | var | uop1 | uop2 | uop3 => exact ⟨by simp, by simp, by simp, by simp⟩
  | app _ _ hf ha =>
    exact ⟨by simp, fun _ e => hf.head (Term.Apply.inj e).1,
      fun _ _ e => hf.consHead _ (Term.Apply.inj e).1,
      fun _ _ _ e => ha.list _ _ (Term.Apply.inj e).2⟩
  | binder q _ vs hv _ hb =>
    refine ⟨by simp [eoApp2], by simp [eoApp2], by simp [eoApp2], fun _ _ _ e => ?_⟩
    exact hb.list _ _ (Term.Apply.inj e).2

theorem stringLit_inj {x y : String} (h : native_string_lit x = native_string_lit y) : x = y := by
  apply String.toList_inj.mp
  unfold native_string_lit at h
  exact (List.map_inj_right (fun _ _ he => Char.toNat_inj.mp he)).mp h

private theorem type_ne_char (T : TypeNode) : T.toEo ≠ .UOp .Char := by
  cases T <;> simp [TypeNode.toEo]

/-- Native binder keys distinguish exactly the same sorts as CPC variables. -/
theorem sort_inj (T U : TypeNode) : T.toEo = U.toEo ↔ T = U := by
  have names (x y : String) : native_string_lit x = native_string_lit y ↔ x = y :=
    ⟨stringLit_inj, fun e => e ▸ rfl⟩
  revert U
  apply TypeNode.rec
      (motive_1 := fun T => ∀ U : TypeNode, T.toEo = U.toEo ↔ T = U)
      (motive_2 := fun d => ∀ e : DtDecl, d.toEo = e.toEo ↔ d = e)
      (motive_3 := fun d => ∀ e : Dt, d.toEo = e.toEo ↔ d = e)
      (motive_4 := fun c => ∀ e : DtCons, c.toEo = e.toEo ↔ c = e)
      (t := T)
  all_goals
    intros
    rename_i rhs
    cases rhs <;> simp [TypeNode.toEo, DtDecl.toEo, Dt.toEo, DtCons.toEo, type_ne_char, *]
  exact (type_ne_char _).symm

theorem keySort_inj {T U : Option TypeNode} (h : keySort T = keySort U) : T = U := by
  have hne (t : TypeNode) : t.toEo ≠ .Stuck := by cases t <;> simp [TypeNode.toEo]
  cases T <;> cases U <;> simp [keySort, sort_inj, hne] at h ⊢
  · exact False.elim ((hne _).symm h)
  · exact h

theorem findMissing {v : Term} (hv : v ≠ .Stuck) (vs : List Term)
    (h : ∀ w ∈ vs, w ≠ .Stuck ∧ v ≠ w) (i : Int) :
    __eo_list_find_rec (eoList vs) v (.Numeral i) = .Numeral (-1) := by
  induction vs generalizing i with
  | nil => exact __eo_list_find_rec.eq_5 _ _ _ (by simp [eoList]) (by simp [eoList]) hv (by simp)
  | cons w vs ih =>
    have hw := h w (by simp)
    rw [eoList, __eo_list_find_rec.eq_4 _ _ _ _ _ hv (by simp),
      eo_eq hw.1 hv, decide_eq_false hw.2, eo_ite_false]
    exact ih (fun u hu => h u (by simp [hu])) _

theorem findPresent {v : Term} (hv : v ≠ .Stuck) (vs : List Term)
    (h : ∀ w ∈ vs, w ≠ .Stuck) (hm : v ∈ vs) (i : Int) (hi : 0 ≤ i) :
    ∃ j : Int, 0 ≤ j ∧ __eo_list_find_rec (eoList vs) v (.Numeral i) = .Numeral j := by
  induction vs generalizing i with
  | nil => simp at hm
  | cons w vs ih =>
    rw [eoList, __eo_list_find_rec.eq_4 _ _ _ _ _ hv (by simp), eo_eq (h w (by simp)) hv]
    by_cases he : v = w
    · rw [decide_eq_true he, eo_ite_true]
      exact ⟨i, hi, rfl⟩
    · rw [decide_eq_false he, eo_ite_false]
      exact ih (fun t ht => h t (by simp [ht])) (by simpa [he] using hm) (i + 1) (by omega)

private def InScope (keys : Std.HashSet BinderKey) (vs : List Term) : Prop :=
  ∀ k, keys.contains k = true →
    Term.Var (.String (native_string_lit k.name)) (keySort k.sort) ∈ vs

theorem boundTerm {v : Node} (h : isBoundVar v = true) :
    v.toEo = .Var (.String (native_string_lit (binderKey v).name)) (keySort (binderKey v).sort) := by
  cases v <;> simp_all [isBoundVar]
  rw [Node.toEo]
  rfl

theorem binderTargets {vs : List Node} (h : ∀ v ∈ vs, isBoundVar v = true) :
    Targets (Std.HashSet.ofList (vs.map binderKey)) (vs.map Node.toEo) := by
  intro t ht
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
  refine ⟨(binderKey v).name, (binderKey v).sort, ?_, boundTerm (h v hv)⟩
  change (Std.HashSet.ofList (vs.map binderKey)).contains (binderKey v) = true
  rw [Std.HashSet.contains_ofList, List.contains_eq_mem, decide_eq_true_eq]
  exact List.mem_map_of_mem hv

theorem boundNeStuck {x : Node} (h : isBoundVar x = true) : x.toEo ≠ .Stuck := by
  rw [boundTerm h]
  simp

private theorem inScopeBind {keys vs} {bs : List Node} (hs : InScope keys vs)
    (hb : ∀ v ∈ bs, isBoundVar v = true) :
    InScope (keys ∪ Std.HashSet.ofList (bs.map binderKey)) (bs.map Node.toEo ++ vs) := by
  intro k hk
  simp only [Std.HashSet.contains_union, Bool.or_eq_true] at hk
  rcases hk with hk | hk
  · exact List.mem_append_right _ (hs k hk)
  · simp only [Std.HashSet.contains_ofList, List.contains_iff_mem] at hk
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hk
    exact List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, boundTerm (hb v hv)⟩)

private theorem Clean.closed {names t} (h : Clean names t) {keys}
    (hm : names = .bound keys) (vs : List Term) (hs : InScope keys vs)
    (hn : ∀ v ∈ vs, v ≠ .Stuck) : __is_closed_rec t (eoList vs) = .Boolean true := by
  induction h generalizing keys vs with
  | atom ha => exact ha.closed vs hn
  | uop1 => cases vs <;> rfl
  | uop2 u _ _ ihx =>
    cases u
    case _at_quantifiers_skolemize =>
      rw [__is_closed_rec.eq_6 _ _ _ (eoList_ne _)]
      exact ihx rfl vs (fun k hk => by simp at hk) hn
    all_goals cases vs <;> rfl
  | uop3 u _ _ _ ihx ihy =>
    cases u
    case _at_re_unfold_pos_component =>
      rw [__is_closed_rec.eq_7 _ _ _ _ (eoList_ne _), ihx rfl vs (fun k hk => by simp at hk) hn,
        ihy rfl vs (fun k hk => by simp at hk) hn]
      rfl
    all_goals cases vs <;> rfl
  | var x T hx =>
    have hx' : keys.contains ⟨x, T⟩ = true := by simpa [hm, Scope.accepts] using hx
    obtain ⟨j, hj, hfind⟩ := findPresent (by simp) vs hn (hs _ hx') 0 (by decide)
    rw [__is_closed_rec.eq_5 _ _ _ (eoList_ne _), __eo_list_find, isList, requires_true, hfind]
    simp [__eo_is_neg, native_zlt, __eo_not, native_not, Int.not_lt.mpr hj]
  | app hf ha ihf iha =>
    rw [__is_closed_rec.eq_4 _ _ _ hf.shape.binder (eoList_ne _), ihf hm vs hs hn, iha hm vs hs hn]
    rfl
  | @binder mode q _ bs hbs _ hb ih =>
    have hk : mode.bind bs = .bound (keys ∪ Std.HashSet.ofList (bs.map binderKey)) := by rw [hm]; rfl
    have hb' : ∀ v ∈ bs.map Node.toEo, v ≠ .Stuck := by
      intro v hv
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
      rw [boundTerm (hbs b hb)]
      simp
    have hb'' := ih hk (bs.map Node.toEo ++ vs) (inScopeBind hs hbs)
      (fun v hv => (List.mem_append.mp hv).elim (hb' v) (hn v))
    cases bs with
    | nil =>
      have pref : Shape (.Apply (.UOp q) Term.__eo_List_nil) := ⟨by simp, by simp, by simp, by simp⟩
      rw [eoApp2, List.map_nil, eoList, __is_closed_rec.eq_4 _ _ _ pref.binder (eoList_ne _),
        __is_closed_rec.eq_4 _ _ _
          (show Shape (.UOp q) from ⟨by simp, by simp, by simp, by simp⟩).binder (eoList_ne _)]
      simp only [List.map_nil, List.nil_append] at hb''
      rw [hb'']
      cases vs <;> rfl
    | cons b bs =>
      rw [eoApp2, List.map_cons, eoList, __is_closed_rec.eq_3 _ _ _ _ _ (eoList_ne _)]
      change __eo_and _ (__is_closed_rec _
        (__eo_list_concat .__eo_List_cons (eoList ((b :: bs).map Node.toEo)) (eoList vs))) = _
      rw [concatBinders, hb'']
      cases vs <;> rfl

private theorem noFreeBinder (q : UserOp) (bs : List Node) {body : Term} {vs scope : List Term}
    (hb : __contains_atomic_term_list_free_rec body (eoList vs)
      (eoList (bs.map Node.toEo ++ scope)) = .Boolean false) :
    __contains_atomic_term_list_free_rec (eoApp2 q (eoList (bs.map Node.toEo)) body)
      (eoList vs) (eoList scope) = .Boolean false := by
  cases bs with
  | nil =>
    have pref : Shape (.Apply (.UOp q) Term.__eo_List_nil) := ⟨by simp, by simp, by simp, by simp⟩
    simp only [List.map_nil, List.nil_append] at hb
    rw [eoApp2, List.map_nil, eoList, __contains_atomic_term_list_free_rec.eq_5 _ _ _ _ pref.binder
      (eoList_ne _) (eoList_ne _), hb]
    rw [__contains_atomic_term_list_free_rec.eq_5 _ _ _ _
      (show Shape (.UOp q) from ⟨by simp, by simp, by simp, by simp⟩).binder
      (eoList_ne _) (eoList_ne _)]
    rw [__contains_atomic_term_list_free_rec.eq_7 (Term.UOp q) _ _ (by simp) (by simp)
      (by simp) (by simp) (eoList_ne _) (eoList_ne _)]
    rw [__contains_atomic_term_list_free_rec.eq_7 Term.__eo_List_nil _ _ (by simp) (by simp)
      (by simp) (by simp) (eoList_ne _) (eoList_ne _)]
    rfl
  | cons b bs =>
    rw [eoApp2, List.map_cons, eoList,
      __contains_atomic_term_list_free_rec.eq_4 _ _ _ _ _ _ (eoList_ne _) (eoList_ne _)]
    change __contains_atomic_term_list_free_rec _ _
      (__eo_list_concat .__eo_List_cons (eoList ((b :: bs).map Node.toEo)) (eoList scope)) = _
    rw [concatBinders, hb]

private theorem Clean.sound {names t} (h : Clean names t) {vars localVars vs}
    (hm : names = .excluding vars localVars) (hv : TargetsExcept vars localVars vs) (scope : List Term) :
    __contains_atomic_term_list_free_rec t (eoList vs) (eoList scope) = .Boolean false := by
  induction h generalizing scope with
  | @atom mode t ha _ =>
    rw [__contains_atomic_term_list_free_rec.eq_7 _ _ _ ha.neStuck (fun _ _ _ _ => ha.app _ _) ha.app ha.var
      (eoList_ne _) (eoList_ne _)]
    change __eo_requires (__is_closed_rec t (eoList [])) _ _ = _
    rw [ha.closed [] (by simp), requires_true]
  | var x T hx =>
    rw [__contains_atomic_term_list_free_rec.eq_6 _ _ _ _ (eoList_ne _) (eoList_ne _),
      __eo_list_find, isList, requires_true, findMissing (by simp)]
    · rfl
    intro v hmem
    obtain ⟨y, U, hy, hlocal, rfl⟩ := hv _ hmem
    refine ⟨by simp, fun e => ?_⟩
    obtain rfl := stringLit_inj (Term.String.inj (Term.Var.inj e).1)
    obtain rfl := keySort_inj (Term.Var.inj e).2
    simp [hm, Scope.accepts, hy, hlocal] at hx
  | app hf _ ihf iha =>
    rw [__contains_atomic_term_list_free_rec.eq_5 _ _ _ _ hf.shape.binder (eoList_ne _) (eoList_ne _),
      ihf hm, eo_ite_false, iha hm]
  | @binder mode q _ binds _ _ hb ih =>
    have he : mode.bind binds = .excluding vars localVars := by rw [hm]; rfl
    exact noFreeBinder q binds (ih he _)
  | uop1 u x =>
    rw [__contains_atomic_term_list_free_rec.eq_7 _ _ _ (by simp) (by simp) (by simp) (by simp)
      (eoList_ne _) (eoList_ne _)]
    change __eo_requires (__is_closed_rec _ (eoList [])) _ _ = _
    rw [show __is_closed_rec (.UOp1 u _) (eoList []) = .Boolean true from rfl, requires_true]
  | @uop2 mode x y u hx hy =>
    rw [__contains_atomic_term_list_free_rec.eq_7 _ _ _ (by simp) (by simp) (by simp) (by simp)
      (eoList_ne _) (eoList_ne _)]
    change __eo_requires (__is_closed_rec _ (eoList [])) _ _ = _
    rw [(Clean.uop2 (names := .bound {}) u hx hy).closed rfl [] (by simp [InScope]) (by simp),
      requires_true]
  | @uop3 mode x y z u hx hy hz =>
    rw [__contains_atomic_term_list_free_rec.eq_7 _ _ _ (by simp) (by simp) (by simp) (by simp)
      (eoList_ne _) (eoList_ne _)]
    change __eo_requires (__is_closed_rec _ (eoList [])) _ _ = _
    rw [(Clean.uop3 (names := .bound {}) u hx hy hz).closed rfl [] (by simp [InScope]) (by simp),
      requires_true]

/-- No target variable occurs free after a successful scan. Under a binder the
occurrence check can find a target, but it also finds it in the scope. -/
private theorem Clean.noFree {names t} (h : Clean names t) {keys vars vs}
    (hm : names = .bound keys ∨ names = .avoiding vars keys) (hv : Targets vars vs)
    (scope : List Term) (hs : InScope keys scope) (hn : ∀ v ∈ scope, v ≠ .Stuck) :
    __contains_atomic_term_list_free_rec t (eoList vs) (eoList scope) = .Boolean false := by
  induction h generalizing keys scope with
  | atom a e => exact (Clean.atom a e).sound rfl hv.withoutExceptions scope
  | uop2 u a b => exact (Clean.uop2 u a b).sound rfl hv.withoutExceptions scope
  | uop3 u a b c => exact (Clean.uop3 u a b c).sound rfl hv.withoutExceptions scope
  | uop1 =>
    rw [__contains_atomic_term_list_free_rec.eq_7 _ _ _ (by simp) (by simp) (by simp) (by simp)
      (eoList_ne _) (eoList_ne _)]
    change __eo_requires (__is_closed_rec _ (eoList [])) _ _ = _
    rw [show __is_closed_rec (.UOp1 _ _) (eoList []) = .Boolean true from rfl, requires_true]
  | var x T hx =>
    have hvs : ∀ v ∈ vs, v ≠ .Stuck := by
      intro v hmem
      obtain ⟨_, _, _, rfl⟩ := hv _ hmem
      simp
    rw [__contains_atomic_term_list_free_rec.eq_6 _ _ _ _ (eoList_ne _) (eoList_ne _),
      __eo_list_find, isList, requires_true]
    by_cases ht : Term.Var (.String (native_string_lit x)) (keySort T) ∈ vs
    · have hk : keys.contains ⟨x, T⟩ = true := by
        obtain ⟨y, U, hy, e⟩ := hv _ ht
        obtain rfl := stringLit_inj (Term.String.inj (Term.Var.inj e).1)
        obtain rfl := keySort_inj (Term.Var.inj e).2
        rcases hm with hm | hm <;> simpa [hm, Scope.accepts, hy] using hx
      obtain ⟨i, hi, hf⟩ := findPresent (by simp) vs hvs ht 0 (by decide)
      obtain ⟨j, hj, hg⟩ := findPresent (by simp) scope hn (hs _ hk) 0 (by decide)
      rw [hf, __eo_list_find, isList, requires_true, hg]
      simp [__eo_is_neg, native_zlt, Int.not_lt.mpr hi, Int.not_lt.mpr hj, eo_ite_false]
    · rw [findMissing (v := .Var (.String (native_string_lit x)) (keySort T)) (by simp) vs
        (fun v hmem => ⟨hvs v hmem, fun e => ht (e ▸ hmem)⟩)]
      rfl
  | app hf _ ihf iha =>
    rw [__contains_atomic_term_list_free_rec.eq_5 _ _ _ _ hf.shape.binder (eoList_ne _) (eoList_ne _),
      ihf hm scope hs hn, eo_ite_false, iha hm scope hs hn]
  | @binder mode q _ bs hbs _ _ ih =>
    let next := keys ∪ Std.HashSet.ofList (bs.map binderKey)
    have hk : mode.bind bs = .bound next ∨ mode.bind bs = .avoiding vars next := by
      rcases hm with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hb := ih hk (bs.map Node.toEo ++ scope) (inScopeBind hs hbs) (by
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
        exact boundNeStuck (hbs v hv)
      · exact hn t ht)
    exact noFreeBinder q bs hb

private theorem Clean.headOp {names q us} (h : Clean names (.Apply (.UOp q) us)) : NotBinder q := by
  cases h with
  | atom ha _ => exact (ha.app _ _ rfl).elim
  | app hf _ =>
    cases hf with
    | atom _ he => exact he.notBinder q rfl

private theorem eoClosedVar {s T : Term} (vs : List Term) (hn : ∀ w ∈ vs, w ≠ .Stuck)
    (hm : Term.Var s T ∈ vs) : __eo_is_closed_rec (.Var s T) (eoList vs) = .Boolean true := by
  induction vs with
  | nil => simp at hm
  | cons w vs ih =>
    rw [eoList, __eo_is_closed_rec.eq_4, eo_eq (by simp) (hn w (by simp))]
    by_cases h : w = .Var s T
    · rw [decide_eq_true h, eo_ite_true]
    · rw [decide_eq_false h, eo_ite_false]
      exact ih (fun u hu => hn u (by simp [hu])) (by simpa [Ne.symm h] using hm)

/-- A clean term is closed (Logos's `__eo_is_closed_rec`) in a scope with the
variables that its scan accepts. -/
private theorem Clean.eoClosed {names t} (h : Clean names t) {keys}
    (hm : names = .bound keys) (vs : List Term) (hs : InScope keys vs)
    (hn : ∀ v ∈ vs, v ≠ .Stuck) : __eo_is_closed_rec t (eoList vs) = .Boolean true := by
  induction h generalizing keys vs with
  | atom _ he => exact he.eoClosed vs hn
  | var x T hx =>
    have hx' : keys.contains ⟨x, T⟩ = true := by simpa [hm, Scope.accepts] using hx
    exact eoClosedVar vs hn (hs _ hx')
  | @app mode f a hf _ ihf iha =>
    have nb (q : UserOp) (hq : ¬ NotBinder q) (us : Term) (he : f = .Apply (.UOp q) us) : False :=
      hq (Clean.headOp (he ▸ hf))
    rw [__eo_is_closed_rec.eq_8 _ _ _ (nb _ (by simp [NotBinder])) (nb _ (by simp [NotBinder]))
      (nb _ (by simp [NotBinder])) (eoList_ne _), ihf hm vs hs hn, iha hm vs hs hn]
    rfl
  | @binder mode q hq bs hbs _ hb ih =>
    have hk : mode.bind bs = .bound (keys ∪ Std.HashSet.ofList (bs.map binderKey)) := by rw [hm]; rfl
    have hb' : ∀ v ∈ bs.map Node.toEo ++ vs, v ≠ .Stuck := by
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
        rw [boundTerm (hbs b hb)]
        simp
      · exact hn v hv
    have hbody := ih hk (bs.map Node.toEo ++ vs) (inScopeBind hs hbs) hb'
    rcases hq with rfl | rfl
    · rw [eoApp2, __eo_is_closed_rec.eq_6 _ _ _ (eoList_ne _), concatBinders, hbody]
    · rw [eoApp2, __eo_is_closed_rec.eq_7 _ _ _ (eoList_ne _), concatBinders, hbody]
  | uop1 u _ ih => rw [__eo_is_closed_rec.eq_9 _ _ _ (eoList_ne _), ih hm vs hs hn]
  | uop2 u _ _ ihx ihy =>
    rw [__eo_is_closed_rec.eq_10 _ _ _ _ (eoList_ne _), ihx rfl vs (fun k hk => by simp at hk) hn,
      ihy rfl vs (fun k hk => by simp at hk) hn]
    rfl
  | uop3 u _ _ _ ihx ihy ihz =>
    rw [__eo_is_closed_rec.eq_11 _ _ _ _ _ (eoList_ne _), ihx rfl vs (fun k hk => by simp at hk) hn,
      ihy rfl vs (fun k hk => by simp at hk) hn, ihz rfl vs (fun k hk => by simp at hk) hn]
    rfl

/-- The CPC term of a `UOp2` term that the scan accepts is an atom for the
substitution and occurrence checks. -/
theorem Clean.uop2Atom {names u x y} (h : Clean names (.UOp2 u x y)) : Atom (.UOp2 u x y) := by
  cases h with
  | atom ha _ => exact ha
  | uop2 _ hx hy =>
    exact ⟨by simp, by simp, by simp, fun bs hb =>
      (Clean.uop2 (names := .bound {}) u hx hy).closed rfl bs (fun k hk => by simp at hk) hb⟩

theorem Clean.uop3Atom {names u x y z} (h : Clean names (.UOp3 u x y z)) : Atom (.UOp3 u x y z) := by
  cases h with
  | atom ha _ => exact ha
  | uop3 _ hx hy hz =>
    exact ⟨by simp, by simp, by simp, fun bs hb =>
      (Clean.uop3 (names := .bound {}) u hx hy hz).closed rfl bs (fun k hk => by simp at hk) hb⟩

private theorem Clean.fold {names f} (hf : Clean names f) (xs : List Term)
    (hx : ∀ x ∈ xs, Clean names x) : Clean names (xs.foldl Term.Apply f) := by
  induction xs generalizing f with
  | nil => exact hf
  | cons x xs ih =>
    exact ih (.app hf (hx x (by simp))) (fun y hy => hx y (by simp [hy]))

private theorem Clean.chain {names op e} (he : Clean names e) (hop : NotBinder op) (xs : List Term)
    (hx : ∀ x ∈ xs, Clean names x) : Clean names (eoRightAssocNil op e xs) := by
  induction xs with
  | nil => exact he
  | cons x xs ih =>
    exact .app (.app (.uop op hop) (hx x (by simp))) (ih (fun y hy => hx y (by simp [hy])))

private theorem cleanType (names : Scope) (T : TypeNode) : Clean names T.toEo := by
  cases T <;> rw [TypeNode.toEo]
  all_goals repeat' first
    | exact Clean.uop _ (by simp [NotBinder])
    | apply Clean.app
    | apply cleanType names
  all_goals leaf

theorem constAtom {c} (h : constOk c = true) : Atom c.toEo := by
  cases c with
  | dtCons T _ | dtSel T _ _ =>
    cases T <;> simp [constOk] at h
    all_goals exact ⟨by simp [Const.toEo], by simp [Const.toEo],
      by simp [Const.toEo], by intro bs _; cases bs <;> rfl⟩
  | _ => exact ⟨by simp [Const.toEo], by simp [Const.toEo],
      by simp [Const.toEo], by intro bs _; cases bs <;> rfl⟩

theorem constClean {names c} (h : constOk c = true) : Clean names c.toEo := by
  have ha := constAtom h
  cases c with
  | emptySet T | emptySeq T => exact .uop1 _ (cleanType names _)
  | dtCons T _ | dtSel T _ _ =>
    cases T <;> simp [constOk] at h
    all_goals
      simp only [Const.toEo]
      exact .atom ha ⟨by intro bs _; apply eoClosedLeaf <;> simp, by simp⟩
  | _ =>
    simp only [Const.toEo]
    exact .atom ha ⟨by intro bs _; apply eoClosedLeaf <;> simp, by simp⟩

/-- Types for which the right-associated operator has a nil. -/
noncomputable def hasTypedNil : UserOp → SmtType → Bool
  | .plus, .Int | .plus, .Real | .mult, .Int | .mult, .Real => true
  -- the empty sequence, with the sequence's sort
  | .str_concat, T@(.Seq _) => (TypeNode.ofSmt T).isSome
  | .concat, .BitVec _ | .bvand, .BitVec _ | .bvor, .BitVec _ | .bvxor, .BitVec _
  | .bvadd, .BitVec _ | .bvmul, .BitVec _ => true
  | _, _ => false

/-- Local checks for applications with fixed heads. -/
noncomputable def shapeOk (cs : Array Node) : AppShape → Bool
  | .spine _ a => a.accepts cs.size
  | .rightAssocNil _ (.const _) => 2 ≤ cs.size
  | .rightAssocNil op .typed => 2 ≤ cs.size && hasTypedNil op (cs[0]?.map smtTypeF |>.getD .None)
  | .typedList _ => 2 ≤ cs.size && (TypeNode.ofSmt (cs[0]?.map smtTypeF |>.getD .None)).isSome
  | _ => false

theorem firstChecked_sound {cs : Array Node} {t : TypeNode} (ht : firstChecked cs = some t) :
    (cs[0]?.map smtTypeF).getD .None = t.asTy := by
  obtain ⟨x, hx, ht⟩ := Option.bind_eq_some_iff.mp ht
  simp [hx, checked_smtTypeF ht]

private theorem head_shape {k : Kind} {t : TypeNode} {cs : Array Node}
    (hk : acceptsHead k t = true) (ht : firstChecked cs = some t) (hs : 2 ≤ cs.size) :
    shapeOk cs k.eoShape = true := by
  have he := firstChecked_sound ht
  unfold acceptsHead at hk
  split at hk <;> try contradiction
  all_goals simp only [Kind.eoShape, shapeOk, he, hs, decide_true, Bool.true_and]
  all_goals first
    | rfl
    | (rw [(TypeNode.valid_sound _ hk).roundtrip]; rfl)
    | (have hr := (TypeNode.valid_sound _ hk).roundtrip
       rw [TypeNode.asTy] at hr
       rw [TypeNode.asTy, hasTypedNil, hr]; rfl)
    | (simp [TypeNode.asTy, hasTypedNil, TypeNode.ofSmt])

private theorem fixedArityOk_eq (k : Kind) (n : Nat) :
    fixedArityOk k n = (kindOp k).any (fun p => n == p.2) := by
  cases k <;> rfl

theorem kindOk_shape {k : Kind} {cs : Array Node} (h : kindOk k cs = true) :
    shapeOk cs k.eoShape = true := by
  unfold kindOk at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true, Option.all_none,
      and_true] at h
    obtain ⟨hs, _, ht, hk⟩ := h
    exact head_shape hk ht hs
  split at h
  · rename_i hf
    cases k <;> first | contradiction | exact h
  · rw [fixedArityOk_eq, Option.any_eq_true] at h
    obtain ⟨⟨op, n⟩, hk, hn⟩ := h
    rw [kindOp_shape hk]
    simpa [shapeOk, Arity.accepts] using hn

theorem indexedOk_shape {k : Kind} {is : List Int} {cs : Array Node}
    (h : indexedOk k is cs.size = true) :
    shapeOk cs (indexedEoShape k is) = true := by
  unfold indexedOk at h
  split at h <;> try contradiction
  all_goals simp_all [indexedEoShape, shapeOk, Arity.accepts]

theorem skolem_shape {id : SkolemId} {cs : Array Node}
    (hq : ¬(id == .QUANTIFIERS_SKOLEMIZE) = true) (hr : ¬(id == .RE_UNFOLD_POS_COMPONENT) = true)
    (h : (cs.size == id.numCacheVals) = true) : shapeOk cs id.eoShape = true := by
  cases id <;> simp_all [shapeOk, SkolemId.eoShape, SkolemId.numCacheVals, Arity.accepts]

theorem typedNilAtom {op T} (h : hasTypedNil op T = true) : Atom (typedNilOfType op T) := by
  unfold hasTypedNil at h
  split at h
  case h_5 =>
    rename_i E
    cases E <;> simp only [typedNilOfType]
    all_goals exact ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩
  all_goals first
    | contradiction
    | exact ⟨by simp [typedNilOfType], by simp [typedNilOfType], by simp [typedNilOfType],
        by intro bs _; cases bs <;> rfl⟩

theorem typedNilClean {names op T} (h : hasTypedNil op T = true) :
    Clean names (typedNilOfType op T) := by
  have ha := typedNilAtom h
  revert ha
  unfold hasTypedNil at h
  split at h
  case h_5 =>
    rename_i E
    obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp h
    cases E
    case Char =>
      intro ha
      simp only [typedNilOfType]
      exact .atom ha ⟨by intro bs _; apply eoClosedLeaf <;> simp, by simp⟩
    all_goals
      intro _
      simp only [typedNilOfType, TypeNode.eoOfSmt, hty]
      exact .uop1 _ (cleanType names ty)
  all_goals first
    | contradiction
    | (intro ha
       simp only [typedNilOfType]
       exact .atom ha ⟨by intro bs _; apply eoClosedLeaf <;> simp, by simp⟩)

theorem cleanTypedListNil {names T} (h : (TypeNode.ofSmt T).isSome = true) :
    Clean names (typedNilOfType ._at__at_TypedList_cons T) := by
  have ht : T ≠ .None := by rintro rfl; simp [TypeNode.ofSmt] at h
  rw [typedNilOfType, ite_eq_right ht, TypeNode.eoOfSmt]
  cases he : TypeNode.ofSmt T with
  | some ty => exact .app (.uop _ (by simp [NotBinder])) (cleanType names ty)
  | none => simp [he] at h

theorem firstType_eq (cs : Array Node) :
    termTy ((cs.toList.map Node.toEo).headD .Stuck) = (cs[0]?.map smtTypeF).getD .None := by
  obtain ⟨cs⟩ := cs
  cases cs with
  | nil => rfl
  | cons c cs => simpa [smtTypeF_eq] using (termTy_toEo c)

def Ready (names : Scope) : AppShape → Prop
  | .spine head _ => Clean names head
  | .rightAssocNil op (.const head) => Clean names head ∧ NotBinder op
  | .rightAssocNil op .typed | .typedList op => NotBinder op
  | _ => True

private theorem shapeClean {names cs shape} (hr : Ready names shape) (hs : shapeOk cs shape = true)
    (hc : ∀ x ∈ cs.toList.map Node.toEo, Clean names x) :
    Clean names (shape.toEo (cs.toList.map Node.toEo)) := by
  cases shape with
  | spine _ arity =>
    have ha : arity.accepts (List.map Node.toEo cs.toList).length = true := by
      simpa [shapeOk] using hs
    simp only [AppShape.toEo, ite_eq_left ha]
    exact Clean.fold hr _ hc
  | rightAssocNil op nil =>
    cases nil with
    | const =>
      have ha : 2 ≤ (List.map Node.toEo cs.toList).length := by simpa [shapeOk] using hs
      simp only [AppShape.toEo, ite_eq_left ha, Nil.eval]
      exact Clean.chain hr.1 hr.2 _ hc
    | typed =>
      obtain ⟨ha, hn⟩ := Bool.and_eq_true_iff.mp hs
      have hl : 2 ≤ (List.map Node.toEo cs.toList).length := by simpa using ha
      simp only [AppShape.toEo, ite_eq_left hl, Nil.eval, typedNil]
      rw [show __smtx_typeof (__eo_to_smt ((List.map Node.toEo cs.toList).headD .Stuck)) =
        _ from firstType_eq cs]
      exact Clean.chain (typedNilClean hn) hr _ hc
  | typedList op =>
    obtain ⟨ha, hn⟩ := Bool.and_eq_true_iff.mp hs
    have hl : 2 ≤ (List.map Node.toEo cs.toList).length := by simpa using ha
    simp only [AppShape.toEo, ite_eq_left hl, eoApp1, typedNil]
    rw [show __smtx_typeof (__eo_to_smt ((List.map Node.toEo cs.toList).headD .Stuck)) =
      _ from firstType_eq cs]
    exact .app (.uop _ hr) (Clean.chain (cleanTypedListNil hn) (by simp [NotBinder]) _ hc)
  | binderList | binder | none => cases hs

theorem kindReady (names : Scope) (k : Kind) : Ready names k.eoShape := by
  cases k <;> simp only [Kind.eoShape, Ready]
  all_goals first
    | trivial
    | (apply Clean.uop; simp [NotBinder])
    | (apply Clean.app
       · apply Clean.uop; simp [NotBinder]
       · leaf)
    | leaf
    | (refine ⟨?_, ?_⟩
       · first
         | (apply Clean.app
            · apply Clean.uop; simp [NotBinder]
            · leaf)
         | (apply Clean.uop; simp [NotBinder])
         | leaf
       · simp [NotBinder])
    | simp [NotBinder]

theorem indexedReady (names : Scope) (k : Kind) (is : List Int) :
    Ready names (indexedEoShape k is) := by
  unfold indexedEoShape
  split <;> first
    | trivial
    | (apply Clean.uop1; leaf)
    | (apply Clean.uop2 <;> leaf)

private theorem skolemReady (names : Scope) (id : SkolemId) : Ready names id.eoShape := by
  cases id <;> simp only [SkolemId.eoShape, Ready] <;>
    first | trivial | (apply Clean.uop; simp [NotBinder])

private theorem nodeOpClean {names k f} {cs : Array Node} (hs : nodeOpOk k f cs.size = true)
    (hf : Clean names f.toEo) (hc : ∀ x ∈ cs.toList.map Node.toEo, Clean names x) :
    Clean names ((nodeEoShape k f.toEo).toEo (cs.toList.map Node.toEo)) := by
  unfold nodeEoShape
  split
  · refine shapeClean (cs := cs) hf ?_ hc
    change (if isFnSkolemTerm f.toEo then Arity.exactly 1 else .atLeast 1).accepts cs.size = true
    cases f
    all_goals simp only [nodeOpOk] at hs
    all_goals first
      | (rw [Node.toEo]; simpa [isFnSkolemTerm, Arity.accepts] using hs)
      | (rw [beq_iff_eq.mp hs]; split <;> rfl)
  · exact shapeClean (cs := cs) hf (by simp [shapeOk, Arity.accepts]) hc
  · exact shapeClean (cs := cs) hf hs hc
  · exact shapeClean (cs := cs) (.uop1 _ hf) hs hc
  · exact shapeClean (cs := cs) (.uop1 _ hf) hs hc
  · unfold nodeOpOk at hs
    split at hs <;> first | contradiction | simp_all

private theorem binderParts {cs : List Node} (h : binderOk cs = true) :
    ∃ bs body rest, cs = .app (.kind .BOUND_VAR_LIST) bs :: body :: rest ∧ rest.length ≤ 1 ∧
      ∀ v ∈ bs.toList, isBoundVar v = true := by
  unfold binderOk at h
  split at h
  · obtain ⟨hn, hv⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨_, _, _, rfl, of_decide_eq_true hn, List.all_eq_true.mp hv⟩
  · cases h

private theorem cleanBinder {names k cs bs body rest}
    (hk : (k == .FORALL || k == .EXISTS) = true)
    (hs : cs.toList = .app (.kind .BOUND_VAR_LIST) bs :: body :: rest)
    (hr : rest.length ≤ 1) (hv : ∀ v ∈ bs.toList, isBoundVar v = true)
    (hc : Clean (names.bind bs.toList) body.toEo) :
    Clean names (Node.app (.kind k) cs).toEo := by
  rw [toEo_app, hs]
  simp only [Bool.or_eq_true, beq_iff_eq] at hk
  rcases rest with _ | ⟨pat, _ | ⟨other, rest⟩⟩
  all_goals rcases hk with rfl | rfl
  all_goals first
    | exact .binder _ (by simp) bs.toList hv hc
    | (simp only [Op.eoShape, Kind.eoShape, List.map_cons, List.map_nil, AppShape.toEo,
          toEo_app]
       exact .binder _ (by simp) _ hv hc)
    | (simp at hr)

private theorem cleanMap {names} {cs : List Node} (h : ∀ c ∈ cs, Clean names c.toEo) :
    ∀ t ∈ cs.map Node.toEo, Clean names t := by
  simpa using h

theorem check_clean (names : Scope) (n : Node) (h : scan names n = true) :
    Clean names n.toEo := by
  have hc (args : List {c : Node // sizeOf c < sizeOf n}) (hs : children names n = some args) :
      ∀ c ∈ args.map Subtype.val, Clean ((childScope? names n).getD names) c.toEo := by
    rw [scan, hs] at h
    intro c hm
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
    exact check_clean _ u.1 (List.all_eq_true.mp h u hu)
  cases n with
  | const c =>
    rw [Node.toEo]
    apply constClean
    rw [scan, children] at h
    split at h <;> simp_all
  | var =>
    rw [Node.toEo]
    leaf
  | boundVar x T =>
    rw [Node.toEo]
    apply Clean.var x (some T)
    rw [scan, children, binderKey] at h
    split at h <;> simp_all
  | skolem id cs =>
    have hsize : (cs.size == id.numCacheVals) = true := by
      rw [scan, children] at h
      split at h <;> simp_all
    have hl := hc _ (by rw [children, ite_eq_left hsize])
    by_cases hid : (id == .QUANTIFIERS_SKOLEMIZE) = true
    · obtain rfl := beq_iff_eq.mp hid
      have hlen : cs.toList.length = 2 := by simpa [SkolemId.numCacheVals] using beq_iff_eq.mp hsize
      obtain ⟨q, i, he⟩ := List.length_eq_two.mp hlen
      have hq : Clean (.bound {}) q.toEo := by
        apply hl
        simp [skolemChildren, he]
      have hi : Clean (.bound {}) i.toEo := by
        apply hl
        simp [skolemChildren, he]
      rw [Node.toEo]
      simp only [Array.toList_attach, List.attachWith_map_val, he, List.map_cons, List.map_nil, SkolemId.toEo]
      exact .uop2 _ hq hi
    by_cases hre : (id == .RE_UNFOLD_POS_COMPONENT) = true
    · obtain rfl := beq_iff_eq.mp hre
      have hlen : cs.toList.length = 3 := by simpa [SkolemId.numCacheVals] using beq_iff_eq.mp hsize
      obtain ⟨a, b, c, he⟩ : ∃ a b c, cs.toList = [a, b, c] := by
        match cs.toList, hlen with
        | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
      have ha : Clean (.bound {}) a.toEo := by
        apply hl
        simp [skolemChildren, he]
      have hb : Clean (.bound {}) b.toEo := by
        apply hl
        simp [skolemChildren, he]
      have hc : Clean (.bound {}) c.toEo := by
        apply hl
        simp [skolemChildren, he]
      rw [Node.toEo]
      simp only [Array.toList_attach, List.attachWith_map_val, he, List.map_cons, List.map_nil, SkolemId.toEo]
      exact .uop3 _ ha hb hc
    · have hs := skolem_shape hid hre hsize
      have hclean : ∀ c ∈ cs.toList, Clean names c.toEo := by
        simpa [childScope?, hid, hre, skolemChildren, List.map_map, List.attach_map_val] using hl
      rw [Node.toEo]
      simp only [Array.toList_attach, List.attachWith_map_val]
      unfold SkolemId.toEo
      split
      · cases hs
      · cases hs
      · exact shapeClean (skolemReady names _) hs (cleanMap hclean)
  | app op cs =>
    cases op with
    | kind k =>
      by_cases hk : (k == .FORALL || k == .EXISTS) = true
      · have hshape : binderOk cs.toList = true := by
          rw [scan, children, ite_eq_left hk] at h
          split at h <;> simp_all
        obtain ⟨bs, body, rest, hlist, hrest, hv⟩ := binderParts hshape
        have hbody := hc _ (by rw [children, ite_eq_left hk, ite_eq_left hshape])
        apply cleanBinder hk hlist hrest hv
        have hi := hbody body (by simp [appChildren, hlist])
        cases names <;> simpa [childScope?, hlist, hk, Scope.bind] using hi
      · have hs : kindOk k cs = true := by
          rw [scan, children, ite_eq_right hk] at h
          split at h <;> simp_all
        have hl := hc _ (by rw [children, ite_eq_right hk, ite_eq_left hs])
        rw [toEo_app]
        apply shapeClean (kindReady names k) (kindOk_shape hs)
        have hscope : (childScope? names (.app (.kind k) cs)).getD names = names := by
          cases names <;> simp [childScope?, hk] <;> (split <;> rfl)
        exact cleanMap (by simpa [hscope, appChildren, List.map_map, List.attach_map_val] using hl)
    | indexed k is =>
      have hs : indexedOk k is.toList cs.size = true := by
        rw [scan, children] at h
        split at h <;> simp_all
      have hl := hc _ (by rw [children, ite_eq_left hs])
      rw [toEo_app]
      apply shapeClean (indexedReady names k is.toList) (indexedOk_shape hs)
      exact cleanMap (by simpa [childScope?, appChildren, List.map_map, List.attach_map_val] using hl)
    | node k f =>
      have hs : nodeOpOk k f cs.size = true := by
        rw [scan, children] at h
        split at h <;> simp_all
      have hl := hc _ (by rw [children, ite_eq_left hs])
      rw [toEo_app]
      have hf : Clean names f.toEo := hl f (by simp)
      apply nodeOpClean hs hf
      apply cleanMap
      intro c hm
      exact hl c (by simp [appChildren, List.map_map, hm])
termination_by sizeOf n
decreasing_by exact u.2

/-- The CPC occurrence check returns false in any surrounding binder scope. -/
theorem sound {names n} (h : check names n = true) {vs : List Term} (hv : Targets names vs)
    (scope : List Term) :
    __contains_atomic_term_list_free_rec n.toEo (eoList vs) (eoList scope) = .Boolean false :=
  (check_clean (.excluding names {}) n h).sound rfl hv.withoutExceptions scope

theorem soundBinder {names body} (h : check names body = true) {vs : List Term}
    (hv : Targets names vs) (q : UserOp) (hq : q = .forall ∨ q = .exists) (binds : List Node)
    (hb : ∀ v ∈ binds, isBoundVar v = true) :
    __contains_atomic_term_list_free_rec (eoApp2 q (eoList (binds.map Node.toEo)) body.toEo) (eoList vs)
      Term.__eo_List_nil = .Boolean false :=
  (Clean.binder (names := .excluding names {}) q hq binds hb (check_clean (.excluding names {}) body h)).sound
    rfl hv.withoutExceptions []

theorem soundExcept {names localVars n} (h : checkExcept names localVars n = true)
    {vs : List Term} (hv : TargetsExcept names localVars vs) :
    __contains_atomic_term_list_free_rec n.toEo (eoList vs) Term.__eo_List_nil = .Boolean false :=
  (check_clean (.excluding names localVars) n h).sound rfl hv []

theorem soundBinderExcept {names localVars body} (h : checkExcept names localVars body = true) {vs : List Term}
    (hv : TargetsExcept names localVars vs) (q : UserOp) (hq : q = .forall ∨ q = .exists)
    (binds : List Node) (hb : ∀ v ∈ binds, isBoundVar v = true) :
    __contains_atomic_term_list_free_rec (eoApp2 q (eoList (binds.map Node.toEo)) body.toEo) (eoList vs)
      Term.__eo_List_nil = .Boolean false :=
  (Clean.binder (names := .excluding names localVars) q hq binds hb
    (check_clean (.excluding names localVars) body h)).sound rfl hv []

theorem notList {names localVars n} (h : checkExcept names localVars n = true) (x xs : Term) :
    n.toEo ≠ .Apply (.Apply .__eo_List_cons x) xs :=
  (check_clean (.excluding names localVars) n h).shape.list x xs

theorem Clean.neStuck {names t} (h : Clean names t) : t ≠ .Stuck := by
  cases h with
  | atom ha => exact ha.neStuck
  | binder => simp [eoApp2]
  | var | app | uop1 | uop2 | uop3 => simp

theorem neStuck {names n} (h : check names n = true) : n.toEo ≠ .Stuck :=
  (check_clean (.excluding names {}) n h).neStuck

theorem neStuckExcept {names localVars n} (h : checkExcept names localVars n = true) : n.toEo ≠ .Stuck :=
  (check_clean (.excluding names localVars) n h).neStuck

private theorem Clean.appArgs {names t f a} (h : Clean names t) (he : t = .Apply f a) :
    f ≠ .Stuck ∧ a ≠ .Stuck := by
  cases h with
  | atom ha => exact (ha.app _ _ he).elim
  | var | uop1 | uop2 | uop3 => cases he
  | app hf ha =>
    cases he
    exact ⟨hf.neStuck, ha.neStuck⟩
  | binder q _ vs _ hb =>
    cases he
    exact ⟨by simp, hb.neStuck⟩

theorem doubleAppArgs {names n f a b} (h : check names n = true)
    (he : n.toEo = .Apply (.Apply f a) b) : f ≠ .Stuck ∧ b ≠ .Stuck := by
  have hc := check_clean (.excluding names {}) n h
  rw [he] at hc
  cases hc with
  | atom ha => exact (ha.app _ _ rfl).elim
  | app hf hb => exact ⟨(hf.appArgs rfl).1, hb.neStuck⟩
  | binder q _ bs _ hb => exact ⟨by simp, hb.neStuck⟩

theorem noFree_sound {n : Node} {vars vs} (h : noFree vars n = true) (hv : Targets vars vs) :
    __contains_atomic_term_list_free_rec n.toEo (eoList vs) .__eo_List_nil = .Boolean false :=
  (check_clean (.avoiding vars {}) n h).noFree (Or.inr rfl) hv [] (by simp [InScope]) (by simp)

theorem closed_noFree {n : Node} {vars vs} (h : closed n = true) (hv : Targets vars vs) :
    __contains_atomic_term_list_free_rec n.toEo (eoList vs) .__eo_List_nil = .Boolean false :=
  (check_clean (.bound {}) n h).noFree (Or.inl rfl) hv [] (by simp [InScope]) (by simp)

theorem Clean.eoClosed_empty {t} (h : Clean (.bound {}) t) :
    __eo_is_closed_rec t .__eo_List_nil = .Boolean true :=
  h.eoClosed rfl [] (fun k hk => by simp at hk) (by simp)

/-- A node that the scan finds closed has a closed CPC term, as Logos's checker
asks of each assumption. -/
theorem closed_sound {n : Node} (h : closed n = true) : __eo_is_closed n.toEo = .Boolean true := by
  have hc := check_clean (.bound {}) n h
  rw [__eo_is_closed.eq_2 _ hc.neStuck]
  exact hc.eoClosed_empty

/-- CPC substitution uses its own closedness test for the same closed nodes. -/
theorem closed_substitute {n : Node} (h : closed n = true) :
    __is_closed_rec n.toEo .__eo_List_nil = .Boolean true :=
  (check_clean (.bound {}) n h).closed rfl [] (fun k hk => by simp at hk) (by simp)

end Telos.QuantFreeVars
