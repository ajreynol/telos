import Telos.Core.Theory.Quantifiers.FreeVars
import TelosProofs.Core.Theory.Quantifiers.BinderList

/-! A successful node scan gives Logos's negative occurrence result. -/

open Eo Smtm SmtEval

namespace Telos.QuantFreeVars

open Node AciProof QuantBinderProof

/-- The CPC variables that the scanner is checking for. -/
def Targets (vars : Std.HashSet BinderKey) (vs : List Term) : Prop :=
  ∀ v ∈ vs, ∃ x : String, ∃ T : Term,
    vars.contains ⟨x, T⟩ = true ∧ v = .Var (.String (native_string_lit x)) T

def TargetsExcept (vars localVars : Std.HashSet BinderKey) (vs : List Term) : Prop :=
  ∀ v ∈ vs, ∃ x : String, ∃ T : Term, vars.contains ⟨x, T⟩ = true ∧
    localVars.contains ⟨x, T⟩ = false ∧ v = .Var (.String (native_string_lit x)) T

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

/-- The translated forms which the node scan visits. A binder carries a list
directly, so the scan has no need to descend into its declarations. -/
inductive Clean : Scope → Term → Prop
  | atom {names t} (h : Atom t) : Clean names t
  | var {names} (x : String) (T : Term) (h : names.accepts ⟨x, T⟩ = true) :
      Clean names (.Var (.String (native_string_lit x)) T)
  | app {names f a} (hf : Clean names f) (ha : Clean names a) : Clean names (.Apply f a)
  | binder {names} (q : UserOp) (vs : List Node) (hv : ∀ v ∈ vs, isBoundVar v = true)
      {body : Term} (hb : Clean (names.bind vs) body) :
      Clean names (eoApp2 q (eoList (vs.map Node.toEo)) body)

private theorem Clean.uop {names} (op : UserOp) : Clean names (.UOp op) :=
  .atom ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩

private theorem Clean.uop1 {names} (op : UserOp1) (x : Term) : Clean names (.UOp1 op x) :=
  .atom ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩

structure Shape (t : Term) : Prop where
  head : t ≠ .__eo_List_cons
  consHead : ∀ a, t ≠ .Apply .__eo_List_cons a
  list : ∀ a as, t ≠ .Apply (.Apply .__eo_List_cons a) as
  binder : ∀ q a as, t ≠ .Apply q (.Apply (.Apply .__eo_List_cons a) as)

theorem Clean.shape {names t} (h : Clean names t) : Shape t := by
  induction h with
  | atom h => exact ⟨h.head, h.app _, fun _ _ => h.app _ _, fun _ _ _ => h.app _ _⟩
  | var => exact ⟨by simp, by simp, by simp, by simp⟩
  | app _ _ hf ha =>
    exact ⟨by simp, fun _ e => hf.head (Term.Apply.inj e).1,
      fun _ _ e => hf.consHead _ (Term.Apply.inj e).1,
      fun _ _ _ e => ha.list _ _ (Term.Apply.inj e).2⟩
  | binder q vs hv _ hb =>
    refine ⟨by simp [eoApp2], by simp [eoApp2], by simp [eoApp2], fun _ _ _ e => ?_⟩
    exact hb.list _ _ (Term.Apply.inj e).2

theorem stringLit_inj {x y : String} (h : native_string_lit x = native_string_lit y) : x = y := by
  apply String.toList_inj.mp
  unfold native_string_lit at h
  exact (List.map_inj_right (fun _ _ he => Char.toNat_inj.mp he)).mp h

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

private theorem Clean.sound {names t} (h : Clean names t) {vars localVars vs}
    (hm : names = .excluding vars localVars) (hv : TargetsExcept vars localVars vs) (scope : List Term) :
    __contains_atomic_term_list_free_rec t (eoList vs) (eoList scope) = .Boolean false := by
  induction h generalizing scope with
  | @atom mode t ha =>
    have hs : t ≠ .Stuck := by
      intro he
      have hc := ha.closed [] (by simp)
      rw [he] at hc
      cases hc
    rw [__contains_atomic_term_list_free_rec.eq_7 _ _ _ hs (fun _ _ _ _ => ha.app _ _) ha.app ha.var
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
    obtain rfl := (Term.Var.inj e).2
    simp [hm, Scope.accepts, hy, hlocal] at hx
  | app hf _ ihf iha =>
    rw [__contains_atomic_term_list_free_rec.eq_5 _ _ _ _ hf.shape.binder (eoList_ne _) (eoList_ne _),
      ihf hm, eo_ite_false, iha hm]
  | @binder mode q binds _ _ hb ih =>
    have he : mode.bind binds = .excluding vars localVars := by rw [hm]; rfl
    cases binds with
    | nil =>
      have pref : Clean names (.Apply (.UOp q) Term.__eo_List_nil) :=
        .app (.uop q) (.atom ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩)
      rw [eoApp2, List.map_nil, eoList, __contains_atomic_term_list_free_rec.eq_5 _ _ _ _ pref.shape.binder
        (eoList_ne _) (eoList_ne _), ih he]
      rw [__contains_atomic_term_list_free_rec.eq_5 _ _ _ _ (Clean.uop (names := names) q).shape.binder
        (eoList_ne _) (eoList_ne _)]
      rw [__contains_atomic_term_list_free_rec.eq_7 (Term.UOp q) _ _ (by simp) (by simp)
        (by simp) (by simp) (eoList_ne _) (eoList_ne _)]
      rw [__contains_atomic_term_list_free_rec.eq_7 Term.__eo_List_nil _ _ (by simp) (by simp)
        (by simp) (by simp) (eoList_ne _) (eoList_ne _)]
      rfl
    | cons b binds =>
      rw [eoApp2, List.map_cons, eoList,
        __contains_atomic_term_list_free_rec.eq_4 _ _ _ _ _ _ (eoList_ne _) (eoList_ne _)]
      change __contains_atomic_term_list_free_rec _ _
        (__eo_list_concat .__eo_List_cons (eoList ((b :: binds).map Node.toEo)) (eoList scope)) = _
      rw [concatBinders, ih he]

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
    Term.Var (.String (native_string_lit k.name)) k.sort ∈ vs

theorem boundTerm {v : Node} (h : isBoundVar v = true) :
    v.toEo = .Var (.String (native_string_lit (binderKey v).name)) (binderKey v).sort := by
  cases v <;> simp_all [isBoundVar]
  rw [Node.toEo, TypeNode.toEo_eq_eo]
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
  | var x T hx =>
    have hx' : keys.contains ⟨x, T⟩ = true := by simpa [hm, Scope.accepts] using hx
    obtain ⟨j, hj, hfind⟩ := findPresent (by simp) vs hn (hs _ hx') 0 (by decide)
    rw [__is_closed_rec.eq_5 _ _ _ (eoList_ne _), __eo_list_find, isList, requires_true, hfind]
    simp [__eo_is_neg, native_zlt, __eo_not, native_not, Int.not_lt.mpr hj]
  | app hf ha ihf iha =>
    rw [__is_closed_rec.eq_4 _ _ _ hf.shape.binder (eoList_ne _), ihf hm vs hs hn, iha hm vs hs hn]
    rfl
  | @binder mode q bs hbs _ hb ih =>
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
      have pref : Clean mode (.Apply (.UOp q) Term.__eo_List_nil) :=
        .app (.uop q) (.atom ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩)
      rw [eoApp2, List.map_nil, eoList, __is_closed_rec.eq_4 _ _ _ pref.shape.binder (eoList_ne _),
        __is_closed_rec.eq_4 _ _ _ (Clean.uop (names := mode) q).shape.binder (eoList_ne _)]
      simp only [List.map_nil, List.nil_append] at hb''
      rw [hb'']
      cases vs <;> rfl
    | cons b bs =>
      rw [eoApp2, List.map_cons, eoList, __is_closed_rec.eq_3 _ _ _ _ _ (eoList_ne _)]
      change __eo_and _ (__is_closed_rec _
        (__eo_list_concat .__eo_List_cons (eoList ((b :: bs).map Node.toEo)) (eoList vs))) = _
      rw [concatBinders, hb'']
      cases vs <;> rfl

private theorem Clean.fold {names f} (hf : Clean names f) (xs : List Term)
    (hx : ∀ x ∈ xs, Clean names x) : Clean names (xs.foldl Term.Apply f) := by
  induction xs generalizing f with
  | nil => exact hf
  | cons x xs ih =>
    exact ih (.app hf (hx x (by simp))) (fun y hy => hx y (by simp [hy]))

private theorem Clean.chain {names op e} (he : Clean names e) (xs : List Term)
    (hx : ∀ x ∈ xs, Clean names x) : Clean names (eoRightAssocNil op e xs) := by
  induction xs with
  | nil => exact he
  | cons x xs ih =>
    exact .app (.app (.uop op) (hx x (by simp))) (ih (fun y hy => hx y (by simp [hy])))

private theorem cleanType (names : Scope) (T : TypeNode) : Clean names T.toEo := by
  cases T <;> rw [TypeNode.toEo]
  all_goals repeat' first | apply Clean.uop | apply Clean.app | apply cleanType names
  all_goals exact .atom ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩

theorem constAtom {c} (h : constOk c = true) : Atom c.toEo := by
  cases c with
  | dtCons T _ | dtSel T _ _ =>
    cases T <;> simp [constOk] at h
    all_goals exact ⟨by simp [Const.toEo], by simp [Const.toEo],
      by simp [Const.toEo], by intro bs _; cases bs <;> rfl⟩
  | _ => exact ⟨by simp [Const.toEo], by simp [Const.toEo],
      by simp [Const.toEo], by intro bs _; cases bs <;> rfl⟩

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

private theorem cleanTypedListNil {names T} (h : (TypeNode.ofSmt T).isSome = true) :
    Clean names (typedNilOfType ._at__at_TypedList_cons T) := by
  have ht : T ≠ .None := by rintro rfl; simp [TypeNode.ofSmt] at h
  rw [typedNilOfType, ite_eq_right ht, TypeNode.eoOfSmt]
  cases he : TypeNode.ofSmt T with
  | some ty => exact .app (.uop _) (cleanType names ty)
  | none => simp [he] at h

theorem firstType_eq (cs : Array Node) :
    termTy ((cs.toList.map Node.toEo).headD .Stuck) = (cs[0]?.map smtTypeF).getD .None := by
  obtain ⟨cs⟩ := cs
  cases cs with
  | nil => rfl
  | cons c cs => simpa [smtTypeF_eq] using (termTy_toEo c)

private def Ready (names : Scope) : AppShape → Prop
  | .spine head _ | .rightAssocNil _ (.const head) => Clean names head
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
      exact Clean.chain hr _ hc
    | typed =>
      obtain ⟨ha, hn⟩ := Bool.and_eq_true_iff.mp hs
      have hl : 2 ≤ (List.map Node.toEo cs.toList).length := by simpa using ha
      simp only [AppShape.toEo, ite_eq_left hl, Nil.eval, typedNil]
      rw [show __smtx_typeof (__eo_to_smt ((List.map Node.toEo cs.toList).headD .Stuck)) =
        _ from firstType_eq cs]
      exact Clean.chain (.atom (typedNilAtom hn)) _ hc
  | typedList op =>
    obtain ⟨ha, hn⟩ := Bool.and_eq_true_iff.mp hs
    have hl : 2 ≤ (List.map Node.toEo cs.toList).length := by simpa using ha
    simp only [AppShape.toEo, ite_eq_left hl, eoApp1, typedNil]
    rw [show __smtx_typeof (__eo_to_smt ((List.map Node.toEo cs.toList).headD .Stuck)) =
      _ from firstType_eq cs]
    exact .app (.uop _) (Clean.chain (cleanTypedListNil hn) _ hc)
  | binderList | binder | none => cases hs

private theorem kindReady (names : Scope) (k : Kind) : Ready names k.eoShape := by
  cases k <;> simp only [Kind.eoShape, Ready]
  all_goals first
    | trivial
    | exact .uop _
    | exact .app (.uop _) (.atom ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩)
    | exact .atom ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩

private theorem indexedReady (names : Scope) (k : Kind) (is : List Int) :
    Ready names (indexedEoShape k is) := by
  unfold indexedEoShape
  split <;> first
    | trivial
    | exact .uop1 _ _
    | exact .atom ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩

private theorem skolemReady (names : Scope) (id : SkolemId) : Ready names id.eoShape := by
  cases id <;> simp only [SkolemId.eoShape, Ready] <;> first | trivial | exact Clean.uop _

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
  · exact shapeClean (cs := cs) (Clean.uop1 _ _) hs hc
  · exact shapeClean (cs := cs) (Clean.uop1 _ _) hs hc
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
    | exact .binder _ bs.toList hv hc
    | (simp only [Op.eoShape, Kind.eoShape, List.map_cons, List.map_nil, AppShape.toEo,
          toEo_app]
       exact .binder _ _ hv hc)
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
    apply Clean.atom
    apply constAtom
    rw [scan, children] at h
    split at h <;> simp_all
  | var =>
    rw [Node.toEo]
    exact .atom ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩
  | boundVar x T =>
    rw [Node.toEo, TypeNode.toEo_eq_eo]
    apply Clean.var
    rw [scan, children, binderKey] at h
    split at h <;> simp_all
  | skolem id cs =>
    by_cases hid : (id == .QUANTIFIERS_SKOLEMIZE) = true
    · obtain rfl := beq_iff_eq.mp hid
      have hsize : (cs.size == 2) = true := by
        rw [scan, children, ite_eq_left hid] at h
        split at h <;> simp_all
      have hl := hc _ (by rw [children, ite_eq_left hid, ite_eq_left hsize])
      have hlen : cs.toList.length = 2 := by simpa using beq_iff_eq.mp hsize
      obtain ⟨q, i, he⟩ := List.length_eq_two.mp hlen
      have hq : Clean (.bound {}) q.toEo := by
        apply hl
        simp [skolemChildren, he]
      rw [Node.toEo]
      simp only [Array.toList_attach, List.attachWith_map_val, he, List.map_cons, List.map_nil, SkolemId.toEo]
      refine .atom ⟨by simp, by simp, by simp, ?_⟩
      intro bs hb
      rw [__is_closed_rec.eq_6 _ _ _ (eoList_ne _)]
      exact hq.closed rfl bs (by intro k hk; simp at hk) hb
    · have hs : shapeOk cs id.eoShape = true := by
        rw [scan, children, ite_eq_right hid] at h
        split at h <;> simp_all
      have hcs := hc _ (by rw [children, ite_eq_right hid, ite_eq_left hs])
      have hl : ∀ c ∈ cs.toList, Clean names c.toEo := by
        simpa [childScope?, hid, skolemChildren, List.map_map, List.attach_map_val] using hcs
      rw [Node.toEo]
      simp only [Array.toList_attach, List.attachWith_map_val]
      unfold SkolemId.toEo
      split
      · cases hs
      · cases hs
      · exact shapeClean (skolemReady names _) hs (cleanMap hl)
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
      · have hs : shapeOk cs k.eoShape = true := by
          rw [scan, children, ite_eq_right hk] at h
          split at h <;> simp_all
        have hl := hc _ (by rw [children, ite_eq_right hk, ite_eq_left hs])
        rw [toEo_app]
        apply shapeClean (kindReady names k) hs
        have hscope : (childScope? names (.app (.kind k) cs)).getD names = names := by
          cases names <;> simp [childScope?, hk] <;> (split <;> rfl)
        exact cleanMap (by simpa [hscope, appChildren, List.map_map, List.attach_map_val] using hl)
    | indexed k is =>
      have hs : shapeOk cs (indexedEoShape k is.toList) = true := by
        rw [scan, children] at h
        split at h <;> simp_all
      have hl := hc _ (by rw [children, ite_eq_left hs])
      rw [toEo_app]
      apply shapeClean (indexedReady names k is.toList) hs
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
    (hv : Targets names vs) (q : UserOp) (binds : List Node)
    (hb : ∀ v ∈ binds, isBoundVar v = true) :
    __contains_atomic_term_list_free_rec (eoApp2 q (eoList (binds.map Node.toEo)) body.toEo) (eoList vs)
      Term.__eo_List_nil = .Boolean false :=
  (Clean.binder (names := .excluding names {}) q binds hb (check_clean (.excluding names {}) body h)).sound
    rfl hv.withoutExceptions []

theorem soundExcept {names localVars n} (h : checkExcept names localVars n = true)
    {vs : List Term} (hv : TargetsExcept names localVars vs) :
    __contains_atomic_term_list_free_rec n.toEo (eoList vs) Term.__eo_List_nil = .Boolean false :=
  (check_clean (.excluding names localVars) n h).sound rfl hv []

theorem soundBinderExcept {names localVars body} (h : checkExcept names localVars body = true) {vs : List Term}
    (hv : TargetsExcept names localVars vs) (q : UserOp) (binds : List Node)
    (hb : ∀ v ∈ binds, isBoundVar v = true) :
    __contains_atomic_term_list_free_rec (eoApp2 q (eoList (binds.map Node.toEo)) body.toEo) (eoList vs)
      Term.__eo_List_nil = .Boolean false :=
  (Clean.binder (names := .excluding names localVars) q binds hb
    (check_clean (.excluding names localVars) body h)).sound rfl hv []

theorem notList {names localVars n} (h : checkExcept names localVars n = true) (x xs : Term) :
    n.toEo ≠ .Apply (.Apply .__eo_List_cons x) xs :=
  (check_clean (.excluding names localVars) n h).shape.list x xs

theorem Clean.neStuck {names t} (h : Clean names t) : t ≠ .Stuck := by
  cases h with
  | atom ha =>
    intro he
    have hc := ha.closed [] (by simp)
    rw [he] at hc
    cases hc
  | binder => simp [eoApp2]
  | var | app => simp

theorem neStuck {names n} (h : check names n = true) : n.toEo ≠ .Stuck :=
  (check_clean (.excluding names {}) n h).neStuck

theorem neStuckExcept {names localVars n} (h : checkExcept names localVars n = true) : n.toEo ≠ .Stuck :=
  (check_clean (.excluding names localVars) n h).neStuck

private theorem Clean.appArgs {names t f a} (h : Clean names t) (he : t = .Apply f a) :
    f ≠ .Stuck ∧ a ≠ .Stuck := by
  cases h with
  | atom ha => exact (ha.app _ _ he).elim
  | var => cases he
  | app hf ha =>
    cases he
    exact ⟨hf.neStuck, ha.neStuck⟩
  | binder q vs _ hb =>
    cases he
    exact ⟨by simp, hb.neStuck⟩

theorem doubleAppArgs {names n f a b} (h : check names n = true)
    (he : n.toEo = .Apply (.Apply f a) b) : f ≠ .Stuck ∧ b ≠ .Stuck := by
  have hc := check_clean (.excluding names {}) n h
  rw [he] at hc
  cases hc with
  | atom ha => exact (ha.app _ _ rfl).elim
  | app hf hb => exact ⟨(hf.appArgs rfl).1, hb.neStuck⟩
  | binder q bs _ hb => exact ⟨by simp, hb.neStuck⟩

end Telos.QuantFreeVars
