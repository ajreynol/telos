import TelosProofs.Core.Node.CheckedTypeSound
import Telos.Core.Theory.Strings.ReConsume
import TelosProofs.Core.Node.EoNe
import TelosProofs.Core.Theory.Strings.Multiset
import TelosProofs.Core.Theory.Strings.ReAtom

/-! Consumption of literal and symbolic string components and the reconstruction of the remainder. -/

open Eo Smtm SmtEval

namespace Telos.ReConsume

open Node Template AciProof ArithRedProof QuantBinderProof WordChain StrMultiset

private abbrev eps : Term := .Apply (.UOp .str_to_re) empty
private abbrev strChain := AciProof.chain .str_concat empty
private abbrev reChain := AciProof.chain .re_concat eps
private abbrev strList (s : List Atom) : Term := strChain (s.map Atom.term)

def Endpoint.eo : Endpoint → Term
  | .char c => .String [c]
  | .symbolic n _ => n.toEo

private theorem Endpoint.nodeEo (e : Endpoint) : e.node.toEo = e.eo := by
  cases e with
  | char => rw [Endpoint.node, toEo, Const.toEo]; rfl
  | symbolic => rfl

private theorem endpointSound {n : Node} {e : Endpoint} (h : endpoint? n = some e) :
    n.toEo = e.eo := by
  rw [← Endpoint.nodeEo]
  unfold endpoint? at h
  split at h
  · cases h; rfl
  · split at h <;> cases h; rfl

def tokenEo : Token → Term
  | .literal l => eoApp1 .str_to_re l.atom.term
  | .call a => a.eo
  | .free x => .UConst (constId x) TypeNode.regExp.toEo
  | .bound x => .Var (.String (x.toList.map Char.toNat)) TypeNode.regExp.toEo
  | .complement b => eoApp1 .re_comp b.toEo
  | .conditional c a b => .Apply (.Apply (.Apply (.UOp .ite) c.toEo) a.toEo) b.toEo
  | .anyChar => .UOp .re_allchar
  | .range lo hi => eoApp2 .re_range lo.eo hi.eo

private abbrev membership := eoApp2 .str_in_re

private theorem regexOp : ListOp .re_concat eps :=
  ⟨rfl, fun _ _ _ => rfl, by simp, by simp⟩

private theorem reAppend (xs ys : List Term) :
    __eo_list_concat (.UOp .re_concat) (reChain xs) (reChain ys) = reChain (xs ++ ys) := by
  rw [__eo_list_concat, get_nil regexOp, get_nil regexOp, eo_eq_self regexOp.ne, requires_true, concat_rec regexOp]

private theorem revString (ss : List Term) : __eo_list_rev (.UOp .str_concat) (strChain ss) = strChain ss.reverse := by
  have go (xs acc : List Term) : __eo_list_rev_rec (strChain xs) (strChain acc) = strChain (xs.reverse ++ acc) := by
    induction xs generalizing acc with
    | nil =>
      exact __eo_list_rev_rec.eq_4 _ _ WordChain.listOp.ne WordChain.listOp.notApp (chain_ne WordChain.listOp _)
    | cons t ts ih =>
      change __eo_list_rev_rec (.Apply (.Apply (.UOp .str_concat) t) (strChain ts)) (strChain acc) = _
      rw [__eo_list_rev_rec.eq_3 _ _ _ _ (chain_ne WordChain.listOp _)]
      change __eo_list_rev_rec (strChain ts) (strChain (t :: acc)) = _
      rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append]
  rw [__eo_list_rev, is_list WordChain.listOp, requires_true, get_nil WordChain.listOp]
  exact (go ss []).trans (congrArg strChain (List.append_nil _))

private theorem revAtoms (ss : List Atom) : __eo_list_rev (.UOp .str_concat) (strList ss) = strList ss.reverse := by
  change __eo_list_rev (.UOp .str_concat) (strChain (ss.map Atom.term)) = strChain (ss.reverse.map Atom.term)
  rw [revString, List.map_reverse]

private theorem revFixedWith (xs : List Token) (tail acc : List Term) :
    __re_rev_map_rev (reChain (xs.map tokenEo ++ tail)) (reChain acc) =
      __re_rev_map_rev (reChain tail) (reChain (xs.reverse.map tokenEo ++ acc)) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    have hx : __re_rev_comp (tokenEo x) = tokenEo x := by
      cases x <;> try rfl
      rw [tokenEo]; apply __re_rev_comp.eq_7 <;> simp
    have hn : tokenEo x ≠ .Stuck := by cases x <;> simp [tokenEo, eoApp1, eoApp2]
    change __re_rev_map_rev (.Apply (.Apply (.UOp .re_concat) (tokenEo x))
      (reChain (xs.map tokenEo ++ tail))) (reChain acc) = _
    rw [__re_rev_map_rev.eq_3 _ _ _ (chain_ne regexOp _), hx, mk_apply (by simp) hn,
      mk_apply (by simp) (chain_ne regexOp _)]
    change __re_rev_map_rev (reChain (xs.map tokenEo ++ tail)) (reChain (tokenEo x :: acc)) = _
    rw [ih, List.reverse_cons, List.map_append, List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]

private theorem letterGood (l : Letter) : l.atom.Good := by
  cases l with
  | char c =>
    change termTy (.String [c.val]) = .Seq .Char
    have hc : native_char_valid c.val = true := by
      simp [native_char_valid, native_z_max_code_point]
      omega
    rw [termTy_string]
    simp [native_string_valid, hc, native_ite]
  | «opaque» n ho ht => exact opaqueGood ho ht

private theorem letterNonempty (l : Letter) : l.atom.term ≠ .String [] := by
  cases l with
  | char => simp [Letter.atom, Atom.term]
  | «opaque» _ ho ht => exact (opaqueGood ho ht).2 []

private theorem introLetter [LogosFacts] (l : Letter) :
    __eo_list_singleton_intro (.UOp .str_concat) l.atom.term = strList [l.atom] := by
  cases l with
  | char => rfl
  | «opaque» _ ho ht => exact (opaqueSingleton ho ht).1

private theorem splitLetters (ls : List Letter) (ts : List Term) :
    __re_split_str_to_re (strList (ls.map Letter.atom)) (reChain ts) =
      reChain ((ls.map Token.literal).map tokenEo ++ ts) := by
  induction ls with
  | nil => exact __re_split_str_to_re.eq_4 empty _ (by simp) (by simp) (chain_ne regexOp _)
  | cons l ls ih =>
    change __re_split_str_to_re (.Apply (.Apply (.UOp .str_concat) l.atom.term)
      (strList (ls.map Letter.atom))) (reChain ts) = _
    rw [__re_split_str_to_re.eq_3 _ _ _ (chain_ne regexOp _), ih, mk_apply (by simp) (chain_ne regexOp _)]
    rfl

private def FlatTerms (r : Term) (ps : List Term) : Prop :=
  __re_flatten (.Boolean true) r = reChain ps ∧
    ∀ t ts, __re_flatten (.Boolean true) t = reChain ts →
      __re_flatten (.Boolean true) (eoApp2 .re_concat r t) = reChain (ps ++ ts)

private abbrev Flat (r : Term) (ps : List Token) := FlatTerms r (ps.map tokenEo)

private theorem lettersFlat {s : Term} (ls : List Letter)
    (hf : __str_flatten (__eo_list_singleton_intro (.UOp .str_concat) s) = strList (ls.map Letter.atom)) :
    Flat (eoApp1 .str_to_re s) (ls.map Token.literal) := by
  constructor
  · by_cases he : s = empty
    · subst s
      cases ls with
      | nil => exact __re_flatten.eq_2
      | cons l ls =>
        change Term.String [] = Term.Apply _ _ at hf
        cases hf
    · rw [eoApp1, __re_flatten.eq_6 _ he, hf]
      exact (splitLetters ls []).trans (congrArg reChain (List.append_nil _))
  · intro t ts ht
    rw [eoApp2, eoApp1, __re_flatten.eq_3, hf, ht, splitLetters]

private theorem letterFlat [LogosFacts] (l : Letter) : Flat (tokenEo (.literal l)) [.literal l] := by
  apply lettersFlat [l]
  rw [introLetter]
  cases l with
  | char c => exact flatten [c.val] (by change (1 : Int) < 4294967296; decide)
  | «opaque» _ ho ht => exact (opaqueSingleton ho ht).2

/-- Flattening leaves a nonliteral token intact, including an entire
conditional or function application with its original arguments. -/
private theorem tokenFlat [LogosFacts] (p : Token) : Flat (tokenEo p) [p] := by
  cases p
  case literal l => exact letterFlat l
  all_goals
    simp only [tokenEo, eoApp1, eoApp2]
    refine ⟨?_, ?_⟩
    · rw [__re_flatten.eq_7 _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        __re_flatten.eq_13 _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
      rw [mk_apply (a := .UOp .re_concat) (by simp) (by simp)]
      rfl
    · intro t ts ht
      rw [eoApp2, __re_flatten.eq_5 _ _ (by simp) (by simp), ht,
        __re_flatten.eq_13 _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        mk_apply (a := .UOp .re_concat) (by simp) (by simp), mk_apply (by simp) (chain_ne regexOp _)]
      rfl

private theorem concatTermsFlat {a b : Term} {xs ys : List Term} (ha : FlatTerms a xs) (hb : FlatTerms b ys) :
    FlatTerms (eoApp2 .re_concat a b) (xs ++ ys) := by
  have hf := ha.2 b ys hb.1
  refine ⟨hf, ?_⟩
  intro t ts ht
  rw [eoApp2, eoApp2, __re_flatten.eq_4, show __re_flatten (.Boolean true) (.Apply (.Apply (.UOp .re_concat) a) b) = _ from hf,
    ht, reAppend]

private abbrev starTerm (r : Term) : Term := .Apply (.UOp .re_mult) r
def SetOp.termOp : SetOp → UserOp
  | .union => .re_union
  | .inter => .re_inter

def SetOp.identity : SetOp → Term
  | .union => .UOp .re_none
  | .inter => .UOp .re_all

mutual

def piecesTerms : Pieces → List Term
  | .fixed p => p.map tokenEo
  | .star p b q => p.map tokenEo ++ starTerm (reChain (piecesTerms b)) :: piecesTerms q
  | .setOp op p a b q =>
    p.map tokenEo ++ eoApp2 op.termOp (reChain (piecesTerms a)) (operandsTerm op b) :: piecesTerms q

def operandsTerm (op : SetOp) : Operands → Term
  | .last p => eoApp2 op.termOp (reChain (piecesTerms p)) op.identity
  | .next p q => eoApp2 op.termOp (reChain (piecesTerms p)) (operandsTerm op q)

end

private abbrev rePieces (p : Pieces) : Term := reChain (piecesTerms p)

private theorem operandsNe (op : SetOp) (r : Operands) : operandsTerm op r ≠ .Stuck := by
  cases r <;> simp [operandsTerm, eoApp2]

private theorem operandsNotIdentity (op : SetOp) (r : Operands) : operandsTerm op r ≠ op.identity := by
  cases op <;> cases r <;> simp [operandsTerm, eoApp2, SetOp.identity]

private theorem mkBinary (op : UserOp) {a b : Term} (ha : a ≠ .Stuck) (hb : b ≠ .Stuck) :
    __eo_mk_apply (__eo_mk_apply (.UOp op) a) b = eoApp2 op a b := by
  rw [mk_apply (by simp) ha, mk_apply (by simp) hb]
  rfl

private theorem flattenSetWith (op : SetOp) {a b a' b' : Term}
    (ha : __re_flatten (.Boolean true) a = a') (hb : __re_flatten (.Boolean false) b = b')
    (hna : a' ≠ .Stuck) (hnb : b' ≠ .Stuck) :
    __re_flatten (.Boolean false) (eoApp2 op.termOp a b) = eoApp2 op.termOp a' b' := by
  cases op with
  | union =>
    change __re_flatten (.Boolean false) ((Term.Apply (.UOp .re_union) a).Apply b) = _
    rw [__re_flatten.eq_12, ha, hb, mkBinary .re_union hna hnb]
    rfl
  | inter =>
    change __re_flatten (.Boolean false) ((Term.Apply (.UOp .re_inter) a).Apply b) = _
    rw [__re_flatten.eq_11, ha, hb, mkBinary .re_inter hna hnb]
    rfl

private theorem flatIdentity (op : SetOp) : __re_flatten (.Boolean false) op.identity = op.identity := by
  cases op
  · exact __re_flatten.eq_9
  · exact __re_flatten.eq_8

private theorem identityNe (op : SetOp) : op.identity ≠ .Stuck := by cases op <;> simp [SetOp.identity]

private theorem setFlat (op : SetOp) {a b : Term} {p : Pieces} {q : Operands}
    (ha : __re_flatten (.Boolean true) a = rePieces p) (hb : __re_flatten (.Boolean false) b = operandsTerm op q) :
    FlatTerms (eoApp2 op.termOp a b) [operandsTerm op (.next p q)] := by
  have hf : __re_flatten (.Boolean false) (eoApp2 op.termOp a b) = operandsTerm op (.next p q) :=
    flattenSetWith op ha hb (chain_ne regexOp _) (operandsNe op q)
  refine ⟨?_, ?_⟩
  · rw [__re_flatten.eq_7 _ (by cases op <;> simp [eoApp2, SetOp.termOp])
      (by cases op <;> simp [eoApp2, SetOp.termOp]) (by cases op <;> simp [eoApp2, SetOp.termOp])
      (by cases op <;> simp [eoApp2, SetOp.termOp]) (by cases op <;> simp [eoApp2, SetOp.termOp])
      (by cases op <;> simp [eoApp2, SetOp.termOp]), hf]
    rfl
  · intro t ts ht
    rw [show eoApp2 .re_concat (eoApp2 op.termOp a b) t =
        (Term.Apply (.UOp .re_concat) (eoApp2 op.termOp a b)).Apply t from rfl,
      __re_flatten.eq_5 _ _ (by cases op <;> simp [eoApp2, SetOp.termOp])
        (by cases op <;> simp [eoApp2, SetOp.termOp]), ht, hf,
      mkBinary .re_concat (operandsNe op _) (chain_ne regexOp _)]
    rfl

private theorem starFlat {r : Term} {b : Pieces} (h : __re_flatten (.Boolean true) r = rePieces b) :
    FlatTerms (starTerm r) [starTerm (rePieces b)] := by
  have hf : __re_flatten (.Boolean false) (starTerm r) = starTerm (rePieces b) := by
    rw [__re_flatten.eq_10, h, mk_apply (by simp) (chain_ne regexOp _)]
  refine ⟨?_, ?_⟩
  · rw [__re_flatten.eq_7 _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hf]
    rfl
  · intro t ts ht
    rw [eoApp2, __re_flatten.eq_5 _ _ (by simp) (by simp), ht, hf,
      show __eo_mk_apply (.UOp .re_concat) (starTerm (rePieces b)) =
        .Apply (.UOp .re_concat) (starTerm (rePieces b)) from rfl,
      mk_apply (by simp) (chain_ne regexOp _)]
    rfl

private theorem termsPrepend (r : List Token) (p : Pieces) :
    piecesTerms (p.prepend r) = r.map tokenEo ++ piecesTerms p := by
  cases p <;> simp [Pieces.prepend, piecesTerms, List.map_append, List.append_assoc]

private theorem termsAppend (p q : Pieces) :
    piecesTerms (p.append q) = piecesTerms p ++ piecesTerms q := by
  cases p with
  | fixed t => exact termsPrepend t q
  | star _ _ t | setOp _ _ _ _ t => simp [Pieces.append, piecesTerms, termsAppend t q, List.append_assoc]
termination_by structural p

private theorem mapLetters {xs : List Atom} {ls : List Letter} (h : xs.mapM letter? = some ls) :
    xs = ls.map Letter.atom := by
  induction xs generalizing ls with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨l, hl, rest, hr, rfl⟩ := (show ∃ l, letter? x = some l ∧
        ∃ rest, xs.mapM letter? = some rest ∧ l :: rest = ls by
      simpa only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] using h)
    have hx : x = l.atom := by
      unfold letter? at hl
      split at hl <;> split at hl <;> cases hl <;> rfl
    rw [hx, ih hr, List.map_cons]

private abbrev Flats := List.Forall₂ (fun t p => FlatTerms t (piecesTerms p))

private theorem concatFlats {ts : List Term} {ps : List Pieces} (h : Flats ts ps) :
    FlatTerms (reChain ts) (piecesTerms (ps.foldr Pieces.append (.fixed []))) := by
  induction h with
  | nil => exact lettersFlat (s := empty) [] rfl
  | cons ha _ ih =>
    rw [List.foldr_cons, termsAppend]
    exact concatTermsFlat ha ih

private theorem operandFlats (op : SetOp) {t : Term} {ts : List Term} {p : Pieces} {ps : List Pieces}
    (h : FlatTerms t (piecesTerms p)) (hs : Flats ts ps) :
    __re_flatten (.Boolean false) (AciProof.chain op.termOp op.identity (t :: ts)) =
      operandsTerm op (operands p ps) := by
  induction hs generalizing t p with
  | nil => exact flattenSetWith op h.1 (flatIdentity op) (chain_ne regexOp _) (identityNe op)
  | cons ha _ ih => exact flattenSetWith op h.1 (ih ha) (chain_ne regexOp _) (operandsNe op _)

private theorem setFlats (op : SetOp) {ts : List Term} {a b : Pieces} {bs : List Pieces}
    (h : Flats ts (a :: b :: bs)) :
    FlatTerms (AciProof.chain op.termOp op.identity ts)
      (piecesTerms (.setOp op [] a (operands b bs) (.fixed []))) := by
  cases h with
  | cons ha hs =>
    cases hs with
    | cons hb hbs => exact setFlat op ha.1 (operandFlats op hb hbs)

private theorem decodeList {xs : List Node} {ps : List Pieces} (h : xs.mapM pieces? = some ps)
    (ih : ∀ x ∈ xs, ∀ p, pieces? x = some p → FlatTerms x.toEo (piecesTerms p)) :
    Flats (xs.map Node.toEo) ps := by
  induction xs generalizing ps with
  | nil => cases h; exact .nil
  | cons x xs next =>
    rw [List.mapM_cons] at h
    obtain ⟨p, hp, rest, hr, rfl⟩ := (show ∃ p, pieces? x = some p ∧
        ∃ rest, xs.mapM pieces? = some rest ∧ p :: rest = ps by
      simpa only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] using h)
    exact .cons (ih _ (by simp) _ hp) (next hr (fun y hy => ih y (by simp [hy])))

private theorem piecesSound [LogosFacts] {n : Node} {p : Pieces} (h : pieces? n = some p) :
    FlatTerms n.toEo (piecesTerms p) ∧ (∀ b, n.toEo = starTerm b → ∃ a, n = mkNode .REGEXP_STAR #[a]) := by
  revert p
  apply (measure sizeOf).wf.induction n
  intro n ih p h
  rw [pieces?.eq_def] at h
  split at h
  · rename_i s
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨as, hs, ls, hl, rfl⟩ := h
    change FlatTerms (mkNode .STRING_TO_REGEXP #[s]).toEo _ ∧ _
    have he := toEo_k1 (k := .STRING_TO_REGEXP) (op := .str_to_re) rfl s
    have hf := (flattenAtoms hs).2
    rw [mapLetters hl] at hf
    constructor
    · rw [he]; exact lettersFlat ls hf
    · intro b hb
      change (mkNode .STRING_TO_REGEXP #[s]).toEo = _ at hb
      rw [he] at hb; cases hb
  · cases h; rw [toEo_app]; exact ⟨tokenFlat .anyChar, by intro b hb; contradiction⟩
  · rename_i lo hi
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨l, hl, u, hu, rfl⟩ := h
    change FlatTerms (mkNode .REGEXP_RANGE #[lo, hi]).toEo _ ∧
      (∀ b, (mkNode .REGEXP_RANGE #[lo, hi]).toEo = _ → _)
    rw [toEo_k2 (op := .re_range) rfl, endpointSound hl, endpointSound hu]
    exact ⟨tokenFlat (.range l u), by simp⟩
  · rename_i b
    cases h
    change FlatTerms (mkNode .REGEXP_COMPLEMENT #[b]).toEo _ ∧
      (∀ t, (mkNode .REGEXP_COMPLEMENT #[b]).toEo = _ → _)
    rw [toEo_k1 (op := .re_comp) rfl]
    exact ⟨tokenFlat (.complement b), by simp⟩
  · rename_i c a b
    cases h
    change FlatTerms (iteNode c a b).toEo _ ∧ (∀ t, (iteNode c a b).toEo = _ → _)
    rw [toEo_iteN]
    exact ⟨tokenFlat (.conditional c a b), by simp⟩
  · rename_i a
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, hb, rfl⟩ := h
    have hf := (ih a (by change sizeOf a < sizeOf (mkNode .REGEXP_STAR #[a]); simp [mkNode]; omega) hb).1
    refine ⟨?_, fun _ _ => ⟨a, rfl⟩⟩
    change FlatTerms (mkNode .REGEXP_STAR #[a]).toEo _
    rw [toEo_k1 (op := .re_mult) rfl]; exact starFlat hf.1
  · rename_i x
    cases h; rw [Node.toEo]
    exact ⟨tokenFlat (.free x), by simp⟩
  · rename_i x
    cases h; rw [Node.toEo]
    exact ⟨tokenFlat (.bound x), by simp⟩
  · rename_i k cs _ _ _ _ _ _
    split at h
    next hs =>
      have hmap : (cs.attach.toList.mapM (fun c => pieces? c.1)) = cs.toList.mapM pieces? := by
        calc
          _ = cs.attach.toList.unattach.mapM pieces? := (List.mapM_unattach (f := pieces?)).symm
          _ = _ := by simp [Array.toList_attach]
      rw [hmap] at h
      obtain ⟨ps, hp, hc⟩ := Option.bind_eq_some_iff.mp h
      have hf := decodeList hp (fun x hx _ hq => (ih x (by
        have hsize := Array.sizeOf_lt_of_mem (show x ∈ cs by simpa using hx)
        change sizeOf x < sizeOf (Node.app (.kind k) cs)
        simp [Node.app.sizeOf_spec]
        omega) hq).1)
      have hlen : 2 ≤ (cs.toList.map Node.toEo).length := by simpa using hs
      have hn (op : UserOp) (e : Term) (b : Term) :
          AciProof.chain op e (cs.toList.map Node.toEo) ≠ starTerm b := by
        generalize cs.toList.map Node.toEo = ts at hlen ⊢
        cases ts with
        | nil => simp at hlen
        | cons => simp [AciProof.chain, eoRightAssocNil, eoApp2]
      unfold combine? at hc
      split at hc
      · cases hc
        rw [toEo_chain_const (op := .re_concat) (e := eps) rfl hs]
        exact ⟨concatFlats hf, fun b hb => False.elim (hn _ _ b hb)⟩
      · cases hc
        rw [toEo_chain_const (op := .re_union) (e := .UOp .re_none) rfl hs]
        exact ⟨setFlats .union hf, fun b hb => False.elim (hn _ _ b hb)⟩
      · cases hc
        rw [toEo_chain_const (op := .re_inter) (e := .UOp .re_all) rfl hs]
        exact ⟨setFlats .inter hf, fun b hb => False.elim (hn _ _ b hb)⟩
      · cases hc
    next => cases h
  · split at h
    · rename_i ha
      cases h
      let a : ReAtom.Call := ⟨_, ha⟩
      exact ⟨tokenFlat (.call a), fun b hb => (a.neOp1 .re_mult b hb).elim⟩
    · cases h

/-- Inclusion and consumption use the same flattened operands. -/
theorem flattenPieces [LogosFacts] {n : Node} {p : Pieces} (h : pieces? n = some p) :
    __re_flatten (.Boolean true) n.toEo = reChain (piecesTerms p) :=
  (piecesSound h).1.1

private theorem flatFixedWith [LogosFacts] (p : List Token) {tail : List Term}
    (h : __re_flatten (.Boolean true) (reChain tail) = reChain tail) :
    __re_flatten (.Boolean true) (reChain (p.map tokenEo ++ tail)) = reChain (p.map tokenEo ++ tail) := by
  induction p with
  | nil => exact h
  | cons x xs ih =>
    change __re_flatten (.Boolean true) (eoApp2 .re_concat (tokenEo x) (reChain (xs.map tokenEo ++ tail))) = _
    exact (tokenFlat x).2 _ _ ih

mutual

private theorem flatPieces [LogosFacts] (r : Pieces) : __re_flatten (.Boolean true) (rePieces r) = rePieces r := by
  cases r with
  | fixed r =>
    change __re_flatten (.Boolean true) (reChain (r.map tokenEo)) = reChain (r.map tokenEo)
    simpa only [List.append_nil] using flatFixedWith r (tail := []) __re_flatten.eq_2
  | star p b q => exact flatFixedWith p ((starFlat (flatPieces b)).2 _ _ (flatPieces q))
  | setOp op p a b q => exact flatFixedWith p ((setFlat op (flatPieces a) (flatOperands op b)).2 _ _ (flatPieces q))
termination_by sizeOf r
decreasing_by all_goals (simp_wf <;> subst_vars <;> simp_wf <;> omega)

private theorem flatOperands [LogosFacts] (op : SetOp) (r : Operands) :
    __re_flatten (.Boolean false) (operandsTerm op r) = operandsTerm op r := by
  cases r with
  | last p => exact flattenSetWith op (flatPieces p) (flatIdentity op) (chain_ne regexOp _) (identityNe op)
  | next p q => exact flattenSetWith op (flatPieces p) (flatOperands op q) (chain_ne regexOp _) (operandsNe op q)
termination_by sizeOf r
decreasing_by all_goals (simp_wf <;> subst_vars <;> simp_wf <;> omega)

end

private theorem revSetWith (op : SetOp) {a b a' b' : Term} (ha : __re_rev_map_rev a eps = a')
    (hb : __re_rev_comp b = b') (hna : a' ≠ .Stuck) (hnb : b' ≠ .Stuck) :
    __re_rev_comp (eoApp2 op.termOp a b) = eoApp2 op.termOp a' b' := by
  cases op <;>
    change __eo_mk_apply (__eo_mk_apply (.UOp _) (__re_rev_map_rev a eps)) (__re_rev_comp b) = _ <;>
    rw [ha, hb] <;> exact mkBinary _ hna hnb

private theorem revIdentity (op : SetOp) : __re_rev_comp op.identity = op.identity := by cases op <;> rfl

private theorem revCompoundWith (p : List Token) {a b : Term} {ts : List Term} (tail : Pieces)
    (ha : __re_rev_comp a = b) (hb : b ≠ .Stuck) :
    __re_rev_map_rev (reChain (p.map tokenEo ++ a :: ts)) (rePieces tail) =
      __re_rev_map_rev (reChain ts) (reChain (b :: piecesTerms (tail.prepend p.reverse))) := by
  rw [revFixedWith, ← termsPrepend]
  change __re_rev_map_rev ((Term.Apply (.UOp .re_concat) a).Apply (reChain ts))
    (rePieces (tail.prepend p.reverse)) = _
  rw [__re_rev_map_rev.eq_3 _ _ _ (chain_ne regexOp _), ha, mkBinary .re_concat hb (chain_ne regexOp _)]
  rfl

mutual

private theorem revPiecesInto (r tail : Pieces) :
    __re_rev_map_rev (rePieces r) (rePieces tail) = rePieces (r.reverseInto tail) := by
  cases r with
  | fixed r =>
    have h := revFixedWith r [] (piecesTerms tail)
    simp only [List.append_nil] at h
    have he : rePieces ((Pieces.fixed r).reverseInto tail) = reChain (r.reverse.map tokenEo ++ piecesTerms tail) :=
      congrArg reChain (termsPrepend r.reverse tail)
    rw [he]
    exact h.trans (__re_rev_map_rev.eq_2 _ (chain_ne regexOp _))
  | star p b q =>
    change __re_rev_map_rev (reChain (p.map tokenEo ++ starTerm (rePieces b) :: piecesTerms q)) (rePieces tail) = _
    have hr : __re_rev_comp (starTerm (rePieces b)) = starTerm (rePieces b.reverse) := by
      change __eo_mk_apply (.UOp .re_mult) (__re_rev_map_rev (rePieces b) eps) = _
      rw [show __re_rev_map_rev (rePieces b) eps = rePieces b.reverse from revPiecesInto b (.fixed []),
        mk_apply (by simp) (chain_ne regexOp _)]
    rw [revCompoundWith p tail hr (by simp)]
    exact revPiecesInto q (.star [] b.reverse (tail.prepend p.reverse))
  | setOp op p a b q =>
    change __re_rev_map_rev (reChain (p.map tokenEo ++ operandsTerm op (.next a b) :: piecesTerms q)) (rePieces tail) = _
    have hA : __re_rev_map_rev (rePieces a) eps = rePieces a.reverse := revPiecesInto a (.fixed [])
    have hB := revOperands op b
    have h : __re_rev_comp (operandsTerm op (.next a b)) = operandsTerm op (.next a.reverse b.reverse) :=
      revSetWith op hA hB (chain_ne regexOp _) (operandsNe op _)
    rw [revCompoundWith p tail h (operandsNe op _)]
    exact revPiecesInto q (.setOp op [] a.reverse b.reverse (tail.prepend p.reverse))
termination_by sizeOf r
decreasing_by all_goals (simp_wf <;> subst_vars <;> simp_wf <;> omega)

private theorem revOperands (op : SetOp) (r : Operands) :
    __re_rev_comp (operandsTerm op r) = operandsTerm op r.reverse := by
  cases r with
  | last p => exact revSetWith op (revPiecesInto p (.fixed [])) (revIdentity op) (chain_ne regexOp _) (identityNe op)
  | next p q =>
    exact revSetWith op (revPiecesInto p (.fixed [])) (revOperands op q) (chain_ne regexOp _) (operandsNe op _)
termination_by sizeOf r
decreasing_by all_goals (simp_wf <;> subst_vars <;> simp_wf <;> omega)

end

private theorem revPieces (r : Pieces) : __re_rev_map_rev (rePieces r) eps = rePieces r.reverse :=
  revPiecesInto r (.fixed [])

private theorem lenOpaque {n : Node} (h : (Atom.opaque n).Good) : __eo_len n.toEo = .Stuck :=
  (opaqueLengthCode h).1

private abbrev reList (r : List Token) : Term := reChain (r.map tokenEo)

private def consumed : Option (List Atom × List Token) → Term
  | none => .Boolean false
  | some (s, r) => membership (strList s) (reList r)

private theorem lenChar (c : Nat) : __eo_is_eq (__eo_len (.String [c])) (.Numeral 1) = .Boolean true := rfl

private def consumeRemainder (tail : List Term) (fuel : List Atom) : Option (List Atom × List Token) → Term
  | none => .Boolean false
  | some (s, []) => __str_re_consume_rec (strList s) (reChain tail) (strList fuel)
  | some (s, r@(_ :: _)) => membership (strList s) (reChain (r.map tokenEo ++ tail))

private def compareResult (next same : Term) : Comparison → Term
  | .matched => next
  | .rejected => .Boolean false
  | .stalled | .unsupported => same

theorem sameOpaque_sound {a b : Node} (h : sameOpaque a b = true) : a.toEo = b.toEo := by
  unfold sameOpaque at h
  split at h
  · simp only [toEo, beq_iff_eq.mp h]
  · simp only [toEo, native_string_lit, beq_iff_eq.mp h]
  · rw [beq_iff_eq.mp h]

private theorem opaqueNeStuck {n : Node} (h : (Atom.opaque n).Good) : n.toEo ≠ .Stuck := by
  intro he
  have hT : termTy n.toEo = .Seq .Char := h.1
  rw [he, termTy_stuck] at hT; cases hT

private theorem compareSound (a : Atom) (p : Token) (s r f : Term) (ha : a.Good) (hf : f ≠ .Stuck)
    (hc : compareAtom a p ≠ .unsupported) :
    __str_re_consume_rec (eoApp2 .str_concat a.term s) (eoApp2 .re_concat (tokenEo p) r) f =
      compareResult (__str_re_consume_rec s r f)
        (membership (eoApp2 .str_concat a.term s) (eoApp2 .re_concat (tokenEo p) r)) (compareAtom a p) := by
  unfold eoApp2
  cases p with
  | complement | conditional | free | bound | call =>
    rw [tokenEo]
    try rw [eoApp1]
    rw [__str_re_consume_rec.eq_10 _ _ _ _ _ (by simp) (by simp) (by simp)
      (by simp) (by simp) hf (by simp), __str_re_consume_rec.eq_14 _ _ _ (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) hf (by simp)]
    rw [compareAtom] <;> first
      | rfl
      | simp
      | (rw [__str_membership_re]
         simp [__eo_is_eq, native_and, native_not, native_teq, Ne.symm (ReAtom.Call.neOp1 _ _ _)]
         rfl)
  | anyChar =>
    rw [tokenEo, __str_re_consume_rec.eq_7 _ _ _ _ hf]
    cases a with
    | char => rfl
    | «opaque» n => rw [Atom.term, lenOpaque ha, compareAtom] <;> first | rfl | simp
  | range lo hi =>
    rw [tokenEo, eoApp2, __str_re_consume_rec.eq_6 _ _ _ _ _ _ hf]
    cases a with
    | «opaque» n => rw [Atom.term, lenOpaque ha, compareAtom] <;> first | rfl | simp
    | char c =>
      cases lo with
      | symbolic n hn => rw [Endpoint.eo, (symbolicTests hn).1]; rfl
      | char lo =>
        cases hi with
        | symbolic n hn => simp only [Endpoint.eo, (symbolicTests hn).1]; rfl
        | char hi =>
          change __eo_ite (.Boolean true)
            (__eo_ite (__eo_requires (.Boolean true) (.Boolean true)
              (__str_eval_str_in_re_rec (__str_flatten (__eo_list_singleton_intro (.UOp .str_concat) (.String [c])))
                (eoApp2 .re_range (.String [lo]) (.String [hi])))) _ _) _ = _
          rw [eo_ite_true, requires_true, flatten [c] (by change (1 : Int) < 4294967296; decide),
            ReAtom.rangeMembership, compareAtom]
          cases ReAtom.inside lo c hi <;> rfl
  | literal l =>
    rw [tokenEo, eoApp1, __str_re_consume_rec.eq_5 _ _ _ _ _ (letterNonempty l) hf]
    cases l with
    | char d =>
      cases a with
      | char c =>
        rw [compareAtom, Atom.term, Letter.atom, Atom.term]
        by_cases he : c = d.val
        · rw [he, eo_eq_self (by simp), eo_ite_true, beq_self_eq_true]; rfl
        · rw [eo_eq (by simp) (by simp), decide_eq_false (by simp [Ne.symm he]), eo_ite_false, lenChar, lenChar,
            ite_eq_right (by simpa using he)]
          rfl
      | «opaque» n =>
        rw [Atom.term, Letter.atom, Atom.term, eo_eq (opaqueNeStuck ha) (by simp),
          decide_eq_false (Ne.symm (ha.2 _)), eo_ite_false, lenOpaque ha, compareAtom] <;> first | rfl | simp
    | «opaque» m ho ht =>
      have hm := opaqueGood ho ht
      cases a with
      | char c =>
        rw [Atom.term, Letter.atom, Atom.term, eo_eq (by simp) (opaqueNeStuck hm),
          decide_eq_false (hm.2 _), eo_ite_false, lenOpaque hm, compareAtom] <;> first | rfl | simp
      | «opaque» n =>
        rw [Atom.term, Letter.atom, Atom.term, compareAtom]
        split
        · rename_i he
          rw [sameOpaque_sound he, eo_eq_self (opaqueNeStuck hm), eo_ite_true]
          rfl
        · split
          · rename_i hn
            rw [eo_eq (opaqueNeStuck ha) (opaqueNeStuck hm), decide_eq_false (Ne.symm (EoNeProof.eoNe_sound hn)),
              eo_ite_false, lenOpaque ha, lenOpaque hm]
            rfl
          · exact False.elim (hc (by rw [compareAtom]; simp_all))

private theorem consumePrefixSound (s : List Atom) (r : List Token) (tail : List Term) (fuel : List Atom)
    (hs : ∀ a ∈ s, a.Good) {budget left : Nat} {out : Option (List Atom × List Token)}
    (h : consumeMetered s r budget = some (out, left)) :
    __str_re_consume_rec (strList s) (reChain (r.map tokenEo ++ tail)) (strList fuel) =
      consumeRemainder tail fuel out := by
  have hf := chain_ne WordChain.listOp (fuel.map Atom.term)
  induction s generalizing r budget with
  | nil =>
    cases h
    cases r with
    | nil => rfl
    | cons p ps =>
      have hn : tokenEo p ≠ eps := by
        cases p with
        | literal l => simpa [tokenEo, eoApp1, empty] using letterNonempty l
        | _ => simp [tokenEo, eoApp1, eoApp2]
      apply __str_re_consume_rec.eq_14 <;> first | exact hf |
        simp [eoApp2, AciProof.chain, eoRightAssocNil, empty, show tokenEo p ≠
          (.UOp .str_to_re : Term).Apply (.String []) from hn]
  | cons a as ih =>
    cases r with
    | nil => cases h; rfl
    | cons p ps =>
      cases budget with
      | zero => cases h
      | succ n =>
        rw [consumeMetered.eq_1] at h
        have hc : compareAtom a p ≠ .unsupported := by intro he; rw [he] at h; cases h
        change __str_re_consume_rec (eoApp2 .str_concat a.term (strList as))
          (eoApp2 .re_concat (tokenEo p) (reChain (ps.map tokenEo ++ tail))) (strList fuel) = _
        rw [compareSound _ _ _ _ _ (hs _ (by simp)) hf hc]
        cases he : compareAtom a p <;> rw [he] at h
        · exact ih ps (fun x hx => hs x (by simp [hx])) h
        · cases h; rfl
        · cases h; rfl
        · cases h

private theorem consumeSound (s : List Atom) (r : List Token) (fuel : List Atom)
    (hs : ∀ a ∈ s, a.Good) {budget left : Nat} {out : Option (List Atom × List Token)}
    (h : consumeMetered s r budget = some (out, left)) :
    __str_re_consume_rec (strList s) (reList r) (strList fuel) = consumed out := by
  have hc := consumePrefixSound s r [] fuel hs h
  simp only [List.append_nil] at hc
  refine hc.trans ?_
  cases out with
  | none => rfl
  | some pair =>
    obtain ⟨ss, rs⟩ := pair
    cases rs with
    | nil =>
      change __str_re_consume_rec (strList ss) eps (strList fuel) = membership (strList ss) eps
      cases ss <;>
        (apply __str_re_consume_rec.eq_14 <;> first | exact chain_ne WordChain.listOp _ |
          simp [eoApp2, AciProof.chain, eoRightAssocNil, empty])
    | cons p ps =>
      change membership (strList ss) (reChain (((p :: ps).map tokenEo) ++ [])) = _
      rw [List.append_nil]
      rfl

private theorem strChainInj {xs ys : List Term} (h : strChain xs = strChain ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [AciProof.chain, eoRightAssocNil, eoApp2, empty]
  | cons x xs ih =>
    cases ys with
    | nil => simp [AciProof.chain, eoRightAssocNil, eoApp2, empty] at h
    | cons y ys =>
      change eoApp2 .str_concat x (strChain xs) = eoApp2 .str_concat y (strChain ys) at h
      have hh : x = y ∧ strChain xs = strChain ys := by simpa only [eoApp2, Term.Apply.injEq, true_and] using h
      rw [hh.1, ih hh.2]

private def pieceConsumed : Pass → Term
  | none => .Boolean false
  | some (s, r) => membership (strList s) (rePieces r)

private def PassGood : Pass → Prop
  | none => True
  | some (s, _) => ∀ a ∈ s, a.Good

private theorem fixedPassEo (o : Option (List Atom × List Token)) : pieceConsumed (fixedPass o) = consumed o := by
  cases o with
  | none => rfl
  | some pair => cases pair; rfl

private theorem starOnEmpty (b q : Pieces) (fuel : List Atom) :
    __str_re_consume_rec empty (rePieces (.star [] b q)) (strList fuel) =
      membership empty (rePieces (.star [] b q)) := by
  change __str_re_consume_rec empty ((Term.Apply (.UOp .re_concat) (starTerm (rePieces b))).Apply (rePieces q))
    (strList fuel) = _
  apply __str_re_consume_rec.eq_14 <;> first | exact chain_ne WordChain.listOp _ | simp

private theorem starNoFuel (b q : Pieces) (s : List Atom) :
    __str_re_consume_rec (strList s) (rePieces (.star [] b q)) empty =
      membership (strList s) (rePieces (.star [] b q)) := by
  cases s with
  | nil => exact starOnEmpty b q []
  | cons a as => exact __str_re_consume_rec.eq_9 empty _ _ _ _ (by simp) (by simp)

private theorem isEqFalseMembership (s r : Term) :
    __eo_is_eq (membership s r) (.Boolean false) = .Boolean false := by
  simp [__eo_is_eq, eoApp2, native_and, native_not, native_teq]

private theorem isEqFalsePieces (o : Pass) : __eo_is_eq (pieceConsumed o) (.Boolean false) = .Boolean o.isNone := by
  cases o with
  | none => rfl
  | some p =>
    obtain ⟨s, r⟩ := p
    exact isEqFalseMembership _ _

private theorem iteIsEqSame (t v : Term) : __eo_ite (__eo_is_eq t (.Boolean false)) v v = v := by
  have h (b : Bool) : __eo_ite (.Boolean b) v v = v := by cases b <;> rfl
  exact h _

private theorem consumeMeteredDrop {s ss : List Atom} {r rs : List Token} {budget left : Nat}
    (h : consumeMetered s r budget = some (some (ss, rs), left)) :
    s.drop (budget - left) = ss ∧ left ≤ budget ∧ budget - left ≤ s.length := by
  induction s generalizing r budget left with
  | nil => cases h; simp
  | cons a as ih =>
    cases r with
    | nil => cases a <;> cases h <;> simp
    | cons p ps =>
      cases budget with
      | zero => cases h
      | succ n =>
        rw [consumeMetered.eq_1] at h
        split at h
        · obtain ⟨hDrop, hLeft, hLen⟩ := ih h
          have he : n + 1 - left = (n - left) + 1 := by omega
          rw [he, List.drop_succ_cons]
          exact ⟨hDrop, by omega, by simp only [List.length_cons]; omega⟩
        · cases h
        · cases h; simp
        · cases h

private def OperandSpec (s : List Atom) (t : Term) : OperandMatch → Prop
  | .rejected => t = .Boolean false
  | .stalled => ∃ ss r, t = membership (strList ss) r ∧ r ≠ eps ∧ r ≠ .Stuck
  | .matched length => t = membership (strList (s.drop length)) eps ∧ length ≤ s.length

private theorem stalledSet (op : SetOp) (s : List Atom) (r : Operands) :
    OperandSpec s (membership (strList s) (operandsTerm op r)) .stalled := by
  refine ⟨s, operandsTerm op r, rfl, ?_, operandsNe op r⟩
  cases op <;> cases r <;> simp [operandsTerm, SetOp.termOp, eoApp2]

private theorem operandIsRejected {s : List Atom} {t : Term} {out : OperandMatch} (h : OperandSpec s t out) :
    __eo_is_eq t (.Boolean false) = .Boolean out.isRejected := by
  cases out with
  | rejected => change t = .Boolean false at h; rw [h]; rfl
  | stalled => obtain ⟨ss, r, rfl, _, _⟩ := h; exact isEqFalseMembership _ _
  | matched length => obtain ⟨rfl, _⟩ := h; exact isEqFalseMembership _ _

private def rejectedOperand (op : SetOp) (other : Term) : Term :=
  match op with
  | .union => other
  | .inter => .Boolean false

private def mergeSetTerms (op : SetOp) (original first rest : Term) : Term :=
  __eo_ite (__eo_is_eq first (.Boolean false)) (rejectedOperand op rest)
    (__eo_ite (__eo_eq (__str_membership_re first) eps)
      (__eo_ite (__eo_is_eq rest (.Boolean false)) (rejectedOperand op first)
        (__eo_ite (__eo_eq first rest) first original))
      (match op with
      | .union => original
      | .inter => __eo_ite (__eo_is_eq rest (.Boolean false)) (.Boolean false) original))

private theorem mergeMatchedSound (op : SetOp) (s : List Atom) (n : Nat) (r : Operands) {t : Term} {o : OperandMatch}
    (hn : n ≤ s.length) (h : OperandSpec s t o) :
    let first := membership (strList (s.drop n)) eps
    OperandSpec s (__eo_ite (__eo_is_eq t (.Boolean false)) (rejectedOperand op first)
      (__eo_ite (__eo_eq first t) first (membership (strList s) (operandsTerm op r))))
        (OperandMatch.mergeMatched op n o) := by
  dsimp only
  cases o with
  | rejected =>
    change t = .Boolean false at h
    rw [h, show __eo_is_eq (.Boolean false) (.Boolean false) = .Boolean true from rfl, eo_ite_true]
    cases op
    · exact ⟨rfl, hn⟩
    · rfl
  | stalled =>
    obtain ⟨ss, rt, ht, hEps, _⟩ := h
    have hDiff : membership (strList ss) rt ≠ membership (strList (s.drop n)) eps := by
      intro he
      exact hEps (congrArg __str_membership_re he)
    rw [ht, isEqFalseMembership, eo_ite_false, eo_eq (by simp [eoApp2]) (by simp [eoApp2]),
      decide_eq_false hDiff, eo_ite_false]
    exact stalledSet op s r
  | matched m =>
    obtain ⟨ht, hm⟩ := h
    rw [ht, isEqFalseMembership, eo_ite_false]
    by_cases he : n = m
    · subst m
      rw [eo_eq_self (by simp [eoApp2]), eo_ite_true]
      simpa [OperandMatch.mergeMatched] using (show OperandSpec s (membership (strList (s.drop n)) eps) (.matched n) from
        ⟨rfl, hn⟩)
    · have hDiff : membership (strList (s.drop m)) eps ≠ membership (strList (s.drop n)) eps := by
        intro hEq
        have hh : strList (s.drop m) = strList (s.drop n) := congrArg __str_membership_str hEq
        have hl := congrArg List.length (strChainInj hh)
        simp only [List.length_map, List.length_drop] at hl
        omega
      rw [eo_eq (by simp [eoApp2]) (by simp [eoApp2]), decide_eq_false hDiff, eo_ite_false]
      simpa [OperandMatch.mergeMatched, he] using stalledSet op s r

private def cpcConsumeSet (op : SetOp) : Term → Term → Term → Term :=
  match op with
  | .union => __str_re_consume_union
  | .inter => __str_re_consume_inter

private theorem setConsumeLast (op : SetOp) (s p fuel : Term) (hs : s ≠ .Stuck) (hf : fuel ≠ .Stuck) :
    cpcConsumeSet op s (eoApp2 op.termOp p op.identity) fuel = __str_re_consume_rec s p fuel := by
  cases op
  · exact __str_re_consume_union.eq_3 _ _ _ hs hf
  · exact __str_re_consume_inter.eq_3 _ _ _ hs hf

private theorem setConsumeNext (op : SetOp) (s p q fuel : Term) (hs : s ≠ .Stuck) (hf : fuel ≠ .Stuck)
    (hq : q ≠ op.identity) : cpcConsumeSet op s (eoApp2 op.termOp p q) fuel =
      mergeSetTerms op (membership s (eoApp2 op.termOp p q)) (__str_re_consume_rec s p fuel)
        (cpcConsumeSet op s q fuel) := by
  cases op
  · exact __str_re_consume_union.eq_4 _ _ _ _ hq hs hf
  · exact __str_re_consume_inter.eq_4 _ _ _ _ hq hs hf

private theorem setHeadOnEmpty (op : SetOp) (a : Pieces) (b : Operands) (tail fuel : Term)
    (hf : fuel ≠ .Stuck) : __str_re_consume_rec empty (eoApp2 .re_concat (operandsTerm op (.next a b)) tail) fuel =
      membership empty (eoApp2 .re_concat (operandsTerm op (.next a b)) tail) := by
  change __str_re_consume_rec empty
    ((Term.Apply (.UOp .re_concat) (operandsTerm op (.next a b))).Apply tail) fuel = _
  apply __str_re_consume_rec.eq_14 <;> first
    | exact hf
    | cases op <;> simp [operandsTerm, SetOp.termOp, eoApp2]

private theorem consumeSetRec (op : SetOp) (s : Term) (a : Pieces) (b : Operands) (fuel : Term)
    (hs : s ≠ .Stuck) (hf : fuel ≠ .Stuck) :
    __str_re_consume_rec s (operandsTerm op (.next a b)) fuel = cpcConsumeSet op s (operandsTerm op (.next a b)) fuel := by
  cases op
  · exact __str_re_consume_rec.eq_13 _ _ _ _ hs hf
  · exact __str_re_consume_rec.eq_12 _ _ _ _ hs hf

private def resumeSet (s : List Atom) (head tail fuel : Term) : OperandMatch → Term
  | .rejected => .Boolean false
  | .stalled => membership (strList s) (eoApp2 .re_concat head tail)
  | .matched length => __str_re_consume_rec (strList (s.drop length)) tail fuel

private theorem consumeSetHeadSound (op : SetOp) (x : Atom) (xs : List Atom) (a : Pieces) (b : Operands)
    (tail fuel : Term) {chosen : OperandMatch} (hf : fuel ≠ .Stuck)
    (h : OperandSpec (x :: xs) (cpcConsumeSet op (strList (x :: xs)) (operandsTerm op (.next a b)) fuel) chosen) :
    __str_re_consume_rec (strList (x :: xs)) (eoApp2 .re_concat (operandsTerm op (.next a b)) tail) fuel =
      resumeSet (x :: xs) (operandsTerm op (.next a b)) tail fuel chosen := by
  let st := (Term.Apply (.UOp .str_concat) x.term).Apply (strList xs)
  let un := operandsTerm op (.next a b)
  have hRec := __str_re_consume_rec.eq_10 fuel x.term (strList xs) un tail
    (by cases op <;> simp [un, operandsTerm, SetOp.termOp, eoApp2])
    (by cases op <;> simp [un, operandsTerm, SetOp.termOp, eoApp2])
    (by cases op <;> simp [un, operandsTerm, SetOp.termOp, eoApp2])
    (by cases op <;> simp [un, operandsTerm, SetOp.termOp, eoApp2])
    (by cases op <;> simp [un, operandsTerm, SetOp.termOp, eoApp2]) hf
    (by cases op <;> simp [un, operandsTerm, SetOp.termOp, eoApp2])
  have hUn := consumeSetRec op st a b fuel (by simp [st]) hf
  change OperandSpec (x :: xs) (cpcConsumeSet op st un fuel) chosen at h
  change __str_re_consume_rec st ((Term.Apply (.UOp .re_concat) un).Apply tail) fuel = _
  rw [hRec, hUn]
  cases chosen with
  | rejected =>
    change cpcConsumeSet op st un fuel = .Boolean false at h
    rw [h, show __eo_is_eq (.Boolean false) (.Boolean false) = .Boolean true from rfl, eo_ite_true]
    rfl
  | stalled =>
    obtain ⟨ss, r, ht, hEps, hN⟩ := h
    have hTest : __eo_is_eq r eps = .Boolean false := by
      simp [__eo_is_eq, native_and, native_not, native_teq, hN, Ne.symm hEps]
    rw [ht, isEqFalseMembership, eo_ite_false,
      show __str_membership_re (membership (strList ss) r) = r from rfl, hTest, eo_ite_false]
    rfl
  | matched k =>
    obtain ⟨ht, _⟩ := h
    rw [ht, isEqFalseMembership, eo_ite_false,
      show __str_membership_re (membership (strList ((x :: xs).drop k)) eps) = eps from rfl,
      show __eo_is_eq eps eps = .Boolean true from rfl, eo_ite_true]
    rfl

/-- The budget can include lookahead. The consumed count tracks only characters
removed from the input of a successful pass. -/
private def ConsumptionTracks (s : List Atom) (r : Consumption) : Prop :=
  ∀ ss q, r.pass = some (ss, q) → s.drop r.consumed = ss ∧ r.consumed ≤ s.length

private structure ConsumptionSpec (s : List Atom) (t : Term) (r : Consumption) : Prop where
  computes : t = pieceConsumed r.pass
  tracks : ConsumptionTracks s r

private theorem ConsumptionTracks.ok {s ss : List Atom} {q : Pieces} {used left : Nat}
    (hd : s.drop used = ss) (hl : used ≤ s.length) :
    ConsumptionTracks s ⟨some (ss, q), used, left⟩ := by
  intro xs ps h
  cases h
  exact ⟨hd, hl⟩

private theorem ConsumptionSpec.unchanged {s : List Atom} {q : Pieces} {t : Term} {left : Nat}
    (h : t = membership (strList s) (rePieces q)) :
    ConsumptionSpec s t ⟨some (s, q), 0, left⟩ :=
  ⟨h, ConsumptionTracks.ok rfl (Nat.zero_le _)⟩

private theorem ConsumptionSpec.rejected {s : List Atom} {t : Term} {used left : Nat}
    (h : t = .Boolean false) : ConsumptionSpec s t ⟨none, used, left⟩ :=
  ⟨h, fun _ _ he => by cases he⟩

private theorem ConsumptionSpec.advance {s ss : List Atom} {t : Term} {r : Consumption} {used : Nat}
    (h : ConsumptionSpec ss t r) (hd : s.drop used = ss) (hl : used ≤ s.length) :
    ConsumptionSpec s t (r.advance used) := by
  refine ⟨h.computes, fun xs q he => ?_⟩
  obtain ⟨hx, hn⟩ := h.tracks xs q he
  constructor
  · change s.drop (used + r.consumed) = xs
    rw [← List.drop_drop, hd, hx]
  · change used + r.consumed ≤ s.length
    rw [← hd, List.length_drop] at hn
    omega

private theorem ConsumptionSpec.good {s : List Atom} {t : Term} {r : Consumption}
    (h : ConsumptionSpec s t r) (hg : ∀ a ∈ s, a.Good) : PassGood r.pass := by
  cases he : r.pass with
  | none => trivial
  | some p =>
    obtain ⟨ss, q⟩ := p
    obtain ⟨hd, _⟩ := h.tracks ss q he
    exact fun a ha => hg a ((List.drop_sublist _ _).subset (by rw [hd]; exact ha))

private theorem piecesNeEps {p : Pieces} (h0 : p ≠ .fixed []) : rePieces p ≠ eps := by
  cases p with
  | fixed p =>
    cases p with
    | nil => exact absurd rfl h0
    | cons x xs => simp [piecesTerms, AciProof.chain, eoRightAssocNil, eoApp2, eps]
  | star p b q => cases p <;> simp [piecesTerms, AciProof.chain, eoRightAssocNil, eoApp2, eps]
  | setOp op p a b q => cases p <;> simp [piecesTerms, AciProof.chain, eoRightAssocNil, eoApp2, eps]

private theorem ConsumptionSpec.operand {s : List Atom} {t : Term} {r : Consumption}
    (h : ConsumptionSpec s t r) : OperandSpec s t r.operandMatch := by
  cases he : r.pass with
  | none =>
    rw [Consumption.operandMatch, he]
    exact h.computes.trans (congrArg pieceConsumed he)
  | some p =>
    obtain ⟨ss, q⟩ := p
    have ht : t = membership (strList ss) (rePieces q) := h.computes.trans (congrArg pieceConsumed he)
    by_cases hq : q = .fixed []
    · subst q
      rw [Consumption.operandMatch, he]
      obtain ⟨hd, hl⟩ := h.tracks _ _ he
      exact ⟨by rw [hd]; exact ht, hl⟩
    · have hh : r.operandMatch = .stalled := by
        cases q with
        | fixed ps => cases ps with
          | nil => exact absurd rfl hq
          | cons p ps => simp [Consumption.operandMatch, he]
        | star _ _ _ | setOp _ _ _ _ _ => simp [Consumption.operandMatch, he]
      rw [hh]
      exact ⟨ss, rePieces q, ht, piecesNeEps hq, chain_ne regexOp _⟩

mutual

private theorem consumeSetSound (op : SetOp) (s fuel : List Atom) (r : Operands) {budget left : Nat} {out : OperandMatch}
    (h : consumeSet op s fuel r budget = some (out, left)) (hg : ∀ a ∈ s, a.Good) :
    OperandSpec s (cpcConsumeSet op (strList s) (operandsTerm op r) (strList fuel)) out := by
  have hs := chain_ne WordChain.listOp (s.map Atom.term)
  have hf := chain_ne WordChain.listOp (fuel.map Atom.term)
  cases r with
  | last p =>
    change OperandSpec s (cpcConsumeSet op (strList s) (eoApp2 op.termOp (rePieces p) op.identity)
      (strList fuel)) out
    rw [setConsumeLast op _ _ _ hs hf]
    rw [consumeSet.eq_1] at h
    cases hp : consumePieces s fuel p budget with
    | none => simp [hp] at h
    | some branch =>
      have ho : branch.operandMatch = out := by
        exact (Prod.mk.inj (Option.some.inj (by simpa [hp] using h))).1
      rw [← ho]
      exact (consumePiecesSound s fuel p budget hp hg).operand
  | next p q =>
    change OperandSpec s (cpcConsumeSet op (strList s) (eoApp2 op.termOp (rePieces p) (operandsTerm op q))
      (strList fuel)) out
    rw [setConsumeNext op _ _ _ _ hs hf (operandsNotIdentity op q)]
    unfold mergeSetTerms
    cases hp : consumePieces s fuel p budget with
    | none => simp [consumeSet, hp] at h
    | some pair =>
      let rest := pair.remaining
      have hp' := (consumePiecesSound s fuel p budget hp hg).operand
      cases hb : pair.operandMatch with
      | rejected =>
        rw [hb] at hp'
        rw [operandIsRejected hp', show OperandMatch.rejected.isRejected = true from rfl, eo_ite_true]
        cases op with
        | union => exact consumeSetSound .union s fuel q (by simpa [consumeSet, hp, hb, rest] using h) hg
        | inter =>
          have hh : some (.rejected, rest) = some (out, left) := by simpa [consumeSet, hp, hb, rest] using h
          rw [← (Prod.mk.inj (Option.some.inj hh)).1]
          rfl
      | stalled =>
        rw [hb] at hp'
        obtain ⟨ss, rt, ht, hEps, hN⟩ := hp'
        rw [ht, isEqFalseMembership, eo_ite_false, show __str_membership_re (membership (strList ss) rt) = rt from rfl,
          eo_eq hN regexOp.ne, decide_eq_false (Ne.symm hEps), eo_ite_false]
        cases op with
        | union =>
          have hh : some (.stalled, rest) = some (out, left) := by simpa [consumeSet, hp, hb, rest] using h
          rw [← (Prod.mk.inj (Option.some.inj hh)).1]
          exact stalledSet .union s (.next p q)
        | inter =>
          cases hq : consumeSet .inter s fuel q rest with
          | none => simp [consumeSet, hp, hb, hq, rest] at h
          | some pair =>
            obtain ⟨other, spare⟩ := pair
            have hh : some ((if other.isRejected then .rejected else .stalled), spare) = some (out, left) := by
              simpa [consumeSet, hp, hb, hq, rest] using h
            cases hh
            change OperandSpec s (__eo_ite (__eo_is_eq (cpcConsumeSet .inter (strList s) (operandsTerm .inter q)
              (strList fuel)) (.Boolean false)) (.Boolean false) (membership (strList s) (operandsTerm .inter (.next p q)))) _
            rw [operandIsRejected (consumeSetSound .inter s fuel q hq hg)]
            cases other.isRejected
            · rw [eo_ite_false]; exact stalledSet .inter s (.next p q)
            · rw [eo_ite_true]; rfl
      | matched n =>
        rw [hb] at hp'
        cases hq : consumeSet op s fuel q rest with
        | none => simp [consumeSet, hp, hb, hq, rest] at h
        | some pair =>
          obtain ⟨other, spare⟩ := pair
          have hh : some (OperandMatch.mergeMatched op n other, spare) = some (out, left) := by
            simpa [consumeSet, hp, hb, hq, rest] using h
          cases hh
          obtain ⟨ht, hn⟩ := hp'
          rw [ht, isEqFalseMembership, eo_ite_false,
            show __str_membership_re (membership (strList (s.drop n)) eps) = eps from rfl,
            eo_eq_self regexOp.ne, eo_ite_true]
          exact mergeMatchedSound op s n (.next p q) hn (consumeSetSound op s fuel q hq hg)

termination_by (r.depth, fuel.length, 1)
decreasing_by
  all_goals simp_wf
  all_goals subst r
  all_goals apply Prod.Lex.left
  all_goals simp [Operands.depth] <;> omega

private theorem consumePiecesSound (s fuel : List Atom) (r : Pieces) (budget : Nat) {out : Consumption}
    (h : consumePieces s fuel r budget = some out) (hg : ∀ a ∈ s, a.Good) :
    ConsumptionSpec s (__str_re_consume_rec (strList s) (rePieces r) (strList fuel)) out := by
  cases budget with
  | zero => rw [consumePieces.eq_4 _ _ _ _ (by simp)] at h; cases h
  | succ n =>
    cases r with
    | fixed p =>
      rw [consumePieces.eq_1] at h
      cases he : consumeMetered s p n with
      | none => simp [he] at h
      | some pair =>
        obtain ⟨used, rest⟩ := pair
        have ho : (⟨fixedPass used, n - rest, rest⟩ : Consumption) = out := by simpa [he] using h
        subst out
        refine ⟨(consumeSound s p fuel hg he).trans (fixedPassEo _).symm, ?_⟩
        cases used with
        | none => exact fun _ _ he => by cases he
        | some p =>
          obtain ⟨ss, rs⟩ := p
          obtain ⟨hd, _, hl⟩ := consumeMeteredDrop he
          exact ConsumptionTracks.ok hd hl
    | star p b q =>
      rw [consumePieces.eq_2] at h
      cases he : consumeMetered s p n with
      | none => simp [he] at h
      | some pair =>
        obtain ⟨used, rest⟩ := pair
        change ConsumptionSpec s (__str_re_consume_rec (strList s)
          (reChain (p.map tokenEo ++ starTerm (rePieces b) :: piecesTerms q)) (strList fuel)) out
        rw [consumePrefixSound s p _ fuel hg he]
        cases used with
        | none =>
          have ho : (⟨none, 0, rest⟩ : Consumption) = out := by simpa [he] using h
          subst out
          exact ConsumptionSpec.rejected rfl
        | some used =>
          obtain ⟨ss, ps⟩ := used
          obtain ⟨hd, _, hl⟩ := consumeMeteredDrop he
          have hs : ∀ a ∈ ss, a.Good := fun a ha => hg a ((List.drop_sublist _ _).subset (by rw [hd]; exact ha))
          cases ps with
          | nil =>
            cases hNext : consumeInnerStar b q ss fuel rest with
            | none => simp [he, hNext] at h
            | some tail =>
              have ho : tail.advance (n - rest) = out := by simpa [he, hNext] using h
              subst out
              exact (consumeInnerStarSound b q ss fuel rest hNext hs).advance hd hl
          | cons t ts =>
            have ho : (⟨some (ss, .star (t :: ts) b q), n - rest, rest⟩ : Consumption) = out := by
              simpa [he] using h
            subst out
            exact ⟨rfl, ConsumptionTracks.ok hd hl⟩
    | setOp op p a b q =>
      rw [consumePieces.eq_3] at h
      cases he : consumeMetered s p n with
      | none => simp [he] at h
      | some pair =>
        obtain ⟨used, rest⟩ := pair
        change ConsumptionSpec s (__str_re_consume_rec (strList s)
          (reChain (p.map tokenEo ++ operandsTerm op (.next a b) :: piecesTerms q)) (strList fuel)) out
        rw [consumePrefixSound s p _ fuel hg he]
        cases used with
        | none =>
          have ho : (⟨none, 0, rest⟩ : Consumption) = out := by simpa [he] using h
          subst out
          exact ConsumptionSpec.rejected rfl
        | some used =>
          obtain ⟨ss, ps⟩ := used
          obtain ⟨hd, _, hl⟩ := consumeMeteredDrop he
          have hs : ∀ x ∈ ss, x.Good := fun x hx => hg x ((List.drop_sublist _ _).subset (by rw [hd]; exact hx))
          cases ps with
          | cons t ts =>
            have ho : (⟨some (ss, .setOp op (t :: ts) a b q), n - rest, rest⟩ : Consumption) = out := by
              simpa [he] using h
            subst out
            exact ⟨rfl, ConsumptionTracks.ok hd hl⟩
          | nil =>
            cases ss with
            | nil =>
              have ho : (⟨some ([], .setOp op [] a b q), n - rest, rest⟩ : Consumption) = out := by
                simpa [he] using h
              subst out
              exact ⟨setHeadOnEmpty op a b (rePieces q) (strList fuel) (chain_ne WordChain.listOp _),
                ConsumptionTracks.ok hd hl⟩
            | cons x xs =>
              cases hu : consumeSet op (x :: xs) fuel (.next a b) rest with
              | none => simp [he, hu] at h
              | some pair =>
                obtain ⟨chosen, remain⟩ := pair
                change ConsumptionSpec s (__str_re_consume_rec (strList (x :: xs))
                  (eoApp2 .re_concat (operandsTerm op (.next a b)) (rePieces q)) (strList fuel)) out
                have hSpec := consumeSetSound op _ fuel _ hu hs
                rw [consumeSetHeadSound op x xs a b (rePieces q) (strList fuel)
                  (chain_ne WordChain.listOp _) hSpec]
                cases chosen with
                | rejected =>
                  have ho : (⟨none, 0, remain⟩ : Consumption) = out := by simpa [he, hu] using h
                  subst out
                  exact ConsumptionSpec.rejected rfl
                | stalled =>
                  have ho : (⟨some (x :: xs, .setOp op [] a b q), n - rest, remain⟩ : Consumption) = out := by
                    simpa [he, hu] using h
                  subst out
                  exact ⟨rfl, ConsumptionTracks.ok hd hl⟩
                | matched k =>
                  cases hn : consumePieces ((x :: xs).drop k) fuel q remain with
                  | none => simp [he, hu, hn] at h
                  | some tail =>
                    have ho : tail.advance (n - rest + k) = out := by simpa [he, hu, hn] using h
                    subst out
                    have hk := hSpec.2
                    have hLen : n - rest + k ≤ s.length := by
                      rw [← hd, List.length_drop] at hk
                      omega
                    have hDrop : s.drop (n - rest + k) = (x :: xs).drop k := by rw [← List.drop_drop, hd]
                    exact (consumePiecesSound _ fuel q remain hn
                      (fun y hy => hs y ((List.drop_sublist _ _).subset hy))).advance hDrop hLen
termination_by (r.depth, fuel.length, 1)
decreasing_by
  all_goals simp_wf
  all_goals subst r
  all_goals first
    | exact Prod.Lex.right _ (Prod.Lex.right _ (by decide))
    | (apply Prod.Lex.left; simp [Pieces.depth, Operands.depth]; omega)

private theorem consumeInnerStarSound (b q : Pieces) (s fuel : List Atom) (budget : Nat)
    {out : Consumption} (h : consumeInnerStar b q s fuel budget = some out) (hg : ∀ a ∈ s, a.Good) :
    ConsumptionSpec s (__str_re_consume_rec (strList s) (rePieces (.star [] b q)) (strList fuel)) out := by
  cases budget with
  | zero => rw [consumeInnerStar.eq_3 _ _ _ _ _ (by simp)] at h; cases h
  | succ n =>
    cases fuel with
    | nil =>
      rw [consumeInnerStar.eq_2 _ _ _ _ _ (by simp)] at h
      change some (⟨some (s, Pieces.star [] b q), 0, n⟩ : Consumption) = some out at h
      cases h
      exact ConsumptionSpec.unchanged (starNoFuel b q s)
    | cons f fuel =>
      cases s with
      | nil =>
        rw [consumeInnerStar.eq_2 _ _ _ _ _ (by simp)] at h
        change some (⟨some ([], Pieces.star [] b q), 0, n⟩ : Consumption) = some out at h
        cases h
        exact ConsumptionSpec.unchanged (starOnEmpty b q (f :: fuel))
      | cons a as =>
        rw [consumeInnerStar.eq_1] at h
        cases hm : consumePieces (a :: as) (f :: fuel) b n with
        | none => simp [hm] at h
        | some body =>
          let s := a :: as
          let fs := f :: fuel
          have he : __str_re_consume_rec (strList s) (rePieces (.star [] b q)) (strList fs) = _ :=
            __str_re_consume_rec.eq_8 a.term (strList as) (rePieces b) (rePieces q) f.term (strList fuel)
          change ConsumptionSpec s (__str_re_consume_rec (strList s) (rePieces (.star [] b q)) (strList fs)) out
          rw [he]
          have hb : OperandSpec s (__str_re_consume_rec ((Term.Apply (.UOp .str_concat) a.term).Apply (strList as))
              (rePieces b) ((Term.Apply (.UOp .str_concat) f.term).Apply (strList fuel))) body.operandMatch :=
            (consumePiecesSound s fs b n hm hg).operand
          have tailSound {o : Consumption} (ht : consumePieces s fs q body.remaining = some o) :
              ConsumptionSpec s (__str_re_consume_rec ((Term.Apply (.UOp .str_concat) a.term).Apply (strList as))
                (rePieces q) ((Term.Apply (.UOp .str_concat) f.term).Apply (strList fuel))) o :=
            consumePiecesSound s fs q body.remaining ht hg
          cases hMatch : body.operandMatch with
          | rejected =>
            rw [hMatch] at hb
            have hTail : consumePieces s fs q body.remaining = some out := by simpa [hm, hMatch] using h
            unfold OperandSpec at hb
            rw [hb, eo_eq_self (by simp), eo_ite_true]
            exact tailSound hTail
          | stalled =>
            rw [hMatch] at hb
            obtain ⟨ss, rs, hb, hn, hr⟩ := hb
            have hh : some (⟨some (s, Pieces.star [] b q), 0, body.remaining⟩ : Consumption) = some out := by
              simpa [hm, hMatch] using h
            cases hh
            rw [hb, eo_eq (by simp [eoApp2]) (by simp), decide_eq_false (by simp [eoApp2]), eo_ite_false,
              show __str_membership_re (membership (strList ss) rs) = rs from rfl,
              eo_eq hr regexOp.ne, decide_eq_false (Ne.symm hn), eo_ite_false]
            exact ConsumptionSpec.unchanged rfl
          | matched used =>
            rw [hMatch] at hb
            obtain ⟨hb, hl⟩ := hb
            rw [hb, eo_eq (by simp [eoApp2]) (by simp), decide_eq_false (by simp [eoApp2]), eo_ite_false,
              show __str_membership_re (membership (strList (s.drop used)) eps) = eps from rfl,
              eo_eq_self regexOp.ne, eo_ite_true,
              show __str_membership_str (membership (strList (s.drop used)) eps) = strList (s.drop used) from rfl]
            by_cases hZero : used = 0
            · subst used
              have hh : some (⟨some (s, Pieces.star [] b q), 0, body.remaining⟩ : Consumption) = some out := by
                simpa [hm, hMatch] using h
              cases hh
              have hEq : __eo_eq (((Term.UOp .str_concat).Apply a.term).Apply (strList as)) (strList (s.drop 0)) =
                  .Boolean true := eo_eq_self (chain_ne WordChain.listOp (s.map Atom.term))
              rw [hEq, eo_ite_true, iteIsEqSame]
              exact ConsumptionSpec.unchanged rfl
            · cases hq : consumePieces (a :: as) (f :: fuel) q body.remaining with
              | none => simp [hm, hMatch, hZero, hq] at h
              | some tail =>
                rw [(tailSound hq).computes, isEqFalsePieces]
                cases hPass : tail.pass with
                | some p =>
                  have hh : some (⟨some (s, Pieces.star [] b q), 0, tail.remaining⟩ : Consumption) = some out := by
                    simpa [hm, hMatch, hZero, hq, hPass] using h
                  cases hh
                  rw [show (some p : Pass).isNone = false from rfl, eo_ite_false]
                  exact ConsumptionSpec.unchanged rfl
                | none =>
                  cases hNext : consumeInnerStar b q ((a :: as).drop used) fuel tail.remaining with
                  | none => simp [hm, hMatch, hZero, hq, hPass, hNext] at h
                  | some following =>
                    have ho : following.advance used = out := by simpa [hm, hMatch, hZero, hq, hPass, hNext] using h
                    subst out
                    have hDiff : strList (s.drop used) ≠ strList s := by
                      intro hEq
                      have hLen := congrArg List.length (strChainInj hEq)
                      simp only [List.length_map, List.length_drop] at hLen
                      omega
                    have hEq : __eo_eq (strList s) (strList (s.drop used)) = .Boolean false := by
                      rw [eo_eq (chain_ne WordChain.listOp _) (chain_ne WordChain.listOp _), decide_eq_false hDiff]
                    change __eo_eq (((Term.UOp .str_concat).Apply a.term).Apply (strList as)) _ = .Boolean false at hEq
                    simp only [Option.isNone, hEq, eo_ite_true, eo_ite_false]
                    exact (consumeInnerStarSound b q _ fuel tail.remaining hNext
                      (fun x hx => hg x ((List.drop_sublist _ _).subset hx))).advance rfl hl
termination_by (b.depth + q.depth + 1, fuel.length, 0)
decreasing_by
  all_goals simp_wf
  all_goals subst_vars
  all_goals first
    | exact Prod.Lex.right _ (Prod.Lex.left _ _ (Nat.lt_succ_self _))
    | (apply Prod.Lex.left; omega)

end

private theorem wordEo (w : List Nat) : (Node.const (.string w)).toEo = .String w := by
  rw [toEo, Const.toEo]

private theorem literalEo (w : List Nat) : (literal w).toEo = eoApp1 .str_to_re (.String w) := by
  rw [literal, toEo_k1 (op := .str_to_re) rfl, wordEo, eoApp1]

private abbrev stringParts (ps : List Part) : Term := strChain (ps.map (fun p => p.string.toEo))
private abbrev regexParts (ns : List Node) : Term := reChain (ns.map Node.toEo)

private theorem packedNode {n : Node} {s : List Atom} (h : Part.node n ∈ pack s) : Atom.opaque n ∈ s := by
  induction s with
  | nil => simp [pack] at h
  | cons a ss ih =>
    cases a with
    | char c =>
      have hn : Part.node n ∈ pack ss := by
        rw [pack] at h
        cases hp : pack ss with
        | nil => simp [hp, prependWord] at h
        | cons p ps => cases p <;> simpa [hp, prependWord] using h
      exact List.mem_cons_of_mem _ (ih hn)
    | «opaque» x =>
      simp only [pack, List.mem_cons, Part.node.injEq] at h
      rcases h with rfl | hm
      · simp
      · exact List.mem_cons_of_mem _ (ih hm)

private theorem collectString {s : List Atom} (h : ∀ n, Atom.opaque n ∈ s → (Atom.opaque n).Good) :
    __str_collect (strList s) = stringParts (pack s) := by
  induction s with
  | nil => rfl
  | cons a as ih =>
    have htail : ∀ n, Atom.opaque n ∈ as → (Atom.opaque n).Good := fun n hn => h n (List.mem_cons_of_mem _ hn)
    change __str_collect (.Apply (.Apply (.UOp .str_concat) a.term) (strList as)) = _
    rw [__str_collect.eq_2, ih htail]
    cases a with
    | «opaque» n =>
      rw [Atom.term, lenOpaque (h n (by simp)), show __eo_is_eq .Stuck (.Numeral 1) = .Boolean false from rfl,
        eo_ite_false, mk_apply (by simp) (chain_ne listOp _)]
      rfl
    | char c =>
      rw [Atom.term, show __eo_is_eq (__eo_len (.String [c])) (.Numeral 1) = .Boolean true from rfl, eo_ite_true, pack]
      cases hp : pack as with
      | nil =>
        change __str_collect_merge (.String [c]) empty = eoApp2 .str_concat (Node.const (.string [c])).toEo empty
        rw [__str_collect_merge.eq_3 _ (by simp), wordEo]
        rfl
      | cons p ps =>
        change __str_collect_merge (.String [c]) (.Apply (.Apply (.UOp .str_concat) p.string.toEo) (stringParts ps)) = _
        rw [__str_collect_merge.eq_2 _ _ _ (by simp)]
        cases p with
        | word w =>
          change __eo_ite (__eo_is_str (Node.const (.string w)).toEo)
            (__eo_mk_apply (__eo_mk_apply (.UOp .str_concat)
              (__eo_concat (.String [c]) (Node.const (.string w)).toEo)) (stringParts ps)) _ =
            eoApp2 .str_concat (Node.const (.string (c :: w))).toEo (stringParts ps)
          rw [wordEo, wordEo, show __eo_is_str (.String w) = .Boolean true from rfl, eo_ite_true,
            show __eo_concat (.String [c]) (.String w) = .String (c :: w) from rfl,
            show __eo_mk_apply (.UOp .str_concat) (.String (c :: w)) = .Apply (.UOp .str_concat) (.String (c :: w)) from rfl,
            mk_apply (by simp) (chain_ne listOp _)]
          rfl
        | node n =>
          have hn := htail n (packedNode (by rw [hp]; simp))
          have hStr : __eo_is_str n.toEo = .Boolean false := by
            generalize he : n.toEo = x
            cases x <;> first | rfl | exact False.elim (hn.2 _ he)
          change __eo_ite (__eo_is_str n.toEo) _ _ =
            eoApp2 .str_concat (Node.const (.string [c])).toEo (stringParts (.node n :: ps))
          rw [hStr, eo_ite_false, wordEo]
          rfl

private theorem joinString (xs : List Node) (ht : (join .STRING_CONCAT (.const (.string [])) xs).smtType = .Seq .Char) :
    __eo_list_singleton_elim (.UOp .str_concat) (strChain (xs.map Node.toEo)) =
      (join .STRING_CONCAT (.const (.string [])) xs).toEo := by
  rw [__eo_list_singleton_elim, is_list listOp, requires_true]
  cases xs with
  | nil => exact (wordEo []).symm
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change strChain ((x :: y :: ys).map Node.toEo) =
        (Node.app (.kind .STRING_CONCAT) (x :: y :: ys).toArray).toEo
      have h := (toEo_chain (k := .STRING_CONCAT) (op := .str_concat) (nil := .typed) (e := empty)
        (R := fun t => termTy t = .Seq .Char) rfl
        (fun t ht => by rw [Nil.eval, typedNil_eq, ht]; rfl)
        (fun a b hab => by rw [termTy_str_concat] at hab; exact StrSplitProof.seq_op_2_char hab)
        (cs := (x :: y :: ys).toArray) (by simp) ht).1
      simpa using h.symm

private theorem joinRegex (xs : List Node) :
    __eo_list_singleton_elim (.UOp .re_concat) (reChain (xs.map Node.toEo)) =
      (join .REGEXP_CONCAT (literal []) xs).toEo := by
  rw [__eo_list_singleton_elim, is_list regexOp, requires_true]
  cases xs with
  | nil => exact (literalEo []).symm
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change reChain ((x :: y :: ys).map Node.toEo) =
        (Node.app (.kind .REGEXP_CONCAT) (x :: y :: ys).toArray).toEo
      have h := (toEo_chain_const (k := .REGEXP_CONCAT) (op := .re_concat) (e := eps) rfl
        (cs := (x :: y :: ys).toArray) (by simp))
      simpa using h.symm

private theorem joinRegexNe (xs : List Node) (hn : ∀ n ∈ xs, n.toEo ≠ .Stuck) :
    (join .REGEXP_CONCAT (literal []) xs).toEo ≠ .Stuck := by
  cases xs with
  | nil => change (literal []).toEo ≠ .Stuck; simp [literalEo, eoApp1]
  | cons x xs =>
    cases xs with
    | nil => exact hn x (by simp)
    | cons y ys =>
      have h := joinRegex (x :: y :: ys)
      rw [__eo_list_singleton_elim, is_list regexOp, requires_true] at h
      have heo : reChain ((x :: y :: ys).map Node.toEo) = (join .REGEXP_CONCAT (literal []) (x :: y :: ys)).toEo := h
      rw [← heo]
      exact chain_ne regexOp _

private theorem packTyped {s : List Atom} (h : ∀ a ∈ s, a.Good) :
    ∀ p ∈ pack s, p.string.smtType = .Seq .Char := by
  induction s with
  | nil => simp [pack]
  | cons a s ih =>
    have ht := ih (fun x hx => h x (by simp [hx]))
    have ha := h a (by simp)
    cases a with
    | «opaque» n =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ha.1
      · exact ht _ hp
    | char c =>
      change termTy (.String [c]) = .Seq .Char at ha
      have hc : native_char_valid c = true := by
        simp [termTy_string, native_string_valid, native_ite] at ha
        exact ha
      intro p hp
      rw [pack] at hp
      cases he : pack s with
      | nil =>
        simp [he, prependWord] at hp
        subst p
        simp [Part.string, smtType_string, native_string_valid, hc, native_ite]
      | cons b bs =>
        cases b with
        | node n =>
          rw [he] at ht
          rw [he, prependWord] at hp <;> try simp
          rcases List.mem_cons.mp hp with rfl | hp
          · simp [Part.string, smtType_string, native_string_valid, hc, native_ite]
          · exact ht _ hp
        | word w =>
          rw [he] at ht
          rw [he, prependWord] at hp <;> try simp
          rcases List.mem_cons.mp hp with rfl | hp
          · have hw := ht (.word w) (by simp)
            simpa [Part.string, smtType_string, native_string_valid, hc] using hw
          · exact ht _ (by simp [hp])

private theorem lettersTyped (ls : List Letter) : (stringResult (ls.map Letter.atom)).smtType = .Seq .Char := by
  have ht : ∀ n ∈ (pack (ls.map Letter.atom)).map Part.string, n.smtType = .Seq .Char := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
    apply packTyped _ p hp
    intro a ha
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp ha
    exact letterGood l
  unfold stringResult
  generalize (pack (ls.map Letter.atom)).map Part.string = ns at ht ⊢
  match ns with
  | [] => exact smtType_string []
  | [x] => exact ht x (by simp)
  | x :: y :: ys =>
    change termTy (Node.app (.kind .STRING_CONCAT) ⟨x :: y :: ys⟩).toEo = _
    rw [LenConcat.toEo_concat (ht x (by simp))]
    exact LenConcat.tail_type_of_nil (termTy_string []) ht

private theorem literalRunNe (ls : List Letter) : (literalRun ls).toEo ≠ .Stuck := by
  rw [literalRun, toEo_k1 (op := .str_to_re) rfl]; simp

private theorem regexNodeNe (r : List Token) (rev : List Letter := []) :
    ∀ n ∈ collectRegex r rev, n.toEo ≠ .Stuck := by
  have flushNe (ls : List Letter) (ns : List Node) (h : ∀ n ∈ ns, n.toEo ≠ .Stuck) :
      ∀ n ∈ flush ls ns, n.toEo ≠ .Stuck := by
    unfold flush
    split
    · exact h
    · intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact literalRunNe _
      · exact h n hn
  induction r generalizing rev with
  | nil => exact flushNe _ [] (by simp)
  | cons t ts ih =>
    cases t with
    | literal l => exact ih _
    | anyChar | range | complement | conditional | free | bound | call =>
      rw [collectRegex]
      apply flushNe
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · first
        | (rename_i a; exact ReAtom.Call.neStuck a)
        | (rw [toEo_k1 (op := .re_comp) rfl]; simp)
        | (rw [toEo_iteN]; simp)
        | (rw [toEo_k2 (op := .re_range) rfl]; simp)
        | (change (Node.app (.kind .REGEXP_ALLCHAR) #[]).toEo ≠ .Stuck; rw [toEo_app]; exact nofun)
        | (rw [Node.toEo]; simp)
      · exact ih [] n hn

private def unflattenFrom (rev : List Letter) (r : Term) :=
  if rev.isEmpty then __re_unflatten (.Boolean true) r
  else __re_unflatten_str (strList (rev.reverse.map Letter.atom)) r

private theorem flushSound (rev : List Letter) {t : Term} {ns : List Node} (hn : t ≠ .Stuck)
    (hHead : ∀ a b, t ≠ eoApp2 .re_concat (eoApp1 .str_to_re a) b)
    (h : __re_unflatten (.Boolean true) t = regexParts ns) :
    unflattenFrom rev t = regexParts (flush rev ns) := by
  unfold unflattenFrom flush
  split
  · exact h
  have hg (a) (ha : a ∈ rev.reverse.map Letter.atom) : a.Good := by
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp ha
    exact letterGood _
  have ht := lettersTyped rev.reverse
  have hs := joinString _ ht
  simp only [List.map_map, Function.comp_def] at hs
  have hx : (stringResult (rev.reverse.map Letter.atom)).toEo ≠ .Stuck := by
    intro he
    change termTy (stringResult _).toEo = _ at ht
    rw [he, termTy_stuck] at ht; cases ht
  rw [__re_unflatten_str.eq_4 _ _ (chain_ne listOp _) hn hHead, collectString (fun n ha => hg _ ha), h]
  change __eo_mk_apply (__eo_mk_apply (.UOp .re_concat) (__eo_mk_apply (.UOp .str_to_re)
    (__eo_list_singleton_elim (.UOp .str_concat) (strChain _)))) (regexParts ns) =
    eoApp2 .re_concat (literalRun rev).toEo (regexParts ns)
  unfold stringResult at hx
  rw [hs, mk_apply (by simp) hx, literalRun, toEo_k1 (op := .str_to_re) rfl,
    mkBinary .re_concat (by simp) (chain_ne regexOp _)]
  rfl

private theorem unflattenHead (rev : List Letter) {a : Term} {n : Node} {ts : List Term} {ns : List Node}
    (hA : ∀ s, a ≠ eoApp1 .str_to_re s) (hE : __re_unflatten (.Boolean false) a = n.toEo)
    (hn : n.toEo ≠ .Stuck) (ht : __re_unflatten (.Boolean true) (reChain ts) = regexParts ns) :
    unflattenFrom rev (reChain (a :: ts)) = regexParts (flush rev (n :: ns)) := by
  apply flushSound rev (chain_ne regexOp _)
  · intro s c he
    change eoApp2 .re_concat a (reChain ts) = eoApp2 .re_concat (eoApp1 .str_to_re s) c at he
    simp only [eoApp2, Term.Apply.injEq, true_and] at he
    exact hA s he.1
  · change __re_unflatten (.Boolean true) ((Term.Apply (.UOp .re_concat) a).Apply (reChain ts)) = _
    rw [__re_unflatten.eq_3 _ _ hA, hE, ht, mkBinary .re_concat hn (chain_ne regexOp _)]
    rfl

private theorem unflattenFixedWith [LogosFacts] (rs : List Token) (tail : List Term) (ns : List Node)
    (h : ∀ rev, unflattenFrom rev (reChain tail) = regexParts (flush rev ns)) (rev : List Letter) :
    unflattenFrom rev (reChain (rs.map tokenEo ++ tail)) = regexParts (collectRegex rs rev ++ ns) := by
  induction rs generalizing rev with
  | nil => cases rev <;> exact h _
  | cons p rs ih =>
    let rest := reChain (rs.map tokenEo ++ tail)
    have ht : __re_unflatten (.Boolean true) rest = regexParts (collectRegex rs [] ++ ns) := ih []
    cases p with
    | literal l =>
      change unflattenFrom rev ((Term.Apply (.UOp .re_concat) (.Apply (.UOp .str_to_re) l.atom.term)).Apply rest) = _
      cases rev with
      | nil =>
        rw [unflattenFrom, ite_eq_left (show ([] : List Letter).isEmpty = true from rfl), __re_unflatten.eq_2, introLetter]
        exact ih [l]
      | cons a ls =>
        let acc := (a :: ls).reverse.map Letter.atom
        have he : __eo_list_concat (.UOp .str_concat) (strList acc) (strList [l.atom]) =
            strList ((l :: a :: ls).reverse.map Letter.atom) := by
          unfold strList
          rw [appendChains, List.reverse_cons, List.map_append, List.map_append]; rfl
        rw [unflattenFrom, ite_eq_right (by simp), __re_unflatten_str.eq_3 _ _ _ (chain_ne listOp _), introLetter, he]
        exact ih (l :: a :: ls)
    | anyChar =>
      have he : __re_unflatten (.Boolean false) (.UOp .re_allchar) = (mkNode .REGEXP_ALLCHAR #[]).toEo := by
        change _ = (Node.app (.kind .REGEXP_ALLCHAR) #[]).toEo
        rw [toEo_app]; apply __re_unflatten.eq_8 <;> simp
      have hn : (mkNode .REGEXP_ALLCHAR #[]).toEo ≠ .Stuck := by
        change (Node.app (.kind .REGEXP_ALLCHAR) #[]).toEo ≠ .Stuck
        rw [toEo_app]; exact nofun
      cases rev <;> exact unflattenHead _ (by simp [tokenEo, eoApp1]) he hn ht
    | range lo hi =>
      let n := mkNode .REGEXP_RANGE #[lo.node, hi.node]
      have he : n.toEo = tokenEo (.range lo hi) := by
        rw [show n.toEo = _ from toEo_k2 (op := .re_range) rfl _ _, Endpoint.nodeEo, Endpoint.nodeEo]; rfl
      have hu : __re_unflatten (.Boolean false) (tokenEo (.range lo hi)) = n.toEo := by
        rw [he]; apply __re_unflatten.eq_8 <;> simp [tokenEo, eoApp2]
      have hn : n.toEo ≠ .Stuck := by rw [he]; simp [tokenEo, eoApp2]
      cases rev <;> exact unflattenHead _ (by simp [tokenEo, eoApp1, eoApp2]) hu hn ht
    | free x =>
      have he : __re_unflatten (.Boolean false) (tokenEo (.free x)) = (Node.var x .regExp).toEo := by
        rw [Node.toEo]; apply __re_unflatten.eq_8 <;> simp [tokenEo]
      cases rev <;> exact unflattenHead _ (by simp [tokenEo, eoApp1]) he (by rw [Node.toEo]; simp) ht
    | bound x =>
      have he : __re_unflatten (.Boolean false) (tokenEo (.bound x)) = (Node.boundVar x .regExp).toEo := by
        rw [Node.toEo]; apply __re_unflatten.eq_8 <;> simp [tokenEo]
      cases rev <;> exact unflattenHead _ (by simp [tokenEo, eoApp1]) he (by rw [Node.toEo]; simp) ht
    | complement b =>
      have he : __re_unflatten (.Boolean false) (eoApp1 .re_comp b.toEo) =
          (mkNode .REGEXP_COMPLEMENT #[b]).toEo := by
        rw [toEo_k1 (op := .re_comp) rfl]; apply __re_unflatten.eq_8 <;> simp [eoApp1]
      have hn : (mkNode .REGEXP_COMPLEMENT #[b]).toEo ≠ .Stuck := by rw [toEo_k1 (op := .re_comp) rfl]; simp
      cases rev <;> exact unflattenHead _ (by simp [tokenEo, eoApp1]) he hn ht
    | call a =>
      have he : __re_unflatten (.Boolean false) a.eo = a.node.toEo := by
        change __re_unflatten _ a.eo = a.eo
        apply __re_unflatten.eq_8 <;> simp
      cases rev <;> exact unflattenHead _ (by simp [tokenEo, eoApp1]) he a.neStuck ht
    | conditional c a b =>
      have he : __re_unflatten (.Boolean false) (tokenEo (.conditional c a b)) = (iteNode c a b).toEo := by
        rw [toEo_iteN]; apply __re_unflatten.eq_8 <;> simp [tokenEo]
      have hn : (iteNode c a b).toEo ≠ .Stuck := by rw [toEo_iteN]; simp
      cases rev <;> exact unflattenHead _ (by simp [tokenEo, eoApp1]) he hn ht

private theorem unflattenRegex [LogosFacts] (rs : List Token) :
    __re_unflatten (.Boolean true) (reList rs) = regexParts (regexNodes rs) := by
  have h : __re_unflatten (.Boolean true) eps = regexParts [] := __re_unflatten.eq_4 eps regexOp.ne (by simp) (by simp)
  have hf := unflattenFixedWith rs [] [] (fun rev => flushSound rev regexOp.ne (by simp [reChain, AciProof.chain, eoRightAssocNil, eoApp1, eoApp2]) h) []
  simp only [List.append_nil] at hf
  exact hf

private abbrev setChain (op : SetOp) := AciProof.chain op.termOp op.identity

private theorem setChainNe (op : SetOp) (xs : List Term) : setChain op xs ≠ .Stuck := by
  cases xs <;> cases op <;> simp [AciProof.chain, eoRightAssocNil, eoApp2, SetOp.identity]

private theorem unflattenIdentity (op : SetOp) : __re_unflatten (.Boolean false) op.identity = op.identity := by
  cases op <;> apply __re_unflatten.eq_8 <;> simp [SetOp.identity]

private theorem setNodeEo (op : SetOp) (a : Pieces) (b : Operands) :
    (setNode op a.nodes b.nodes).toEo = setChain op ((Operands.next a b).nodes.map Node.toEo) := by
  have hs : 2 ≤ (Operands.next a b).nodes.toArray.size := by cases b <;> simp [Operands.nodes]
  change (Node.app (.kind op.kind) (Operands.next a b).nodes.toArray).toEo = _
  simpa only [List.toList_toArray] using
    (toEo_chain_const (k := op.kind) (op := op.termOp) (e := op.identity) (by cases op <;> rfl) hs)

private theorem piecesNodeNe (r : Pieces) : ∀ n ∈ r.nodes, n.toEo ≠ .Stuck := by
  cases r with
  | fixed p => exact regexNodeNe p []
  | star p b q =>
    intro n hn
    rw [Pieces.nodes, List.mem_append, List.mem_cons] at hn
    rcases hn with hn | rfl | hn
    · exact regexNodeNe p [] n hn
    · rw [toEo_k1 (op := .re_mult) rfl]
      simp
    · exact piecesNodeNe q n hn
  | setOp op p a b q =>
    intro n hn
    rw [Pieces.nodes, List.mem_append, List.mem_cons] at hn
    rcases hn with hn | rfl | hn
    · exact regexNodeNe p [] n hn
    · rw [setNodeEo]
      exact setChainNe op _
    · exact piecesNodeNe q n hn
termination_by structural r

private theorem piecesRegexNe (p : Pieces) : p.regex.toEo ≠ .Stuck :=
  joinRegexNe _ (piecesNodeNe p)

private theorem unflattenJoined (p : Pieces)
    (h : __re_unflatten (.Boolean true) (rePieces p) = regexParts p.nodes) :
    __eo_list_singleton_elim (.UOp .re_concat) (__re_unflatten (.Boolean true) (rePieces p)) = p.regex.toEo := by
  rw [h]; exact joinRegex p.nodes

private theorem unflattenSetWith (op : SetOp) {p p' q q' : Term}
    (hp : __eo_list_singleton_elim (.UOp .re_concat) (__re_unflatten (.Boolean true) p) = p')
    (hq : __re_unflatten (.Boolean false) q = q') (hnp : p' ≠ .Stuck) (hnq : q' ≠ .Stuck) :
    __re_unflatten (.Boolean false) (eoApp2 op.termOp p q) = eoApp2 op.termOp p' q' := by
  cases op with
  | union =>
    change __re_unflatten (.Boolean false) ((Term.Apply (.UOp .re_union) p).Apply q) = _
    rw [__re_unflatten.eq_7, hp, hq]
    exact mkBinary .re_union hnp hnq
  | inter =>
    change __re_unflatten (.Boolean false) ((Term.Apply (.UOp .re_inter) p).Apply q) = _
    rw [__re_unflatten.eq_6, hp, hq]
    exact mkBinary .re_inter hnp hnq

private theorem unflattenCompoundWith [LogosFacts] (p : List Token) {a : Term} {n : Node} {ts : List Term} {ns : List Node}
    (hA : ∀ s, a ≠ eoApp1 .str_to_re s) (hE : __re_unflatten (.Boolean false) a = n.toEo)
    (hn : n.toEo ≠ .Stuck) (ht : __re_unflatten (.Boolean true) (reChain ts) = regexParts ns) :
    __re_unflatten (.Boolean true) (reChain (p.map tokenEo ++ a :: ts)) =
      regexParts (regexNodes p ++ n :: ns) :=
  unflattenFixedWith p _ _ (fun rev => unflattenHead rev hA hE hn ht) []

mutual

private theorem unflattenPieces [LogosFacts] (r : Pieces) :
    __re_unflatten (.Boolean true) (rePieces r) = regexParts r.nodes := by
  cases r with
  | fixed r => exact unflattenRegex r
  | star p b q =>
    let star := mkNode .REGEXP_STAR #[b.regex]
    have he : star.toEo = starTerm (b.regex).toEo := toEo_k1 rfl _
    have hn : star.toEo ≠ .Stuck := by rw [he]; simp
    have hStar : __re_unflatten (.Boolean false) (starTerm (rePieces b)) = star.toEo := by
      rw [__re_unflatten.eq_5, unflattenJoined b (unflattenPieces b), he, mk_apply (by simp) (piecesRegexNe b)]
    exact unflattenCompoundWith p (by simp [eoApp1]) hStar hn (unflattenPieces q)
  | setOp op p a b q =>
    have hChain : __re_unflatten (.Boolean false) (operandsTerm op (.next a b)) =
        setChain op ((Operands.next a b).nodes.map Node.toEo) :=
      unflattenSetWith op (unflattenJoined a (unflattenPieces a)) (unflattenOperands op b)
        (piecesRegexNe a) (setChainNe op _)
    have hSet := hChain.trans (setNodeEo op a b).symm
    have hn : (setNode op a.nodes b.nodes).toEo ≠ .Stuck := by rw [setNodeEo]; exact setChainNe op _
    exact unflattenCompoundWith p (by cases op <;> simp [SetOp.termOp, eoApp2, eoApp1])
      hSet hn (unflattenPieces q)
termination_by sizeOf r
decreasing_by all_goals (simp_wf <;> subst_vars <;> simp_wf <;> omega)

private theorem unflattenOperands [LogosFacts] (op : SetOp) (r : Operands) :
    __re_unflatten (.Boolean false) (operandsTerm op r) = setChain op (r.nodes.map Node.toEo) := by
  cases r with
  | last p =>
    exact unflattenSetWith op (unflattenJoined p (unflattenPieces p)) (unflattenIdentity op)
      (piecesRegexNe p) (identityNe op)
  | next p q =>
    exact unflattenSetWith op (unflattenJoined p (unflattenPieces p)) (unflattenOperands op q)
      (piecesRegexNe p) (setChainNe op _)
termination_by sizeOf r
decreasing_by all_goals (simp_wf <;> subst_vars <;> simp_wf <;> omega)

end

private theorem membershipTypes {s r : Term} (h : termTy (membership s r) ≠ .None) :
    termTy s = .Seq .Char ∧ termTy r = .RegLan := by
  change termTy (.Apply (.Apply (.UOp .str_in_re) s) r) ≠ .None at h
  rw [termTy_str_in_re] at h
  constructor
  · by_contra ht
    exact h (by simp [native_ite, native_Teq, ht])
  · by_contra ht
    exact h (by simp [native_ite, native_Teq, ht])

private theorem termNotStuck {t : Term} (h : termTy t ≠ .None) : t ≠ .Stuck := by
  intro he
  exact h (he ▸ termTy_stuck)

private theorem mkMembership {s r : Term} (hs : termTy s = .Seq .Char) (hr : termTy r = .RegLan) :
    __eo_mk_apply (__eo_mk_apply (.UOp .str_in_re) s) r = membership s r := by
  have hs' := termNotStuck (t := s) (by rw [hs]; simp)
  have hr' := termNotStuck (t := r) (by rw [hr]; simp)
  rw [mk_apply (by simp) hs', mk_apply (by simp) hr']
  rfl

private theorem resultPiecesSound [LogosFacts] (s : List Atom) (r : Pieces)
    (hg : ∀ a ∈ s, a.Good) (ht : (ReSigma.membership (stringResult s) r.regex).smtType ≠ .None) :
    __eo_mk_apply (__eo_mk_apply (.UOp .str_in_re)
      (__eo_list_singleton_elim (.UOp .str_concat) (__str_collect (strList s))))
      (__eo_list_singleton_elim (.UOp .re_concat) (__re_unflatten (.Boolean true) (rePieces r))) =
        (ReSigma.membership (stringResult s) r.regex).toEo := by
  let x := stringResult s
  have he : (ReSigma.membership x r.regex).toEo = membership x.toEo r.regex.toEo := toEo_k2 rfl _ _
  change termTy (ReSigma.membership x r.regex).toEo ≠ .None at ht
  rw [he] at ht
  obtain ⟨hx, hRe⟩ := membershipTypes ht
  have hStr := joinString ((pack s).map Part.string) hx
  have hRegex := unflattenJoined r (unflattenPieces r)
  simp only [List.map_map, Function.comp_def] at hStr
  rw [collectString (fun n hn => hg (.opaque n) hn), hStr, hRegex]
  exact (mkMembership hx hRe).trans he.symm

private theorem eqFalseMembership (s r : Term) :
    __eo_eq (membership s r) (.Boolean false) = .Boolean false := by
  rw [eo_eq (by simp [eoApp2]) (by simp), decide_eq_false (by simp [eoApp2])]

private theorem prependTwice (r : Pieces) (p q : List Token) :
    (r.prepend q).prepend p = r.prepend (p ++ q) := by
  cases r <;> simp [Pieces.prepend, List.append_assoc]

private theorem reversePrepend (r t : Pieces) (p : List Token) :
    (r.prepend p).reverseInto t = r.reverseInto (t.prepend p.reverse) := by
  cases r <;> rw [Pieces.prepend, Pieces.reverseInto, List.reverse_append, Pieces.reverseInto, prependTwice]

private theorem prependEmpty (r : Pieces) : r.prepend [] = r := by cases r <;> rfl

private theorem reverseEmpty (r : Pieces) : (Pieces.fixed []).reverseInto r = r := prependEmpty r

private theorem appendEmpty (r : Pieces) : r.append (.fixed []) = r := by
  cases r with
  | fixed p => simp [Pieces.append, Pieces.prepend]
  | star _ _ q | setOp _ _ _ _ q => simp [Pieces.append, appendEmpty q]
termination_by structural r

mutual

private theorem reverseTwice (r t u : Pieces) :
    (r.reverseInto t).reverseInto u = t.reverseInto (r.append u) := by
  cases r with
  | fixed p => rw [Pieces.reverseInto, reversePrepend, List.reverse_reverse]; rfl
  | star p b q =>
    rw [Pieces.reverseInto, reverseTwice q, Pieces.reverseInto, reversePrepend, List.reverse_reverse,
      reverseTwice b, appendEmpty]
    rw [reverseEmpty, List.reverse_nil, prependEmpty, Pieces.prepend, List.append_nil]; rfl
  | setOp op p a b q =>
    rw [Pieces.reverseInto, reverseTwice q, Pieces.reverseInto, reversePrepend, List.reverse_reverse,
      reverseTwice a, appendEmpty, operandsTwice]
    rw [reverseEmpty, List.reverse_nil, prependEmpty, Pieces.prepend, List.append_nil]; rfl
termination_by sizeOf r
decreasing_by all_goals (simp_wf <;> subst_vars <;> simp_wf <;> omega)

private theorem operandsTwice (r : Operands) : r.reverse.reverse = r := by
  cases r with
  | last p => rw [Operands.reverse, Operands.reverse, reverseTwice, appendEmpty, reverseEmpty]
  | next p q => rw [Operands.reverse, Operands.reverse, reverseTwice, appendEmpty, reverseEmpty, operandsTwice q]
termination_by sizeOf r
decreasing_by all_goals (simp_wf <;> subst_vars <;> simp_wf <;> omega)

end

private theorem reverseReverse (r : Pieces) : r.reverse.reverse = r := by
  rw [Pieces.reverse, Pieces.reverse, reverseTwice, appendEmpty, reverseEmpty]

private theorem piecesEmpty (r : Pieces) : r.isEmpty = true ↔ r = .fixed [] := by
  cases r with
  | fixed p => cases p <;> simp [Pieces.isEmpty]
  | star | setOp => simp [Pieces.isEmpty]

private theorem rollback (starred : Bool) (r : Pieces) :
    __eo_and (.Boolean starred) (__eo_not (__eo_eq (rePieces r) eps)) = .Boolean (starred && !r.isEmpty) := by
  by_cases he : r = .fixed []
  · subst r
    rw [show rePieces (.fixed []) = eps from rfl, eo_eq_self regexOp.ne]; cases starred <;> rfl
  · have hn : r.isEmpty = false := Bool.eq_false_iff.mpr (mt (piecesEmpty r).mp he)
    rw [eo_eq (chain_ne regexOp _) regexOp.ne, decide_eq_false (Ne.symm (piecesNeEps he)), hn]
    rfl

private theorem falseEo : mkFalse.toEo = .Boolean false := by
  change (Node.const (.boolean false)).toEo = _
  rw [toEo, Const.toEo]

private def finish (t : Term) : Term :=
  __eo_ite (__eo_eq t (.Boolean false)) (.Boolean false)
    (__eo_mk_apply (__eo_mk_apply (.UOp .str_in_re)
      (__eo_list_singleton_elim (.UOp .str_concat) (__str_collect (__str_membership_str t))))
      (__eo_list_singleton_elim (.UOp .re_concat) (__re_unflatten (.Boolean true) (__str_membership_re t))))

private def afterSuffix (starred : Bool) (s r first : Term) : Term :=
  let rest := __str_membership_re first
  let back := __eo_and (.Boolean starred) (__eo_not (__eo_eq rest eps))
  let remaining := __eo_list_rev (.UOp .str_concat) (__eo_ite back s (__str_membership_str first))
  let regex := __re_rev_map_rev (__re_flatten (.Boolean true) (__eo_ite back r rest)) eps
  __eo_ite (__eo_eq first (.Boolean false)) (.Boolean false) (finish (__str_re_consume_rec remaining regex remaining))

private theorem finishSound [LogosFacts] (s : List Atom) (r : Pieces) (hg : ∀ a ∈ s, a.Good)
    (ht : (ReSigma.membership (stringResult s) r.regex).smtType ≠ .None) :
    finish (pieceConsumed (some (s, r))) = (ReSigma.membership (stringResult s) r.regex).toEo := by
  have hF : __eo_eq (pieceConsumed (some (s, r))) (.Boolean false) = .Boolean false := eqFalseMembership _ _
  rw [finish, hF, eo_ite_false]
  exact resultPiecesSound s r hg ht

private def restoreStar (body t : Term) : Term :=
  __eo_ite (__eo_eq t (.Boolean false)) (.Boolean false)
    (__eo_requires (__str_membership_re t) eps
      (__eo_mk_apply (__eo_mk_apply (.UOp .str_in_re) (__str_membership_str t)) (.Apply (.UOp .re_mult) body)))

private theorem restoreStarSound [LogosFacts] {body : Term} {star : Node} {s : List Atom}
    (hStar : star.toEo = .Apply (.UOp .re_mult) body) (hg : ∀ a ∈ s, a.Good)
    (ht : (ReSigma.membership (stringResult s) star).smtType ≠ .None) :
    restoreStar body (finish (pieceConsumed (some (s, .fixed [])))) = (ReSigma.membership (stringResult s) star).toEo := by
  have he : (ReSigma.membership (stringResult s) star).toEo = membership (stringResult s).toEo star.toEo :=
    toEo_k2 rfl _ _
  change termTy (ReSigma.membership (stringResult s) star).toEo ≠ .None at ht
  rw [he] at ht
  obtain ⟨hs, hr⟩ := membershipTypes ht
  have hEps : (ReSigma.membership (stringResult s) (literal [])).toEo = membership (stringResult s).toEo eps := by
    rw [show (ReSigma.membership (stringResult s) (literal [])).toEo = membership (stringResult s).toEo (literal []).toEo from toEo_k2 rfl _ _, literalEo]
    rfl
  have hTyped : (ReSigma.membership (stringResult s) (literal [])).smtType ≠ .None := by
    change termTy (ReSigma.membership (stringResult s) (literal [])).toEo ≠ .None
    rw [hEps]
    change termTy (.Apply (.Apply (.UOp .str_in_re) (stringResult s).toEo) eps) ≠ .None
    rw [termTy_str_in_re, hs, show termTy eps = .RegLan from rfl]
    simp [native_ite, native_Teq]
  rw [finishSound s (.fixed []) hg hTyped, show (ReSigma.membership (stringResult s) (Pieces.fixed []).regex).toEo = _ from hEps, restoreStar, eqFalseMembership, eo_ite_false]
  change __eo_requires eps eps
    (__eo_mk_apply (__eo_mk_apply (.UOp .str_in_re) (stringResult s).toEo) (.Apply (.UOp .re_mult) body)) = _
  rw [requires_self regexOp.ne, ← hStar, mkMembership hs hr, he]

private theorem consumePassSound (s : List Atom) (r : Pieces) {out : Pass}
    (h : consumePass s r = some out) (hg : ∀ a ∈ s, a.Good) :
    __str_re_consume_rec (strList s) (rePieces r) (strList s) = pieceConsumed out ∧ PassGood out := by
  unfold consumePass at h
  cases he : consumePieces s s r (4 * (s.length + r.width + 1)) with
  | none => simp [he] at h
  | some p =>
    have ho : p.pass = out := by simpa [he] using h
    subst out
    have hp := consumePiecesSound s s r _ he hg
    exact ⟨hp.computes, hp.good hg⟩

private theorem afterPiecesSound [LogosFacts] (starred : Bool) (s : List Atom) (r : Pieces) {out : Pass}
    (h : consumeBoth starred s r = some out) (hg : ∀ a ∈ s, a.Good) :
    afterSuffix starred (strList s.reverse) (rePieces r.reverse)
      (__str_re_consume_rec (strList s.reverse) (rePieces r.reverse) (strList s.reverse)) =
        finish (pieceConsumed out) ∧ PassGood out := by
  have hs : ∀ a ∈ s.reverse, a.Good := fun a ha => hg a (List.mem_reverse.mp ha)
  cases he : consumePass s.reverse r.reverse with
  | none => simp [consumeBoth, he] at h
  | some suffix =>
    obtain ⟨hf, hg'⟩ := consumePassSound _ _ he hs
    rw [hf]
    cases suffix with
    | none =>
      have ho : (none : Pass) = out := by simpa [consumeBoth, he] using h
      subst out
      exact ⟨rfl, trivial⟩
    | some p =>
      obtain ⟨ss, rs⟩ := p
      have hS : __str_membership_str (pieceConsumed (some (ss, rs))) = strList ss := rfl
      have hR : __str_membership_re (pieceConsumed (some (ss, rs))) = rePieces rs := rfl
      have hF : __eo_eq (pieceConsumed (some (ss, rs))) (.Boolean false) = .Boolean false := eqFalseMembership _ _
      rw [afterSuffix, hS, hR, hF, rollback]
      have hLast : (if starred && !rs.isEmpty then consumePass s r else consumePass ss.reverse rs.reverse) =
          some out := by simpa [consumeBoth, he] using h
      cases hBack : starred && !rs.isEmpty with
      | false =>
        rw [hBack, ite_eq_right (by decide)] at hLast
        have hN := consumePassSound _ _ hLast (fun a ha => hg' a (List.mem_reverse.mp ha))
        simp only [eo_ite_false]
        rw [revAtoms, flatPieces, revPieces, hN.1]
        exact ⟨rfl, hN.2⟩
      | true =>
        rw [hBack, ite_eq_left rfl] at hLast
        have hN := consumePassSound _ _ hLast hg
        simp only [eo_ite_false, eo_ite_true]
        rw [revAtoms, flatPieces, revPieces, List.reverse_reverse, reverseReverse, hN.1]
        exact ⟨rfl, hN.2⟩

private theorem rhsSound [LogosFacts] {r m : Node} {x : Term} {s : List Atom} {p : Pattern}
    (hx : x ≠ .Stuck) (hP : pattern? r = some p)
    (hf : __str_flatten (__eo_list_singleton_intro (.UOp .str_concat) x) = strList s)
    (hg : ∀ a ∈ s, a.Good) (hr : rhs? s p = some (some m)) (ht : m.smtType ≠ .None) :
    __str_re_consume x r.toEo = m.toEo := by
  unfold pattern? at hP
  split at hP
  · rename_i a
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hP
    have hStar : (mkNode .REGEXP_STAR #[a]).toEo = starTerm a.toEo := toEo_k1 rfl _
    have hFlat : __re_flatten (.Boolean true) a.toEo = rePieces b := (piecesSound hb).1.1
    change __str_re_consume x (mkNode .REGEXP_STAR #[a]).toEo = _
    rw [hStar, __str_re_consume.eq_3 _ _ hx, hf, hFlat, revAtoms, revPieces]
    change restoreStar a.toEo (afterSuffix true (strList s.reverse) (rePieces b.reverse)
      (__str_re_consume_rec (strList s.reverse) (rePieces b.reverse) (strList s.reverse))) = _
    rw [rhs?] at hr
    obtain ⟨out, ho, hr⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨hRun, hGood⟩ := afterPiecesSound true s b ho hg
    rw [hRun]
    cases out with
    | none => cases hr; exact falseEo.symm
    | some pair =>
      obtain ⟨ss, rs⟩ := pair
      by_cases he : rs.isEmpty = true
      · have hm : ReSigma.membership (stringResult ss) (mkNode .REGEXP_STAR #[a]) = m := by simpa [he, mkNode] using hr
        subst m
        rw [(piecesEmpty rs).mp he]
        exact restoreStarSound hStar hGood ht
      · simp [he] at hr
  · rename_i hn
    obtain ⟨rs, hb, rfl⟩ := Option.map_eq_some_iff.mp hP
    obtain ⟨hF, hStar⟩ := piecesSound hb
    have hFlat : __re_flatten (.Boolean true) r.toEo = rePieces rs := hF.1
    have hNe : r.toEo ≠ .Stuck := by
      intro he
      rw [he, __re_flatten.eq_1] at hFlat
      exact chain_ne regexOp _ hFlat.symm
    have hPlain : ∀ body, r.toEo ≠ starTerm body := by
      intro body he
      obtain ⟨a, ha⟩ := hStar body he
      exact hn a ha
    rw [__str_re_consume.eq_4 _ _ hx hNe hPlain, hf, hFlat, revAtoms, revPieces]
    change afterSuffix false (strList s.reverse) (rePieces rs.reverse)
      (__str_re_consume_rec (strList s.reverse) (rePieces rs.reverse) (strList s.reverse)) = _
    rw [rhs?] at hr
    obtain ⟨out, ho, hr⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨hRun, hGood⟩ := afterPiecesSound false s rs ho hg
    rw [hRun]
    cases out with
    | none => cases hr; exact falseEo.symm
    | some pair =>
      obtain ⟨ss, rest⟩ := pair
      cases hr
      exact finishSound ss rest hGood ht

private theorem eval [LogosFacts] {n m : Node} (h : Ok n m) (hm : m.smtType ≠ .None) :
    __eo_prog_str_in_re_consume (eqFormula n m) = eqFormula n m := by
  obtain ⟨input, hi, hr, _ht⟩ := h
  unfold input? at hi
  split at hi
  · rename_i s r
    cases hs : atoms? false s with
    | none => simp [hs] at hi
    | some ss =>
      cases hP : pattern? r with
      | none => simp [hs, hP] at hi
      | some p =>
        have he : (ss, p) = input := by simpa [hs, hP] using hi
        subst input
        obtain ⟨hg, hf⟩ := flattenAtoms hs
        have hS : s.toEo ≠ .Stuck := by
          intro he
          rw [he] at hf
          change Term.Stuck = strList ss at hf
          exact chain_ne listOp _ hf.symm
        let n := ReSigma.membership s r
        have hn : n.toEo = membership s.toEo r.toEo := toEo_k2 rfl _ _
        have hRun := rhsSound hS hP hf hg hr hm
        change __eo_prog_str_in_re_consume (eqFormula n m) = eqFormula n m
        simp only [eqFormula, hn, eoApp2]
        rw [__eo_prog_str_in_re_consume.eq_1, hRun, requires_self (termNotStuck hm)]
  · cases hi

theorem provesEq [LogosFacts] {n m : Node} (h : Ok n m) : ProvesEq (cmds n m) n m := by
  have hb : HasBoolType (eqFormula n m) := by
    rw [← toEo_eq]
    exact checkedBool_sound h.choose_spec.2.2
  have ht := hb
  rw [HasBoolType, typeof_eqFormula, typeof_eq_eq_bool_iff] at ht
  refine provesEq_one (cmdTranslationOk_of_args ⟨?_, trivial⟩) (eval h (ht.2 ▸ ht.1)) hb
  rw [eoHasSmtTranslation, hb]; simp

end Telos.ReConsume
