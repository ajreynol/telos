import Telos.Core.Theory.Strings.ReIncl
import TelosProofs.Core.Theory.Strings.ReComposite
import TelosProofs.Core.Theory.Strings.ReConsume

/-! The two representations of flattened regular expressions agree with CPC. -/

open Eo Smtm SmtEval

namespace Telos.ReIncl

open ReComposite ReConsume Template AciProof ArithRedProof QuantBinderProof

def binTerm : Binary → UserOp
  | .concat => .re_concat
  | .union => .re_union
  | .inter => .re_inter

def Flat.eo : Flat → Term
  | .epsilon => emp
  | .empty => .UOp .re_none
  | .all => .UOp .re_all
  | .atom t => tokenEo t
  | .star r => eoApp1 .re_mult r.eo
  | .binary k a b => eoApp2 (binTerm k) a.eo b.eo

@[simp] private theorem flat_ne (r : Flat) : r.eo ≠ .Stuck := by
  cases r with
  | atom t => cases t <;> simp [Flat.eo, tokenEo, eoApp1, eoApp2]
  | _ => simp [Flat.eo, emp, eoApp1, eoApp2]

private theorem catEo (rs : List Flat) :
    (catList rs).eo = AciProof.chain .re_concat emp (rs.map Flat.eo) := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    change cat x.eo (catList xs).eo = _
    rw [ih]; rfl

private theorem binaryEo (k : SetOp) (a b : Flat) :
    (Flat.binary (binary k) a b).eo = eoApp2 k.termOp a.eo b.eo := by
  cases k <;> rfl

mutual

private theorem flattenSound (p : Pieces) : (flatten p).map Flat.eo = piecesTerms p := by
  cases p with
  | fixed ts => rw [flatten, List.map_map]; rfl
  | star ts b q =>
    rw [flatten, List.map_append, List.map_map, List.map_cons, Flat.eo, catEo, flattenSound b, flattenSound q]
    rfl
  | setOp k ts a b q =>
    rw [flatten, List.map_append, List.map_map, List.map_cons, binaryEo, catEo, flattenSound a,
      operandsSound k b, flattenSound q]
    rfl

private theorem operandsSound (k : SetOp) (ps : Operands) :
    (flatOperands k ps).eo = operandsTerm k ps := by
  cases ps with
  | last p =>
    cases k <;> rw [flatOperands, binaryEo, catEo, flattenSound p] <;> rfl
  | next p ps =>
    rw [flatOperands, binaryEo, catEo, flattenSound p, operandsSound k ps]
    rfl

end

theorem flatSound [LogosFacts] {n : Node} {r : Flat} (h : flat? n = some r) :
    __re_flatten (.Boolean true) n.toEo = r.eo := by
  unfold flat? at h
  split at h
  · cases h
    rw [Node.toEo]
    change __re_flatten (.Boolean true) (.UOp .re_none) = _
    rw [__re_flatten.eq_7 _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      __re_flatten.eq_9]
    rfl
  · cases h
    rw [Node.toEo]
    change __re_flatten (.Boolean true) (.UOp .re_all) = _
    rw [__re_flatten.eq_7 _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      __re_flatten.eq_8]
    rfl
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Function.comp_apply, catEo, flattenSound]
  exact flattenPieces hp

private theorem constantSound {a : Flat} {r : Regex} (h : constant? a = some r) :
    a.eo = encode r := by
  induction a generalizing r with
  | epsilon | empty | all => cases h; rfl
  | atom t =>
    cases t with
    | free | bound | conditional | call => contradiction
    | literal l => cases l <;> cases h; rfl
    | anyChar => cases h; rfl
    | range l u => cases l <;> cases u <;> cases h; rfl
    | complement n =>
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [Flat.eo, tokenEo, decodeEo hb]; rfl
  | star a ih =>
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Flat.eo, ih hb]; rfl
  | binary k a b iha ihb =>
    simp only [constant?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨s, hs, t, ht, rfl⟩ := h
    rw [Flat.eo, iha hs, ihb ht]; cases k <;> rfl

private theorem sameNodeSound {a b : Node} {v : Bool} (h : sameNode? a b = some v) :
    v = true ↔ a.toEo = b.toEo := by
  unfold sameNode? at h
  split at h
  · rename_i e; cases h; simp [sameOpaque_sound e]
  · split at h
    · rename_i e; cases h; simp [EoNeProof.eoNe_sound e]
    · contradiction

private theorem sameEndpointSound {a b : Endpoint} {v : Bool} (h : sameEndpoint? a b = some v) :
    v = true ↔ a.eo = b.eo := by
  have ne {n : Node} (hn : StrMultiset.symbolicWord n = true) (c : Nat) : n.toEo ≠ .String [c] := by
    intro he
    have hl := (StrMultiset.symbolicTests hn).1
    rw [he] at hl; cases hl
  cases a <;> cases b <;> simp [sameEndpoint?, Endpoint.eo] at h ⊢
  · simp [← h]
  · rename_i hn; simp [← h, Ne.symm (ne hn _)]
  · rename_i hn _; simp [← h, ne hn _]
  · exact sameNodeSound h

private theorem sameTokenSound {a b : Token} {v : Bool} (h : sameToken? a b = some v) :
    v = true ↔ tokenEo a = tokenEo b := by
  cases a <;> cases b <;> simp [sameToken?, tokenEo, eoApp1, eoApp2,
    Ne.symm (ReAtom.Call.neConst _ _ _), Ne.symm (ReAtom.Call.neVar _ _ _),
    Ne.symm (ReAtom.Call.neOp _ _), Ne.symm (ReAtom.Call.neOp1 _ _ _),
    Ne.symm (ReAtom.Call.neOp2 _ _ _ _), Ne.symm (ReAtom.Call.neIte _ _ _ _)] at h ⊢
  all_goals try exact sameNodeSound h
  all_goals try (subst v; simp)
  rename_i a b
  cases a <;> cases b <;> simp [Letter.atom, StrMultiset.Atom.term] at h ⊢
  · subst v; simp [Fin.ext_iff]
  · rename_i n ho ht; simp [← h, Ne.symm ((StrMultiset.opaqueGood ho ht).2 _)]
  · rename_i n ho ht _; simp [← h, (StrMultiset.opaqueGood ho ht).2 _]
  · exact sameNodeSound h
  · obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    cases u
    · cases h; simp [← sameEndpointSound hu]
    simp [← sameEndpointSound hu, sameEndpointSound h]
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
  cases u
  · cases h; simp [← sameNodeSound hu]
  obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
  cases w
  · cases h; simp [← sameNodeSound hw]
  simp [← sameNodeSound hu, ← sameNodeSound hw, sameNodeSound h]

@[simp] private theorem binTerm_inj (k l : Binary) : binTerm k = binTerm l ↔ k = l := by
  cases k <;> cases l <;> simp [binTerm]

private theorem atomNotBinary (t : Token) (k : Binary) (a b : Term) :
    tokenEo t ≠ eoApp2 (binTerm k) a b := by
  cases t <;> cases k <;> simp [tokenEo, binTerm, eoApp1, eoApp2]

private theorem atomNotStar (t : Token) (a : Term) : tokenEo t ≠ eoApp1 .re_mult a := by
  cases t <;> simp [tokenEo, eoApp1, eoApp2]

private theorem atomNotEps (t : Token) : tokenEo t ≠ emp := by
  cases t with
  | literal l =>
    cases l with
    | char => simp [tokenEo, Letter.atom, StrMultiset.Atom.term, eoApp1, emp]
    | «opaque» n ho ht => exact fun h => (StrMultiset.opaqueGood ho ht).2 [] (Term.Apply.inj h).2
  | _ => simp [tokenEo, emp, eoApp2, eoApp1]

private theorem epsInj {a : Flat} (h : a.eo = emp) : a = .epsilon := by
  cases a <;> simp_all [Flat.eo, emp, eoApp1, eoApp2]
  exact (atomNotEps _ h).elim

private theorem anyInj {a : Flat} (h : a.eo = .UOp .re_allchar) : a = .atom .anyChar := by
  cases a with
  | atom t => cases t <;> simp_all [Flat.eo, tokenEo, eoApp1, eoApp2]
  | _ => simp [Flat.eo, emp, eoApp1, eoApp2] at h

private theorem oneInj {a : Flat} (h : a.eo = cat (.UOp .re_allchar) emp) :
    a = .binary .concat (.atom .anyChar) .epsilon := by
  cases a with
  | binary k a b =>
    simp only [Flat.eo, eoApp2, cat, Term.Apply.injEq, Term.UOp.injEq] at h
    have hk : k = .concat := (binTerm_inj _ _).mp h.1.1
    rw [hk, anyInj h.1.2, epsInj h.2]
  | atom t => exact (atomNotBinary t .concat _ _ h).elim
  | _ => simp [Flat.eo, emp, eoApp1, cat] at h

private theorem sameFlatSound {a b : Flat} {v : Bool} (h : sameFlat? a b = some v) :
    v = true ↔ a.eo = b.eo := by
  induction a generalizing b v <;> cases b <;>
    simp [sameFlat?, Flat.eo, atomNotEps, Ne.symm (atomNotEps _), atomNotStar, Ne.symm (atomNotStar _ _),
      atomNotBinary, Ne.symm (atomNotBinary _ _ _ _)] at h ⊢
  all_goals try exact sameTokenSound h
  all_goals try (subst v; simp [emp, eoApp1, eoApp2])
  case star.star _ ih _ => simpa [eoApp1] using ih h
  case binary.binary k a b iha ihb l c d =>
    simp only [eoApp2, Term.Apply.injEq, Term.UOp.injEq, binTerm_inj]
    by_cases hk : k = l
    · subst l
      cases he : sameFlat? a c with
      | none => simp [he] at h
      | some w =>
        have e := iha he
        cases w with
        | false => simp at e; simp [he] at h; simp [e, ← h]
        | true => simp at e; simp [he] at h; simpa [e] using ihb h
    · simp [hk] at h; simp [hk, ← h]
  all_goals cases ‹Token› <;> simp_all [tokenEo, eoApp1, eoApp2, Ne.symm (ReAtom.Call.neOp _ _)]

open Ops

def CorrectAnswer (t : Term) (v : Option Bool) : Prop :=
  ∀ b, v = some b → t = .Boolean b

/-- Either compare the leaf directly or dispatch to the union,
intersection and star search. -/
def LeafOk (a b : Term) : Leaf → Prop
  | .done v => CorrectAnswer (__str_re_includes_base_rec a b) v
  | .blocked => __str_re_includes_base_rec a b = .Stuck
  | .search =>
    __str_re_includes_base_rec a b =
    __eo_ite (__eo_eq (__str_re_includes_lhs_union a b) (.Boolean true)) (.Boolean true)
      (__eo_ite (__eo_eq (__str_re_includes_rhs_inter a b) (.Boolean true)) (.Boolean true)
        (__eo_ite (__eo_eq (__str_re_includes_lhs_star a b) (.Boolean true)) (.Boolean true) (.Boolean false)))

/-- The representation preserves precisely the observations made by the search. -/
class Correct (α : Type) [Ops α] where
  eo : α → Term
  equal : ∀ {a b v}, equal? a b = some v → (v = true ↔ eo a = eo b)
  eps_inj : ∀ {a}, eo a = emp → a = epsilon
  one_inj : ∀ {a}, eo a = cat (.UOp .re_allchar) emp → a = single
  good : ∀ a, valid a = true ↔ eo a ≠ .Stuck
  eps : eo epsilon = emp
  one : eo single = cat (.UOp .re_allchar) emp
  all : eo universal = sigmaStar
  concat : ∀ a b, eo (link a b) = cat (eo a) (eo b)
  split : ∀ k a, match split? k a with
    | some (l,r) => eo a = eoApp2 (binTerm k) (eo l) (eo r)
    | none => ∀ x y, eo a ≠ eoApp2 (binTerm k) x y
  body : ∀ a, match body? a with
    | some r => eo a = eoApp1 .re_mult (eo r)
    | none => ∀ x, eo a ≠ eoApp1 .re_mult x
  wildcard : ∀ a, CorrectAnswer (__re_is_unbound_wildcard (eo a)) (wild a)
  base : ∀ a b, eo a ≠ .Stuck → eo b ≠ .Stuck → LeafOk (eo a) (eo b) (leaf a b)

private theorem booleanOk (t : Term) : CorrectAnswer t (boolean? t) := by
  intro b hb
  cases t <;> simp_all [boolean?]

private theorem termLeaf (a b : Term) (ha : a ≠ .Stuck) (hb : b ≠ .Stuck) :
    LeafOk a b (leaf a b) := by
  simp only [leaf]
  split
  · exact booleanOk _
  · rename_i h
    simp only [LeafOk, CorrectAnswer, Option.some.injEq]
    intro v hv
    subst v
    rw [__str_re_includes_base_rec] <;> simp_all
  · exact booleanOk _
  · rw [LeafOk, __str_re_includes_base_rec] <;> assumption

instance : Correct Term where
  eo := id
  equal := by simp [equal?, eqTerm]
  eps_inj := fun h => h
  one_inj := fun h => h
  good a := by cases a <;> simp [valid]
  eps := rfl
  one := rfl
  all := rfl
  concat _ _ := rfl
  split k a := by
    cases k <;> simp only [split?, binTerm, id_eq, eoApp2] <;>
      split <;> rename_i h <;> split at h <;> simp_all
  body a := by
    simp only [body?, id_eq, eoApp1]
    split <;> rename_i h <;> split at h <;> simp_all
  wildcard a := booleanOk _
  base := termLeaf


private theorem rangesOk (l h i j : Nat) :
    CorrectAnswer (__str_re_includes_base_rec (encode (.range l h)) (encode (.range i j))) (ranges? l h i j) := by
  intro b hb
  unfold ranges? at hb
  split at hb
  · contradiction
  · rename_i good
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at good
    obtain ⟨⟨⟨hl, hh⟩, hi⟩, hj⟩ := good
    have nonneg (a : Int) (h : ¬ a < 0) : __eo_is_neg (.Numeral a) = .Boolean false := by
      change Term.Boolean (decide (a < 0)) = _
      rw [decide_eq_false h]
    cases hb
    rw [encode, encode, eoApp2, eoApp2, __str_re_includes_base_rec.eq_5,
      ReAtom.asCode, ReAtom.asCode, ReAtom.asCode, ReAtom.asCode,
      nonneg _ hl, nonneg _ hh, nonneg _ hi, nonneg _ hj,
      ReAtom.leCode, ReAtom.leCode, ReAtom.leCode, ReAtom.leCode]
    simp only [__eo_requires, __eo_and, native_teq, native_and, ReAtom.inside, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
    rfl

private theorem notWord {r : Flat} (he : r ≠ .epsilon) (hl : ∀ l, r ≠ .atom (.literal l)) :
    ∀ s, r.eo ≠ .Apply (.UOp .str_to_re) s := by
  cases r with
  | atom t => cases t <;> simp_all [Flat.eo, tokenEo, eoApp1, eoApp2]
  | binary k a b => cases k <;> simp [Flat.eo, binTerm, eoApp2]
  | _ => simp_all [Flat.eo, eoApp1]

private theorem isRange {r : Flat} {s t : Term}
    (h : r.eo = .Apply (.Apply (.UOp .re_range) s) t) : ∃ l i, r = .atom (.range l i) := by
  cases r with
  | atom tok => cases tok <;> simp_all [Flat.eo, tokenEo, eoApp1, eoApp2]
  | binary k a b => cases k <;> simp [Flat.eo, binTerm, eoApp2] at h
  | _ => simp_all [Flat.eo, emp, eoApp1]

private theorem nullCombine (k : Binary) (x y : Term) (a b : Verdict)
    (hx : __re_nullable x = a.eo) (hy : __re_nullable y = b.eo) :
    __re_nullable (eoApp2 (binTerm k) x y) = (Verdict.combine k a b).eo := by
  cases k <;> simp only [eoApp2, binTerm, __re_nullable.eq_7, __re_nullable.eq_8, __re_nullable.eq_9, hx, hy] <;>
    cases a <;> cases b <;> rfl

private theorem nullableOk {r : Flat} {v : Verdict} (h : r.nullable? = some v) :
    __re_nullable r.eo = v.eo := by
  induction r generalizing v with
  | epsilon | empty | all | star => cases h; rfl
  | atom t =>
    cases t with
    | literal l =>
      cases l with
      | char => cases h; rfl
      | «opaque» n ho ht =>
        cases h
        rw [Flat.eo, tokenEo, Letter.atom, StrMultiset.Atom.term, eoApp1,
          __re_nullable.eq_4, (opaqueTests ho ht).1]
        rfl
    | complement n =>
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [Flat.eo, tokenEo, eoApp1, __re_nullable.eq_10, nodeNullable_sound ha, neg_eo]
    | call a => cases h; exact a.nullable
    | anyChar | range | free | bound | conditional => cases h; rfl
  | binary k a b iha ihb =>
    simp only [Flat.nullable?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    exact nullCombine k _ _ x y (iha hx) (ihb hy)

private theorem stuckRight (op : UserOp) (t : Term) :
    __re_ac_merge (.UOp op) t .Stuck = .Stuck := by
  by_cases ht : t = .Stuck
  · subst t; rfl
  exact __re_ac_merge.eq_3 _ _ (by simp) ht

private theorem blockedOk (c : Nat) {r : Flat} (h : r.blocked = true) :
    __derivative (.String [c]) r.eo = .Stuck := by
  induction r with
  | epsilon | empty | all => contradiction
  | atom t =>
    cases t with
    | call a => exact a.derivative c
    | free | bound | conditional => rfl
    | literal l =>
      cases l with
      | char => contradiction
      | «opaque» n ho ht =>
        rw [Flat.eo, tokenEo, Letter.atom, StrMultiset.Atom.term, eoApp1,
          __derivative.eq_8 _ _ ((StrMultiset.opaqueGood ho ht).2 []) (by simp), (opaqueTests ho ht).2]
        rfl
    | range l u =>
      apply range_stuck
      cases l with
      | symbolic _ hl => exact .inl (StrMultiset.symbolicTests hl).2
      | char =>
        cases u with
        | char => contradiction
        | symbolic _ hu => exact .inr (StrMultiset.symbolicTests hu).2
    | complement n =>
      rw [Flat.eo, tokenEo, eoApp1, __derivative.eq_5 _ _ (by simp), derivative_stuck c h]
      rfl
    | _ => contradiction
  | star a ih =>
    rw [Flat.eo, eoApp1, __derivative.eq_6 _ _ (by simp), ih h]
    rfl
  | binary k a b iha ihb =>
    cases k with
    | concat =>
      rw [Flat.eo, binTerm, eoApp2, __derivative.eq_3 _ _ _ (by simp)]
      simp only [Flat.blocked, Bool.or_eq_true] at h
      rcases h with h | h
      · rw [iha h, __re_concat_merge.eq_1, stuckRight]
        simp [__eo_ite, native_ite]
      · split at h
        · rename_i hn
          rw [nullableOk hn, Verdict.eo]
          rfl
        · rename_i hn
          rw [nullableOk hn, Verdict.eo, eo_ite_true, ihb h]
          rfl
        · contradiction
    | union | inter =>
      simp only [Flat.blocked, Bool.or_eq_true] at h
      rw [Flat.eo, binTerm, eoApp2]
      first | rw [__derivative.eq_2 _ _ _ (by simp)] | rw [__derivative.eq_4 _ _ _ (by simp)]
      rcases h with h | h
      · rw [iha h]; rfl
      · rw [ihb h, stuckRight]

private theorem terminatedOk {t : Flat} (h : t.terminated = true) :
    ∃ xs, t.eo = AciProof.chain .re_concat emp xs := by
  induction t with
  | epsilon => exact ⟨[], rfl⟩
  | binary k a b _ ih =>
    cases k <;> try contradiction
    obtain ⟨xs, he⟩ := ih h
    refine ⟨a.eo :: xs, ?_⟩
    rw [Flat.eo, he]; rfl
  | _ => contradiction

private theorem unaryOk {a : Flat} (h : a.unaryPrefix = true) : UnaryPrefix a.eo := by
  unfold Flat.unaryPrefix at h
  split at h
  · exact ⟨_, .inl rfl⟩
  · exact ⟨_, .inr rfl⟩
  · contradiction

mutual

private theorem operandOk {r : Flat} {c : Nat} {d : Residual} (h : r.operand? c = some d) :
    Represents (__derivative (.String [c]) r.eo) d := by
  rw [Flat.operand?.eq_def] at h
  split at h
  · rename_i re hr
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [constantSound hr, deriveSound c hu]
    exact ofRegex_sound _
  split at h
  · split at h
    · contradiction
    rename_i ht
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact (flatConcatOk (by simpa using ht) hu).1
  · exact (componentOk h).1
termination_by (sizeOf r, 2)
decreasing_by all_goals subst_vars; simp_wf; decreasing_tactic

private theorem flatConcatOk {r : Flat} {c : Nat} {s : ConcatResult} (ht : r.terminated = true)
    (h : r.concatResult? c = some s) : ConcatOk c r.eo s := by
  rw [Flat.concatResult?.eq_def] at h
  split at h
  · obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    cases v with
    | stuck => contradiction
    | value b =>
      obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact concatEndOk (b := b) (nullableOk hv) (componentOk hd)
  · rename_i a x y
    have step : ∃ p, PrefixOk c a.eo x.eo y.eo p ∧
        concatStep? p (Flat.binary .concat x y).nullable?
          (fun _ => (Flat.binary .concat x y).concatResult? c) = some s := by
      split at h
      · rename_i p hp
        obtain ⟨re, hr, hp⟩ := Option.bind_eq_some_iff.mp hp
        rw [constantSound hr]
        exact ⟨p, constantPrefixOk hp, h⟩
      · obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
        exact ⟨p, symbolicPrefixOk (terminatedOk (t := y) ht) nullableOk unaryOk (componentOk hd).1 hp, h⟩
    obtain ⟨p, hp, h⟩ := step
    refine concatStepOk hp ?_ ?_ h
    · intro v hv
      exact nullableOk hv
    · intro v hv
      exact flatConcatOk (r := .binary .concat x y) ht hv
  · contradiction
termination_by (sizeOf r, 1)
decreasing_by all_goals subst_vars; simp_wf; decreasing_tactic

private theorem componentOk {r : Flat} {c : Nat} {d : Residual} (h : r.component? c = some d) :
    NodeResult (__derivative (.String [c]) r.eo) d := by
  rw [Flat.component?.eq_def] at h
  split at h
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Flat.eo, eoApp1, __derivative.eq_6 _ _ (by simp)]
    exact (operandOk hu).starResult _
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Flat.eo, tokenEo, eoApp1, __derivative.eq_5 _ _ (by simp)]
    exact (residual_sound c _ hu).1.negResult
  · rename_i k a b
    split at h
    · contradiction
    rename_i hk
    exact (mergedOk (k := k) (by simpa using hk) h).result (by simpa using hk)
  · obtain ⟨re, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · contradiction
    rename_i hh
    cases h
    rw [constantSound hr, deriveSound c hu]
    exact ofRegex_result (Bool.eq_false_iff.mpr hh)
termination_by (sizeOf r, 1)
decreasing_by all_goals subst_vars; simp_wf; decreasing_tactic

private theorem mergedOk {k : Binary} (hk : k ≠ .concat) {r : Flat} {c : Nat} {v : Residual}
    (h : r.merged? k c = some v) : Folded k (__derivative (.String [c]) r.eo) v := by
  cases r with
  | empty =>
    rw [Flat.merged?] at h
    split at h
    · rename_i he
      rw [beq_iff_eq.mp he] at h ⊢
      cases h
      exact mergeNil .union (by decide) c
    · contradiction
  | all =>
    rw [Flat.merged?] at h
    split at h
    · rename_i he
      rw [beq_iff_eq.mp he] at h ⊢
      cases h
      exact mergeNil .inter (by decide) c
    · contradiction
  | binary j a b =>
    rw [Flat.merged?] at h
    split at h
    · contradiction
    rename_i he
    have e : k = j := by simpa using he
    subst j
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    have hm := mergeStep hk (operandOk hd) (mergedOk hk hw) h
    cases k <;> first | contradiction | exact hm
  | _ => simp [Flat.merged?] at h
termination_by (sizeOf r, 0)
decreasing_by all_goals subst_vars; simp_wf; decreasing_tactic

end

private theorem charOk {r : Flat} {c : Nat} {v : Verdict} (h : r.char? c = some v) :
    __str_eval_str_in_re_rec (WordChain.ofWord [c]) r.eo = v.eo := by
  rw [charEval]
  unfold Flat.char? at h
  split at h
  · rename_i hb
    cases h
    rw [blockedOk c hb]; rfl
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact (operandOk hd).test

private theorem wordLeaf (r : Flat) (w : List Nat) (hw : (w.length : Int) < 4294967296)
    (ans : Option Verdict)
    (h : ∀ v, ans = some v → __str_eval_str_in_re_rec (WordChain.ofWord w) r.eo = v.eo) :
    LeafOk r.eo (.Apply (.UOp .str_to_re) (.String w)) (.ofResult ans) := by
  have e : __str_re_includes_base_rec r.eo (.Apply (.UOp .str_to_re) (.String w)) =
      __str_eval_str_in_re_rec (WordChain.ofWord w) r.eo := by
    rw [__str_re_includes_base_rec.eq_3 _ _ (flat_ne _),
      show __eo_is_str (.String w) = .Boolean true from rfl, requires_true, WordChain.flatten w hw]
  rcases ans with _ | (v | _)
  · rw [Leaf.ofResult, LeafOk]
    intro _ hv; cases hv
  · rw [Leaf.ofResult, LeafOk]
    intro b hb; cases hb; rw [e]; exact h _ rfl
  · rw [Leaf.ofResult, LeafOk, e]; exact h _ rfl

private theorem rangePairStuck {l h i j : Term}
    (hs : __eo_to_z l = .Stuck ∨ __eo_to_z h = .Stuck ∨
          __eo_to_z i = .Stuck ∨ __eo_to_z j = .Stuck) :
    __str_re_includes_base_rec (eoApp2 .re_range l h) (eoApp2 .re_range i j) = .Stuck := by
  have stop (t : Term) : __eo_requires t (.Boolean false) .Stuck = .Stuck := by
    simp [__eo_requires, native_ite]
  have bad (t : Term) : __eo_requires (__eo_is_neg .Stuck) (.Boolean false) t = .Stuck := by rfl
  rw [eoApp2, eoApp2, __str_re_includes_base_rec.eq_5]
  rcases hs with hs | hs | hs | hs <;> rw [hs, bad] <;> simp only [stop]

private theorem rangeLeafOk (l h i j : Endpoint) :
    LeafOk (eoApp2 .re_range l.eo h.eo) (eoApp2 .re_range i.eo j.eo) (rangeLeaf l h i j) := by
  cases l with
  | symbolic _ hl => exact rangePairStuck (.inl (StrMultiset.symbolicTests hl).2)
  | char l =>
    cases h with
    | symbolic _ hh => exact rangePairStuck (.inr (.inl (StrMultiset.symbolicTests hh).2))
    | char h =>
      cases i with
      | symbolic _ hi => exact rangePairStuck (.inr (.inr (.inl (StrMultiset.symbolicTests hi).2)))
      | char i =>
        cases j with
        | symbolic _ hj => exact rangePairStuck (.inr (.inr (.inr (StrMultiset.symbolicTests hj).2)))
        | char j => exact rangesOk l h i j

private theorem flatLeaf (a b : Flat) : LeafOk a.eo b.eo (leaf a b) := by
  simp only [leaf]
  split
  · rename_i r n ho ht
    rw [LeafOk, Flat.eo, tokenEo, ReConsume.Letter.atom, StrMultiset.Atom.term, eoApp1,
      __str_re_includes_base_rec.eq_3 _ _ (flat_ne _), (opaqueTests ho ht).1]
    rfl
  · apply wordLeaf _ [] (by decide)
    intro v hv
    change __str_eval_str_in_re_rec (.String []) _ = _
    rw [__str_eval_str_in_re_rec.eq_3 _ (flat_ne _)]
    exact nullableOk hv
  · rename_i c
    exact wordLeaf a [c.val] (by change (1 : Int) < 4294967296; decide) _ (fun _ => charOk)
  · intro v hv
    cases hv
    rw [Flat.eo, emp, __str_re_includes_base_rec.eq_4 _ _ (flat_ne _) (notWord (by assumption) (by intro l; cases l <;> solve_by_elim))]
  · intro v hv
    cases hv
    rw [Flat.eo, tokenEo, eoApp1, __str_re_includes_base_rec.eq_4 _ _ (flat_ne _) (notWord (by assumption) (by intro l; cases l <;> solve_by_elim))]
  · exact rangeLeafOk _ _ _ _
  · rename_i hr
    rw [LeafOk, __str_re_includes_base_rec.eq_6]
    · exact flat_ne _
    · apply notWord <;> assumption
    · exact flat_ne _
    · apply notWord (by assumption); intro l; cases l <;> solve_by_elim
    · intro s t u v h h'
      obtain ⟨l,h,rfl⟩ := isRange h
      obtain ⟨i,j,rfl⟩ := isRange h'
      exact hr _ _ _ _ rfl rfl

private theorem unboundSound (r : Flat) :
    __re_is_unbound_wildcard r.eo = .Boolean (unbound r) := by
  induction r using unbound.induct with
  | case1 => rfl
  | case2 b ih =>
    change __re_is_unbound_wildcard (cat (.UOp .re_allchar) b.eo) = _
    rw [cat, __re_is_unbound_wildcard.eq_3, ih]
    rfl
  | case3 r h1 h2 =>
    rw [unbound.eq_3 _ h1 h2, __re_is_unbound_wildcard.eq_4]
    · exact flat_ne _
    · intro b h
      cases r with
      | binary op x y =>
        cases op <;> simp [Flat.eo, eoApp2, binTerm] at h
        cases x with
        | star x =>
          rw [Flat.eo, eoApp1] at h
          have e := oneInj (Term.Apply.inj h.1).2
          subst x; exact h1 _ rfl
        | atom t => exact (atomNotStar _ _ h.1).elim
        | _ => simp [Flat.eo, emp, eoApp2] at h
      | atom t => exact (atomNotBinary t .concat _ _ h).elim
      | _ => simp [Flat.eo, emp, eoApp1] at h
    · intro b h
      cases r with
      | binary op x y =>
        cases op <;> simp [Flat.eo, eoApp2, binTerm] at h
        exact h2 y (by rw [anyInj h.1])
      | atom t => exact (atomNotBinary t .concat _ _ h).elim
      | _ => simp [Flat.eo, emp, eoApp1] at h

instance : Correct Flat where
  eo := Flat.eo
  equal := by
    intro a b v h
    simp only [equal?, eqFlat, decide_eq_true_eq] at h
    split at h
    · rename_i he; subst b; cases h; simp
    · exact sameFlatSound h
  eps_inj := epsInj
  one_inj := oneInj
  good a := by simp [valid]
  eps := rfl
  one := rfl
  all := rfl
  concat _ _ := rfl
  split k a := by
    cases a with
    | binary op a b => cases op <;> cases k <;> simp [split?, Flat.eo, binTerm, eoApp2]
    | atom t => exact atomNotBinary t k
    | _ => simp [split?, Flat.eo, emp, eoApp1, eoApp2]
  body a := by
    cases a with
    | atom t => exact atomNotStar t
    | _ => simp [body?, Flat.eo, emp, eoApp1, eoApp2]
  wildcard a := by
    intro v hv
    exact (unboundSound a).trans (congrArg Term.Boolean (Option.some.inj hv))
  base a b _ _ := flatLeaf a b

end Telos.ReIncl
