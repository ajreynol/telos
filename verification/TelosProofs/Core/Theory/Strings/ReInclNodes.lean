import Telos.Core.Theory.Strings.ReIncl
import TelosProofs.Core.Theory.Strings.ReComposite
import TelosProofs.Core.Theory.Strings.ReConsume

/-! The two representations of flattened regular expressions agree with CPC. -/

open Eo Smtm SmtEval

namespace Telos.ReIncl

open ReComposite ReConsume Template AciProof ArithRedProof QuantBinderProof

private theorem tokenSound {a : Token} {r : Regex} (h : token? a = some r) :
    encode r = tokenEo a := by
  unfold token? at h
  split at h
  · cases h; rfl
  · contradiction
  · cases h; rfl
  · cases h; rfl
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [encode, tokenEo, decodeEo hb]

private theorem tokensSound {p : List Token} {rs : List Regex} (h : p.mapM token? = some rs) :
    rs.map encode = p.map tokenEo := by
  induction p generalizing rs with
  | nil => cases h; rfl
  | cons a p ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨r, hr, t, ht, rfl⟩ := h
    rw [List.map_cons, List.map_cons, tokenSound hr, ih ht]

private theorem catEo (rs : List Regex) :
    encode (chain .concat rs) = AciProof.chain .re_concat emp (rs.map encode) := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    change cat (encode x) (encode (chain .concat xs)) = _
    rw [ih]; rfl

private theorem binaryEo (k : SetOp) (a b : Regex) :
    encode (.binary (binary k) a b) = eoApp2 k.termOp (encode a) (encode b) := by
  cases k <;> rfl

mutual

private theorem flattenSound {p : Pieces} {rs : List Regex} (h : flatten? p = some rs) :
    rs.map encode = piecesTerms p := by
  cases p with
  | fixed ts => exact tokensSound (by simpa only [flatten?] using h)
  | star ts b q =>
    simp only [flatten?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨xs, hx, ys, hy, zs, hz, rfl⟩ := h
    rw [List.map_append, List.map_cons, tokensSound hx, encode, catEo, flattenSound hy, flattenSound hz]
    rfl
  | setOp k ts a b q =>
    simp only [flatten?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨ys, hy, z, hz, xs, hx, us, hu, rfl⟩ := h
    rw [List.map_append, List.map_cons, tokensSound hx, binaryEo, catEo, flattenSound hy,
      operandsSound hz, flattenSound hu]
    rfl

private theorem operandsSound {k : SetOp} {ps : Operands} {r : Regex} (h : operands? k ps = some r) :
    encode r = operandsTerm k ps := by
  cases ps with
  | last p =>
    simp only [operands?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨xs, hx, rfl⟩ := h
    rw [binaryEo, catEo, flattenSound hx]
    cases k <;> rfl
  | next p ps =>
    simp only [operands?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨xs, hx, ys, hy, rfl⟩ := h
    rw [binaryEo, catEo, flattenSound hx, operandsSound hy]
    rfl

end

theorem flatSound [LogosFacts] {n : Node} {r : Regex} (h : flat? n = some r) :
    __re_flatten (.Boolean true) n.toEo = encode r := by
  simp only [flat?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨p, hp, rs, hr, rfl⟩ := h
  rw [catEo, flattenSound hr]
  exact flattenPieces hp

open Ops

def binTerm : Binary → UserOp
  | .concat => .re_concat
  | .union => .re_union
  | .inter => .re_inter

def CorrectAnswer (t : Term) (v : Option Bool) : Prop :=
  ∀ b, v = some b → t = .Boolean b

/-- Either compare the leaf directly or dispatch to the union,
intersection and star search. -/
def LeafOk (a b : Term) : Leaf → Prop
  | .done v => CorrectAnswer (__str_re_includes_base_rec a b) v
  | .search =>
    __str_re_includes_base_rec a b =
    __eo_ite (__eo_eq (__str_re_includes_lhs_union a b) (.Boolean true)) (.Boolean true)
      (__eo_ite (__eo_eq (__str_re_includes_rhs_inter a b) (.Boolean true)) (.Boolean true)
        (__eo_ite (__eo_eq (__str_re_includes_lhs_star a b) (.Boolean true)) (.Boolean true) (.Boolean false)))

/-- The representation preserves precisely the observations made by the search. -/
class Correct (α : Type) [Ops α] where
  eo : α → Term
  inj : ∀ {a b}, eo a = eo b → a = b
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
  inj := fun h => h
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

private theorem notWord {r : Regex} (h : ∀ w, r ≠ .word w) : ∀ s, encode r ≠ .Apply (.UOp .str_to_re) s := by
  cases r <;> simp_all [encode, eoApp1, eoApp2]

private theorem encodeBinary (k : Binary) (a b : Regex) :
    encode (.binary k a b) = eoApp2 (binTerm k) (encode a) (encode b) := by
  cases k <;> rfl

private theorem isRange {r : Regex} {s t : Term}
    (h : encode r = .Apply (.Apply (.UOp .re_range) s) t) : ∃ l i, r = .range l i := by
  cases r with
  | binary op _ _ => rw [encodeBinary] at h; cases op <;> simp [binTerm, eoApp2] at h
  | _ => simp_all [encode, eoApp1, eoApp2]

private theorem regexLeaf (a b : Regex) : LeafOk (encode a) (encode b) (leaf a b) := by
  simp only [leaf]
  split
  · rename_i r w
    intro v hv
    split at hv
    · rename_i hw
      rw [encode, eoApp1, __str_re_includes_base_rec.eq_3 _ _ (encode_ne _),
        show __eo_is_str (.String w) = .Boolean true from rfl, requires_true, WordChain.flatten w hw]
      exact acceptsSound hv
    · contradiction
  · rename_i w r h
    simp only [LeafOk, CorrectAnswer, Option.some.injEq]
    rintro _ rfl
    rw [encode, eoApp1, __str_re_includes_base_rec.eq_4 _ _ (encode_ne _) (notWord h)]
  · exact rangesOk _ _ _ _
  · rename_i a b hw hw' hr
    rw [LeafOk, __str_re_includes_base_rec.eq_6]
    · exact encode_ne _
    · exact notWord hw
    · exact encode_ne _
    · exact notWord hw'
    · intro s t u v ha hb
      obtain ⟨l,h,rfl⟩ := isRange ha
      obtain ⟨i,j,rfl⟩ := isRange hb
      exact hr _ _ _ _ rfl rfl


private theorem unboundSound (r : Regex) :
    __re_is_unbound_wildcard (encode r) = .Boolean (unbound r) := by
  induction r using unbound.induct with
  | case1 => rfl
  | case2 b ih =>
    change __re_is_unbound_wildcard (cat (.UOp .re_allchar) (encode b)) = _
    rw [cat, __re_is_unbound_wildcard.eq_3, ih]
    rfl
  | case3 r h1 h2 =>
    rw [unbound.eq_3 _ h1 h2, __re_is_unbound_wildcard.eq_4]
    · exact encode_ne _
    · intro b h
      cases r with
      | binary op x y =>
        rw [encodeBinary] at h
        cases op <;> simp [eoApp2, binTerm] at h
        have hx : x = .star (.binary .concat .allchar (.word [])) := encode_inj h.1
        subst x; exact h1 _ rfl
      | _ => simp [encode, eoApp1, eoApp2] at h
    · intro b h
      cases r with
      | binary op x y =>
        rw [encodeBinary] at h
        cases op <;> simp [eoApp2, binTerm] at h
        have hx : x = .allchar := encode_inj h.1
        subst x; exact h2 _ rfl
      | _ => simp [encode, eoApp1, eoApp2] at h

instance : Correct Regex where
  eo := encode
  inj := encode_inj
  good a := by simp [valid]
  eps := rfl
  one := rfl
  all := rfl
  concat _ _ := rfl
  split k a := by
    cases a with
    | binary op a b => cases op <;> cases k <;> simp [split?, encodeBinary, binTerm, eoApp2]
    | range _ _ => cases k <;> simp [split?, encode, eoApp2, binTerm]
    | _ => simp [split?, encode, eoApp1, eoApp2]
  body a := by
    cases a <;> simp [body?, encode, eoApp1, eoApp2]
  wildcard a := by
    intro v hv
    exact (unboundSound a).trans (congrArg Term.Boolean (Option.some.inj hv))
  base a b _ _ := regexLeaf a b

end Telos.ReIncl
