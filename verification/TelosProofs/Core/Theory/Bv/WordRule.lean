import TelosProofs.Core.Theory.Bv.BvAddSolve
import TelosProofs.Core.Theory.Bv.BitOp
import Telos.Core.Theory.Bv.WordRule

/-! Soundness of `SemProc.bvWord`: the two sides of a `WordRule` have the same
value. -/

open Eo Smtm SmtEval

namespace Telos.WordRule

open BvEval ExtractConcat

variable {M : SmtModel}

/-- `n` has the value `x`. -/
private abbrev Has (M : SmtModel) {w : Nat} (n : Node) (x : BitVec w) : Prop :=
  __smtx_model_eval M n.toSmt = .Binary w x.toNat

private theorem has_bv {w v : Nat} (h : v < 2 ^ w) : Has M (bv w v) (BitVec.ofNat w v) := by
  unfold Has bv
  rw [smt_bin, evalBin, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem eval_join {ps : List Node} {m : Node} (h : join ps = some m) {v : Nat} {x : BitVec v}
    (hx : __smtx_model_eval M (chain ps) = .Binary v x.toNat)
    (h1 : ∀ p, ps = [p] → ∃ (u : Nat) (y : BitVec u), Has M p y) : Has M m x := by
  unfold join at h
  split at h
  · cases h
  next p =>
    obtain rfl := Option.some.inj h
    obtain ⟨u, y, hy⟩ := h1 p rfl
    have h0 : __smtx_model_eval M (chain []) = .Binary (0 : Nat) (0#0).toNat := evalBin M 0 0
    refine Eq.trans ?_ hx
    rw [eval_cons hy h0, hy]
    exact binary_eq _ _ (by omega) fun i hi => by simp
  next p q ps =>
    split at h
    next hp =>
      obtain rfl := Option.some.inj h
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hp
      unfold Has
      rw [chain_eq (by simp) (w := u) (by simpa using hu)]
      exact hx
    next => cases h

private theorem join_two {p q m : Node} (h : join [p, q] = some m) {v u : Nat} {x : BitVec v}
    {y : BitVec u} (hx : Has M p x) (hy : Has M q y) : Has M m (x ++ y) := by
  have h0 : __smtx_model_eval M (chain []) = .Binary (0 : Nat) (0#0).toNat := evalBin M 0 0
  refine eval_join h ((eval_cons hx (eval_cons hy h0)).trans ?_) (by simp)
  exact binary_eq _ _ (by omega) fun i hi => by simp [BitVec.getLsbD_append]

/-! ## Slicing -/

private theorem nary_sound [LogosFacts] (hM : model_wf M) (op : BitOp) {w : Nat} {cs : List Node}
    (hs : cs ≠ []) (h : ∀ c ∈ cs, width? c = some w) : Has M (nary op cs) (op.fold M w cs) := by
  unfold nary
  split
  next x => exact (eval_val hM (h x (by simp))).trans (by simp [BitOp.fold, op.eval_unit])
  next hne =>
    have hl : 2 ≤ cs.length := by
      match cs, hs, hne with
      | [x], _, hne => exact absurd rfl (hne x)
      | _ :: _ :: _, _, _ => simp
    exact op.eval_app (by simpa using hl) (h _ (by simp)) fun c hc => eval_val hM (h c (by simpa using hc))

private theorem slice_sound (op : BitOp) {c a : Node} {w hi lo : Nat} {x y : BitVec w}
    (hl : lo ≤ hi) (hw : width? (extractNode hi lo c) = some (hi + 1 - lo)) (hx : Has M c x)
    (hy : Has M a y) :
    Has M (slice op c a (hi, lo)) ((op.eval x y).extractLsb' lo (hi + 1 - lo)) := by
  have hc := eval_extract (M := M) hi lo _ rfl (by omega) hx
  have ha := eval_extract (M := M) hi lo _ rfl (by omega) hy
  refine (op.eval_app (cs := #[extractNode hi lo c, extractNode hi lo a]) (by simp) hw ?_).trans ?_
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · rw [val_eq hc, hc]
    · rw [val_eq ha, ha]
  · simp only [BitOp.fold, List.foldr_cons, List.foldr_nil, op.eval_unit, val_eq hc, val_eq ha,
      op.eval_extract]

private theorem runs_sound (op : BitOp) {c a : Node} {w : Nat} {x y : BitVec w} (hx : Has M c x)
    (hy : Has M a y) (v : Nat) : ∀ {e start : Nat}, e ≤ start →
    (∀ r ∈ runs v start e, width? (extractNode r.1 r.2 c) = some (r.1 + 1 - r.2)) →
    __smtx_model_eval M (chain ((runs v start e).map (slice op c a))) =
      .Binary (start + 1 : Nat) ((op.eval x y).extractLsb' 0 (start + 1)).toNat ∧
    ∀ p, (runs v start e).map (slice op c a) = [p] → ∃ (u : Nat) (z : BitVec u), Has M p z
  | 0, start, _, h => by
    have hs := slice_sound op (Nat.zero_le start) (h (start, 0) (by simp [runs])) hx hy
    have h0 : __smtx_model_eval M (chain []) = .Binary (0 : Nat) (0#0).toNat := evalBin M 0 0
    refine ⟨(eval_cons hs h0).trans (binary_eq _ _ (by omega) fun i hi => ?_), fun p hp => ?_⟩
    · simp
    · obtain rfl : slice op c a (start, 0) = p := by simpa [runs] using hp
      exact ⟨_, _, hs⟩
  | e + 1, start, he, h => by
    unfold runs at h ⊢
    split at h
    next hb =>
      rw [ite_eq_left hb]
      exact runs_sound op hx hy v (by omega) h
    next hb =>
      rw [ite_eq_right hb]
      have hs := slice_sound op he (h (start, e + 1) (by simp)) hx hy
      obtain ⟨hr, _⟩ := runs_sound op hx hy v (Nat.le_refl e) fun r hr => h r (List.mem_cons_of_mem _ hr)
      refine ⟨(eval_cons hs hr).trans (binary_eq _ _ (by omega) fun i hi => ?_), fun p hp => ?_⟩
      · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
        by_cases h₁ : i < e + 1
        · simp [h₁, show i < start + 1 by omega]
        · simp [h₁, show i - (e + 1) < start - e by omega, show i < start + 1 by omega,
            show e + 1 + (i - (e + 1)) = i by omega]
      · obtain ⟨hp, _⟩ := List.cons.inj hp
        exact ⟨_, _, hp ▸ hs⟩

/-! ## Pulling a concatenation out of a bitwise operation -/

/-- Compute a group's value both alone and in front of any lower bits. -/
private theorem group_value [LogosFacts] (hM : model_wf M) {g : List Node}
    (hg : ∀ c ∈ g, (width? c).isSome) :
    ∃ w, ∃ x : BitVec w, __smtx_model_eval M (chain g) = .Binary w x.toNat ∧
      ∀ {cs : List Node} {v : Nat} {y : BitVec v},
        __smtx_model_eval M (chain cs) = .Binary v y.toNat →
        __smtx_model_eval M (chain (g ++ cs)) = .Binary (w + v) (x ++ y).toNat := by
  induction g with
  | nil =>
    refine ⟨0, 0#0, evalBin M 0 0, ?_⟩
    intro cs v y hy
    exact hy.trans (binary_eq _ _ (by omega) fun i hi => by simp [hi])
  | cons c g ih =>
    obtain ⟨hc, hg⟩ := List.forall_mem_cons.mp hg
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hc
    obtain ⟨a, ha⟩ := evalWord hM hu
    obtain ⟨w, x, hx, hxs⟩ := ih hg
    refine ⟨u + w, a ++ x, eval_cons ha hx, ?_⟩
    intro cs v y hy
    refine (eval_cons ha (hxs hy)).trans (binary_eq _ _ (by omega) fun i hi => ?_)
    simp only [BitVec.getLsbD_append]
    split_ifs <;> first | rfl | omega | congr 1 <;> omega

private theorem joined [LogosFacts] (hM : model_wf M) {g : List Node} {p : Node} {w : Nat}
    {x : BitVec w} {u : Nat} (hj : join g = some p) (hw : width? p = some u)
    (hx : __smtx_model_eval M (chain g) = .Binary w x.toNat) : Has M p x := by
  apply eval_join hj hx
  intro c he
  subst g
  obtain rfl : c = p := Option.some.inj hj
  exact ⟨_, evalWord hM hw⟩

private theorem pull_piece (op : BitOp) {rest p : Node} {v w lo : Nat} {y : BitVec v}
    {x : BitVec w} (hy : Has M rest y) (hx : Has M p x) (hw : 0 < w)
    (ht : width? (extractNode (w + lo - 1) lo rest) = some w) :
    Has M (Node.mkNode op.kind #[extractNode (w + lo - 1) lo rest, p])
      (op.eval x (y.extractLsb' lo w)) := by
  have he := eval_extract (w + lo - 1) lo w (by omega) (by omega) hy
  refine (op.eval_app (cs := #[extractNode (w + lo - 1) lo rest, p]) (by simp) ht ?_).trans ?_
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [val_eq he, he]
    · rw [val_eq hx, hx]
  · simp only [BitOp.fold, List.foldr_cons, List.foldr_nil, op.eval_unit, val_eq he, val_eq hx]
    rw [op.eval_comm]

private theorem pull_bits (op : BitOp) {v w lo : Nat} (a : BitVec w) (x : BitVec lo) (y : BitVec v) :
    (op.eval a (y.extractLsb' lo w) ++ op.eval x (y.extractLsb' 0 lo)) =
      op.eval (a ++ x) (y.extractLsb' 0 (w + lo)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases op <;> simp only [BitOp.eval, BitVec.getLsbD_append, BitVec.getLsbD_and,
    BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb']
  all_goals
    by_cases h : i < lo
    · simp [h, hi]
    · simp [h, hi, show i - lo < w by omega, show lo + (i - lo) = i by omega]

/-- After processing the low groups, the result is the bitwise operation
on their concatenation and the equally wide suffix of the other operands. -/
private theorem pieces_sound [LogosFacts] (hM : model_wf M) (op : BitOp) {rest : Node}
    {v : Nat} {y : BitVec v} (hy : Has M rest y) {gs : List (List Node)} {w : Nat} {ps : List Node}
    (h : pullPieces op rest gs = some (w, ps)) :
    ∃ x : BitVec w, __smtx_model_eval M (chain gs.flatten) = .Binary w x.toNat ∧
      __smtx_model_eval M (chain ps) = .Binary w (op.eval x (y.extractLsb' 0 w)).toNat := by
  induction gs generalizing w ps with
  | nil =>
    cases h
    refine ⟨0#0, evalBin M 0 0, ?_⟩
    rw [Subsingleton.elim (op.eval _ _) (0#0)]
    exact evalBin M 0 0
  | cons g gs ih =>
    rw [pullPieces] at h
    split at h <;> try contradiction
    rename_i lo qs p hqs hj
    split at h <;> try contradiction
    rename_i u hu
    dsimp only at h
    split at h <;> try contradiction
    rename_i hc
    obtain ⟨hw, ht, hg⟩ := hc
    cases h
    obtain ⟨x, hx, hps⟩ := ih hqs
    obtain ⟨d, a, ha, hax⟩ := group_value hM hg
    have hp := joined hM hj hu ha
    have hd : d = u := by
      have hval := eval_val hM hu
      rw [hp] at hval
      exact_mod_cast (SmtValue.Binary.inj hval).1
    subst d
    refine ⟨a ++ x, hax hx, ?_⟩
    rw [← pull_bits]
    exact eval_cons (pull_piece op hy hp hw ht) hps

private theorem pull_sound [LogosFacts] (hM : model_wf M) {op : BitOp} {before after : List Node}
    {gs : List (List Node)} {n m : Node} (h : pullSides op before after gs = some (n, m)) :
    __smtx_model_eval M n.toSmt = __smtx_model_eval M m.toSmt := by
  simp only [pullSides] at h
  split at h <;> try contradiction
  rename_i c w ps hj hp
  split at h <;> try contradiction
  rename_i k hk
  split at h <;> try contradiction
  rename_i hc
  obtain ⟨hne, hw, hm, hr⟩ := hc
  cases h
  have hy := nary_sound hM op hne hr
  obtain ⟨x, hx, hz⟩ := pieces_sound hM op hy hp
  have hn := nary_sound hM op (cs := before ++ c :: after) (w := w) (by simp) fun a ha => by
    rcases List.mem_append.mp ha with ha | ha
    · exact hr a (List.mem_append_left _ ha)
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hw
      · exact hr a (List.mem_append_right _ ha)
  rw [hn, joined hM hk hm hz, op.fold_middle, val_eq (joined hM hj hw hx)]
  simp

/-! ## Repetition -/

private theorem eval_repeat {x m : Node} {w : Nat} {a : BitVec w}
    (hx : Has M x a) (k : Nat) (hm : join (List.replicate k x) = some m) :
    __smtx_model_eval M (Node.app (.indexed .BITVECTOR_REPEAT #[(k : Int)]) #[x]).toSmt =
      __smtx_model_eval M m.toSmt := by
  have hto : (Node.app (.indexed .BITVECTOR_REPEAT #[(k : Int)]) #[x]).toSmt =
      .repeat (.Numeral k) x.toSmt := by
    unfold Node.toSmt
    rw [Node.toEo_app]
    simp [Op.eoShape, indexedEoShape, AppShape.toEo, Arity.accepts]
    rfl
  have hrec (i : Nat) : ∃ u, ∃ y : BitVec u,
      __smtx_repeat_rec i (.Binary w a.toNat) = .Binary u y.toNat ∧
      __smtx_model_eval M (chain (List.replicate i x)) = .Binary u y.toNat := by
    induction i with
    | zero => exact ⟨0, 0#0, rfl, evalBin M 0 0⟩
    | succ i ih =>
      obtain ⟨u, y, hy, hc⟩ := ih
      refine ⟨w + u, a ++ y, ?_, ?_⟩
      · rw [__smtx_repeat_rec.eq_def]
        simp only [hy]
        exact evalBvConcat _ _
      · rw [List.replicate_succ]
        exact eval_cons hx hc
  obtain ⟨u, y, hy, hc⟩ := hrec k
  have h1 : ∀ p, List.replicate k x = [p] → ∃ v, ∃ z : BitVec v, Has M p z := by
    intro p hp
    have hpx := List.mem_replicate.mp (show p ∈ List.replicate k x by rw [hp]; simp)
    exact ⟨w, a, hpx.2.symm ▸ hx⟩
  rw [hto, __smtx_model_eval.eq_def, eval_join hm hc h1]
  simp only [__smtx_model_eval, hx]
  exact hy

private theorem repeat_sound {p : Node} (b : Bool) (h : Has M p (BitVec.ofBool b)) (a : Nat) :
    ∃ y : BitVec a, Has M (.app (.indexed .BITVECTOR_REPEAT #[(a : Int)]) #[p]) y ∧
      ∀ i, i < a → y.getLsbD i = b := by
  have hto : (Node.app (.indexed .BITVECTOR_REPEAT #[(a : Int)]) #[p]).toSmt =
      .repeat (.Numeral a) p.toSmt := by
    unfold Node.toSmt
    rw [Node.toEo_app]
    simp [Op.eoShape, indexedEoShape, AppShape.toEo, Arity.accepts]
    rfl
  have hrec (a : Nat) : ∃ y : BitVec a, __smtx_repeat_rec a (.Binary (1 : Nat) (BitVec.ofBool b).toNat) =
      .Binary a y.toNat ∧ ∀ i, i < a → y.getLsbD i = b := by
    induction a with
    | zero => exact ⟨0#0, rfl, by simp⟩
    | succ a ih =>
      obtain ⟨y, hy, hb⟩ := ih
      refine ⟨(BitVec.ofBool b ++ y).cast (Nat.add_comm 1 a), ?_, fun i hi => ?_⟩
      · rw [__smtx_repeat_rec.eq_def]
        simp only [hy]
        rw [evalBvConcat]
        exact binary_eq _ _ (Nat.add_comm 1 a) fun i _ => by simp
      · simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]
        by_cases h : i < a
        · rw [ite_eq_left h]
          exact hb i h
        · simp [h, show i - a = 0 by omega]
  obtain ⟨y, hy, hb⟩ := hrec a
  refine ⟨y, ?_, hb⟩
  unfold Has at h ⊢
  rw [hto, __smtx_model_eval.eq_def]
  simp only [__smtx_model_eval, h]
  exact hy

/-! ## The rules -/

private theorem eval_shift {x y : Node} {w : Nat} {a b : BitVec w} (hx : Has M x a) (hy : Has M y b) :
    Has M (.app (.kind .BITVECTOR_SHL) #[x, y]) (a <<< b.toNat) ∧
    Has M (.app (.kind .BITVECTOR_LSHR) #[x, y]) (a >>> b.toNat) ∧
    Has M (.app (.kind .BITVECTOR_ASHR) #[x, y]) (a.sshiftRight b.toNat) := by
  unfold Has at hx hy ⊢
  refine ⟨?_, ?_, ?_⟩
  all_goals
    unfold Node.toSmt
    rw [Node.toEo_app]
    simp only [Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]
    first
    | change __smtx_model_eval M (.bvshl x.toSmt y.toSmt) = _
    | change __smtx_model_eval M (.bvlshr x.toSmt y.toSmt) = _
    | change __smtx_model_eval M (.bvashr x.toSmt y.toSmt) = _
    rw [__smtx_model_eval.eq_def]
    simp only [hx, hy]
    first | exact evalBvShl _ _ | exact evalBvLshr _ _ | exact evalBvAshr _ _

private theorem toNat_amount {w a : Nat} (h : a < w) : a < 2 ^ w ∧ (BitVec.ofNat w a).toNat = a := by
  have : a < 2 ^ w := h.trans Nat.lt_two_pow_self
  exact ⟨this, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]⟩

private theorem eval_zeroExtend {x : Node} {w : Nat} {a : BitVec w} (hx : Has M x a) (k : Nat) :
    Has M (.app (.indexed .BITVECTOR_ZERO_EXTEND #[(k : Int)]) #[x]) (0#k ++ a) := by
  unfold Has at hx ⊢
  have hto : (Node.app (.indexed .BITVECTOR_ZERO_EXTEND #[(k : Int)]) #[x]).toSmt =
      .zero_extend (.Numeral k) x.toSmt := by
    unfold Node.toSmt
    rw [Node.toEo_app]
    simp [Op.eoShape, indexedEoShape, AppShape.toEo, Arity.accepts]
    rfl
  rw [hto, __smtx_model_eval.eq_def]
  simp only [__smtx_model_eval, hx, __smtx_model_eval_zero_extend, native_zplus, ← Int.natCast_add]
  congr 2
  simp [BitVec.toNat_append]

private theorem eval_sub {x y : Node} {w : Nat} {a b : BitVec w} (hw : width? x = some w)
    (hx : Has M x a) (hy : Has M y b) :
    Has M (.app (.kind .BITVECTOR_SUB) #[x, y]) (a + -b) ∧
    Has M (.app (.kind .BITVECTOR_ADD) #[x, .app (.kind .BITVECTOR_NEG) #[y]]) (a + -b) := by
  have hneg : Has M (.app (.kind .BITVECTOR_NEG) #[y]) (-b) := by
    have hto : (Node.app (.kind .BITVECTOR_NEG) #[y]).toSmt = .bvneg y.toSmt := by
      unfold Node.toSmt
      rw [Node.toEo_app]
      simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]
      rfl
    unfold Has at hy ⊢
    rw [hto, __smtx_model_eval.eq_def]
    simp only [hy]
    exact evalBvNeg b
  unfold Has at hx hy hneg ⊢
  constructor
  · have hto : (Node.app (.kind .BITVECTOR_SUB) #[x, y]).toSmt = .bvsub x.toSmt y.toSmt := by
      unfold Node.toSmt
      rw [Node.toEo_app]
      simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]
      rfl
    rw [hto, __smtx_model_eval.eq_def]
    simp only [hx, hy, __smtx_model_eval_bvsub, evalBvNeg, evalBvAdd]
  · unfold Node.toSmt
    rw [toEo_chain _ (by simp) (op := .bvadd) rfl, Node.typedNil_eq, Node.termTy_toEo]
    simp only [List.getElem_toArray, List.getElem_cons_zero, width_type hw, typedNilOfType]
    change __smtx_model_eval M (.bvadd x.toSmt (.bvadd (Node.toSmt _) (.Binary w 0))) = _
    rw [__smtx_model_eval.eq_def]
    simp only
    rw [__smtx_model_eval.eq_def M (.bvadd _ _)]
    simp only [hneg, hx, evalBin]
    rw [show SmtValue.Binary w 0 = .Binary w (0#w).toNat by simp, evalBvAdd, evalBvAdd]
    simp

private theorem eval_negated {x y : Node} {w : Nat} {a b : BitVec w}
    (op : BitOp) (hx : Has M x a) (hy : Has M y b) :
    Has M (.app (.kind (negatedKind op)) #[x, y]) (~~~(op.eval a b)) := by
  unfold Has at *
  unfold Node.toSmt
  rw [Node.toEo_app]
  cases op <;> simp [negatedKind, Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts,
    -BitVec.toNat_not]
  · change __smtx_model_eval M (.bvnand x.toSmt y.toSmt) = _
    rw [__smtx_model_eval.eq_def]
    simp only [hx, hy, __smtx_model_eval_bvnand, evalBvAnd, evalBvNot, BitOp.eval]
  · change __smtx_model_eval M (.bvnor x.toSmt y.toSmt) = _
    rw [__smtx_model_eval.eq_def]
    simp only [hx, hy, __smtx_model_eval_bvnor, evalBvOr, evalBvNot, BitOp.eval]
  · change __smtx_model_eval M (.bvxnor x.toSmt y.toSmt) = _
    rw [__smtx_model_eval.eq_def]
    simp only [hx, hy, __smtx_model_eval_bvxnor, evalBvXor, evalBvNot, BitOp.eval]

private theorem shift_eq {w a : Nat} (ha : a < w) (x : BitVec w) :
    SmtValue.Binary w (x <<< a).toNat =
      .Binary (w - (1 + a) + 1 + a : Nat) ((x.extractLsb' 0 (w - (1 + a) + 1)) ++ BitVec.ofNat a 0).toNat := by
  refine binary_eq _ _ (by omega) fun i hi => ?_
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < a
  · simp [h]
  · simp [h, hi, show i - a < w - (1 + a) + 1 by omega]

open BvAddSolve in
private theorem product_value [LogosFacts] (hM : model_wf M) {w : Nat} {cs : List Node}
    (hne : cs ≠ []) (ht : ∀ c ∈ cs, width? c = some w) :
    __smtx_model_eval M (product cs).toSmt =
      .Binary w ((cs.map (payload M)).prod % (2 : Int) ^ w) := by
  match cs, hne with
  | [c], _ =>
    have h := evalPayload M hM (width_type (ht c (by simp)))
    simp only [product, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [h.1, ← h.2]
  | c :: d :: cs, _ =>
    exact evalNary w M hM (.inr rfl) _ (by simp) fun x hx => width_type (ht x hx)

open BvAddSolve in
private theorem signed_value [LogosFacts] (hM : model_wf M) (neg : Bool) {w : Nat} {cs : List Node}
    (hne : cs ≠ []) (ht : ∀ c ∈ cs, width? c = some w) :
    __smtx_model_eval M (signedProduct neg cs).toSmt =
      .Binary w ((if neg then -(cs.map (payload M)).prod else (cs.map (payload M)).prod) %
        (2 : Int) ^ w) := by
  cases neg
  · exact product_value hM hne ht
  · have hto : (signedProduct true cs).toSmt = .bvneg (product cs).toSmt := by
      simp [signedProduct, Node.toSmt, Node.toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo,
        Arity.accepts]
      rfl
    rw [hto, __smtx_model_eval.eq_def]
    simp only [product_value hM hne ht, __smtx_model_eval_bvneg, native_mod_total, native_zneg,
      native_pow2, ↓reduceIte]
    congr 1
    exact Int.ModEq.neg (Int.emod_emod _ _)

open BvAddSolve in
private theorem mulPow2_value [LogosFacts] (hM : model_wf M) (neg : Bool) {w a : Nat}
    {before after : List Node} (ha : a < w) (hne : before ++ after ≠ [])
    (hf : width? (factor neg w a) = some w)
    (ht : ∀ c ∈ before ++ after, width? c = some w)
    (hx : width? (signedProduct neg (before ++ after)) = some w) :
    Has M (.app (.kind .BITVECTOR_MULT) (before ++ factor neg w a :: after).toArray)
      (val M w (signedProduct neg (before ++ after)) <<< a) := by
  have hl : 2 ≤ (before ++ factor neg w a :: after).length := by
    have hs : 0 < (before ++ after).length := List.length_pos_of_ne_nil hne
    simp only [List.length_append, List.length_cons] at hs ⊢
    omega
  have ht' : ∀ c ∈ before ++ factor neg w a :: after, c.smtType = .BitVec w := by
    intro c hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with hc | rfl | hc
    · exact width_type (ht c (List.mem_append_left _ hc))
    · exact width_type hf
    · exact width_type (ht c (List.mem_append_right _ hc))
  have hval := eval_val hM hx
  rw [signed_value hM neg hne ht] at hval
  have hnum := (SmtValue.Binary.inj hval).2.symm
  have hfac : payload M (factor neg w a) =
      (if neg then (2 : Int) ^ w - 2 ^ a else 2 ^ a) := by
    unfold payload factor bv
    rw [smt_bin, evalBin]
    have hle : (2 : Nat) ^ a ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) ha.le
    cases neg <;> simp [Int.ofNat_sub hle]
  unfold Has
  rw [evalNary w M hM (.inr rfl) _ hl ht']
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, hfac,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Int.natCast_emod, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, reduceCtorEq, ↓reduceIte] at hnum ⊢
  rw [hnum, Int.mul_emod (_ % _), Int.emod_emod, ← Int.mul_emod]
  congr 1
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    ring_nf
  · simp only [↓reduceIte]
    rw [show (before.map (payload M)).prod * (((2 : Int) ^ w - 2 ^ a) * (after.map (payload M)).prod) =
          -((before.map (payload M)).prod * (after.map (payload M)).prod) * 2 ^ a +
          ((before.map (payload M)).prod * (after.map (payload M)).prod) * 2 ^ w by ring]
    simp

private theorem sides_sound [LogosFacts] (hM : model_wf M) {r : WordRule} {n m : Node}
    (h : r.sides = some (n, m)) : __smtx_model_eval M n.toSmt = __smtx_model_eval M m.toSmt := by
  cases r with
  | pullUp op split before cs after =>
    exact pull_sound hM (op := op) (before := before) (after := after) (gs := split.groups cs) h
  | slicing op w v before after =>
    simp only [sides] at h
    split at h
    next hc =>
      obtain ⟨h0, hne, hw, hws, hr⟩ := hc
      obtain ⟨k, hk, he⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have hx := eval_val hM hw
      have hy := nary_sound hM op hne hws
      obtain ⟨hv, h1⟩ := runs_sound op hx hy v (Nat.le_refl _) hr
      have hn : Has M (nary op (before ++ bv w v :: after)) (op.fold M w (before ++ bv w v :: after)) :=
        nary_sound hM op (by simp) fun x hx' => by
          rcases List.mem_append.1 hx' with h | h
          · exact hws x (List.mem_append_left _ h)
          · rcases List.mem_cons.1 h with rfl | h
            · exact hw
            · exact hws x (List.mem_append_right _ h)
      rw [hn, eval_join hk hv h1, op.fold_middle]
      exact binary_eq _ _ (by omega) fun i hi => by simp [show i < w - 1 + 1 by omega]
    next => cases h
  | extractNot hi lo x =>
    simp only [sides] at h
    split at h
    next w hw =>
      split at h
      next hc =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        have hx := eval_val hM hw
        rw [eval_extract hi lo _ rfl (by omega) (eval_notNode hx),
          eval_notNode (eval_extract hi lo _ rfl (by omega) hx)]
        exact binary_eq _ _ rfl fun i hi' => by simp [hi', show lo + i < w by omega]
      next => cases h
    next => cases h
  | extractExtract l k j i x =>
    simp only [sides] at h
    split at h
    next hc =>
      obtain ⟨hw, hkl, hij⟩ := hc
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have hx := eval_val hM hw
      rw [eval_extract l k _ rfl (by omega) (eval_extract j i _ rfl (by omega) hx),
        eval_extract (i + l) (i + k) _ rfl (by omega) hx]
      refine binary_eq _ _ (by omega) fun b hb => ?_
      have h₁ : b < i + (l + 1) - (i + k) := by omega
      simp only [BitVec.getLsbD_extractLsb', hb, show k + b < j + 1 - i by omega, decide_true,
        Bool.true_and, Nat.add_assoc, h₁]
    next => cases h
  | subEliminate x y =>
    simp only [sides] at h
    split at h
    next hc =>
      obtain ⟨hw, hxy⟩ := hc
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨h₁, h₂⟩ := eval_sub hw (eval_val hM hw) (eval_val hM (hxy.trans hw))
      rw [h₁, h₂]
    next => cases h
  | repeatEliminate k x =>
    simp only [sides] at h
    split at h
    next hc =>
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hc.2.2
      obtain ⟨m, hm, he⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact eval_repeat (eval_val hM hw) k hm
    next => cases h
  | negated op x y =>
    simp only [sides] at h
    split at h
    next hc =>
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hc.1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have hxy := nary_sound hM op (cs := [x, y]) (w := w) (by simp)
        (by simp [hw, hc.2.trans hw])
      simp only [nary, BitOp.fold, List.foldr_cons, List.foldr_nil, op.eval_unit] at hxy
      exact (eval_negated op (eval_val hM hw) (eval_val hM (hc.2.trans hw))).trans
        (eval_notNode hxy).symm
    next => cases h
  | xorOnes w before after =>
    simp only [sides] at h
    split at h
    next hc =>
      obtain ⟨_, hne, hw, ht⟩ := hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      let c := bv w (2 ^ w - 1)
      have hcs : ∀ t ∈ before ++ c :: after, width? t = some w := by
        intro t h
        simp only [List.mem_append, List.mem_cons] at h
        rcases h with h | rfl | h
        · exact ht _ (List.mem_append_left _ h)
        · exact hw
        · exact ht _ (List.mem_append_right _ h)
      have he : Has M c (BitVec.allOnes w) := by
        unfold Has c bv
        rw [smt_bin, evalBin, BitVec.toNat_allOnes]
      rw [nary_sound hM .xor (by simp) hcs, eval_notNode (nary_sound hM .xor hne ht),
        BitOp.fold_middle, val_eq he]
      exact binary_eq _ _ rfl fun i hi => by simp [BitOp.eval, hi]
    next => cases h
  | zeroExtend k x =>
    simp only [sides] at h
    split at h
    next hc =>
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hc
      obtain ⟨m, hm, he⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have hx := eval_val hM hw
      rw [eval_zeroExtend hx k, join_two hm (has_bv (Nat.two_pow_pos k)) hx]
    next => cases h
  | shlConst x a =>
    simp only [sides] at h
    split at h
    next w hw =>
      split at h
      next ha =>
        obtain ⟨m, hm, he⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        have hx := eval_val hM hw
        obtain ⟨hlt, hto⟩ := toNat_amount ha
        rw [(eval_shift hx (has_bv hlt)).1,
          join_two hm (eval_extract (w - (1 + a)) 0 _ rfl (by omega) hx) (has_bv (Nat.two_pow_pos a)), hto]
        exact shift_eq ha _
      next => cases h
    next => cases h
  | mulPow2 neg w a before after =>
    simp only [sides] at h
    split at h
    next hc =>
      obtain ⟨ha, _, hne, hf, ht, hx⟩ := hc
      obtain ⟨m, hm, he⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      rw [mulPow2_value hM neg ha hne hf ht hx,
        join_two hm (eval_extract (w - (1 + a)) 0 _ rfl (by omega) (eval_val hM hx))
          (has_bv (Nat.two_pow_pos a))]
      exact shift_eq ha _
    next => cases h
  | lshrConst x a =>
    simp only [sides] at h
    split at h
    next w hw =>
      split at h
      next ha =>
        obtain ⟨m, hm, he⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        have hx := eval_val hM hw
        obtain ⟨hlt, hto⟩ := toNat_amount ha
        rw [(eval_shift hx (has_bv hlt)).2.1,
          join_two hm (has_bv (Nat.two_pow_pos a)) (eval_extract (w - 1) a _ rfl (by omega) hx), hto]
        refine binary_eq _ _ (by omega) fun i hi => ?_
        simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
        by_cases h : i < w - 1 + 1 - a
        · simp [h]
        · simp [h, BitVec.getLsbD_of_ge _ (a + i) (show w ≤ a + i by omega)]
      next => cases h
    next => cases h
  | ashrConst x a =>
    simp only [sides] at h
    split at h
    next w hw =>
      split at h
      next ha =>
        obtain ⟨m, hm, he⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        have hx := eval_val hM hw
        obtain ⟨hlt, hto⟩ := toNat_amount ha.2
        have hb : Has M (extractNode (w - 1) (w - 1) x) (BitVec.ofBool (val M w x).msb) := by
          have := eval_extract (M := M) (w - 1) (w - 1) 1 (by omega) (by omega) hx
          rwa [extract_one, ← BitVec.msb_eq_getLsbD_last] at this
        obtain ⟨y, hy, hyb⟩ := repeat_sound _ hb a
        rw [(eval_shift hx (has_bv hlt)).2.2,
          join_two hm hy (eval_extract (w - 1) a _ rfl (by omega) hx), hto]
        refine binary_eq _ _ (by omega) fun i hi => ?_
        simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
        by_cases h : i < w - 1 + 1 - a
        · simp [h, show a + i < w by omega, show ¬ w ≤ i by omega]
        · simp [h, show ¬ a + i < w by omega, show ¬ w ≤ i by omega,
            hyb (i - (w - 1 + 1 - a)) (by omega)]
      next => cases h
    next => cases h

theorem equiv [LogosFacts] {r : WordRule} {n m : Node} (h : r.Ok n m) (hn : n.WellTyped) :
    n.Equiv m := by
  obtain ⟨hs, ht⟩ := h
  rw [Node.smtTypeF_eq, Node.smtTypeF_eq] at ht
  refine (Node.equiv_iff _ _).2 ⟨hn, ht, fun M hM => ?_⟩
  rw [sides_sound hM hs]
  exact LogosFacts.value_rel_refl _

end Telos.WordRule
