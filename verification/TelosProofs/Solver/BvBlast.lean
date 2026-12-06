import TelosProofs.Core.Semantic
import Telos.Solver.BvBlast
import Lean.Data.RArray

/-! The circuit output links used in a SAT refutation preserve SMT semantics. -/

open Eo Smtm SmtEval
open Std.Sat Std.Tactic.BVDecide

namespace Telos.Solver.BvBlast

set_option linter.unusedSectionVars false

variable [LogosFacts]

private theorem width_type {n : Node} {w : Nat} (h : width? n = some w) :
    __smtx_typeof n.toSmt = .BitVec w := by
  unfold width? at h
  split at h
  · rename_i w' ht
    have hw : w' = w := Option.some.inj h
    subst w'
    rwa [Node.smtTypeF_eq] at ht
  · cases h

private theorem evalWord {M : SmtModel} (hM : model_wf M) {n : Node} {w : Nat}
    (h : width? n = some w) :
    ∃ p : Int, __smtx_model_eval M n.toSmt = .Binary w p ∧ p = p % (2 : Int) ^ w :=
  LogosFacts.eval_bv M _ w hM (width_type h)

private noncomputable def packed (M : SmtModel) (n : Node) : BVExpr.PackedBitVec :=
  match width? n with
  | some w =>
    let value := match __smtx_model_eval M n.toSmt with | .Binary _ x => x | _ => 0
    ⟨BitVec.ofInt w value⟩
  | none => ⟨(0 : BitVec 0)⟩

private noncomputable def assignment (M : SmtModel) (terms : Array Node) : BVExpr.Assignment :=
  if h : 0 < terms.size then
    .branch terms.size (.ofFn (fun i => packed M terms[i]) h) (.leaf (packed M Node.mkFalse))
  else .leaf (packed M Node.mkFalse)

private theorem assignment_get (M : SmtModel) (terms : Array Node) (i : Nat) :
    (assignment M terms).get i = packed M (terms[i]?.getD Node.mkFalse) := by
  by_cases hi : i < terms.size
  · have h : 0 < terms.size := by omega
    simp only [assignment, h, ↓reduceDIte, BVExpr.Assignment.get,
      Lean.RArray.get_eq_getImpl, Lean.RArray.getImpl, hi, ↓reduceIte, getElem?_pos, Option.getD_some]
    rw [← Lean.RArray.get_eq_getImpl]
    exact Lean.RArray.get_ofFn _ h ⟨i, hi⟩
  · unfold assignment
    split <;> simp [BVExpr.Assignment.get, Lean.RArray.get_eq_getImpl, Lean.RArray.getImpl, hi, getElem?_neg]

private theorem toInt_ofInt_mod (w : Nat) (x : Int) :
    ((BitVec.ofInt w x).toNat : Int) = x % (2 : Int) ^ w := by
  rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg x (by positivity))]
  simp

private theorem smt_eq (a b : Node) : (Node.eqNode a b).toSmt = .eq a.toSmt b.toSmt := by
  unfold Node.toSmt Node.eqNode Node.mkNode
  rw [Node.toEo_app]
  simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]
  rfl

private theorem smt_extract (n : Node) (i : Nat) :
    (Node.mkIndexedNode .BITVECTOR_EXTRACT #[i, i] #[n]).toSmt = .extract (.Numeral i) (.Numeral i) n.toSmt := by
  unfold Node.toSmt Node.mkIndexedNode
  rw [Node.toEo_app]
  simp [Op.eoShape, indexedEoShape, AppShape.toEo, Arity.accepts]
  rfl

private theorem smt_bin (w p : Int) :
    (Node.const (.bitVector w p)).toSmt = .Binary w p := by
  unfold Node.toSmt Node.toEo Const.toEo
  rw [__eo_to_smt.eq_def]

private theorem evalEq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (.eq a b) =
      __smtx_model_eval_eq (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

private theorem evalBin (M : SmtModel) (w p : Int) :
    __smtx_model_eval M (.Binary w p) = .Binary w p := by rw [__smtx_model_eval.eq_def]

private theorem evalFalse (M : SmtModel) :
    __smtx_model_eval M Node.mkFalse.toSmt = .Boolean false := by
  unfold Node.mkFalse Node.toSmt Node.toEo Const.toEo
  rw [__eo_to_smt.eq_def]
  simp only
  rw [__smtx_model_eval.eq_def]

private theorem evalBit {M : SmtModel} {n : Node} {i w : Nat} {p : Int}
    (hv : __smtx_model_eval M n.toSmt = .Binary w p)
    (hp : p = p % (2 : Int) ^ w) :
    __smtx_model_eval M (bit n i).toSmt =
      .Boolean ((BitVec.ofInt w p).getLsbD i) := by
  unfold bit
  rw [smt_eq, smt_extract, smt_bin, evalEq, evalBin, __smtx_model_eval.eq_def]
  simp only [__smtx_model_eval, hv, __smtx_model_eval_extract, native_zplus, native_zneg]
  rw [show (i : Int) + 1 + -(i : Int) = 1 by omega]
  have hp0 : 0 ≤ p := by rw [hp]; exact Int.emod_nonneg _ (by positivity)
  simp only [__smtx_model_eval_eq, native_veq, native_binary_extract, native_div_total,
    native_mod_total, native_int_pow2, native_zexp_total]
  simp [BitVec.getLsbD, BitVec.toNat_ofInt, ← hp, Nat.testBit_eq_decide_div_mod_eq,
    show ¬ (i : Int) < 0 by omega]
  conv => rhs; rw [← Int.ofNat_inj]
  push_cast
  rw [Int.toNat_of_nonneg hp0]

private theorem evalInputBit {M : SmtModel} (hM : model_wf M) (terms : Array Node) (v : BVBit) :
    __smtx_model_eval M (inputBit terms v).toSmt =
      .Boolean ((assignment M terms).toAIGAssignment v) := by
  rw [BVExpr.Assignment.toAIGAssignment_apply, assignment_get]
  unfold inputBit packed
  split <;> rename_i hw
  · rename_i w
    obtain ⟨p, hp, hmod⟩ := evalWord hM hw
    rw [hp]
    by_cases hi : v.idx.val < w
    · simpa [hw, hi] using (evalBit (i := v.idx.val) hp hmod)
    · simp [hw, hi, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt hi), evalFalse]
  · simp [hw, evalFalse]

private theorem evalInvert {M : SmtModel} {n : Node} {b : Bool}
    (h : __smtx_model_eval M n.toSmt = .Boolean b) (neg : Bool) :
    __smtx_model_eval M (invert n neg).toSmt = .Boolean (b ^^ neg) := by
  cases neg with
  | false => simpa [invert] using h
  | true =>
    have hs : (Node.notNode n).toSmt = .not n.toSmt := by
      unfold Node.toSmt Node.notNode Node.mkNode
      rw [Node.toEo_app]
      simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]
      rfl
    simp only [invert, ↓reduceIte, hs]
    rw [__smtx_model_eval.eq_def]
    simp only
    rw [h]
    cases b <;> rfl

private theorem evalAnd {M : SmtModel} {a b : Node} {x y : Bool}
    (ha : __smtx_model_eval M a.toSmt = .Boolean x)
    (hb : __smtx_model_eval M b.toSmt = .Boolean y) :
    __smtx_model_eval M (Node.andNode a b).toSmt = .Boolean (x && y) := by
  have hs : (Node.andNode a b).toSmt = .and a.toSmt (.and b.toSmt (.Boolean true)) := by
    unfold Node.toSmt Node.andNode Node.mkNode
    rw [Node.toEo_app]
    simp [Op.eoShape, Kind.eoShape, AppShape.toEo, eoRightAssocNil, Nil.eval, eoApp2]
    rfl
  rw [hs]
  rw [eval_and, eval_and, ha, hb, eval_true]
  cases x <;> cases y <;> rfl

private def GateInv (M : SmtModel) (terms : Array Node) (aig : AIG BVBit) (nodes : Array Node) : Prop :=
  nodes.size ≤ aig.decls.size ∧ ∀ i (hi : i < nodes.size) (hg : i < aig.decls.size),
    __smtx_model_eval M nodes[i].toSmt =
      .Boolean (AIG.denote.go i aig.decls (assignment M terms).toAIGAssignment hg aig.hdag)

private theorem appendGates_sound {M : SmtModel} (hM : model_wf M) (terms : Array Node) (aig : AIG BVBit)
    (count : Nat) (nodes : Array Node) (h : GateInv M terms aig nodes)
    (hlen : nodes.size + count ≤ aig.decls.size) :
    GateInv M terms aig (addGates terms aig count nodes) ∧
      (addGates terms aig count nodes).size = nodes.size + count := by
  induction count generalizing nodes with
  | zero => simpa [addGates] using h
  | succ count ih =>
    have hi : nodes.size < aig.decls.size := by omega
    simp only [addGates, getElem?_pos aig.decls nodes.size hi, Option.getD_some]
    let n := gate terms nodes aig.decls[nodes.size]
    have hn : __smtx_model_eval M n.toSmt = .Boolean
        (AIG.denote.go nodes.size aig.decls (assignment M terms).toAIGAssignment hi aig.hdag) := by
      rw [AIG.denote.go.eq_def]
      unfold n
      split
      · simp [gate, evalFalse, *]
      · rename_i v hv
        simpa [gate, hv] using evalInputBit hM terms v
      · rename_i l r hg
        have ⟨hl, hr⟩ := aig.hdag hi hg
        simp only [hg, gate, getElem?_pos nodes l.gate hl, getElem?_pos nodes r.gate hr, Option.getD_some]
        exact evalAnd (evalInvert (h.2 l.gate hl _) l.invert)
          (evalInvert (h.2 r.gate hr _) r.invert)
    have hp : GateInv M terms aig (nodes.push n) := by
      refine ⟨by simpa using Nat.succ_le_of_lt hi, ?_⟩
      intro i hi' hg
      by_cases hlt : i < nodes.size
      · simpa [Array.getElem_push, hlt] using h.2 i hlt hg
      · have he : i = nodes.size := by simp at hi'; omega
        subst i
        simpa using hn
    have hlen' : (nodes.push n).size + count ≤ aig.decls.size := by simp; omega
    simpa [n, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (nodes.push n) hp hlen'

private theorem smt_add (a b : Node) {w : Nat} (h : width? a = some w) :
    (Node.mkNode .BITVECTOR_ADD #[a, b]).toSmt =
      .bvadd a.toSmt (.bvadd b.toSmt (.Binary w 0)) := by
  have ht := width_type h
  unfold Node.mkNode
  rw [Node.toSmt, Node.toEo_app]
  simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Nil.eval, typedNil,
    show __smtx_typeof (__eo_to_smt a.toEo) = .BitVec w from ht,
    typedNilOfType, eoRightAssocNil, eoApp2]
  rfl

private theorem evalBvAdd (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (.bvadd a b) =
      __smtx_model_eval_bvadd (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

private theorem word_sound {M : SmtModel} (hM : model_wf M) (inputs : Inputs) (w : Nat) (n : Node)
    (expr : BVExpr w) (h : word inputs w n = some expr) :
    width? n = some w ∧ __smtx_model_eval M n.toSmt = .Binary w (expr.eval (assignment M inputs.terms)).toNat := by
  fun_induction word inputs w n generalizing expr
  · cases h
  · rename_i j p hw'
    have hw : width? (Node.const (.bitVector j p)) = some w := by simpa using hw'
    simp only [Option.some.injEq] at h
    subst expr
    obtain ⟨v, hv, hm⟩ := evalWord hM hw
    have hc : __smtx_model_eval M (Node.const (.bitVector j p)).toSmt = .Binary j p := by
      rw [smt_bin, evalBin]
    rw [hc] at hv
    have hval := (SmtValue.Binary.inj hv).2
    subst v
    exact ⟨hw, by rw [hc, hv, BVExpr.eval_const, toInt_ofInt_mod, ← hm]⟩
  · rename_i cs hcs hw iha ihb
    cases ha : word inputs w cs[0] <;> simp [ha] at h
    cases hb : word inputs w cs[1] <;> simp [hb] at h
    subst expr
    obtain ⟨haW, haV⟩ := iha _ ha
    obtain ⟨_, hbV⟩ := ihb _ hb
    have hcs' : cs = #[cs[0], cs[1]] := by
      ext i hi hj
      · simpa using hcs
      · have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> rfl
    refine ⟨by simpa using hw, ?_⟩
    rw [show Node.app (.kind .BITVECTOR_ADD) cs = Node.mkNode .BITVECTOR_ADD #[cs[0], cs[1]] from
      congrArg (Node.app (.kind .BITVECTOR_ADD)) hcs',
      smt_add _ _ haW, evalBvAdd, evalBvAdd, haV, hbV, evalBin]
    simp [BVExpr.eval_bin, __smtx_model_eval_bvadd, native_zplus, native_mod_total, native_int_pow2,
      native_zexp_total, BitVec.toNat_add, show ¬ (w : Int) < 0 by omega]
  · cases h
  · rename_i n _ _ _
    have hw : width? n = some w := by
      simpa using (show ¬(width? n != some w) = true from by assumption)
    unfold inputExpr at h
    split at h
    next i hi =>
      split at h
      next hterm =>
        injection h with hExpr
        subst expr
        obtain ⟨p, hp, hm⟩ := evalWord hM hw
        refine ⟨hw, ?_⟩
        rw [hp, BVExpr.eval_var, assignment_get, hterm]
        have hpak : packed M n = ⟨BitVec.ofInt w p⟩ := by
          unfold packed
          rw [hw]
          simp [hp]
        rw [show (some n).getD Node.mkFalse = n from rfl, hpak]
        rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_eq, toInt_ofInt_mod, ← hm]
      next => cases h
    next => cases h

private theorem predicate_sound {M : SmtModel} (hM : model_wf M) (inputs : Inputs) (n : Node)
    (e : BVLogicalExpr) (h : predicate inputs n = some e) :
    __smtx_model_eval M n.toSmt = .Boolean (e.eval (assignment M inputs.terms)) := by
  unfold predicate at h
  split at h
  next k cs =>
    split at h
    next hcs =>
      cases ho : comparison k <;> simp [ho] at h
      rename_i op
      cases hw : width? cs[0] <;> simp [hw] at h
      rename_i w
      cases ha : word inputs w cs[0] <;> simp [ha] at h
      cases hb : word inputs w cs[1] <;> simp [hb] at h
      subst e
      let a := cs[0]
      let b := cs[1]
      have h1 := (word_sound hM inputs w a _ ha).2
      have h2 := (word_sound hM inputs w b _ hb).2
      have hcs' : cs = #[a, b] := by
        ext i hi hj
        · simpa using hcs
        · have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl <;> rfl
      have hk : (k = .EQUAL ∧ op = .eq) ∨ (k = .BITVECTOR_ULT ∧ op = .ult) := by
        unfold comparison at ho
        split at ho
        · exact .inl ⟨by assumption, (Option.some.inj ho).symm⟩
        · split at ho
          · exact .inr ⟨by assumption, (Option.some.inj ho).symm⟩
          · cases ho
      rw [congrArg (Node.app (.kind k)) hcs']
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [show Node.app (.kind .EQUAL) #[a, b] = Node.eqNode a b from rfl, smt_eq, evalEq, h1, h2]
        simp [BVLogicalExpr.eval, BVPred.eval_bin, __smtx_model_eval_eq, native_veq,
          BitVec.toNat_inj, Bool.beq_eq_decide_eq]
      · have ht : (Node.app (.kind .BITVECTOR_ULT) #[a, b]).toSmt = .bvult a.toSmt b.toSmt := by
          unfold Node.toSmt
          rw [Node.toEo_app]
          simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]
          rfl
        rw [ht, __smtx_model_eval.eq_def]
        simp only
        rw [h1, h2]
        simp [BVLogicalExpr.eval, BVPred.eval_bin, __smtx_model_eval_bvult, __smtx_model_eval_bvugt,
          native_zlt, BitVec.ult]
    next => cases h
  next => cases h

private def CircuitInv (M : SmtModel) (inputs : Inputs) (s : Circuit) : Prop :=
  GateInv M inputs.terms s.aig s.nodes ∧
    BVExpr.Cache.Inv (assignment M inputs.terms) s.aig s.cache

private theorem emptyInv (M : SmtModel) (inputs : Inputs) : CircuitInv M inputs {} :=
  ⟨⟨Nat.zero_le _, fun _ h => by cases h⟩, BVExpr.Cache.Inv_empty _⟩

private theorem extend_sound {M : SmtModel} (hM : model_wf M) (inputs : Inputs) (s : Circuit)
    (h : CircuitInv M inputs s) (atom link : Node) (next : Circuit)
    (he : extend s inputs atom = some (link, next)) :
    TrueIn M link.toEo ∧ CircuitInv M inputs next := by
  unfold extend at he
  cases hp : predicate inputs atom with
  | none => simp [hp] at he
  | some expr =>
    simp only [hp] at he
    let blasted := expr.bitblastWithCache s.aig s.cache
    let entry := blasted.result.val
    let nodes := addGates inputs.terms entry.aig (entry.aig.decls.size - s.nodes.size) s.nodes
    change (nodes[entry.ref.gate]?.map fun n =>
      (Node.eqNode atom (invert n entry.ref.invert), { aig := entry.aig, cache := blasted.cache, nodes := nodes })) =
        some (link, next) at he
    have hle : s.nodes.size ≤ entry.aig.decls.size := h.1.1.trans blasted.result.property
    have hprefix : GateInv M inputs.terms entry.aig s.nodes := by
      refine ⟨hle, fun i hi hg => ?_⟩
      have hi' : i < s.aig.decls.size := Nat.lt_of_lt_of_le hi h.1.1
      have hd := BVLogicalExpr.bitblastWithCache.go_denote_mem_prefix
        (expr := expr) (inv := false) (assign := (assignment M inputs.terms).toAIGAssignment)
        s.aig s.cache hi'
      simp only [AIG.denote, Bool.xor_false] at hd
      exact (h.1.2 i hi hi').trans (congrArg SmtValue.Boolean hd.symm)
    have ⟨hn, hlen⟩ := appendGates_sound hM inputs.terms entry.aig
      (entry.aig.decls.size - s.nodes.size) s.nodes hprefix (by omega)
    have hsize : nodes.size = entry.aig.decls.size := by
      change nodes.size = s.nodes.size + (entry.aig.decls.size - s.nodes.size) at hlen
      omega
    have hi : entry.ref.gate < nodes.size := by rw [hsize]; exact entry.ref.hgate
    rw [getElem?_pos nodes entry.ref.gate hi] at he
    simp at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨?_, hn, BVLogicalExpr.bitblastWithCache.go_Inv_of_Inv expr _ _ _ h.2⟩
    have hlink := evalInvert (hn.2 entry.ref.gate hi entry.ref.hgate) entry.ref.invert
    have hout := BVLogicalExpr.bitblastWithCache.go_eval_eq_eval expr _ _ _ h.2
    have hatom := predicate_sound hM inputs atom expr hp
    change __smtx_model_eval M (Node.eqNode atom (invert nodes[entry.ref.gate] entry.ref.invert)).toSmt =
      .Boolean true
    rw [smt_eq, evalEq, hatom, hlink]
    change (AIG.denote.go entry.ref.gate entry.aig.decls (assignment M inputs.terms).toAIGAssignment
      entry.ref.hgate entry.aig.hdag ^^ entry.ref.invert) = _ at hout
    rw [hout]
    simp [__smtx_model_eval_eq, native_veq]

private theorem replayFrom_sound {M : SmtModel} (hM : model_wf M) (inputs : Inputs) :
    ∀ (atoms : List Node) (s : Circuit), CircuitInv M inputs s →
      ∀ n, some n ∈ replayFrom inputs s atoms → TrueIn M n.toEo
  | [], _, _, _, h => by simp [replayFrom] at h
  | atom :: atoms, s, h, n, hm => by
    simp only [replayFrom] at hm
    cases he : extend s inputs atom with
    | none => simp [he] at hm; exact replayFrom_sound hM inputs atoms s h n hm
    | some out =>
      obtain ⟨link, next⟩ := out
      obtain ⟨hl, hn⟩ := extend_sound hM inputs s h atom link next he
      simp [he] at hm
      rcases hm with rfl | hm
      · exact hl
      · exact replayFrom_sound hM inputs atoms next hn n hm

theorem replay_sound {M : SmtModel} (hM : model_wf M) (terms atoms : Array Node) (n : Node)
    (h : some n ∈ replay terms atoms) : TrueIn M n.toEo := by
  apply replayFrom_sound hM (Inputs.ofTerms terms) atoms.toList {} (emptyInv M _) n
  simpa [replay] using h

end Telos.Solver.BvBlast
