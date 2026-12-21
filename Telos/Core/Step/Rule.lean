import Telos.Core.Step.Static
import Telos.Core.Template.RuleIds
import Telos.Core.Theory.Strings.SeqEmpty

/-!
# CPC rule identifiers for rewrites

Proof emission and rewrite labels share these choices. The theory checks
compute their results on nodes without selecting a CPC rule.
-/

namespace Telos

/-- `arith_eq_elim_int` for integers, `arith_eq_elim_real` for reals. -/
def StaticProc.arithEqElimRule (int : Bool) : RuleId :=
  if int then .arith_eq_elim_int else .arith_eq_elim_real

def DeMorgan.rule (conj : Bool) : RuleId := if conj then .bool_and_de_morgan else .bool_or_de_morgan

def BvConvert.Direction.rule : BvConvert.Direction → RuleId
  | .toInt => .ubv_to_int_elim
  | .toBv => .int_to_bv_elim

def DtTester.rule (inst : Bool) : RuleId := if inst then .dt_inst else .dt_collapse_tester_singleton

def DtRewrite.Rule.ruleId : DtRewrite.Rule → RuleId
  | .consEq => .dt_cons_eq
  | .consClash => .dt_cons_eq_clash
  | .condDeq .. => .eq_cond_deq
  | .collapseSelector => .dt_collapse_selector
  | .collapseTester => .dt_collapse_tester
  | .collapseUpdater => .dt_collapse_updater
  | .updaterElim => .dt_updater_elim
  | .tupleInst _ => .dt_inst
  | .cycle _ => .dt_cycle

def QuantRewrite.Rule.ruleId : QuantRewrite.Rule → RuleId
  | .patterns => .refl
  | .existsElim => .exists_elim
  | .varReordering => .quant_var_reordering
  | .miniscopeAnd => .quant_miniscope_and
  | .mergePrenex | .splitPrenex => .quant_merge_prenex
  | .unusedVars => .quant_unused_vars
  | .miniscopeIte => .quant_miniscope_ite
  | .miniscopeOr => .quant_miniscope_or
  | .varElimEq => .quant_var_elim_eq
  | .dtSplit => .quant_dt_split

def StrOverlap.Rule.ruleId : StrOverlap.Rule → RuleId
  | .splitContains => .str_overlap_split_ctn
  | .contains => .str_overlap_endpoints_ctn
  | .indexOf => .str_overlap_endpoints_indexof
  | .replace => .str_overlap_endpoints_replace

def ReEvalBoundary.Rule.ruleId : ReEvalBoundary.Rule → RuleId
  | .indexOf => .str_indexof_re_eval
  | .replace => .str_replace_re_eval
  | .replaceAll => .str_replace_re_all_eval

def ReIncl.rule (inter : Bool) : RuleId := if inter then .re_inter_inclusion else .re_union_inclusion

def ReSigma.rule (starred : Bool) : RuleId := if starred then .str_in_re_sigma_star else .str_in_re_sigma

def SeqEmpty.template (c : SeqEmpty) : TRule := match c.op with
  | .range .. => .strSubstrEmptyRange
  | .start .. => .strSubstrEmptyStart
  | .negative .. => .strSubstrEmptyStartNeg
  | .nested .. => .strSubstrSubstrStartGeqLen
  | .short .. => .strSubstrCharStartEqLen
  | .containsChar .. => .strContainsChar
  | .lenZero => .strLenEqZeroBase
  | .indexSelf .. => .strIndexofSelf

end Telos
