import TelosTests.Native.Rules

/-! Exercise the compiled CPC dispatcher, including the two ways it reads
premises. The equality proofs in `NativeRules` cover arbitrary commands. -/

open Eo Telos.NativeRules

private def runStep (s : CState) (r : CRule) (args : CArgList) (ps : CIndexList) : Term :=
  (step s (factAt s) (factAt_eq s) r args ps).1

private def binary (op : UserOp) (a b : Term) : Term := .Apply (.Apply (.UOp op) a) b

private def p : Term := .Boolean true
private def q : Term := .Boolean false
private def facts : CState := .cons (.proven (binary .imp p q)) (.cons (.assume p) .nil)

-- Fixed premises, including a mismatched premise and malformed commands.
#guard runStep facts .modus_ponens .nil (.cons 1 (.cons 0 .nil)) = q
#guard runStep facts .modus_ponens .nil (.cons 0 (.cons 1 .nil)) = .Stuck
#guard runStep facts .modus_ponens .nil (.cons 1 .nil) = .Stuck
#guard runStep facts .modus_ponens (.cons p .nil) (.cons 1 (.cons 0 .nil)) = .Stuck

-- A variable number of premises, read in the given order by a recursive helper.
private def equalities : CState :=
  .cons (.proven (binary .eq p q)) (.cons (.proven (binary .eq (.UOp .not) (.UOp .not))) .nil)

#guard runStep equalities .ho_cong .nil (.cons 1 (.cons 0 .nil)) =
  binary .eq (.Apply (.UOp .not) p) (.Apply (.UOp .not) q)
#guard runStep equalities .ho_cong .nil .nil = .Stuck

-- Sequence update replaces an element in bounds and leaves the sequence
-- unchanged out of bounds. The checker must reject a wrong result.
private def unitSeq (n : Int) : Term := .Apply (.UOp .seq_unit) (.Numeral n)
private def updateEq (i result : Int) : Term :=
  binary .eq (.Apply (binary .str_update (unitSeq 1) (.Numeral i)) (unitSeq 2)) (unitSeq result)

#guard runStep .nil .seq_eval_op (.cons (updateEq 0 2) .nil) .nil = updateEq 0 2
#guard runStep .nil .seq_eval_op (.cons (updateEq 1 1) .nil) .nil = updateEq 1 1
#guard runStep .nil .seq_eval_op (.cons (updateEq 0 1) .nil) .nil = .Stuck

-- A bit-vector rule with a premise that must agree with the arguments.
private def x : Term := .Binary 4 7
private def sizeFact : CState :=
  .cons (.proven (binary .eq (.Numeral 4) (.Apply (.UOp ._at_bvsize) x))) .nil

#guard runStep sizeFact .bv_urem_self (.cons x (.cons (.Numeral 4) .nil)) (.cons 0 .nil) =
  binary .eq (binary .bvurem x x) (.Apply (.UOp1 .int_to_bv (.Numeral 4)) (.Numeral 0))
#guard runStep sizeFact .bv_urem_self (.cons x (.cons (.Numeral 3) .nil)) (.cons 0 .nil) = .Stuck

-- Scope is only valid in a pop command.
#guard runStep facts .scope .nil (.cons 1 .nil) = .Stuck
#guard (stepPop facts (factAt facts) (factAt_eq facts) .scope .nil q (.cons 1 .nil)).1 = binary .imp q p
