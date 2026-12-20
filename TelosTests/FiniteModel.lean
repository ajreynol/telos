import Telos

open Telos Telos.Frontend Telos.Solver

private def singleton : Model :=
  { consts := ({} : Std.HashMap _ _).insert (keyName "c") (.USort 1, .uval 1 0) }

private def onlyC : Node :=
  let T : TypeNode := .sort 1
  let x : Node := .boundVar "x" T
  Node.mkNode .FORALL #[Node.mkNode .BOUND_VAR_LIST #[x], Node.eqNode x (.var "c" T)]

#guard singleton.satisfiesFinite [onlyC]

#guard
  let withExtra := { singleton with usortElements := singleton.usortElements.insert 1 [1] }
  !withExtra.satisfiesFinite [onlyC]

#guard
  let invalid := { singleton with consts := singleton.consts.insert (keyName "c") (.USort 1, .uval 1 2) }
  !invalid.satisfiesFinite [onlyC]

-- A model can store several entries under the same name. The sort must
-- match, and the innermost matching binder shadows older bindings.
#guard
  let m := { singleton with others := #[(keyName "c", .Int, .int 8), (keyName "c", .USort 1, .uval 1 1)] }
  m.const "c" .integer == some (.int 8) && m.const "c" (.sort 1) == some (.uval 1 1) &&
    (m.const "c" (.sort 2)).isNone && (m.const "c" (.bitVector (-1))).isNone

#guard
  let x := SmtEval.native_string_lit "x"
  let env : Model.Env := [(x, .Bool, .bool true), (x, .Int, .int 7), (x, .Int, .int 9)]
  env.boundVar "x" .integer == some (.int 7) && env.boundVar "x" .boolean == some (.bool true) &&
    (env.boundVar "x" .real).isNone

-- Tuple selection checks the fields on the model value, including
-- their order. The declaration alone cannot justify a mismatched value.
#guard Id.run do
  let m : Model := {}
  let unit := Node.mkNode .TUPLE_UNIT #[]
  let pair := Node.mkNode .TUPLE #[.const (.integer 7), Node.mkNode .TUPLE #[Node.mkTrue, unit]]
  let some value := m.eval pair | return false
  let wrong := Node.var "p" (TypeNode.mkTuple [.boolean, .integer])
  return m.eval (Node.mkIndexedNode .TUPLE_SELECT #[0] #[pair]) == some (.int 7) &&
    m.eval (Node.mkIndexedNode .TUPLE_SELECT #[1] #[pair]) == some (.bool true) &&
    (Model.tupleSel wrong 0 value).isNone && (Model.tupleSel pair (-1) value).isNone &&
    (Model.tupleSel pair 2 value).isNone

#guard
  let s := Node.var "s" (.set .integer)
  let v := MVal.sins (.int 1) (.sempty .Int)
  Model.combine .SET_IS_SINGLETON #[s] [v] == some (.bool true) &&
    Model.combine .SET_CHOOSE #[s] [v] == some (.int 1) &&
    (Model.combine .SET_CHOOSE #[Node.var "s" (.set .boolean)] [v]).isNone

private def twoElements := "
(set-logic UF)
(declare-sort U 0)
(declare-const a U)
(declare-const b U)
(declare-fun p (U) Bool)
(assert (distinct a b))
(assert (p a))
(assert (forall ((x U)) (p x)))
"

-- The candidate with p false on the second element needs a new instance.
#guard
  match do
    let sc ← readScript (twoElements ++ "(check-sat)")
    solveScript sc { finiteModelFind := true } with
  | .ok (_, r) =>
    r.answer == .sat && r.events.any fun
      | .lemma _ .THEORY_QUANTIFIERS "QUANTIFIERS_INST_FMF_EXH" _ => true
      | _ => false
  | _ => false

#guard
  (do
    let sc ← readScript (twoElements ++ "(assert (not (p b)))\n(check-sat)")
    solve sc { finiteModelFind := true }).toOption == some .unsat

private def modelSize (facts : String) : Option Nat := do
  let sc ← (readScript ("
(set-logic QF_UF)
(declare-sort U 0)
(declare-const a U)
(declare-const b U)
(declare-const c U)
(declare-fun p (U) Bool)
(assert (p a))
(assert (p b))
(assert (p c))
" ++ facts ++ "\n(check-sat)")).toOption
  let (_, r) ← (solveScript sc { finiteModelFind := true }).toOption
  guard (r.events.any fun
    | .lemma _ .THEORY_UF "UF_CARD_CLIQUE" _ => true
    | _ => false)
  return ((← r.model).sortElements 1).length

#guard modelSize "" == some 1
#guard modelSize "(assert (distinct a b c))" == some 3

-- The guarded clique clause must check without any cardinality premise.
#guard [1, 2].all fun size =>
  let q := Uf.Cardinality.guard 1 size
  let ts := (Array.range (size + 1)).map fun i => Node.var s!"c{i}" (.sort 1)
  let d := Uf.Cardinality.disjunction (Uf.Cardinality.equalities ts)
  let lemma := Node.mkNode .IMPLIES #[q, d]
  match Quantifiers.LemmaProof.prove { id := "UF_CARD_CLIQUE", lem := lemma, inst := some (q, ts, lemma) } with
  | some p => (SatProof.Just.lemma lemma p).check #[] #[Node.notNode q, d]
  | none => false
