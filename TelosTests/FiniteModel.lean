import Telos

open Telos Telos.Frontend Telos.Solver

private def singleton : Model :=
  { consts := ({} : Std.HashMap _ _).insert (.const "c") (.sort 1, .uval 1 0) }

private def onlyC : Node :=
  let T : TypeNode := .sort 1
  let x : Node := .boundVar "x" T
  Node.mkNode .FORALL #[Node.mkNode .BOUND_VAR_LIST #[x], Node.eqNode x (.var "c" T)]

#guard singleton.satisfiesFinite [onlyC]

#guard
  let withExtra := { singleton with usortElements := singleton.usortElements.insert 1 [1] }
  !withExtra.satisfiesFinite [onlyC]

#guard
  let invalid := { singleton with consts := singleton.consts.insert (.const "c") (.sort 1, .uval 1 2) }
  !invalid.satisfiesFinite [onlyC]

-- A model can store several entries under the same name. The sort must
-- match, and the innermost matching binder shadows older bindings.
#guard
  let m := { singleton with others := #[(.const "c", .integer, .int 8), (.const "c", .sort 1, .uval 1 1)] }
  m.const "c" .integer == some (.int 8) && m.const "c" (.sort 1) == some (.uval 1 1) &&
    (m.const "c" (.sort 2)).isNone && (m.const "c" (.bitVector (-1))).isNone

#guard
  let x := "x"
  let env : Model.Env := [(x, .boolean, .bool true), (x, .integer, .int 7), (x, .integer, .int 9)]
  env.boundVar "x" .integer == some (.int 7) && env.boundVar "x" .boolean == some (.bool true) &&
    (env.boundVar "x" .real).isNone && (env.boundVar "X" .integer).isNone

-- A user's spelling cannot alias an auxiliary function. The indices of a
-- wrong-constructor selector are local to its declaration.
#guard Id.run do
  let T := TypeNode.function .integer .integer
  let (some div, b) := (tableOf .divByZero T).run {} | return false
  let (some user, b) := (tableOf (.const "@div_by_zero") T).run b | return false
  let box (t : TypeNode) := TypeNode.datatype "Box"
    (.cons "Box" (.sum .unit (.sum (.cons t .unit) .null)) .nil)
  let sel (t : TypeNode) := tableOf (.wrongSel 1 0) (.function (box t) t)
  let (some i, b) := (sel .integer).run b | return false
  let (some j, b) := (sel .boolean).run b | return false
  let (same, _) := (sel .integer).run b
  return user != div && i != j && same == some i

#guard
  let labels := ["", "x", "x\u0000", "é", "α", "αβ", "αβγ", "@u.0", "@oob_seq_nth"]
  let b := labels.zipIdx.foldl (fun b (s, i) => setConst s .integer (.int i) b) {}
  labels.zipIdx.all fun (s, i) => b.model.const s .integer == some (.int i)

-- Tuple assembly preserves declaration order and rejects missing fields.
#guard Id.run do
  let T := TypeNode.mkTuple [.boolean, .integer, .string]
  let some D := ModelDatatype.of? T | return false
  let xs := [MVal.bool true, .int 42, .str [97]]
  let head := MVal.dtc D 0
  let tail := MVal.mkDt D 0 xs
  let bad := MVal.sins (.int 0) (.sempty ⟨.boolean, rfl⟩)
  return Model.tupleRest tail 3 head == some tail && (Model.tupleRest tail 4 head).isNone &&
    (Model.tupleRest (.app tail bad) 1 head).isNone

-- A name and sort alone do not validate a malformed value.
#guard
  let bad := MVal.qcons (.int 0) (.qempty ⟨.boolean, rfl⟩)
  let c := (setConst "xs" (.sequence .boolean) bad {}).model
  let aux : Model := { others := #[(.oobSeqNth, .sequence .boolean, bad)] }
  !c.constsOk && !aux.constsOk

-- A curried function has a distinct default table for unobserved prefixes.
-- Both its declaration and its table must agree with the function value.
#guard Id.run do
  let T : TypeNode := .function (.sort 1) (.function .integer .boolean)
  let (_, b) := (addEntry (.const "f") T [.uval 1 0, .int 7] (.bool true)).run {}
  let (some fid, b) := (tableOf (.const "f") T).run b | return false
  let some t := b.model.funs[fid]? | return false
  let f := MVal.fn fid t.dom t.rng
  let m := (setConst "f" T f b).model
  let wrong : TypeNode := .function (.sort 2) (.function .integer .boolean)
  return m.tablesOk && m.constsOk && m.const "f" T == some f &&
    (m.const "f" wrong).isNone && !(setConst "f" wrong f b).model.constsOk &&
    m.applyAll f [.uval 1 0, .int 7] == some (.bool true) &&
    m.applyAll f [.uval 1 0, .int 8] == some (.bool false) &&
    m.applyAll f [.uval 1 1, .int 7] == some (.bool false) &&
    (m.apply (.fn fid ⟨.integer, rfl⟩ t.rng) (.int 0)).isNone

#guard
  let bad : TypeNode := .bitVector (-1)
  let m : Model := {}
  let (fid, b) := (tableOf (.const "f") (.function .integer (.function bad .boolean))).run {}
  fid.isNone && b.model.funs.isEmpty && (m.candidates bad).isEmpty &&
    (m.candidates (.set bad)).isEmpty && (m.candidates (.set (.bitVector 3))).length == 2

-- A different representation of the same argument must extend the
-- original subtable. Both applications remain reachable through either
-- representation, and the first entry wins on a repeated argument.
private def sharedTable (D : TypeNode) (s t : MVal) : Bool := Id.run do
  let T := TypeNode.function D (.function .integer .boolean)
  let f := ModelSymbol.const "f"
  let (_, b) := (addEntry f T [s, .int 7] (.bool true)).run {}
  let (_, b) := (addEntry f T [t, .int 8] (.bool true)).run b
  let (_, b) := (addEntry f T [t, .int 7] (.bool false)).run b
  let (some fid, b) := (tableOf f T).run b | return false
  let some tbl := b.model.funs[fid]? | return false
  let v := MVal.fn fid tbl.dom tbl.rng
  return b.model.tablesOk && b.model.funs.size == 3 && tbl.entries.length == 1 &&
    b.model.applyAll v [t, .int 7] == some (.bool true) &&
    b.model.applyAll v [s, .int 8] == some (.bool true)

#guard
  let e := MVal.sempty ⟨.integer, rfl⟩
  sharedTable (.set .integer) (e.insAll [.int 1, .int 2]) (e.insAll [.int 2, .int 1])

#guard
  let a := MVal.aconst .integer (.int 0)
  sharedTable (.array .integer .integer) a (.astore a (.int 2) (.int 0))

-- Completing declarations preserves existing assignments and creates just
-- one table per argument, even if the declaration occurs twice.
#guard Id.run do
  let R := TypeNode.mkTuple [.string, .integer]
  let T : TypeNode := .function .integer (.function .boolean R)
  let f : Node := .var "f" T
  let m := singleton.withDefaults [("c", .var "c" (.sort 1)), ("f", f), ("f", f),
    ("bad", .var "bad" (.function (.bitVector (-1)) .integer))]
  let some v := m.const "f" T | return false
  return m.tablesOk && m.constsOk && m.consts.size == 2 && m.funs.size == 2 &&
    m.const "c" (.sort 1) == singleton.const "c" (.sort 1) &&
    m.applyAll v [.int 4, .bool true] == defaultValue R

-- The tail selector on nil needs a table whose range resolves the recursive
-- reference back to the full List declaration.
#guard
  let D := TypeNode.datatype "List"
    (.cons "List" (.sum .unit (.sum (.cons .integer (.cons (.typeRef "List") .unit)) .null)) .nil)
  let nil := Node.const (.dtCons D 0)
  let tail := Node.app (.node .APPLY_SELECTOR (.const (.dtSel D 1 1))) #[nil]
  let m := buildModel {} {} [] [] [tail]
  m.constsOk && m.tablesOk && Model.wrongSelSort D 1 1 == some (.function D D) &&
    (m.lookupWrongSel D 1 0).isNone && (m.eval tail).isSome && m.eval tail == m.eval nil

-- Constructor indices and names can coincide across different declarations.
#guard Id.run do
  let box (t : TypeNode) := TypeNode.datatype "Box"
    (.cons "Box" (.sum .unit (.sum (.cons t .unit) .null)) .nil)
  let m : Model := {}
  let empty (t : TypeNode) := Node.const (.dtCons (box t) 0)
  let some a := m.eval (empty .integer) | return false
  let some b := m.eval (empty .boolean) | return false
  return !a.veq b && a.veq a && m.eval (empty (.typeRef "Unknown")) == none &&
    (m.eval (.const (.dtCons (.datatype "@Tuple" .nil) 0))).isNone

-- The field list determines both the arity and order of an application.
#guard Id.run do
  let T := TypeNode.mkTuple [.integer, .boolean]
  let some D := ModelDatatype.of? T | return false
  let pair := MVal.mkDt D 0 [.int 3, .bool true]
  return pair.sort? == some T && (MVal.dtc D 0).sort?.isNone &&
    (MVal.mkDt D 0 [.int 3]).sort?.isNone && (MVal.app pair (.int 0)).sort?.isNone &&
    (MVal.mkDt D 0 [.bool true, .int 3]).sort?.isNone && (MVal.dtc D 1).sort?.isNone

-- An out-of-bounds choice is used only when there is no explicit symbol
-- with the corresponding nested array sort.
#guard
  let s := MVal.qempty ⟨.integer, rfl⟩
  let m : Model := { oobSeqNth := [(s, [(3, .int 42)])] }
  let key (e : TypeNode) := TypeNode.array (.sequence e) (.array .integer e)
  let override (e : TypeNode) := { m with others := #[(.oobSeqNth, key e, .int 0)] }
  let read (m : Model) := m.evalOobSeqNth .SEQ_NTH [s, .int 3]
  read m == some (.int 42) && read (override .boolean) == some (.int 42) &&
    (read (override .integer)).isNone && read {} == some (.int 0) &&
    m.evalOobSeqNth .SEQ_NTH [s, .int 4] == some (.int 0) &&
    m.evalOobSeqNth .SEQ_NTH [.qempty ⟨.string, rfl⟩, .int (-1)] == some (.str []) &&
    (m.evalOobSeqNth .SEQ_NTH [.qcons (.int 4) s, .int 0]).isNone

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
  let v := MVal.sins (.int 1) (.sempty ⟨.integer, rfl⟩)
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

-- The model that is checked has values for the constants that the input does not
-- mention. It is read as a finite one only if the input needs that.
private def completed (facts : String) : Option Solver.Model := do
  let sc ← (readScript ("
(set-logic ALL)
(declare-sort U 0)
(declare-datatype D ((mk (sel U))))
(declare-const c U)
(declare-fun p (U) Bool)
(declare-const i Int)
(declare-const a (Array Int D))
(declare-const b (Array U Int))
(declare-fun g (Int) (Set U))
(assert (p c))
" ++ facts ++ "\n(check-sat)")).toOption
  let (_, r) ← (solveScript sc { finiteModelFind := true }).toOption
  let M ← r.model
  guard (r.answer == .sat && M.tablesOk && M.constsOk && sc.declared.all fun
    | (x, .var _ T) => (M.const x T).isSome
    | _ => false)
  return M

#guard (completed "(assert (forall ((x U)) (= x c)))").any (·.finite)
#guard (completed "").any (!·.finite)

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
