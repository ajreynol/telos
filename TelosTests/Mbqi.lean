import Telos

open Telos Telos.Frontend Telos.Solver

#guard
  (do
    let (settings, _) ← Cvc5Opt.parseCli ["--mbqi"]
    return (← Cvc5Opt.apply settings).pp.mbqi).toOption == some true

#guard
  (do
    let (settings, _) ← Cvc5Opt.parseCli ["--mbqi", "--no-mbqi"]
    return (← Cvc5Opt.apply settings).pp.mbqi).toOption == some false

private def mixedArithmetic := "
(set-logic ALL)
(declare-fun r (Real) Int)
(assert (forall ((x Real) (i Int)) (= (> x (to_real i)) (= 0 (r x)))))
(check-sat)
"

#guard
  match do
    let sc ← readScript mixedArithmetic
    solveScript sc { mbqi := true, enumInst := true } with
  | .ok (_, r) =>
    r.answer == .unsat && r.satCert.isSome && r.events.any fun
      | .lemma _ .THEORY_QUANTIFIERS "QUANTIFIERS_INST_MBQI" _ => true
      | _ => false
  | .error _ => false

private def predicates := "
(set-logic ALL)
(declare-fun Q (Int) Bool)
(declare-fun P (Int) Bool)
(assert (forall ((x Int)) (=> (Q x) (P x))))
(assert (not (P 1)))
(assert (not (P 3)))
(assert (not (P 7)))
(assert (not (Q 2)))
(assert (not (Q 5)))
(check-sat)
"

#guard
  (do
    let sc ← readScript predicates
    solve sc { mbqi := true }).toOption == some .sat

-- Fresh constants depend on the binder position, including across decimal
-- boundaries and when the input already uses a generated-looking name.
#guard
  let xs := (List.range 12).map fun i => Node.boundVar s!"@mbqi.{11 - i}" .integer
  let q := Node.mkNode .FORALL #[Node.mkNode .BOUND_VAR_LIST xs.toArray, Node.eqNode xs[0]! xs[11]!]
  match Quantifiers.Mbqi.query {} q with
  | some r => r.vars.toList == (List.range 12).map fun i => Node.var s!"@mbqi.{i}" .integer
  | none => false

-- A non-default table entry defeats the candidate model.
#guard
  let x := Node.boundVar "x" .integer
  let p := Node.var "p" (.function .integer .boolean)
  let q := Node.mkNode .FORALL #[Node.mkNode .BOUND_VAR_LIST #[x], .app (.node .APPLY_UF p) #[x]]
  let model : Model :=
    { consts := ({} : Std.HashMap _ _).insert (keyName "p") (.function .integer .boolean, .fn 0 ⟨.integer, rfl⟩ ⟨.boolean, rfl⟩)
      funs := #[{ dom := ⟨.integer, rfl⟩, rng := ⟨.boolean, rfl⟩, entries := [(.int 3, .bool false)], default := .bool true }] }
  !satisfiesMbqi model [q] &&
    match (Quantifiers.Mbqi.query model q).map checkMbqiQuery with
    | some (.instanceAt terms) => terms == #[.const (.integer 3)]
    | _ => false
