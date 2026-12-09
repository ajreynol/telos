import Telos.Solver.Theory.Model

/-!
# Finite model certificates for quantified UF

The certificate lists the elements of each uninterpreted sort, with zero
implicit. Evaluation checks every value of a quantified variable. Function
tables already provide a default for arguments absent from the table.

cvc5's finite model finding (`src/theory/quantifiers/fmf/`) finds such models;
the certificate is telos's own.
-/

namespace Telos.Solver.Model

open Smtm SmtEval

def sortElements (M : Model) (s : Nat) : List Nat :=
  0 :: (M.usortElements.get? s).getD []

/-- The fragment whose values are canonical in the finite interpretation. -/
def finiteValueOk (M : Model) : MVal → Bool
  | .bool _ | .fn .. => true
  | .uval s i => (M.sortElements s).contains i
  | _ => false

def finiteValuesOk (M : Model) : Bool :=
  (M.consts.toList.all fun (_, _, v) => M.finiteValueOk v) &&
    (M.others.all fun (_, _, v) => M.finiteValueOk v) &&
    (M.funs.all fun t =>
      M.finiteValueOk t.default && t.entries.all fun (a, b) =>
        M.finiteValueOk a && M.finiteValueOk b)

def finiteDomain (M : Model) : SmtType → Option (List MVal)
  | .Bool => some [.bool false, .bool true]
  | .USort s => some ((M.sortElements s).map (.uval s))
  | _ => none

/-- Evaluate the body under the Cartesian product of its binders' domains.
An unsupported binder or body propagates failure. -/
def evalFiniteBinders (M : Model) (forall_ : Bool) (body : Env → Option Bool)
    (env : Env) : List Node → Option Bool
  | [] => body env
  | .boundVar x T :: vs => do
    let ty := tyS T
    let values ← M.finiteDomain ty
    let outcomes ← values.mapM fun v =>
      M.evalFiniteBinders forall_ body ((native_string_lit x, ty, v) :: env) vs
    return if forall_ then outcomes.all id else outcomes.any id
  | _ :: _ => none

def evalFinite (M : Model) (env : Env) : Nat → Node → Option MVal
  | 0, _ => none
  | _ + 1, .const (.boolean b) => some (.bool b)
  | _ + 1, .var x T => M.const x T
  | _ + 1, .boundVar x T => env.lookup (native_string_lit x) (tyS T)
  | n + 1, .app (.node k f) cs =>
    if k != .APPLY_UF || cs.isEmpty then none else
      match f with
      | .var x T => do
        let head ← M.const x T
        let args ← cs.toList.mapM (M.evalFinite env n)
        M.applyAll head args
      | _ => none
  | n + 1, .app (.kind k) cs =>
    match k with
    | .FORALL | .EXISTS =>
      match cs.toList with
      | [.app (.kind .BOUND_VAR_LIST) vs, body] =>
        if vs.isEmpty then none else
          (M.evalFiniteBinders (k == .FORALL) (fun e => boolValue (M.evalFinite e n body))
            env vs.toList).map MVal.bool
      | _ => none
    | .NOT | .AND | .OR | .IMPLIES | .XOR | .EQUAL | .ITE => do
      let args ← cs.toList.mapM (M.evalFinite env n)
      Model.combine k cs args
    | .DISTINCT => do
      if !Model.distinctTyped cs then none else
        let args ← cs.toList.mapM (M.evalFinite env n)
        if 2 ≤ args.length && !(args.any (·.isRe)) then some (.bool (Model.distinctVals args))
        else none
    | _ => none
  | _ + 1, _ => none

def satisfiesFinite (M : Model) (as : List Node) : Bool :=
  M.tablesOk && M.constsOk && M.finiteValuesOk &&
    as.all fun a => boolValue (M.evalFinite [] fuel a) == some true

end Telos.Solver.Model

namespace Telos.Solver

/-- The finite interpretation of the equality engine's classes and function tables. -/
def buildFiniteModel (ee : Uf.EE.EqualityEngine) (vals : Std.HashMap Nat MVal) (syms : List Node)
    (defs : List (Node × Node)) (inputs : List Node) (asserted : Array Node)
    (bv : Array (Node × MVal) := #[]) : Model :=
  let model := buildModelWithValues ee vals (relevantTerms asserted) syms defs inputs #[] asserted bv
  let usortElements := vals.fold (fun dom _ v => match v with
    | .uval s (i + 1) => dom.alter s fun vs => some ((i + 1) :: vs.getD [])
    | .uval s 0 => if dom.contains s then dom else dom.insert s []
    | _ => dom) ({} : Std.HashMap Nat (List Nat))
  { model with usortElements := usortElements.map fun _ vs => vs.mergeSort }

end Telos.Solver
