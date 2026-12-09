import Telos.Solver.Theory.Quantifiers.Cegqi.InstStrategyCegqi
import Telos.Rewriter.Theory.Quantifiers

/-! cvc5's dynamic datatype splitting at quantifier conflict effort. -/

namespace Telos.Solver.Quantifiers

open Telos.QuantifiersRewriter (hasPattern mkQuant pats?)

/-- The default `fmf-type-completion-thresh` is a strict upper bound. Only
closed enumerable types can be completed by enumerating their values. -/
private def completionThreshold : Nat := 1000

private partial def smallCardinality (T : TypeNode) (seen : List TypeNode := []) : Option Nat := do
  if seen.contains T then none
  let smallPow2 (n : Nat) := if n < 10 then some (2 ^ n) else none
  match T with
  | .boolean => some 2
  | .bitVector w => if w < 0 then none else smallPow2 w.toNat
  | .set E => smallPow2 (← smallCardinality E seen)
  | .datatype .. | .tuple .. | .unitTuple =>
    let mut total := 0
    for i in [0:DType.numConstructors T] do
      let mut product := 1
      for F in ← DType.fieldTypes? T i do
        product := product * (← smallCardinality F (T :: seen))
        if product ≥ completionThreshold then none
      total := total + product
      if total ≥ completionThreshold then none
    return total
  | _ => none

/-- `QuantDSplit::checkOwnership`: consider the first eligible variable.
Telos's bounded-integer module handles only integer variables, so the finite
bound test for a datatype is the type completion test. -/
def dsplitRegister (q : Node) : EM Unit := do
  let mode := (← ectx).quantDsplit
  if mode == .disabled || ((pats? q).any hasPattern) then return
  for (v, i) in (quantVars q).toList.zipIdx do
    let some T := v.typeHint | continue
    if !T.isDatatype && !DType.isTupleType T then continue
    let finite := DType.isFiniteType T
    let eligible := match mode with
      | .disabled => false
      | .aggressive => finite
      | .conservative => (smallCardinality T).isNone && (finite || DType.numConstructors T == 1)
    if eligible then
      -- CPC represents tuple constructors as binary chains. Its split rule
      -- cannot certify cvc5's flat tuple expansion.
      if !T.isDatatype then return
      -- CEGQI registers its ownership before the splitting module.
      let owns ← if mode == .conservative && finite then do
        let cbqi ← doCbqi q
        pure !cbqi
      else pure false
      modify fun e => { e with dsplit := { e.dsplit with
        candidates := e.dsplit.candidates.push (q, i)
        owned := if owns then e.dsplit.owned.insert ⟨q⟩ else e.dsplit.owned } }
      return

/-- Intern constructor field variables as cvc5's `QUANT_DT_SPLIT` bound variable
cache does. Exclude names in the original formula to avoid capture in CPC,
where variables of the same name and type have the same identity. -/
private def fieldVars (q x : Node) (fields : List TypeNode) : EM (Array Node) := do
  if fields.isEmpty then return #[]
  let key : Key × Key := (⟨quantBody q⟩, ⟨x⟩)
  let names := q.vars.foldl (fun (ns : Std.HashSet String) v => match v with
    | .var n _ | .boundVar n _ => ns.insert n
    | _ => ns) {}
  let s := (← get).dsplit
  if let some vs := s.vars.get? key then
    if vs.all (fun v => match v with | .boundVar n _ => !names.contains n | _ => false) then
      return vs
  let mut vs := #[]
  let mut next := s.nextVar
  for T in fields do
    while names.contains s!"@dtsplit.{next}" do next := next + 1
    vs := vs.push (.boundVar s!"@dtsplit.{next}" T)
    next := next + 1
  modify fun e => { e with dsplit := { e.dsplit with vars := e.dsplit.vars.insert key vs, nextVar := next } }
  return vs

private def splitLemma (q : Node) (i : Nat) : EM (Option Lemma) := do
  let vs := quantVars q
  let some x := vs[i]? | return none
  let some T := x.typeHint | return none
  let some fields := (List.range (DType.numConstructors T)).mapM (DType.fieldTypes? T ·) | return none
  if fields.isEmpty then return none
  let others := vs.eraseIdx! i
  let body := quantBody q
  let vars ← fieldVars q x fields.flatten
  let branch (c : Node) (bs : Array Node) : Node :=
    let b := substitute #[x] #[c] body
    if bs.isEmpty then b
    else
      let n := mkQuant .FORALL bs b
      match pats? q with
      | some p => Node.mkNode .FORALL (n.getChildren.push (substitute #[x] #[c] p))
      | none => n
  let mut branches := #[]
  let mut start := 0
  for (fs, j) in fields.zipIdx do
    let args := vars.extract start (start + fs.length)
    branches := branches.push (branch (DType.mkCons T j args) (others ++ args))
    start := start + fs.length
  let rhs := if branches.size == 1 then branches[0]! else Node.mkNode .AND branches
  let lhs := if i == 0 then q else mkQuant .FORALL (#[x] ++ others) body
  return some { id := "QUANTIFIERS_DSPLIT", lem := Node.eqNode q rhs, dsplit := some lhs }

/-- Reduce each active, asserted candidate once, in its registration order. -/
def dsplitCheck : EM Unit := do
  let e ← get
  let c ← ectx
  for (q, i) in e.dsplit.candidates do
    if e.dsplit.added.contains ⟨q⟩ || e.inactiveQuants.contains ⟨q⟩ ||
        !e.st.asserted.contains q then continue
    let some l ← splitLemma q i | continue
    let fresh ← modifyGet fun e => (e.fresh, { e with fresh := {} })
    let fresh := c.order.numberFresh fresh l.lem
    modify fun e => { e with fresh, dsplit := { e.dsplit with added := e.dsplit.added.insert ⟨q⟩ } }
    let _ ← emitLemma l

end Telos.Solver.Quantifiers
