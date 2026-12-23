import Telos.Core.Node.Walk
import Telos.Solver.Theory.AssertFact

/-!
# Preprocessing lemmas

What cvc5's `TheoryPreprocessor` (`src/theory/theory_preprocessor.cpp`) does to
a lemma before the SAT solver gets it: the rewrites and theory preprocessing of
its atoms (`lemmaPreprocess`), and the constant of a model value
(`constOfValue`).
-/

namespace Telos.Solver

/-- A purification skolem (as `--post-asserts` names it in a script read back). -/
def isPurifySkolem : Node → Bool
  | .skolem .PURIFY _ => true
  | .var name _ => name.startsWith "@purify_"
  | _ => false

/-- The skolem a formula defines, if it is a skolem definition of term formula
removal: `(ite c (= k t₁) (= k t₂))` for an `ite` term, `(= k t)` for a
Boolean term. -/
def skolemOfDefinition (f : Node) : Option Node :=
  let sides : Node → Array Node
    | .app (.kind .EQUAL) #[a, b] => #[a, b]
    | _ => #[]
  match f with
  | .app (.kind .ITE) #[_, e1, e2] =>
    (sides e1).find? fun k => isPurifySkolem k && (sides e2).contains k
  | .app (.kind .EQUAL) #[a, b] =>
    if isPurifySkolem a && a.typeHint == some .boolean then some a
    else if isPurifySkolem b && b.typeHint == some .boolean then some b else none
  | _ => none

/-- The lemma has what term formula removal purifies: a non-Boolean `ite`, or
a Boolean term (not a constant) inside a term. Each subterm is visited once
inside a term and once outside one. -/
def hasTermFormula (n : Node) (inTerm : Bool := false) : Bool := Id.run do
  let mut seen : Std.HashSet (Key × Bool) := {}
  let mut work := #[(n, inTerm)]
  while !work.isEmpty do
    let (cur, inTerm) := work.back!
    work := work.pop
    if seen.contains (⟨cur⟩, inTerm) then continue
    seen := seen.insert (⟨cur⟩, inTerm)
    let isBool := cur.typeHint == some .boolean
    if (cur.getKind == .ITE && !isBool) || (inTerm && isBool && !cur.isConst && !isPurifySkolem cur) then
      return true
    if cur.getKind.isQuantifier then continue
    let below := inTerm || Preprocess.hasNestedTermChildren cur
    for c in cur.getChildren do work := work.push (c, below)
  return false

/-- Not to be searched for what preprocessing eliminates. -/
private def opaqueTerm (n : Node) : Bool :=
  n.getKind.isQuantifier || n matches .skolem ..

/-- Whether `n` has an operator that the theory of arithmetic's `ppRewrite`
eliminates, not below quantifiers. -/
def hasArithOperator (n : Node) : Bool :=
  n.anySubterm (stop := opaqueTerm) fun t => match t.getKind with
    | .INTS_DIVISION | .INTS_DIVISION_TOTAL | .INTS_MODULUS | .INTS_MODULUS_TOTAL
    | .DIVISION | .DIVISION_TOTAL | .ABS | .TO_INTEGER | .IS_INTEGER => true
    | _ => false

/-- Conversions that UF's eager preprocessing expands. -/
def hasBvConversion (n : Node) : Bool :=
  n.anySubterm (Uf.conversionKind ·.getKind) opaqueTerm

/-- `TheoryPreprocessor::preprocessLemma`: the lemma with its term formulas
removed (and the theories' `ppRewrite`), certified; the lemmas of the
skolems it introduced, each with a proof of `(F, true)` (`skolem_intro`,
`ite_eq`); and the certificate of `(= lem lem')`. -/
def lemmaPreprocess (lem : Node) :
    EngineM (Node × Array (Node × Option EqProof) × Option EqProof) := do
  let st ← modifyGet fun s => (s.tpp, { s with tpp := {} })
  let ⟨map, memo⟩ ← takeRwCache
  let c ← read
  let st := { st with order := ← engineOrder, solving := true, strictUserPatterns := c.strictUserPatterns,
                      eagerArithBvConv := c.eagerArithBvConv, rwCache := { map := memo } }
  let (r, st) := (Preprocess.preprocessAssertion lem).run st
  let lems := st.allLemmas
  putRwCache ⟨map, st.rwCache.map⟩
  modify fun s => { s with ee := { s.ee with freshIds := st.order.fresh }
                           tpp := { st with order := {}, allLemmas := #[], newSkolems := #[], rwCache := {} } }
  let skl := lems.map fun l =>
    (l.1, some (EqProof.symm (EqProof.ofRw l)))
  return (r.1, skl, if r.1 == lem then none else some (EqProof.ofRw r))

/-- The constant of a value, of a type. -/
partial def constOfValue (T : TypeNode) (v : MVal) : Option Node :=
  match T, v with
  | .boolean, .bool b => some (Node.mkBool b)
  | .integer, .int i => some (.const (.integer i))
  | .real, .rat q => some (.const (.rational q))
  | .bitVector width, .bv w v _ =>
    if width == (w : Int) then some (.const (.bitVector width v)) else none
  | .string, .str w => some (.const (.string w))
  | T, v => do
    let .dtc _ i := v.head | none
    let fs ← DType.fieldTypes? T i
    let rec args (v : MVal) (acc : List MVal) : List MVal := match v with
      | .app f a => args f (a :: acc)
      | _ => acc
    let vs := args v []
    if vs.length != fs.length then none
    let cs ← (fs.zip vs).mapM fun (F, w) => constOfValue F w
    some (DType.mkCons T i cs.toArray)

end Telos.Solver
