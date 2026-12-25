import Telos.Core.Node.FastType
import Telos.Solver.Theory.ModelEval

/-!
# Model-based quantifier instantiation

Specialize the body of a universal formula to a candidate model. Each
first-order function table becomes a tree of if-then-else terms, and each
binder becomes a fresh constant of the counterexample query.

After cvc5's `InstStrategyMbqi` (`src/theory/quantifiers/inst_strategy_mbqi.cpp`).
-/

namespace Telos.Solver.Quantifiers.Mbqi

def scalarType (T : TypeNode) : Bool :=
  T == .boolean || T == .integer || T == .real || T.isBitVector

def scalarNode : MVal → Option Node
  | .bool b => some (Node.mkBool b)
  | .int i => some (.const (.integer i))
  | .rat q => some (.const (.rational q))
  | .bv w v _ => some (.const (.bitVector w v))
  | _ => none

def tableCases (compile : MVal → Option Node) (a d : Node) : List (MVal × MVal) → Option Node
  | [] => some d
  | (k, v) :: entries => do
    let key ← scalarNode k
    let branch ← compile v
    let rest ← tableCases compile a d entries
    return Node.mkNode .ITE #[Node.eqNode key a, branch, rest]

/-- Turn a curried table into a term, using its entries in lookup order. -/
def tableTerm (M : Model) : List Node → MVal → Option Node
  | [], v => scalarNode v
  | a :: args, .fn fid dom rng => do
    let t ← M.funs[fid]?
    if t.dom != dom || t.rng != rng then none else
      let d ← tableTerm M args t.default
      tableCases (tableTerm M args) a d t.entries
  | _ :: _, _ => none

/-- A binder's name and declared sort, and the corresponding query constant. -/
abbrev Binding := (String × TypeNode) × Node

def supported (k : Kind) : Bool :=
  match k with
  | .NOT | .AND | .OR | .IMPLIES | .XOR | .ITE | .EQUAL
  | .ADD | .MULT | .SUB | .NEG | .TO_REAL | .LT | .LEQ | .GT | .GEQ
  | .ABS | .INTS_DIVISION_TOTAL | .INTS_MODULUS_TOTAL
  | .BITVECTOR_ADD | .BITVECTOR_MULT | .BITVECTOR_SUB | .BITVECTOR_NEG
  | .BITVECTOR_AND | .BITVECTOR_OR | .BITVECTOR_XOR | .BITVECTOR_NOT | .BITVECTOR_CONCAT
  | .BITVECTOR_SHL | .BITVECTOR_LSHR | .BITVECTOR_ASHR | .BITVECTOR_UDIV | .BITVECTOR_UREM
  | .BITVECTOR_ULT | .BITVECTOR_SLT
  | .BITVECTOR_NAND | .BITVECTOR_NOR | .BITVECTOR_XNOR | .BITVECTOR_COMP
  | .BITVECTOR_SDIV | .BITVECTOR_SREM | .BITVECTOR_SMOD
  | .BITVECTOR_ULE | .BITVECTOR_UGT | .BITVECTOR_UGE | .BITVECTOR_SLE | .BITVECTOR_SGT | .BITVECTOR_SGE
  | .BITVECTOR_NEGO | .BITVECTOR_UADDO | .BITVECTOR_SADDO | .BITVECTOR_UMULO | .BITVECTOR_SMULO
  | .BITVECTOR_USUBO | .BITVECTOR_SSUBO | .BITVECTOR_SDIVO => true
  | _ => false

def scalarPreserving (t : Node) (compiled : Option Node) : Option Node := do
  let t' ← compiled
  let T ← t.checkedType
  if scalarType T && t'.checkedType == some T then some t' else none

/-- Substitute the elements of a set constant in the candidate model. -/
def specializeMember (M : Model) (visit : Node → Option Node) (cs : Array Node) : Option Node := do
  let [a, .var x T] := cs.toList | none
  let s ← M.const x T
  let some (.set _) := s.sort? | none
  if !s.isSet then none else
    let a ← visit a
    tableCases scalarNode a Node.mkFalse (s.elems.map fun e => (e, .bool true))

def specializeStep (M : Model) (bs : List Binding) (visit : Node → Option Node) : Node → Option Node
  | .const (.boolean b) => some (Node.mkBool b)
  | .const (.integer i) => some (.const (.integer i))
  | .const (.rational q) => some (.const (.rational q))
  | .const (.bitVector w v) => some (.const (.bitVector w v))
  | .boundVar x T => (bs.find? (·.1 == (x, T))).map (·.2)
  | .var x T => (M.const x T).bind scalarNode
  | .app (.node k f) cs =>
    if k != .APPLY_UF || cs.isEmpty then none else
      match f with
      | .var x T => do
        let head ← M.const x T
        let args ← cs.toList.mapM visit
        tableTerm M args head
      | _ => none
  | .app (.kind k) cs => do
    if k == .SET_MEMBER then specializeMember M visit cs
    else if !supported k then none else
      let cs' ← cs.toList.mapM visit
      return Node.mkNode k cs'.toArray
  | .app (.indexed .BITVECTOR_EXTRACT is) cs => do
    let [hi, lo] := is.toList | none
    let [a] := cs.toList | none
    let a ← visit a
    return .app (.indexed .BITVECTOR_EXTRACT #[hi, lo]) #[a]
  | _ => none

def specialize (M : Model) (bs : List Binding) : Nat → Node → Option Node
  | 0, _ => none
  | n + 1, t => scalarPreserving t (specializeStep M bs (specialize M bs n) t)

structure Query where
  vars : Array Node
  formula : Node

def bindings (vs : Array Node) : Option (List Binding) :=
  vs.toList.zipIdx.mapM fun
    | (.boundVar x T, i) =>
      if scalarType T then some ((x, T), .var s!"@mbqi.{i}" T)
      else none
    | _ => none

def query (M : Model) (q : Node) : Option Query := do
  let .app (.kind .FORALL) cs := q | none
  let [.app (.kind .BOUND_VAR_LIST) vs, body] := cs.toList | none
  if vs.isEmpty then none else
    let bs ← bindings vs
    let p ← specialize M bs.reverse Model.fuel body
    if !p.checkedBool then none else
      return { vars := (bs.map (·.2)).toArray, formula := Node.notNode p }

/-- What a query needs of the solver: arithmetic, products or divisions of
terms that are not constants, bit-vectors. -/
structure GroundLogic where
  arith : Bool := false
  nonlinear : Bool := false
  bv : Bool := false

def groundLogic (q : Node) : GroundLogic := Id.run do
  let mut l : GroundLogic := {}
  let mut pending := #[q]
  let mut seen : Std.HashSet Key := {}
  while !pending.isEmpty do
    let t := pending.back!
    pending := pending.pop
    if seen.contains ⟨t⟩ then continue
    seen := seen.insert ⟨t⟩
    let nonlinear := match t with
      | .app (.kind .MULT) cs => (cs.filter (!·.isConst)).size > 1
      | .app (.kind .INTS_DIVISION_TOTAL) #[_, d] | .app (.kind .INTS_MODULUS_TOTAL) #[_, d] => !d.isConst
      | _ => false
    l := { arith := l.arith || t.getKind.theoryId == .THEORY_ARITH ||
             t.typeHint == some .integer || t.typeHint == some .real
           nonlinear := l.nonlinear || nonlinear
           bv := l.bv || t.getKind.theoryId == .THEORY_BV || t.typeHint.any TypeNode.isBitVector }
    pending := pending ++ t.getChildren
  return l

inductive Answer where
  | unknown
  | valid
  | instanceAt (terms : Array Node)
  deriving Inhabited

end Telos.Solver.Quantifiers.Mbqi
