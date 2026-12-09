import Telos.Solver.Theory.Model

/-!
# Model-based quantifier instantiation

Specialize the body of a universal formula to a candidate model. Each
first-order function table becomes a tree of if-then-else terms, and each
binder becomes a fresh constant of the counterexample query.

After cvc5's `InstStrategyMbqi` (`src/theory/quantifiers/inst_strategy_mbqi.cpp`).
-/

namespace Telos.Solver.Quantifiers.Mbqi

open Smtm SmtEval

def scalarType (T : TypeNode) : Bool :=
  T == .boolean || T == .integer || T == .real || T.isBitVector

def scalarSmtType : SmtType → Bool
  | .Bool | .Int | .Real | .BitVec _ => true
  | _ => false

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

/-- A binder's Logos name and type, and the corresponding query constant. -/
abbrev Binding := (native_String × SmtType) × Node

def supported (k : Kind) : Bool :=
  match k with
  | .NOT | .AND | .OR | .IMPLIES | .XOR | .ITE | .EQUAL
  | .ADD | .MULT | .SUB | .NEG | .TO_REAL | .LT | .LEQ | .GT | .GEQ
  | .BITVECTOR_ADD | .BITVECTOR_MULT | .BITVECTOR_SUB | .BITVECTOR_NEG
  | .BITVECTOR_AND | .BITVECTOR_OR | .BITVECTOR_XOR | .BITVECTOR_NOT | .BITVECTOR_CONCAT
  | .BITVECTOR_SHL | .BITVECTOR_LSHR | .BITVECTOR_ASHR | .BITVECTOR_UDIV | .BITVECTOR_UREM
  | .BITVECTOR_ULT | .BITVECTOR_SLT => true
  | _ => false

def scalarPreserving (t : Node) (compiled : Option Node) : Option Node := do
  let t' ← compiled
  if scalarSmtType t.smtTypeF && t.smtTypeF == t'.smtTypeF then some t' else none

/-- Substitute the elements of a set constant in the candidate model. -/
def specializeMember (M : Model) (visit : Node → Option Node) (cs : Array Node) : Option Node := do
  let [a, .var x T] := cs.toList | none
  let s ← M.const x T
  let .Set _ := s.ty | none
  if !s.isSet then none else
    let a ← visit a
    tableCases scalarNode a Node.mkFalse (s.elems.map fun e => (e, .bool true))

def specializeStep (M : Model) (bs : List Binding) (visit : Node → Option Node) : Node → Option Node
  | .const (.boolean b) => some (Node.mkBool b)
  | .const (.integer i) => some (.const (.integer i))
  | .const (.rational q) => some (.const (.rational q))
  | .const (.bitVector w v) => some (.const (.bitVector w v))
  | .boundVar x T => (bs.find? (·.1 == (native_string_lit x, tyS T))).map (·.2)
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
      if scalarType T then some ((native_string_lit x, tyS T), .var s!"@mbqi.{i}" T)
      else none
    | _ => none

def bindingKey (binding : Binding) : native_String × SmtType :=
  match binding.2 with
  | .var x T => (keyName x, tyS T)
  | _ => ([], .None)

def query (M : Model) (q : Node) : Option Query := do
  let .app (.kind .FORALL) cs := q | none
  let [.app (.kind .BOUND_VAR_LIST) vs, body] := cs.toList | none
  if vs.isEmpty then none else
    let bs ← bindings vs
    if !(bs.map bindingKey).Nodup then none else
      let p ← specialize M bs.reverse Model.fuel body
      if p.smtTypeF != .Bool then none else
        return { vars := (bs.map (·.2)).toArray, formula := Node.notNode p }

/-- A final candidate with bit-vector universal conjuncts can use the ground
counterexample checker even when MBQI is disabled during search. -/
def hasBvBinder (as : List Node) : Bool :=
  as.any fun a => a.conjuncts.any fun
    | .app (.kind .FORALL) #[.app (.kind .BOUND_VAR_LIST) vs, _] =>
      vs.any fun v => v.typeHint.any TypeNode.isBitVector
    | _ => false

/-- The arithmetic and bit-vector theories used by a specialized query. -/
def groundTheories (q : Node) : Bool × Bool := Id.run do
  let mut arith := false
  let mut bv := false
  let mut pending := #[q]
  let mut seen : Std.HashSet Key := {}
  while !pending.isEmpty && !(arith && bv) do
    let t := pending.back!
    pending := pending.pop
    if seen.contains ⟨t⟩ then continue
    seen := seen.insert ⟨t⟩
    arith := arith || t.getKind.theoryId == .THEORY_ARITH ||
      t.typeHint == some .integer || t.typeHint == some .real
    bv := bv || t.getKind.theoryId == .THEORY_BV || t.typeHint.any TypeNode.isBitVector
    pending := pending ++ t.getChildren
  return (arith, bv)

inductive Answer where
  | unknown
  | valid
  | instanceAt (terms : Array Node)
  deriving Inhabited

end Telos.Solver.Quantifiers.Mbqi
