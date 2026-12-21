import Telos.Core.Native.EvalConst

/-!
# Patterns of template rules

The two sides of a template rule (`Telos/Core/Template.lean`) are patterns over
the rule's arguments. `TPat.inst` builds them as nodes. Verification defines
`TPat.term` and proves that instantiation agrees with the CPC program
(`TPat.toEo_inst`, `verification/TelosProofs/Core/Template.lean`).
-/

namespace Telos

/-- A pattern over the arguments of a rule. -/
inductive TPat where
  /-- Argument `i`. -/
  | var (i : Nat)
  | const (c : Const)
  /-- The indices are integer literals or arguments bound to integer literals. -/
  | indexed (k : Kind) (indices args : List TPat)
  /-- CPC uses a zero-width terminator for concatenation. -/
  | bvConcat (args : List TPat)
  /-- An application of the operator kind `k`. -/
  | app (k : Kind) (args : List TPat)
  deriving Repr, Inhabited

namespace TPat

mutual

/-- The node of `p` for the arguments `xs`. -/
def inst (xs : List Node) : TPat → Option Node
  | .var i => xs[i]?
  | .const c => some (.const c)
  | .indexed k is ps => do
    let indices ← EvalConst.ints (← instList xs is)
    return .app (.indexed k indices.toArray) (← instList xs ps).toArray
  | .bvConcat ps => do
    let cs ← instList xs ps
    let some c := cs.head? | none
    let some _ := c.checkedWidth | none
    return .app (.kind .BITVECTOR_CONCAT) cs.toArray
  | .app k ps => (instList xs ps).map fun cs => .app (.kind k) cs.toArray

def instList (xs : List Node) : List TPat → Option (List Node)
  | [] => some []
  | p :: ps => do
    let n ← inst xs p
    let ns ← instList xs ps
    return n :: ns

end

end TPat

/-- Whether the arguments have the SMT types `tys` asks for (`none`: any). -/
def tysOk : List (Option TypeNode) → List Node → Bool
  | some T :: ts, a :: as => a.checkedType == some T && tysOk ts as
  | none :: ts, _ :: as => tysOk ts as
  | _, _ => true

/-- Whether the arguments `ws` marks are well typed as elements of a set or a
sequence (Logos's `wfElem` side condition). -/
def wfOk : List Bool → List Node → Bool
  | true :: ws, a :: as =>
    (a.checkedType.any fun t => t.componentKind && t.valid) && wfOk ws as
  | false :: ws, _ :: as => wfOk ws as
  | _, _ => true

/-- `xs` with each `(p, t)` of `ts` inserted at position `p`, in order: the type
arguments of a rule among its term arguments. -/
def insertAt {α : Type} (ts : List (Nat × α)) (xs : List α) : List α :=
  ts.foldl (fun acc (p, t) => acc.take p ++ [t] ++ acc.drop p) xs

end Telos
