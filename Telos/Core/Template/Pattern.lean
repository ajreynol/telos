import Cpc.Logos
import Telos.Core.Native.EvalConst

/-!
# Patterns of template rules

The two sides of a template rule (`Telos/Core/Template.lean`) are patterns over
the rule's arguments: `TPat.inst` builds them as nodes, and `TPat.term` builds
the CPC term that Logos's program writes. The two agree: the translation of
the node is the term for the translated arguments
(`TPat.toEo_inst`, `verification/TelosProofs/Core/Template.lean`).
-/

open Eo Smtm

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
    let .BitVec _ := c.smtTypeF | none
    return .app (.kind .BITVECTOR_CONCAT) cs.toArray
  | .app k ps => (instList xs ps).map fun cs => .app (.kind k) cs.toArray

def instList (xs : List Node) : List TPat → Option (List Node)
  | [] => some []
  | p :: ps => do
    let n ← inst xs p
    let ns ← instList xs ps
    return n :: ns

end

/-- `indexedEoShape` with symbolic indices, for the generated rule proofs. -/
def indexedShape : Kind → List Term → AppShape
  | .BITVECTOR_EXTRACT, [i, j] => .spine (.UOp2 .extract i j) (.exactly 1)
  | .REGEXP_REPEAT, [i] => .spine (.UOp1 .re_exp i) (.exactly 1)
  | .REGEXP_LOOP, [i, j] => .spine (.UOp2 .re_loop i j) (.exactly 1)
  | .INT_TO_BITVECTOR, [i] => .spine (.UOp1 .int_to_bv i) (.exactly 1)
  | .TUPLE_SELECT, [i] => .spine (.UOp1 .tuple_select i) (.exactly 1)
  | .TUPLE_UPDATE, [i] => .spine (.UOp1 .tuple_update i) (.exactly 2)
  | .BITVECTOR_REPEAT, [i] => .spine (.UOp1 .repeat i) (.exactly 1)
  | .BITVECTOR_ZERO_EXTEND, [i] => .spine (.UOp1 .zero_extend i) (.exactly 1)
  | .BITVECTOR_SIGN_EXTEND, [i] => .spine (.UOp1 .sign_extend i) (.exactly 1)
  | .BITVECTOR_ROTATE_LEFT, [i] => .spine (.UOp1 .rotate_left i) (.exactly 1)
  | .BITVECTOR_ROTATE_RIGHT, [i] => .spine (.UOp1 .rotate_right i) (.exactly 1)
  | _, _ => .none

mutual

/-- The CPC term of `p` for the argument terms `xs`, as `Node.toEo` writes it. -/
def term (xs : List Term) : TPat → Term
  | .var i => xs.getD i Term.Stuck
  | .const c => c.toEo
  | .indexed k is ps => (indexedShape k (termList xs is)).toEo (termList xs ps)
  | .bvConcat ps => (AppShape.rightAssocNil .concat (.const (.Binary 0 0))).toEo (termList xs ps)
  | .app k ps => k.eoShape.toEo (termList xs ps)

def termList (xs : List Term) : List TPat → List Term
  | [] => []
  | p :: ps => term xs p :: termList xs ps

end

end TPat

/-- Whether the arguments have the SMT types `tys` asks for (`none`: any). -/
def tysOk : List (Option SmtType) → List Node → Bool
  | some T :: ts, a :: as => a.smtTypeF == T && tysOk ts as
  | none :: ts, _ :: as => tysOk ts as
  | _, _ => true

/-- `tysOk` for the argument terms. -/
def TysOkT : List (Option SmtType) → List Term → Prop
  | some T :: ts, x :: xs => __smtx_typeof (__eo_to_smt x) = T ∧ TysOkT ts xs
  | none :: ts, _ :: xs => TysOkT ts xs
  | _, _ => True

/-- Whether the arguments `ws` marks are well typed as elements of a set or a
sequence (Logos's `wfElem` side condition). -/
def wfOk : List Bool → List Node → Bool
  | true :: ws, a :: as => __smtx_type_wf_component a.smtTypeF && wfOk ws as
  | false :: ws, _ :: as => wfOk ws as
  | _, _ => true

/-- `wfOk` for the argument terms. -/
def WfOkT : List Bool → List Term → Prop
  | true :: ws, x :: xs => __smtx_type_wf_component (__smtx_typeof (__eo_to_smt x)) = true ∧ WfOkT ws xs
  | false :: ws, _ :: xs => WfOkT ws xs
  | _, _ => True

/-- `[0, 1, …, k-1]`: premises `0` to `k-1`, the first on top of the state. -/
def idxList (k : Nat) : CIndexList :=
  (List.range k).foldr (fun i acc => .cons (Int.ofNat i) acc) .nil

/-- `xs` with each `(p, t)` of `ts` inserted at position `p`, in order: the type
arguments of a rule among its term arguments. -/
def insertAt {α : Type} (ts : List (Nat × α)) (xs : List α) : List α :=
  ts.foldl (fun acc (p, t) => acc.take p ++ [t] ++ acc.drop p) xs

/-- The Eunoia type `(Seq Char)`, the type argument of a template rule for strings. -/
def strTy : Term := Term.Apply (Term.UOp UserOp.Seq) (Term.UOp UserOp.Char)

/-- Argument terms as a CPC argument list. -/
def argListT : List Term → CArgList
  | [] => .nil
  | x :: xs => .cons x (argListT xs)

end Telos
