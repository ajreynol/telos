import Cpc.Logos
import Telos.Core.Node.SmtTypeFast

/-! Static certificates for testers and constructor case splits. -/

open Eo

namespace Telos.DtTester

def ctor (s : String) (d : DtDecl) (i : Nat) : Node := .const (.dtCons (.datatype s d) i)

def lhs (s : String) (d : DtDecl) (i : Nat) (t : Node) : Node :=
  .app (.node .APPLY_TESTER (ctor s d i)) #[t]

def splitTesters (s : String) (d : DtDecl) (t : Node) : Array Node :=
  (Array.range ((d.lookup? s).map Dt.numConstructors |>.getD 0)).map fun i => lhs s d i t

def split (s : String) (d : DtDecl) (t : Node) : Node :=
  .app (.kind .OR) (splitTesters s d t)

def splitOk (s : String) (d : DtDecl) (t m : Node) : Bool :=
  2 ≤ ((d.lookup? s).map Dt.numConstructors).getD 0 &&
    varTy (.datatype s d) == some t.smtTypeF && m.smtTypeF == .Bool

def constructor? (s : String) (d : DtDecl) (i : Nat) : Option DtCons :=
  (d.lookup? s).bind (fun dt => dt.toList[i]?)

/-- Constructor `i` applied to its selectors of `t`. -/
def instCons (s : String) (d : DtDecl) (i : Nat) (t : Node) : Node :=
  let arity := ((constructor? s d i).map (·.toList.length)).getD 0
  let args := (Array.range arity).map fun j =>
    Node.app (.node .APPLY_SELECTOR (.const (.dtSel (.datatype s d) i j))) #[t]
  .app (.node .APPLY_CONSTRUCTOR (ctor s d i)) args

def rhs (inst : Bool) (s : String) (d : DtDecl) (i : Nat) (t : Node) : Node :=
  if inst then Node.eqNode t (instCons s d i t) else Node.mkTrue

def rule (inst : Bool) : CRule := if inst then .dt_inst else .dt_collapse_tester_singleton

def ShapeOk (inst : Bool) (s : String) (d : DtDecl) (i : Nat) : Prop :=
  if inst then (constructor? s d i).isSome = true
  else (d.lookup? s).map Dt.numConstructors = some 1

def Check (inst : Bool) (s : String) (d : DtDecl) (i : Nat) (t n m : Node) : Prop :=
  ShapeOk inst s d i ∧ varTy (.datatype s d) = some t.smtTypeF ∧
    n.smtTypeF = .Bool ∧ m.smtTypeF = .Bool

instance (inst : Bool) (s : String) (d : DtDecl) (i : Nat) (t n m : Node) :
    Decidable (Check inst s d i t n m) := by
  unfold Check ShapeOk
  infer_instance

def Ok (inst : Bool) (s : String) (d : DtDecl) (i : Nat) (t n m : Node) : Prop :=
  n = lhs s d i t ∧ m = rhs inst s d i t ∧ Check inst s d i t n m

def cmds (inst : Bool) (n m : Node) : CCmdList :=
  .cons (.step (rule inst) (.cons (eqFormula n m) .nil) .nil) .nil

end Telos.DtTester
