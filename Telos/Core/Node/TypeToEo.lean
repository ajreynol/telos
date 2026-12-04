import Cpc.SmtTranslate
import Telos.Core.Node.TypeNode

/-!
# The CPC terms of types

`TypeNode.toEo`: the CPC term of a type. It comes before the nodes, so that the
type a node keeps (`Node.kept`) can be that of its type's translation
(`smtTyOf`, `Telos/Core/Node/KindTy.lean`).
-/

open Eo
open Smtm
open SmtEval

namespace Telos

namespace TypeNode

mutual

def toEo : TypeNode → Term
  | .boolean => Term.Bool
  | .integer => Term.UOp UserOp.Int
  | .real => Term.UOp UserOp.Real
  | .string => Term.Apply (Term.UOp UserOp.Seq) (Term.UOp UserOp.Char)
  | .regExp => Term.UOp UserOp.RegLan
  | .bitVector w => Term.Apply (Term.UOp UserOp.BitVec) (Term.Numeral w)
  | .array i e => Term.Apply (Term.Apply (Term.UOp UserOp.Array) i.toEo) e.toEo
  | .sequence e => Term.Apply (Term.UOp UserOp.Seq) e.toEo
  | .set e => Term.Apply (Term.UOp UserOp.Set) e.toEo
  | .function a r => Term.Apply (Term.Apply Term.FunType a.toEo) r.toEo
  | .sort id => Term.USort id
  | .datatype s d => Term.DatatypeType (native_string_lit s) (DtDecl.toEo d)
  | .typeRef s => Term.DatatypeTypeRef (native_string_lit s)
  | .unitTuple => Term.UOp UserOp.UnitTuple
  | .tuple h rest => Term.Apply (Term.Apply (Term.UOp UserOp.Tuple) h.toEo) rest.toEo

def _root_.Telos.DtDecl.toEo : DtDecl → DatatypeDecl
  | .nil => .nil
  | .cons s d rest => .cons (native_string_lit s) (Dt.toEo d) (DtDecl.toEo rest)

def _root_.Telos.Dt.toEo : Dt → Datatype
  | .null => .null
  | .sum c rest => .sum (DtCons.toEo c) (Dt.toEo rest)

def _root_.Telos.DtCons.toEo : DtCons → DatatypeCons
  | .unit => .unit
  | .cons f rest => .cons (toEo f) (DtCons.toEo rest)

end

/-! The translations, from the terms the types keep (`eo`): the same
(`toEo_eq_eo`), computed once per type built. -/

mutual

theorem toEo_eq_eo : (T : TypeNode) → T.toEo = T.eo
  | .boolean | .integer | .real | .string | .regExp | .bitVector _ | .sort _ | .typeRef _
  | .unitTuple => by simp [toEo, eo]
  | .array i e => by simp [toEo, eo, toEo_eq_eo i, toEo_eq_eo e]
  | .sequence e | .set e => by simp [toEo, eo, toEo_eq_eo e]
  | .function a r => by simp [toEo, eo, toEo_eq_eo a, toEo_eq_eo r]
  | .datatype s d => by simp [toEo, eo, dtDecl_toEo_eq_eo d]
  | .tuple h r => by simp [toEo, eo, toEo_eq_eo h, toEo_eq_eo r]

theorem dtDecl_toEo_eq_eo : (d : DtDecl) → d.toEo = d.eo
  | .nil => by simp [DtDecl.toEo, DtDecl.eo]
  | .cons s d rest => by
    simp [DtDecl.toEo, DtDecl.eo, dt_toEo_eq_eo d, dtDecl_toEo_eq_eo rest]

theorem dt_toEo_eq_eo : (d : Dt) → d.toEo = d.eo
  | .null => by simp [Dt.toEo, Dt.eo]
  | .sum c rest => by simp [Dt.toEo, Dt.eo, dtCons_toEo_eq_eo c, dt_toEo_eq_eo rest]

theorem dtCons_toEo_eq_eo : (c : DtCons) → c.toEo = c.eo
  | .unit => by simp [DtCons.toEo, DtCons.eo]
  | .cons f rest => by simp [DtCons.toEo, DtCons.eo, toEo_eq_eo f, dtCons_toEo_eq_eo rest]

end

/-- `toEo`, from the term the type keeps. -/
def toEoK (T : TypeNode) : Term := T.eo

/-- `DtDecl.toEo`, from the declaration the block keeps. -/
def _root_.Telos.DtDecl.toEoK (d : DtDecl) : DatatypeDecl := d.eo

@[csimp] theorem toEo_csimp : @toEo = @toEoK := funext toEo_eq_eo

@[csimp] theorem dtDecl_toEo_csimp : @DtDecl.toEo = @DtDecl.toEoK := funext dtDecl_toEo_eq_eo

end TypeNode

end Telos
