import Cpc.Logos
import Telos.Core.Node.EoNe
import Telos.Core.Node.FastType
import Telos.Core.Node.SmtTypeFast
import Telos.Core.Theory.Quantifiers.FreeVars

/-! Native side conditions for datatype and tuple rewrites. -/

open Eo Smtm

namespace Telos.DtRewrite

open Node

inductive Rule where
  | consEq
  | consClash
  | condDeq (t a b : Node)
  | collapseSelector
  | collapseTester
  | collapseUpdater
  | updaterElim
  | tupleInst (t : Node)
  | cycle (path : List Nat)

def Rule.cpc : Rule → CRule
  | .consEq => .dt_cons_eq
  | .consClash => .dt_cons_eq_clash
  | .condDeq .. => .eq_cond_deq
  | .collapseSelector => .dt_collapse_selector
  | .collapseTester => .dt_collapse_tester
  | .collapseUpdater => .dt_collapse_updater
  | .updaterElim => .dt_updater_elim
  | .tupleInst _ => .dt_inst
  | .cycle _ => .dt_cycle

/-- A constructor application with the datatype, constructor index and fields. -/
def consApp? : Node → Option (TypeNode × Nat × Array Node)
  | .app (.node .APPLY_CONSTRUCTOR (.const (.dtCons T i))) cs => some (T, i, cs)
  | _ => none

/-- The fields of a tuple, in order. -/
def tupleElems? : Node → Option (List Node)
  | .app (.kind .TUPLE_UNIT) ⟨[]⟩ => some []
  | .app (.kind .TUPLE) ⟨[a, r]⟩ => (a :: ·) <$> tupleElems? r
  | _ => none

def mkTupleNode (es : List Node) : Node :=
  es.foldr (fun a r => mkNode .TUPLE #[a, r]) (mkNode .TUPLE_UNIT #[])

/-- Reconstruct a tuple from its projections, in field order. -/
def tupleInst (t : Node) (arity : Nat) : Node :=
  mkTupleNode ((List.range arity).map fun j : Nat => mkIndexedNode .TUPLE_SELECT #[j] #[t])

def mkAndOf : List Node → Node
  | [] => mkTrue
  | [e] => e
  | es => mkNode .AND es.toArray

def fieldEqualities (as bs : List Node) : Node :=
  mkAndOf (List.zipWith eqNode as bs)

def consEqRhs? (a b : Node) : Option Node := do
  match a, b with
  | .app (.node .APPLY_CONSTRUCTOR (.const (.dtCons T i))) as,
      .app (.node .APPLY_CONSTRUCTOR (.const (.dtCons U j))) bs =>
    if T == U && i == j && as.size == bs.size && (T.dtFields? i).isSome then
      some (fieldEqualities as.toList bs.toList)
    else none
  | _, _ =>
    let as ← tupleElems? a
    let bs ← tupleElems? b
    if as.length == bs.length then some (fieldEqualities as bs) else none

def typedAs (t : Node) (T : TypeNode) : Bool :=
  varTy T == some t.smtTypeF

def constantClash : Const → Const → Option Bool
  | .boolean a, .boolean b => some (a != b)
  | .integer a, .integer b => some (a != b)
  | .rational a, .rational b => some (a != b)
  | .bitVector w a, .bitVector v b => some (w != v || a != b)
  | .string a, .string b => some (a != b)
  | _, _ => none

/-- These nodes translate to neither literals nor constructor applications.
Ordinary built-in operators retain their heads in CPC. The two tuple
operators are constructors, and special translations need separate checks. -/
def opaqueHead : Node → Bool
  | .var .. | .boundVar .. => true
  | .app (.kind k) _ => !k.isEoOther && k != .TUPLE && k != .TUPLE_UNIT
  | .app (.node .APPLY_UF (.var ..)) cs => !cs.isEmpty
  | .app (.node .APPLY_SELECTOR (.const (.dtSel (.datatype ..) _ _))) cs => cs.size == 1
  | _ => false

def opaqueSort : TypeNode → Bool
  | .boolean | .integer | .real | .string | .bitVector _ | .datatype .. | .tuple .. | .unitTuple => true
  | _ => false

def opaqueComparison (a b : Node) : Option Bool := do
  if opaqueHead a || opaqueHead b then
    let T ← a.typeHint
    if opaqueSort T && typedAs a T && b.smtTypeF != .None then some false else none
  else none

/-- Compare literals and constructor fields. The caller supplies the
comparison for leaves of other theories. A field that cannot be
compared stops the scan before later fields. -/
def clashWith? (leaf : Node → Node → Option Bool) (a b : Node) : Option Bool :=
  if a == b then
    if a.smtTypeF == .None then none else some false
  else
    match a, b with
    | .const a, .const b => constantClash a b
    | a@(.app (.node .APPLY_CONSTRUCTOR (.const (.dtCons T i))) as),
        b@(.app (.node .APPLY_CONSTRUCTOR (.const (.dtCons U j))) bs) =>
      if T == U && typedAs a T && b.smtTypeF != .None && (T.dtFields? i).isSome && (T.dtFields? j).isSome then
        if i != j then some true
        else if as.size == bs.size then
          (as.attach.toList.zip bs.toList).foldlM
            (fun found (x, y) => if found then some true else clashWith? leaf x.1 y) false
        else none
      else none
    | a@(.app (.kind .TUPLE) ⟨[x, xs]⟩), b@(.app (.kind .TUPLE) ⟨[y, ys]⟩) => do
      let T@(.tuple ..) ← a.typeHint | none
      if typedAs a T && b.smtTypeF != .None then
        if ← clashWith? leaf x y then some true else clashWith? leaf xs ys
      else none
    | _, _ => leaf a b
termination_by sizeOf a
decreasing_by
  all_goals first
    | (have hs := Array.sizeOf_lt_of_mem x.2; simp [Node.app.sizeOf_spec]; omega)
    | (simp [Node.app.sizeOf_spec]; omega)

def clash? : Node → Node → Option Bool := clashWith? opaqueComparison

def tupleSort? (t : Node) : Option (TypeNode × List TypeNode) := do
  let T ← t.typeHint
  let fs ← T.tupleFields?
  if typedAs t T then some (T, fs) else none

def collapseSelectorRhs? : Node → Option Node
  | .app (.node .APPLY_SELECTOR (.const (.dtSel T i j))) ⟨[t]⟩ => do
    let (U, k, cs) ← consApp? t
    let fs ← T.dtFields? i
    if U == T && k == i && typedAs t T && j < fs.length then cs[j]? else none
  | .app (.indexed .TUPLE_SELECT ⟨[j]⟩) ⟨[t]⟩ => do
    let (_, fs) ← tupleSort? t
    let cs ← tupleElems? t
    if 0 ≤ j && j.toNat < fs.length then cs[j.toNat]? else none
  | _ => none

def collapseTesterRhs? : Node → Option Node
  | .app (.node .APPLY_TESTER (.const (.dtCons T i))) ⟨[t]⟩ => do
    let (U, k, _) ← consApp? t
    if U == T && typedAs t T && (T.dtFields? i).isSome && (T.dtFields? k).isSome then
      some (mkBool (i == k))
    else none
  | _ => none

def collapseUpdaterRhs? : Node → Option Node
  | .app (.node .APPLY_UPDATER (.const (.dtSel T i j))) ⟨[t, u]⟩ => do
    let (U, k, cs) ← consApp? t
    let fs ← T.dtFields? i
    let gs ← T.dtFields? k
    if U == T && typedAs t T && j < fs.length && cs.size == gs.length then
      if k == i then some (.app (.node .APPLY_CONSTRUCTOR (.const (.dtCons T i))) (cs.set! j u)) else some t
    else none
  | .app (.indexed .TUPLE_UPDATE ⟨[j]⟩) ⟨[t, u]⟩ => do
    let cs ← tupleElems? t
    if 0 ≤ j && j.toNat < cs.length then some (mkTupleNode (cs.set j.toNat u)) else none
  | _ => none

def updateFields (count j : Nat) (u : Node) (select : Nat → Node) : List Node :=
  (List.range count).map fun i => if i == j then u else select i

def updaterElimRhs? : Node → Option Node
  | .app (.node .APPLY_UPDATER (.const (.dtSel T i j))) ⟨[t, u]⟩ => do
    let fs ← T.dtFields? i
    if typedAs t T && j < fs.length then
      let c := Node.const (.dtCons T i)
      let cs := updateFields fs.length j u (fun k => .app (.node .APPLY_SELECTOR (.const (.dtSel T i k))) #[t])
      some (iteNode (.app (.node .APPLY_TESTER c) #[t]) (.app (.node .APPLY_CONSTRUCTOR c) cs.toArray) t)
    else none
  | .app (.indexed .TUPLE_UPDATE ⟨[j]⟩) ⟨[t, u]⟩ => do
    let (_, fs) ← tupleSort? t
    if 0 ≤ j && j.toNat < fs.length then
      some (mkTupleNode (updateFields fs.length j.toNat u (fun k => mkIndexedNode .TUPLE_SELECT #[k] #[t])))
    else none
  | _ => none

def consEqOk : Node → Node → Bool
  | .app (.kind .EQUAL) ⟨[a, b]⟩, m => consEqRhs? a b == some m
  | _, _ => false

def consClashOk : Node → Node → Bool
  | .app (.kind .EQUAL) ⟨[a, b]⟩, m => m == mkFalse && clash? a b == some true
  | _, _ => false

/-- One edge of a constructor path. Tuples use their binary node shape. -/
def cycleField? (j : Nat) : Node → Option Node
  | .app (.node .APPLY_CONSTRUCTOR (.const (.dtCons T@(.datatype ..) i))) cs =>
    if (T.dtFields? i).isSome then cs[j]? else none
  | .app (.kind .TUPLE) ⟨[x, xs]⟩ => #[x, xs][j]?
  | _ => none

def followCycle? : List Nat → Node → Option Node
  | [], t => some t
  | j :: js, t => (cycleField? j t).bind (followCycle? js)

/-- The left side occurs strictly below the right side through constructors.
The cached scan also checks the shapes of siblings the CPC search may visit. -/
def cycleOk (path : List Nat) : Node → Node → Bool
  | .app (.kind .EQUAL) ⟨[s, t]⟩, m =>
    m == mkFalse && !path.isEmpty && followCycle? path t == some s && QuantFreeVars.check {} t
  | _, _ => false

def condDeqLhs (t a b : Node) : Node := eqNode (eqNode t a) (eqNode t b)

def condDeqRhs (t a b : Node) : Node := andNode (notNode (eqNode t a)) (notNode (eqNode t b))

def shapeOk : Rule → Node → Node → Bool
  | .consEq => consEqOk
  | .consClash => consClashOk
  | .condDeq t a b => fun n m =>
    n == condDeqLhs t a b && m == condDeqRhs t a b && t.smtTypeF != .None &&
      clash? a b == some true && (eqNode (eqNode a b) mkFalse).smtTypeF == .Bool
  | .collapseSelector => fun n m => collapseSelectorRhs? n == some m
  | .collapseTester => fun n m => collapseTesterRhs? n == some m
  | .collapseUpdater => fun n m => collapseUpdaterRhs? n == some m
  | .updaterElim => fun n m => updaterElimRhs? n == some m
  | .tupleInst t => fun n m =>
    match tupleSort? t with
    | some (_, fs) => n == mkTrue && m == eqNode t (tupleInst t fs.length)
    | none => false
  | .cycle path => cycleOk path

def check (r : Rule) (n m : Node) : Bool :=
  shapeOk r n m && (eqNode n m).smtTypeF == .Bool

def Ok (r : Rule) (n m : Node) : Prop := check r n m = true

def cmds (r : Rule) (n m : Node) : CCmdList :=
  match r with
  | .condDeq t a b =>
    .cons (.step .dt_cons_eq_clash (.cons (eqFormula (eqNode a b) mkFalse) .nil) .nil)
      (.cons (.step .eq_cond_deq (.cons t.toEo (.cons a.toEo (.cons b.toEo .nil))) (.cons 0 .nil)) .nil)
  | _ => .cons (.step r.cpc (.cons (eqFormula n m) .nil) .nil) .nil

end Telos.DtRewrite
