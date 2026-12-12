import Cpc.Logos
import Telos.Core.Node.Key
import Telos.Core.Node.SmtTypeFast
import Telos.Core.Theory.Quantifiers.FreeVars

/-! Native side conditions for quantifier rewrites. -/

open Eo Smtm

namespace Telos.QuantRewrite

open Node

inductive Rule where
  | existsElim
  | varReordering
  | miniscopeAnd
  | mergePrenex
  | splitPrenex
  | unusedVars

def Rule.cpc : Rule → CRule
  | .existsElim => .exists_elim
  | .varReordering => .quant_var_reordering
  | .miniscopeAnd => .quant_miniscope_and
  | .mergePrenex | .splitPrenex => .quant_merge_prenex
  | .unusedVars => .quant_unused_vars

export QuantFreeVars (isBoundVar)

/-- Count binder occurrences, including repeated binders. -/
def counts : List Node → Std.HashMap Key Nat
  | [] => {}
  | v :: vs =>
    let m := counts vs
    m.insert ⟨v⟩ (m.getD ⟨v⟩ 0 + 1)

/-- The lists contain the same binders with the same multiplicities. -/
def sameBinders (xs ys : List Node) : Bool :=
  let a := counts xs
  let b := counts ys
  let same := fun v => a.getD ⟨v⟩ 0 == b.getD ⟨v⟩ 0
  xs.all same && ys.all same

def existsElimOk : Node → Node → Bool
  | .app (.kind .EXISTS) ⟨[.app (.kind .BOUND_VAR_LIST) vs, body]⟩, m =>
    body.smtTypeF == .Bool && m == notNode (forallNode vs (notNode body))
  | _, _ => false

def varReorderingOk : Node → Node → Bool
  | .app (.kind .FORALL) ⟨[.app (.kind .BOUND_VAR_LIST) xs, body]⟩,
      .app (.kind .FORALL) ⟨[.app (.kind .BOUND_VAR_LIST) ys, other]⟩ =>
    body == other && body.smtTypeF == .Bool && xs.toList.all isBoundVar &&
      sameBinders xs.toList ys.toList
  | _, _ => false

def miniscopeAndOk : Node → Node → Bool
  | .app (.kind .FORALL) ⟨[.app (.kind .BOUND_VAR_LIST) vs,
      .app (.kind .AND) cs]⟩, m =>
    2 ≤ cs.size && m == mkNode .AND (cs.map (forallNode vs))
  | _, _ => false

/-- A nullary constructor application translates to its operator. Follow it
when checking whether a node can translate to a quantifier at the root. -/
def hasBinderHead (k : Kind) : Node → Bool
  | .app (.kind j) _ => j == k
  | .app (.node .APPLY_CONSTRUCTOR f) cs => cs.isEmpty && hasBinderHead k f
  | _ => false

/-- Collect the binders of the maximal nest of quantifiers of kind `k`.
Pattern lists do not enter the CPC term. -/
def mergeBinders (k : Kind) : Node → List Node × Node
  | n@(.app (.kind j) ⟨.app (.kind .BOUND_VAR_LIST) vs :: body :: rest⟩) =>
    if j == k && rest.length ≤ 1 then
      let (ws, b) := mergeBinders k body
      (vs.toList ++ ws, b)
    else ([], n)
  | n => ([], n)

def mergePrenexOk : Node → Node → Bool
  | n@(.app (.kind k) _), m =>
    (k == .FORALL || k == .EXISTS) &&
      let (vs, body) := mergeBinders k n
      !vs.isEmpty && !hasBinderHead k body && body.smtTypeF == .Bool &&
        m == mkNode k #[mkNode .BOUND_VAR_LIST vs.toArray, body]
  | _, _ => false

def distinctBinders : List QuantFreeVars.BinderKey → Std.HashSet QuantFreeVars.BinderKey → Bool
  | [], _ => true
  | x :: xs, seen => !seen.contains x && distinctBinders xs (seen.insert x)

def removedBinders (xs ys : List Node) : Std.HashSet QuantFreeVars.BinderKey :=
  let kept := Std.HashSet.ofList (ys.map Key.mk)
  Std.HashSet.ofList ((xs.filter fun v => !kept.contains ⟨v⟩).map QuantFreeVars.binderKey)

/-- The retained binders occur in the original list, and the dropped binders
do not occur in the body. -/
def unusedBindersOk (xs ys : List Node) (body : Node) : Bool :=
  let original := Std.HashSet.ofList (xs.map Key.mk)
  xs.all isBoundVar && ys.all (fun v => original.contains ⟨v⟩) &&
    distinctBinders (ys.map QuantFreeVars.binderKey) {} &&
      QuantFreeVars.check (removedBinders xs ys) body

def unusedVarsOk : Node → Node → Bool
  | .app (.kind k) ⟨[.app (.kind .BOUND_VAR_LIST) xs, body]⟩, m =>
    (k == .FORALL || k == .EXISTS) &&
      if m == body then unusedBindersOk xs.toList [] body
      else match m with
        | .app (.kind j) ⟨[.app (.kind .BOUND_VAR_LIST) ys, other]⟩ =>
          j == k && other == body && unusedBindersOk xs.toList ys.toList body
        | _ => false
  | _, _ => false

def shapeOk : Rule → Node → Node → Bool
  | .existsElim => existsElimOk
  | .varReordering => varReorderingOk
  | .miniscopeAnd => miniscopeAndOk
  | .mergePrenex => mergePrenexOk
  | .splitPrenex => fun n m => mergePrenexOk m n
  | .unusedVars => unusedVarsOk

def check (r : Rule) (n m : Node) : Bool :=
  shapeOk r n m && (eqNode n m).smtTypeF == .Bool

def Ok (r : Rule) (n m : Node) : Prop := check r n m = true

def cmds (r : Rule) (n m : Node) : CCmdList :=
  match r with
  | .splitPrenex =>
    .cons (.step .quant_merge_prenex (.cons (eqFormula m n) .nil) .nil)
      (.cons (.step .symm .nil (.cons 0 .nil)) .nil)
  | r => .cons (.step r.cpc (.cons (eqFormula n m) .nil) .nil) .nil

end Telos.QuantRewrite
