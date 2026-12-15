import Cpc.Logos
import Telos.Core.Node.Key
import Telos.Core.Node.SmtTypeFast
import Telos.Core.Theory.Quantifiers.Substitute

/-! Native side conditions for quantifier rewrites. -/

open Eo Smtm

namespace Telos.QuantRewrite

open Node

inductive Rule where
  | patterns
  | existsElim
  | varReordering
  | miniscopeAnd
  | mergePrenex
  | splitPrenex
  | unusedVars
  | miniscopeIte
  | miniscopeOr
  | varElimEq
  | dtSplit

def Rule.cpc : Rule → CRule
  | .patterns => .refl
  | .existsElim => .exists_elim
  | .varReordering => .quant_var_reordering
  | .miniscopeAnd => .quant_miniscope_and
  | .mergePrenex | .splitPrenex => .quant_merge_prenex
  | .unusedVars => .quant_unused_vars
  | .miniscopeIte => .quant_miniscope_ite
  | .miniscopeOr => .quant_miniscope_or
  | .varElimEq => .quant_var_elim_eq
  | .dtSplit => .quant_dt_split

export QuantFreeVars (isBoundVar)

/-- CPC omits the optional third argument of a quantifier. -/
def patternFreeArgs : Op → List Node → List Node
  | .kind .FORALL, [vs, body, _] | .kind .EXISTS, [vs, body, _] => [vs, body]
  | _, cs => cs

theorem patternFreeArgs_subset (op : Op) (cs : List Node) : patternFreeArgs op cs ⊆ cs := by
  unfold patternFreeArgs
  split <;> simp

/-- Drop the annotations of nested quantifiers, leaving skolems untouched. -/
def dropPatterns : Node → Node
  | .app op ⟨cs⟩ => .app op ⟨(patternFreeArgs op cs).attach.map fun c => dropPatterns c.1⟩
  | n => n
termination_by n => sizeOf n
decreasing_by
  have h := List.sizeOf_lt_of_mem (patternFreeArgs_subset op cs c.2)
  simp [Node.app.sizeOf_spec]
  omega

theorem dropPatterns_app (op : Op) (cs : List Node) :
    dropPatterns (.app op ⟨cs⟩) = .app op ⟨(patternFreeArgs op cs).map dropPatterns⟩ := by
  rw [dropPatterns]
  simp

private instance (n : Node) : Inhabited {m // m = dropPatterns n} := ⟨⟨_, rfl⟩⟩
private instance (cs : List Node) : Inhabited {ds // ds = cs.map dropPatterns} := ⟨⟨_, rfl⟩⟩

private partial def dropPatternsM (n : Node) : StateM (PtrMemo dropPatterns) {m // m = dropPatterns n} :=
  PtrMemo.memo id (fun m f => f m) n (Node.same n) fun _ => do
    match h : n with
    | .app op ⟨cs⟩ =>
      let rec visit : (xs : List Node) → StateM (PtrMemo dropPatterns) {ys // ys = xs.map dropPatterns}
        | [] => pure ⟨[], rfl⟩
        | x :: xs => do
          let ⟨y, hy⟩ ← dropPatternsM x
          let ⟨ys, hys⟩ ← visit xs
          pure ⟨y :: ys, by rw [hy, hys, List.map_cons]⟩
      let ⟨ds, hd⟩ ← visit (patternFreeArgs op cs)
      pure ⟨.app op ⟨ds⟩, by rw [hd, h, dropPatterns_app]⟩
    | .skolem .. | .const .. | .var .. | .boundVar .. => pure ⟨n, by simp [h, dropPatterns]⟩

private def dropPatternsCached (n : Node) : Node := ((dropPatternsM n).run' {}).1

@[csimp] private theorem dropPatterns_csimp : @dropPatterns = @dropPatternsCached :=
  funext fun n => ((dropPatternsM n).run' {}).2.symm

def sameModuloPatterns (n m : Node) : Bool :=
  n == m || dropPatterns n == dropPatterns m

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
  | .app (.kind .FORALL) ⟨.app (.kind .BOUND_VAR_LIST) xs :: body :: pats⟩,
      .app (.kind .FORALL) ⟨.app (.kind .BOUND_VAR_LIST) ys :: other :: pats'⟩ =>
    pats.length ≤ 1 && pats'.length ≤ 1 &&
      body == other && body.smtTypeF == .Bool && xs.toList.all isBoundVar &&
      sameBinders xs.toList ys.toList
  | _, _ => false

def miniscopeAndOk : Node → Node → Bool
  | .app (.kind .FORALL) ⟨[.app (.kind .BOUND_VAR_LIST) vs,
      .app (.kind .AND) cs]⟩, m =>
    2 ≤ cs.size && m == mkNode .AND (cs.map (forallNode vs))
  | _, _ => false

/-- A nullary constructor application translates to its operator. Follow it
when checking the head of a binary application. -/
def hasBinaryHead (k : Kind) : Node → Bool
  | .app (.kind j) _ => j == k
  | .app (.node .APPLY_CONSTRUCTOR f) cs => cs.isEmpty && hasBinaryHead k f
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
      !vs.isEmpty && !hasBinaryHead k body && body.smtTypeF == .Bool &&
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

def binderSet (xs : List Node) : Std.HashSet QuantFreeVars.BinderKey :=
  Std.HashSet.ofList (xs.map QuantFreeVars.binderKey)

def miniscopeIteOk : Node → Node → Bool
  | .app (.kind .FORALL) ⟨[.app (.kind .BOUND_VAR_LIST) vs, .app (.kind .ITE) ⟨[a, t, e]⟩]⟩, m =>
    m == iteNode a (forallNode vs t) (forallNode vs e) &&
      vs.toList.all isBoundVar && t.smtTypeF == .Bool && e.smtTypeF == .Bool &&
      QuantFreeVars.check (binderSet vs.toList) a
  | _, _ => false

def scopedDisjunct (f : Node) (vs : List Node) : Node :=
  if vs.isEmpty then f else forallNode vs.toArray f

/-- Match each disjunct to its original body and record the binders assigned
to it. Original disjuncts that are themselves quantifiers can remain bare. -/
def orGroup (f g : Node) : Option (List Node) :=
  if f == g then some [] else
    match g with
    | .app (.kind .FORALL) ⟨[.app (.kind .BOUND_VAR_LIST) vs, b]⟩ =>
      if b == f && !vs.isEmpty then some vs.toList else none
    | _ => none

def orGroups : List Node → List Node → Option (List (Node × List Node))
  | [], [] => some []
  | f :: fs, g :: gs => do
    let vs ← orGroup f g
    return (f, vs) :: (← orGroups fs gs)
  | _, _ => none

def miniscopeOrOk : Node → Node → Bool
  | .app (.kind .FORALL) ⟨[.app (.kind .BOUND_VAR_LIST) vs, .app (.kind .OR) fs]⟩,
      .app (.kind .OR) gs =>
    2 ≤ fs.size && 2 ≤ gs.size && vs.toList.all isBoundVar &&
      distinctBinders (vs.toList.map QuantFreeVars.binderKey) {} &&
      match orGroups fs.toList gs.toList with
      | some groups =>
        let vars := binderSet vs.toList
        vs.toList == groups.flatMap Prod.snd &&
          groups.all (fun (f, localVars) => QuantFreeVars.checkExcept vars (binderSet localVars) f)
      | none => false
  | _, _ => false

def disjunction : List Node → Node
  | [] => mkFalse
  | [f] => f
  | f :: g :: fs => mkNode .OR (f :: g :: fs).toArray

def varElimLitOk (x lit body m : Node) : Bool :=
  match lit with
  | .app (.kind .NOT) ⟨[.app (.kind .EQUAL) ⟨[v, t]⟩]⟩ =>
    x == v && isBoundVar x && QuantFreeVars.check (binderSet [x]) t &&
      QuantSubstitute.run (QuantFreeVars.binderKey x) t body == some m
  | _ => false

def varElimEqOk : Node → Node → Bool
  | .app (.kind .FORALL) ⟨.app (.kind .BOUND_VAR_LIST) ⟨[x]⟩ :: body :: rest⟩, m =>
    rest.length ≤ 1 &&
      match body with
      | .app (.kind .OR) ⟨lit :: f :: fs⟩ => varElimLitOk x lit (disjunction (f :: fs)) m
      | _ => varElimLitOk x body mkFalse m
  | _, _ => false

def boundSort : Node → Option TypeNode
  | .boundVar _ t => some t
  | _ => none

def splitConstructor (T : TypeNode) (i : Nat) (args : List Node) : Node :=
  .app (.node .APPLY_CONSTRUCTOR (.const (.dtCons T i))) args.toArray

def splitBranchBodyOk (T : TypeNode) (i : Nat) (x body : Node) (args : List Node) (m : Node) : Bool :=
  let constructor := splitConstructor T i args
  QuantFreeVars.check (binderSet args) body && QuantFreeVars.check {} constructor &&
    QuantSubstitute.run (QuantFreeVars.binderKey x) constructor body == some m

def splitBranchOk (T : TypeNode) (i : Nat) (x body : Node) (ys : List Node) (fields : List TypeNode)
    (m : Node) : Bool :=
  if ys.isEmpty && fields.isEmpty then
    !hasBinaryHead .FORALL m && splitBranchBodyOk T i x body [] m
  else
    match m with
    | .app (.kind .FORALL) ⟨.app (.kind .BOUND_VAR_LIST) vs :: b :: rest⟩ =>
      let args := vs.toList.drop ys.length
      rest.length ≤ 1 && vs.toList.take ys.length == ys &&
        args.mapM boundSort == some fields &&
        distinctBinders (vs.toList.map QuantFreeVars.binderKey) {} &&
        splitBranchBodyOk T i x body args b
    | _ => false

def splitBranchesOk (s : String) (d : DtDecl) (x body : Node) (ys : List Node) :
    Nat → List DtCons → List Node → Bool
  | _, [], [] => true
  | i, c :: cs, m :: ms =>
    splitBranchOk (.datatype s d) i x body ys (c.toList.map (TypeNode.resolveIn d)) m &&
      splitBranchesOk s d x body ys (i + 1) cs ms
  | _, _, _ => false

def dtSplitOk : Node → Node → Bool
  | .app (.kind .FORALL) ⟨.app (.kind .BOUND_VAR_LIST) ⟨(.boundVar name (.datatype s d)) :: ys⟩ :: body :: rest⟩, m =>
    rest.length ≤ 1 && ys.all isBoundVar &&
    match d.lookup? s with
    | some dt =>
      let x := .boundVar name (.datatype s d)
      match dt.toList with
      | [c] =>
        !hasBinaryHead .AND m && splitBranchOk (.datatype s d) 0 x body ys
          (c.toList.map (TypeNode.resolveIn d)) m
      | c :: c' :: cs =>
        match m with
        | .app (.kind .AND) ⟨b :: b' :: bs⟩ =>
          splitBranchesOk s d x body ys 0 (c :: c' :: cs) (b :: b' :: bs)
        | _ => false
      | [] => false
    | none => false
  | _, _ => false

def shapeOk : Rule → Node → Node → Bool
  | .patterns => sameModuloPatterns
  | .existsElim => existsElimOk
  | .varReordering => varReorderingOk
  | .miniscopeAnd => miniscopeAndOk
  | .mergePrenex => mergePrenexOk
  | .splitPrenex => fun n m => mergePrenexOk m n
  | .unusedVars => unusedVarsOk
  | .miniscopeIte => miniscopeIteOk
  | .miniscopeOr => miniscopeOrOk
  | .varElimEq => varElimEqOk
  | .dtSplit => dtSplitOk

def check (r : Rule) (n m : Node) : Bool :=
  shapeOk r n m && (eqNode n m).smtTypeF == .Bool

def Ok (r : Rule) (n m : Node) : Prop := check r n m = true

def cmds (r : Rule) (n m : Node) : CCmdList :=
  match r with
  | .patterns => .cons (.step .refl (.cons n.toEo .nil) .nil) .nil
  | .splitPrenex =>
    .cons (.step .quant_merge_prenex (.cons (eqFormula m n) .nil) .nil)
      (.cons (.step .symm .nil (.cons 0 .nil)) .nil)
  | r => .cons (.step r.cpc (.cons (eqFormula n m) .nil) .nil) .nil

end Telos.QuantRewrite
