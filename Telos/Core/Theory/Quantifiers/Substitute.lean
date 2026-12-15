import Telos.Core.Theory.Quantifiers.FreeVars

/-! Checked simultaneous substitution on nodes. The layout preserves the
types of implicit list terminators and checks for capture at each binder. -/

namespace Telos.QuantSubstitute

open Eo Smtm Node QuantFreeVars

def firstType (cs : Array Node) : SmtType :=
  (cs[0]?.map smtTypeF).getD .None

def compatible (shape : AppShape) (cs ds : Array Node) : Bool :=
  shapeOk cs shape && shapeOk ds shape &&
    match shape with
    | .rightAssocNil _ .typed | .typedList _ => firstType cs == firstType ds
    | _ => true

abbrev Bindings := List (BinderKey × Node)

structure Substitution where
  terms : List Node
  lookup : Std.HashMap BinderKey Node
  /-- In a renaming the binder declarations change along with their uses. -/
  rename : Bool

/-- CPC uses the first binding of a repeated variable. -/
def Substitution.ofList (bs : Bindings) (rename : Bool := false) : Substitution :=
  ⟨bs.map Prod.snd, bs.foldr (fun (v, t) m => m.insert v t) {}, rename⟩

def Substitution.replace (σ : Substitution) (bound : List BinderKey) (n : Node) : Node :=
  let key := binderKey n
  if bound.contains key then n else σ.lookup[key]?.getD n

structure Layout (n : Node) where
  children : List {c : Node // sizeOf c < sizeOf n}
  rebuild : List Node → Option Node
  binders : List BinderKey

def fixed (n : Node) : Layout n := ⟨[], fun _ => some n, []⟩

def binderParts (cs : List Node) : Option (Array Node × Node × List Node) :=
  match cs with
  | .app (.kind .BOUND_VAR_LIST) vs :: body :: rest => some (vs, body, rest)
  | _ => none

def layout (σ : Substitution) (bound : List BinderKey) : (n : Node) → Option (Layout n)
  | n@(.boundVar ..) => some ⟨[], fun _ => some (σ.replace bound n), []⟩
  | .var name ty => some (fixed (.var name ty))
  | .const c => if constOk c then some (fixed (.const c)) else none
  | .skolem id cs =>
    if id == .QUANTIFIERS_SKOLEMIZE || id == .RE_UNFOLD_POS_COMPONENT then
      if QuantFreeVars.check {} (.skolem id cs) then some (fixed (.skolem id cs)) else none
    else
      some ⟨skolemChildren id cs, fun ds =>
        if compatible id.eoShape cs ds.toArray then some (.skolem id ds.toArray) else none, []⟩
  | .app (.kind k) cs =>
    if k == .FORALL || k == .EXISTS then do
      let (vs, _, rest) ← binderParts cs.toList
      let binders := vs.toList.map binderKey
      let vars := Std.HashSet.ofList binders
      if rest.length ≤ 1 && vs.toList.all isBoundVar && σ.terms.all (QuantFreeVars.check vars) then
        let ws := if σ.rename then vs.map (σ.replace bound) else vs
        some ⟨(appChildren (.kind k) cs).drop 1 |>.take 1,
          fun
            | [b] => some (.app (.kind k) ⟨.app (.kind .BOUND_VAR_LIST) ws :: b :: rest⟩)
            | _ => none, if σ.rename then [] else binders⟩
      else none
    else
      some ⟨appChildren (.kind k) cs, fun ds =>
        if compatible k.eoShape cs ds.toArray then some (.app (.kind k) ds.toArray) else none, []⟩
  | .app (.indexed k is) cs =>
    let shape := indexedEoShape k is.toList
    some ⟨appChildren (.indexed k is) cs, fun ds =>
      if compatible shape cs ds.toArray then some (.app (.indexed k is) ds.toArray) else none, []⟩
  | .app (.node k f) cs =>
    if nodeOpOk k f cs.size then
      some ⟨⟨f, by simp [Node.app.sizeOf_spec, Op.node.sizeOf_spec]; omega⟩ :: appChildren (.node k f) cs,
        fun
          | g :: ds => if g == f then some (.app (.node k f) ds.toArray) else none
          | [] => none, []⟩
    else none

def runIn (σ : Substitution) (bound : List BinderKey) (n : Node) : Option Node := do
  let p ← layout σ bound n
  let cs ← p.children.mapM fun c => runIn σ (p.binders ++ bound) c.1
  p.rebuild cs
termination_by sizeOf n
decreasing_by exact c.2

private abbrev Cache (σ : Substitution) (bound : List BinderKey) := PtrMemo (runIn σ bound)
private abbrev Result (σ : Substitution) (bound : List BinderKey) (n : Node) :=
  {r // r = runIn σ bound n}
private instance (σ : Substitution) (bound : List BinderKey) (n : Node) :
    Inhabited (Result σ bound n) := ⟨⟨_, rfl⟩⟩

private abbrev ChildResult (σ : Substitution) (bound : List BinderKey) (p : Layout n)
    (cs : List {c : Node // sizeOf c < sizeOf n}) :=
  {r // r = cs.mapM fun c => runIn σ (p.binders ++ bound) c.1}
private instance (σ : Substitution) (bound : List BinderKey) (p : Layout n)
    (cs : List {c : Node // sizeOf c < sizeOf n}) : Inhabited (ChildResult σ bound p cs) :=
  ⟨⟨_, rfl⟩⟩

private partial def runM (σ : Substitution) (bound : List BinderKey) (n : Node) :
    StateM (Cache σ bound) (Result σ bound n) :=
  PtrMemo.memo id (fun c f => f c) n (Node.same n) fun _ => do
    match h : layout σ bound n with
    | none => pure ⟨none, by rw [runIn, h]; rfl⟩
    | some p =>
      let childBound := p.binders ++ bound
      let visitChild (c : Node) : StateM (Cache σ bound) (Result σ childBound c) := do
        if hb : p.binders = [] then
          let ⟨r, hr⟩ ← runM σ bound c
          pure ⟨r, by simpa only [childBound, hb, List.nil_append] using hr⟩
        else
          pure ((runM σ childBound c).run' {})
      let rec visit : (cs : List {c : Node // sizeOf c < sizeOf n}) →
          StateM (Cache σ bound) (ChildResult σ bound p cs)
        | [] => pure ⟨some [], rfl⟩
        | c :: cs => do
          let ⟨r, hr⟩ ← visitChild c.1
          match he : r with
          | none => pure ⟨none, by rw [List.mapM_cons, ← hr, he]; rfl⟩
          | some v =>
            let ⟨rs, hrs⟩ ← visit cs
            pure ⟨rs.map (v :: ·), by rw [List.mapM_cons, ← hr, he, ← hrs]; cases rs <;> rfl⟩
      let ⟨cs, hc⟩ ← visit p.children
      pure ⟨cs.bind p.rebuild, by rw [runIn, h, hc]; rfl⟩

private def runCached (σ : Substitution) (bound : List BinderKey) (n : Node) : Option Node :=
  ((runM σ bound n).run' {}).1

@[csimp] private theorem runIn_csimp : @runIn = @runCached :=
  funext fun σ => funext fun bound => funext fun n => ((runM σ bound n).run' {}).2.symm

def runMany (bs : Bindings) (n : Node) (rename : Bool := false) : Option Node :=
  runIn (Substitution.ofList bs rename) [] n

def run (x : BinderKey) (t n : Node) : Option Node :=
  runMany [(x, t)] n

end Telos.QuantSubstitute
