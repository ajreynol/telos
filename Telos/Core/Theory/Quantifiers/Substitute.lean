import Telos.Core.Theory.Quantifiers.FreeVars

/-! A checked single-variable substitution on nodes. The layout preserves the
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

structure Layout (n : Node) where
  children : List {c : Node // sizeOf c < sizeOf n}
  rebuild : List Node → Option Node

def fixed (n : Node) : Layout n := ⟨[], fun _ => some n⟩

def binderParts (cs : List Node) : Option (Array Node × Node × List Node) :=
  match cs with
  | .app (.kind .BOUND_VAR_LIST) vs :: body :: rest => some (vs, body, rest)
  | _ => none

def layout (x : BinderKey) (t : Node) : (n : Node) → Option (Layout n)
  | n@(.boundVar ..) => some ⟨[], fun _ => some (if binderKey n == x then t else n)⟩
  | .var name ty => some (fixed (.var name ty))
  | .const c => if constOk c then some (fixed (.const c)) else none
  | .skolem id cs =>
    if id == .QUANTIFIERS_SKOLEMIZE then
      if QuantFreeVars.check {} (.skolem id cs) then some (fixed (.skolem id cs)) else none
    else
      some ⟨skolemChildren id cs, fun ds =>
        if compatible id.eoShape cs ds.toArray then some (.skolem id ds.toArray) else none⟩
  | .app (.kind k) cs =>
    if k == .FORALL || k == .EXISTS then do
      let (vs, _, rest) ← binderParts cs.toList
      let vars := Std.HashSet.ofList (vs.toList.map binderKey)
      if rest.length ≤ 1 && vs.toList.all isBoundVar && !vars.contains x && QuantFreeVars.check vars t then
        some ⟨(appChildren (.kind k) cs).drop 1 |>.take 1,
          fun
            | [b] => some (.app (.kind k) ⟨.app (.kind .BOUND_VAR_LIST) vs :: b :: rest⟩)
            | _ => none⟩
      else none
    else
      some ⟨appChildren (.kind k) cs, fun ds =>
        if compatible k.eoShape cs ds.toArray then some (.app (.kind k) ds.toArray) else none⟩
  | .app (.indexed k is) cs =>
    let shape := indexedEoShape k is.toList
    some ⟨appChildren (.indexed k is) cs, fun ds =>
      if compatible shape cs ds.toArray then some (.app (.indexed k is) ds.toArray) else none⟩
  | .app (.node k f) cs =>
    if nodeOpOk k f cs.size then
      some ⟨⟨f, by simp [Node.app.sizeOf_spec, Op.node.sizeOf_spec]; omega⟩ :: appChildren (.node k f) cs,
        fun
          | g :: ds => if g == f then some (.app (.node k f) ds.toArray) else none
          | [] => none⟩
    else none

def run (x : BinderKey) (t n : Node) : Option Node := do
  let p ← layout x t n
  let cs ← p.children.mapM fun c => run x t c.1
  p.rebuild cs
termination_by sizeOf n
decreasing_by exact c.2

private abbrev Cache (x : BinderKey) (t : Node) := PtrMemo (run x t)
private abbrev Result (x : BinderKey) (t n : Node) := {r // r = run x t n}
private instance (x : BinderKey) (t n : Node) : Inhabited (Result x t n) := ⟨⟨_, rfl⟩⟩

private abbrev ChildResult (x : BinderKey) (t n : Node) (cs : List {c : Node // sizeOf c < sizeOf n}) :=
  {r // r = cs.mapM fun c => run x t c.1}
private instance (x : BinderKey) (t n : Node) (cs : List {c : Node // sizeOf c < sizeOf n}) :
    Inhabited (ChildResult x t n cs) := ⟨⟨_, rfl⟩⟩

private partial def runM (x : BinderKey) (t n : Node) : StateM (Cache x t) (Result x t n) :=
  PtrMemo.memo id (fun c f => f c) n (Node.same n) fun _ => do
    match h : layout x t n with
    | none => pure ⟨none, by rw [run, h]; rfl⟩
    | some p =>
      let rec visit : (cs : List {c : Node // sizeOf c < sizeOf n}) →
          StateM (Cache x t) (ChildResult x t n cs)
        | [] => pure ⟨some [], rfl⟩
        | c :: cs => do
          let ⟨r, hr⟩ ← runM x t c.1
          match he : r with
          | none => pure ⟨none, by rw [List.mapM_cons, ← hr, he]; rfl⟩
          | some v =>
            let ⟨rs, hrs⟩ ← visit cs
            pure ⟨rs.map (v :: ·), by rw [List.mapM_cons, ← hr, he, ← hrs]; cases rs <;> rfl⟩
      let ⟨cs, hc⟩ ← visit p.children
      pure ⟨cs.bind p.rebuild, by rw [run, h, hc]; rfl⟩

private def runCached (x : BinderKey) (t n : Node) : Option Node :=
  ((runM x t n).run' {}).1

@[csimp] private theorem run_csimp : @run = @runCached :=
  funext fun x => funext fun t => funext fun n => ((runM x t n).run' {}).2.symm

end Telos.QuantSubstitute
