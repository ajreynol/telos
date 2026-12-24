import Telos.Frontend.Elab
import Telos.Rewriter.Rewrite

/-!
# The node ids of a script with definitions

telos expands a `define-fun` where it is used, while the script is read
(`Elab.lean`). cvc5 does so after the script is parsed, so that the terms with a
defined symbol are created, expanded, after all the terms without one. This file
follows it, for the order of node ids (`NodeOrder.ids`):

* the terms that the parser builds are numbered first, in the order of the
  script (`Elab.readParsed`); the body of a function is expanded and rewritten
  when it is defined (cvc5's `Assertions::addFormula`);
* then each assertion is expanded: the functions first (`DefinitionExpander`),
  then the constants (`SubstitutionMap::internalSubstitute`), each from the last
  child to the first, and an instance of a body from the first to the last
  (`Node::substitute`).

The assertions as telos expands them have the bodies as written: they are
numbered so too, before the nodes with the rewritten bodies.

Untrusted, as is `NodeOrder`: the assertions solved do not depend on it.
-/

namespace Telos.Frontend.DefinitionOrder

/-- The nodes built, each shared with the copy that the input has of it, and
those built by an expansion, in order. -/
structure State where
  shared : Std.HashMap Key Node := {}
  created : Array Node := #[]

abbrev M := StateM State

/-- With the results of a traversal, by node. -/
abbrev Memo := StateT (Std.HashMap Key Node) M

def mkApp (op : Op) (cs : Array Node) : M Node := modifyGet fun ⟨shared, created⟩ =>
  let n := Node.app op cs
  match shared[(⟨n⟩ : Key)]? with
  | some m => (m, ⟨shared, created.push m⟩)
  | none => (n, ⟨shared.insert ⟨n⟩ n, created.push n⟩)

/-- Share the subterms of `n`. -/
partial def share (m : Std.HashMap Key Node) (n : Node) : Std.HashMap Key Node :=
  match n with
  | .app op cs =>
    if m.contains ⟨n⟩ then m else
    let m := match op with
      | .node _ f => share m f
      | _ => m
    cs.foldl share (m.insert ⟨n⟩ n)
  | _ => m

/-- `t` with the variables of `σ` replaced, built from the first child to the last. -/
partial def substitute (σ : Std.HashMap Key Node) (t : Node) : Memo Node := do
  match t with
  | .app op cs =>
    if let some r := (← get)[(⟨t⟩ : Key)]? then return r
    let op' ← match op with
      | .node k f => .node k <$> substitute σ f
      | op => pure op
    let cs' ← cs.mapM (substitute σ)
    let r ← if op' == op && cs' == cs then pure t else mkApp op' cs'
    modify (·.insert ⟨t⟩ r)
    return r
  | t => return σ.getD ⟨t⟩ t

/-- The definitions: of functions, their parameters and bodies, and of constants. -/
structure Defs where
  fns : Std.HashMap Key (Array Node × Node) := {}
  consts : Std.HashMap Key Node := {}

/-- `t` with the functions `fns` and the constants `consts` expanded, built from
the last child to the first. -/
partial def expandIn (d : Defs) (t : Node) : Memo Node := do
  if let some r := (← get)[(⟨t⟩ : Key)]? then return r
  let r ← match t with
    | .app op cs =>
      let mut cs' := cs
      for i in [0:cs.size] do
        let j := cs.size - 1 - i
        cs' := cs'.set! j (← expandIn d cs[j]!)
      let r ← if cs' == cs then pure t else mkApp op cs'
      match op with
      | .node .APPLY_UF f => match d.fns[(⟨f⟩ : Key)]? with
        | some (xs, b) =>
          let σ := (xs.zip cs').foldl (fun m (x, c) => m.insert ⟨x⟩ c) ({} : Std.HashMap Key Node)
          (substitute σ b).run' {}
        | none => pure r
      | _ => pure r
    | t => match d.consts[(⟨t⟩ : Key)]? with
      | some b => expandIn d b
      | none => return t
  modify (·.insert ⟨t⟩ r)
  return r

/-- `t` with the functions expanded, and then the constants. -/
def expand (d : Defs) (t : Node) : M Node := do
  let t ← if d.fns.isEmpty then pure t else (expandIn { d with consts := {} } t).run' {}
  if d.consts.isEmpty then return t else (expandIn { d with fns := {} } t).run' {}

/-- The order `o` of the declared symbols with the terms of the script numbered:
`defs`, each with the number of assertions before it, and the assertions as the
parser builds them (`parsed`: the values of the `let`s, then the assertion) and
as telos expands them (`as`). -/
def number (o : NodeOrder) (defs : Array (Nat × Elab.Definition)) (parsed : Array (Array Node))
    (as : List Node) : NodeOrder := Id.run do
  let mut o := o
  let mut st : State := { shared := as.foldl share {} }
  -- the definitions as written, and with rewritten bodies
  let mut raw : Defs := {}
  let mut rw : Defs := {}
  let mut first := true
  let mut k := 0
  for i in [0:parsed.size + 1] do
    while k < defs.size && defs[k]!.1 ≤ i do
      let (_, d) := defs[k]!
      k := k + 1
      o := d.terms.foldl (·.parse ·) o
      if first then o := NodeOrder.solverConstants.foldl (·.parse ·) o
      first := false
      let some b := d.terms.back? | continue
      if d.params.isEmpty then
        let (b₁, st₁) := (expand { raw with consts := {} } b).run st
        let (b₂, st₂) := (expand { rw with consts := {} } b).run st₁
        st := st₂
        raw := { raw with consts := raw.consts.insert ⟨d.fn⟩ b₁ }
        rw := { rw with consts := rw.consts.insert ⟨d.fn⟩ b₂ }
      else
        let (b₁, st₁) := (expand raw b).run st
        let (b₂, st₂) := (expand rw b).run { st₁ with created := #[] }
        o := st₂.created.foldl (·.parse ·) o
        let b₂ := Telos.rewrite b₂ o
        o := o.add b₂
        st := { st₂ with shared := share st₂.shared b₂, created := #[] }
        raw := { raw with fns := raw.fns.insert ⟨d.fn⟩ (d.params, b₁) }
        rw := { rw with fns := rw.fns.insert ⟨d.fn⟩ (d.params, b₂) }
    if let some ts := parsed[i]? then
      o := ts.foldl (·.parse ·) o
      if first then o := NodeOrder.solverConstants.foldl (·.parse ·) o
      first := false
  for (ts, a) in parsed.toList.zip as do
    if let some t := ts.back? then
      for d in [raw, rw] do
        let (_, st') := (expand d t).run { st with created := #[] }
        st := st'
        o := st.created.foldl (·.parse ·) o
    -- (what the expansions do not have, as a renamed variable)
    o := o.parse a
  return o

end Telos.Frontend.DefinitionOrder
