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

It also finds each instance of a function with the instance of the rewritten body
(`NodeOrder.instances`), by which preprocessing replaces it.

Untrusted, as is `NodeOrder`: the assertions solved do not depend on it, and the
replacement is a certified rewrite.
-/

namespace Telos.Frontend.DefinitionOrder

/-- The nodes built, each shared with the copy that the input has of it, those
built by an expansion, in order, and the instances of functions expanded, also
those in the bodies of others. -/
structure State where
  shared : Std.HashMap Key Node := {}
  created : Array Node := #[]
  insts : Array Node := #[]

abbrev M := StateM State

/-- With the results of a traversal, by node. -/
abbrev Memo := StateT (Std.HashMap Key Node) M

def mkApp (op : Op) (cs : Array Node) : M Node := modifyGet fun ⟨shared, created, insts⟩ =>
  let n := Node.app op cs
  match shared[(⟨n⟩ : Key)]? with
  | some m => (m, ⟨shared, created.push m, insts⟩)
  | none => (n, ⟨shared.insert ⟨n⟩ n, created.push n, insts⟩)

/-- Closes the termination goals of a recursion on the subterms of a node. -/
local macro "node_decreasing" : tactic =>
  `(tactic| (simp_wf; (try have := Array.sizeOf_lt_of_mem ‹_ ∈ _›); omega))

/-- Share the subterms of `n`. -/
def share (m : Std.HashMap Key Node) (n : Node) : Std.HashMap Key Node :=
  match n with
  | .app op cs =>
    if m.contains ⟨n⟩ then m else
    let m := match op with
      | .node _ f => share m f
      | _ => m
    cs.attach.foldl (fun m ⟨c, _⟩ => share m c) (m.insert ⟨n⟩ n)
  | _ => m
termination_by sizeOf n
decreasing_by all_goals node_decreasing

/-- `t` with the variables of `σ` replaced, built from the first child to the last. -/
def substitute (σ : Std.HashMap Key Node) (t : Node) : Memo Node := do
  match t with
  | .app op cs =>
    if let some r := (← get)[(⟨t⟩ : Key)]? then return r
    let op' ← match op with
      | .node k f => .node k <$> substitute σ f
      | op => pure op
    let cs' ← cs.attach.mapM fun ⟨c, _⟩ => substitute σ c
    let r ← if op' == op && cs' == cs then pure t else mkApp op' cs'
    modify (·.insert ⟨t⟩ r)
    return r
  | t => return σ.getD ⟨t⟩ t
termination_by sizeOf t
decreasing_by all_goals node_decreasing

/-- A function defined: its parameters, its body expanded, and the instances of
functions expanded in it. -/
structure Fn where
  params : Array Node
  body : Node
  insts : Array Node

/-- The definitions: of functions, and of constants. -/
structure Defs where
  fns : Std.HashMap Key Fn := {}
  consts : Std.HashMap Key Node := {}

/-- `f` on instances: the nodes built are not in the order (cvc5 has no such
nodes, if they are of the body before its rewrite). -/
def onInstances (f : Node → Memo Node) (ts : Array Node) : Memo (Array Node) := do
  if ts.isEmpty then return ts
  let n := (← getThe State).created.size
  let ts ← ts.mapM f
  modifyThe State fun ⟨shared, created, insts⟩ => ⟨shared, created.shrink n, insts⟩
  return ts

/-- `t` with the functions `fns` and the constants `consts` expanded, built from
the last child to the first. The body of a constant has only constants defined
before it, so that at most `n` are expanded within each other, the number of them. -/
def expandIn (d : Defs) (t : Node) (n : Nat := d.consts.size) : Memo Node := do
  if let some r := (← get)[(⟨t⟩ : Key)]? then return r
  let r ← match t with
    | .app op cs =>
      let cs' ← cs.attach.foldrM (fun ⟨c, _⟩ out => return out.push (← expandIn d c n)) #[]
      let cs' := cs'.reverse
      let r ← if cs' == cs then pure t else mkApp op cs'
      match op with
      | .node .APPLY_UF f => match d.fns[(⟨f⟩ : Key)]? with
        | some ⟨xs, b, ts⟩ =>
          let σ := (xs.zip cs').foldl (fun m (x, c) => m.insert ⟨x⟩ c) ({} : Std.HashMap Key Node)
          let (r, ts) ← (do return (← substitute σ b, ← onInstances (substitute σ) ts) : Memo _).run' {}
          modifyThe State fun ⟨shared, created, insts⟩ => ⟨shared, created, insts.push r ++ ts⟩
          pure r
        | none => pure r
      | _ => pure r
    | t => match d.consts[(⟨t⟩ : Key)]?, n with
      | some b, n + 1 => expandIn d b n
      | some b, 0 => pure b
      | none, _ => return t
  modify (·.insert ⟨t⟩ r)
  return r
termination_by (n, sizeOf t)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; node_decreasing)

/-- The results of `expand`, by node: of the functions, of the constants, and of
the constants in the instances (whose nodes are not in the order). -/
structure Expanded where
  fns : Std.HashMap Key Node := {}
  consts : Std.HashMap Key Node := {}
  insts : Std.HashMap Key Node := {}

/-- `t` with the functions expanded, and then the constants. The instances
expanded are those of the state, without those of the terms that `m` has the
results of: `m` are the results of the same definitions on the terms before. -/
def expandWith (d : Defs) (t : Node) (m : Expanded) : M (Node × Expanded) := do
  let ⟨fns, consts, insts⟩ := m
  modify fun ⟨shared, created, _⟩ => ⟨shared, created, #[]⟩
  let (t, fns) ← if d.fns.isEmpty then pure (t, fns) else (expandIn { d with consts := {} } t).run fns
  if d.consts.isEmpty then return (t, ⟨fns, consts, insts⟩) else
  let d := { d with fns := {} }
  let (t, consts) ← (expandIn d t).run consts
  let (ts, insts) ← (onInstances (expandIn d ·) (← get).insts).run insts
  modify fun ⟨shared, created, _⟩ => ⟨shared, created, ts⟩
  return (t, ⟨fns, consts, insts⟩)

/-- `expandWith` without results of other terms. -/
def expand (d : Defs) (t : Node) : M Node := Prod.fst <$> expandWith d t {}

/-- Expand the constants in the instances of the state. -/
def expandInstances (d : Defs) : M Unit := do
  let ts ← (onInstances (expandIn { d with fns := {} } ·) (← get).insts).run' {}
  modify fun ⟨shared, created, _⟩ => ⟨shared, created, ts⟩

/-- The instances `ts` expanded with bodies as written, each once, with those of
`ts'`, expanded with rewritten bodies, where they differ. (The two expansions of
a term visit it in the same order.) -/
def pairs (ts ts' : Array Node) (m : Std.HashMap Key Node := {}) : Std.HashMap Key Node :=
  if ts.size != ts'.size then m else
  (ts.zip ts').foldl (fun m (t, t') => if t == t' then m else m.insertIfNew ⟨t⟩ t') m

/-- The order `o` of the declared symbols with the terms of the script numbered:
the symbols declared after a term (`late`), each with the numbers of assertions
and of definitions before it; `defs`, each with the number of assertions before it, and the assertions as the
parser builds them (`parsed`: the values of the `let`s, then the assertion) and
as telos expands them (`as`). -/
def number (o : NodeOrder) (late : Array (Nat × Nat × List Node)) (defs : Array (Nat × Elab.Definition)) (parsed : Array (Array Node))
    (as : List Node) : NodeOrder := Id.run do
  let mut o := o
  let mut st : State := { shared := as.foldl share {} }
  let mut insts : Std.HashMap Key Node := {}
  -- the definitions as written, and with rewritten bodies
  let mut raw : Defs := {}
  let mut rw : Defs := {}
  let mut first := true
  let mut k := 0
  let mut l := 0
  for i in [0:parsed.size + 1] do
    while k < defs.size && defs[k]!.1 ≤ i do
      while l < late.size && late[l]!.1 ≤ i && late[l]!.2.1 ≤ k do
        o := late[l]!.2.2.foldl (·.parse ·) o
        l := l + 1
      let (_, d) := defs[k]!
      k := k + 1
      o := d.terms.foldl (·.parse ·) o
      if first then o := NodeOrder.solverConstants.foldl (·.parse ·) o
      first := false
      let some b := d.terms.back? | continue
      if d.params.isEmpty then
        -- (its instances, unlike it, with the constants expanded)
        let (b₁, st₁) := (do let b ← expand { raw with consts := {} } b; expandInstances raw; return b : M _).run st
        let (b₂, st₂) := (do let b ← expand { rw with consts := {} } b; expandInstances rw; return b : M _).run st₁
        insts := pairs st₁.insts st₂.insts insts
        st := st₂
        raw := { raw with consts := raw.consts.insert ⟨d.fn⟩ b₁ }
        rw := { rw with consts := rw.consts.insert ⟨d.fn⟩ b₂ }
      else
        let (b₁, st₁) := (expand raw b).run st
        let (b₂, st₂) := (expand rw b).run { st₁ with created := #[] }
        o := st₂.created.foldl (·.parse ·) o
        let b₂ := Telos.rewrite b₂ o
        o := o.add b₂
        let ts := (pairs st₁.insts st₂.insts).toArray
        st := { st₂ with shared := share st₂.shared b₂, created := #[] }
        raw := { raw with fns := raw.fns.insert ⟨d.fn⟩ ⟨d.params, b₁, ts.map (·.1.node)⟩ }
        rw := { rw with fns := rw.fns.insert ⟨d.fn⟩ ⟨d.params, b₂, ts.map (·.2)⟩ }
    while l < late.size && late[l]!.1 ≤ i do
      o := late[l]!.2.2.foldl (·.parse ·) o
      l := l + 1
    if let some ts := parsed[i]? then
      o := ts.foldl (·.parse ·) o
      if first then o := NodeOrder.solverConstants.foldl (·.parse ·) o
      first := false
  -- (the definitions are the same for all assertions, which share terms)
  let mut mraw : Expanded := {}
  let mut mrw : Expanded := {}
  for (ts, a) in parsed.toList.zip as do
    if let some t := ts.back? then
      let ((_, m₁), st₁) := (expandWith raw t mraw).run { st with created := #[] }
      let ts₁ := st₁.insts
      o := st₁.created.foldl (·.parse ·) o
      let ((_, m₂), st₂) := (expandWith rw t mrw).run { st₁ with created := #[] }
      insts := pairs ts₁ st₂.insts insts
      o := st₂.created.foldl (·.parse ·) o
      mraw := m₁; mrw := m₂; st := st₂
    -- (what the expansions do not have, as a renamed variable)
    o := o.parse a
  return { o with instances := insts }

end Telos.Frontend.DefinitionOrder
