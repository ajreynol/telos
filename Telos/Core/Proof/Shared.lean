import Std.Data.HashMap
import Std.Data.HashSet
import Telos.Core.Proof.Emit
import Telos.Core.Node.OfEo
import Telos.Core.Node.Shared

/-!
# Printing large proofs with shared terms

`CheckedProof.render` prints each term in full, as a tree, which is fine for the
rewriter's proofs but not for the preprocessor's, whose terms are the
assertions: large, and highly shared. `renderShared` prints a proof in time
linear in the size of its terms as DAGs, as cvc5 does: each subterm that occurs
more than once is given a name by a `define`, `(define @t3 () (f a b))`, and
written as its name.

A node is defined when it occurs more than once (counting each distinct parent
once, and each occurrence as a step argument), has children, has a type, and
has no variable bound outside it. Its body is
printed with its defined children as their names: the children are replaced by
constants `Term.UConst` of the name, which the printer writes as the name.

Arguments that are Logos terms are read back as nodes (`Node.ofEo`) when they
translate back to the same term. Nodes are interned from the leaves up, so
equal subterms share a representative before their parents are compared.

The steps are printed without their conclusions, which the checker computes
(Ethos and Logos accept `(step @p :rule …)`), so printing needs no checking.
The printer is not trusted: whoever reads the proof checks it.
-/

open Eo

namespace Telos.Proof

/-- Whether a node contains a bound variable, memoized. -/
partial def hasBound (n : Node) : StateM (Std.HashMap Key Bool) Bool := do
  if let some b := (← get).get? ⟨n⟩ then return b
  let b ← match n with
    | .boundVar .. => pure true
    | .skolem _ cs => cs.anyM hasBound
    | .app _ cs => cs.anyM hasBound
    | _ => pure false
  modify (·.insert ⟨n⟩ b)
  return b

/-- Bound variables whose binders are outside the node, memoized. -/
private partial def openVars (n : Node) : StateM (Std.HashMap Key (Std.HashSet Key)) (Std.HashSet Key) := do
  if let some vs := (← get).get? ⟨n⟩ then return vs
  let merge (acc : Std.HashSet Key) (child : Node) := do
    return (← openVars child).fold (fun vs v => vs.insert v) acc
  let vs : Std.HashSet Key ← match n with
    | .boundVar .. => pure (({} : Std.HashSet Key).insert ⟨n⟩)
    | .skolem _ cs => cs.foldlM merge {}
    | .app (.kind k) cs => do
      if k == .FORALL || k == .EXISTS then
        if let (some (Node.app (.kind .BOUND_VAR_LIST) bound), some body) := (cs[0]?, cs[1]?) then
          return bound.foldl (fun vs v => vs.erase ⟨v⟩) (← openVars body)
      cs.foldlM merge {}
    | .app (.node _ f) cs => cs.foldlM merge (← openVars f)
    | .app _ cs => cs.foldlM merge {}
    | _ => pure {}
  modify (·.insert ⟨n⟩ vs)
  return vs

private def closedNodes (roots : Array Node) : Std.HashSet Key :=
  let (_, vars) := (roots.forM fun r => do let _ ← openVars r).run {}
  vars.fold (fun closed n vs => if vs.isEmpty then closed.insert n else closed) {}

/-- The nodes interned, and the interned form of each node visited. Nothing
can depend on which there are (`PtrMemo`): an interned node is equal to the
node it stands for, and only its place in memory differs. -/
structure InternState where
  private nodes : Squash (Std.HashMap Key Node) := Squash.mk {}
  private seen : PtrMemo (fun n : Node => n) := {}

private instance : Subsingleton InternState :=
  ⟨fun ⟨a, b⟩ ⟨c, d⟩ => by rw [Subsingleton.elim a c, Subsingleton.elim b d]⟩

private abbrev Interned (n : Node) := { m : Node // m = n }
private instance (n : Node) : Inhabited (Interned n) := ⟨⟨n, rfl⟩⟩
private instance (n : Node) : Subsingleton (Interned n × InternState) :=
  ⟨fun ⟨a, s⟩ ⟨b, t⟩ => Prod.ext (Subtype.ext (a.2.trans b.2.symm)) (Subsingleton.elim s t)⟩
private instance (ns : List Node) : Inhabited { ms : List Node // ms = ns } := ⟨⟨ns, rfl⟩⟩

/-- The one copy kept of `n`, whose children are interned. -/
private def keepOne (n : Node) : StateM InternState (Interned n) := fun ⟨nodes, seen⟩ =>
  Squash.lift (β := Interned n × InternState) nodes fun nodes =>
    let fresh (_ : Unit) : Interned n × InternState := (⟨n, rfl⟩, ⟨Squash.mk (nodes.insert ⟨n⟩ n), seen⟩)
    match nodes.get? ⟨n⟩ with
    | some m => if h : m = n then (⟨m, h⟩, ⟨Squash.mk nodes, seen⟩) else fresh ()
    | none => fresh ()

mutual

/-- Intern the children before looking up their parent, and visit each
original node only once. -/
private partial def internM (n : Node) : StateM InternState (Interned n) :=
  PtrMemo.memo (·.seen) (fun s g => { s with seen := g s.seen }) n (Node.same n) fun _ => do
    match h : n with
    | .app op cs =>
      let ⟨xs, hx⟩ ← internListM cs.toList
      let ⟨m, hm⟩ ← keepOne (.app op xs.toArray)
      return ⟨m, by rw [hm, hx, h]⟩
    | .skolem id cs =>
      let ⟨xs, hx⟩ ← internListM cs.toList
      let ⟨m, hm⟩ ← keepOne (.skolem id xs.toArray)
      return ⟨m, by rw [hm, hx, h]⟩
    | _ => keepOne n

private partial def internListM : (ns : List Node) → StateM InternState { ms : List Node // ms = ns }
  | [] => return ⟨[], rfl⟩
  | n :: ns => do
    let ⟨m, hm⟩ ← internM n
    let ⟨ms, hms⟩ ← internListM ns
    return ⟨m :: ms, by rw [hm, hms]⟩

end

/-- `n`, sharing in memory its subterms equal to ones interned before. -/
def intern (n : Node) : StateM InternState Node := return (← internM n).1

/-- An argument as an interned node when possible: a node, or a Logos term
that `Node.ofEo` reads back exactly. -/
partial def internArg (a : PArg) : StateM InternState PArg := do
  match a with
  | .node n => return .node (← intern n)
  | .term t =>
    let some n := Node.ofEo [] t | return a
    if @decide _ (Node.decTermEq n.toEo t) then return .node (← intern n) else return a
  | .app head args => return .app head (← args.mapM internArg)

private partial def argNodes : PArg → List Node
  | .node n => [n]
  | .term _ => []
  | .app _ args => args.flatMap argNodes

structure ShareState where
  /-- How many times each node occurs: as a root, or as a child of distinct
  parents. -/
  refs : Std.HashMap Key Nat := {}
  seen : Std.HashSet Key := {}

/-- Count the occurrences of the subterms of `n`, visiting each node once. -/
partial def countRefs (n : Node) : StateM ShareState Unit := do
  modify fun s => { s with refs := s.refs.insert ⟨n⟩ (s.refs.getD ⟨n⟩ 0 + 1) }
  if (← get).seen.contains ⟨n⟩ then return
  modify fun s => { s with seen := s.seen.insert ⟨n⟩ }
  match n with
  | .skolem _ cs | .app _ cs => for c in cs do countRefs c
  | _ => pure ()

structure PrintState where
  /-- The term of each node printed so far: its name, if defined. -/
  terms : Std.HashMap Key Term := {}
  /-- The body of each node printed so far, even if it is defined: the
  term written in full, its children as their names. -/
  bodies : Std.HashMap Key Term := {}
  defs : Array String := #[]

/-- The term of `n` for printing, with the defined subterms as their names;
the definitions are added to the state, children first. -/
partial def sharedTerm (N : Eunoia.Names) (refs : Std.HashMap Key Nat)
    (closed : Std.HashSet Key) (n : Node) :
    StateM PrintState Term := do
  if let some t := (← get).terms.get? ⟨n⟩ then return t
  let (cs, rebuild) : Array Node × (List Term → Term) := match n with
    | .skolem id cs => (cs, id.toEo)
    -- (a typed nil from the type of the first child, not of its term here,
    -- which may be the name of a defined term: some terms' types depend on
    -- the structure of their arguments)
    | .app op cs => (cs, fun ts => match op.eoShape with
      | .rightAssocNil o .typed =>
        if 2 ≤ ts.length then eoRightAssocNil o (typedNilOfType o (cs[0]!.smtTypeF)) ts else .Stuck
      | .typedList o =>
        if 2 ≤ ts.length then
          eoApp1 o (eoRightAssocNil UserOp._at__at_TypedList_cons
            (typedNilOfType UserOp._at__at_TypedList_cons (cs[0]!.smtTypeF)) ts)
        else .Stuck
      | sh => sh.toEo ts)
    | _ => (#[], fun _ => n.toEo)
  let body ← if cs.isEmpty then pure n.toEo else do
    let ts ← cs.toList.mapM (sharedTerm N refs closed)
    -- The rest of a tuple is written in full, never as its name: CPC's
    -- `tuple` is right-associative (nil `tuple.unit`), so `(tuple a b)` is a
    -- tuple applied to `a` and the rest `(tuple b)`, and with the rest as a
    -- name the printer could only write the application with `_`, which
    -- Ethos and Logos read differently (found by anoieu: 0c0a69772d0bcbc3).
    let ts ← match n, ts.reverse with
      | .app (.kind .TUPLE) cs, _ :: front =>
        match cs.back? with
        | some tail =>
          let some b := (← get).bodies.get? ⟨tail⟩ | pure ts
          pure (front.reverse ++ [b])
        | none => pure ts
      | _, _ => pure ts
    pure (rebuild ts)
  let t ← match n.typeHint with
    | some T =>
      if !cs.isEmpty && refs.getD ⟨n⟩ 0 ≥ 2 && closed.contains ⟨n⟩ then do
        let name := s!"@t{(← get).defs.size + 1}"
        let line := s!"(define {name} () {Eunoia.print N body})"
        modify fun s => { s with defs := s.defs.push line }
        pure (Term.UConst (constId name) T.toEo)
      else pure body
    | none => pure body
  modify fun s => { s with terms := s.terms.insert ⟨n⟩ t, bodies := s.bodies.insert ⟨n⟩ body }
  return t

private partial def sharedArg (N : Eunoia.Names) (refs : Std.HashMap Key Nat)
    (closed : Std.HashSet Key) : PArg → StateM PrintState Term
  | .term t => pure t
  | .node n => sharedTerm N refs closed n
  | .app head args => return (← args.mapM (sharedArg N refs closed)).foldl Term.Apply head

/-- Print the proof `steps` of `(= t s)` as Eunoia commands: the given
declarations, the definitions of the shared terms, the assumption
`(not (= t s))`, the steps (without conclusions), and `false` by `contra`. -/
def renderShared (N : Eunoia.Names) (decls : List String) (steps : Array Step) (t s : Node) :
    String := Id.run do
  let ((goal, steps), _) := Profile.time "print" (fun _ => "intern") fun _ => (do
      let g ← intern (Node.mkNode .EQUAL #[t, s])
      let ss ← steps.mapM fun st => do return { st with args := ← st.args.mapM internArg }
      return (g, ss) : StateM InternState _).run {}
  let roots := #[goal] ++ steps.flatMap fun st => (st.args.flatMap argNodes).toArray
  let ((), sh) := Profile.time "print" (fun _ => "count") fun _ => (roots.forM countRefs).run {}
  let closed := Profile.time "print" (fun _ => "closed") fun _ => closedNodes roots
  let mut ps : PrintState := {}
  let mut lines : Array String := #[]
  let pr (a : PArg) (ps : PrintState) : String × PrintState :=
    let (x, ps) := (sharedArg N sh.refs closed a).run ps
    (Eunoia.print N x, ps)
  let name (i : Nat) := s!"@p{i}"
  let (g, ps') := pr (.node goal) ps
  ps := ps'
  for h : i in [0:steps.size] do
    let st := steps[i]
    let prems := if st.premises.isEmpty then ""
      else s!" :premises ({" ".intercalate (st.premises.map name)})"
    let mut args : Array String := #[]
    for a in st.args do
      let (x, ps') := pr a ps
      ps := ps'
      args := args.push x
    let argStr := if args.isEmpty then "" else s!" :args ({" ".intercalate args.toList})"
    lines := lines.push <| match st.kind with
      | .assume => s!"(assume-push {name i} {args[0]?.getD "false"})"
      | .pop => s!"(step-pop {name i} :rule {ruleName st.rule}{prems}{argStr})"
      | .step => s!"(step {name i} :rule {ruleName st.rule}{prems}{argStr})"
  let last := name (steps.size - 1)
  return "\n".intercalate (decls ++ ps.defs.toList ++ [s!"(assume @goal (not {g}))"] ++
    lines.toList ++ [s!"(step @false false :rule contra :premises ({last} @goal))"]) ++ "\n"

/-- Print the proof `steps` of `false` from assumptions as Eunoia commands, as
cvc5's `get-proof` prints a refutation: the given declarations, the definitions
of the shared terms, the first `inputs` steps (whose one argument is a formula)
as `assume`s, the others as steps, the last stating its conclusion, `false`. -/
def renderRefutation (N : Eunoia.Names) (decls : List String) (steps : Array Step) (inputs : Nat)
    (concls : Std.HashMap Nat Node := {}) : String := Id.run do
  let ((steps, concls), _) := Profile.time "print" (fun _ => "intern") fun _ => (do
      let ss ← steps.mapM fun st => do return { st with args := ← st.args.mapM internArg }
      let cs ← concls.toList.mapM fun (i, n) => do return (i, ← intern n)
      return (ss, (cs.foldl (fun m (i, n) => m.insert i n) {} : Std.HashMap Nat Node)) :
      StateM InternState _).run {}
  let roots := steps.flatMap (fun st => (st.args.flatMap argNodes).toArray) ++ concls.toArray.map (·.2)
  let ((), sh) := Profile.time "print" (fun _ => "count") fun _ => (roots.forM countRefs).run {}
  let closed := Profile.time "print" (fun _ => "closed") fun _ => closedNodes roots
  let mut ps : PrintState := {}
  let mut lines : Array String := #[]
  let pr (a : PArg) (ps : PrintState) : String × PrintState :=
    let (x, ps) := (sharedArg N sh.refs closed a).run ps
    (Eunoia.print N x, ps)
  let name (i : Nat) := s!"@p{i}"
  for h : i in [0:steps.size] do
    let st := steps[i]
    let mut args : Array String := #[]
    for a in st.args do
      let (x, ps') := pr a ps
      ps := ps'
      args := args.push x
    if i < inputs then
      lines := lines.push s!"(assume {name i} {args[0]?.getD "true"})"
      continue
    let prems := if st.premises.isEmpty then ""
      else s!" :premises ({" ".intercalate (st.premises.map name)})"
    let argStr := if args.isEmpty then "" else s!" :args ({" ".intercalate args.toList})"
    let concl ← if i + 1 == steps.size then pure " false" else
      match concls.get? i with
      | some c => do
        let (x, ps') := pr (.node c) ps
        ps := ps'
        pure s!" {x}"
      | none => pure ""
    lines := lines.push <| match st.kind with
      | .assume => s!"(assume-push {name i} {args[0]?.getD "false"})"
      | .pop => s!"(step-pop {name i}{concl} :rule {ruleName st.rule}{prems}{argStr})"
      | .step => s!"(step {name i}{concl} :rule {ruleName st.rule}{prems}{argStr})"
  return "(\n" ++ "\n".intercalate (decls ++ ps.defs.toList ++ lines.toList) ++ "\n)"

end Telos.Proof
