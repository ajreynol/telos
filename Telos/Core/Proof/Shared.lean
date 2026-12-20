import Telos.Core.Proof.DatatypePrelude
import Std.Data.HashMap
import Std.Data.HashSet
import Telos.Core.Node.FastType
import Telos.Core.Node.Intern

/-!
# Printing large proofs with shared terms

`renderShared` prints a proof in time
linear in the size of its terms as DAGs, as cvc5 does: each subterm that occurs
more than once is given a name by a `define`, `(define @t3 () (f a b))`, and
written as its name.

A node is defined when it occurs more than once (counting each distinct parent
once, and each occurrence as a step argument), has children, has a type, and
has no variable bound outside it. Its body is
printed directly from the node, looking up the names of its defined children.

Nodes are interned from the leaves up, so
equal subterms share a representative before their parents are compared.

The steps are printed without their conclusions, which the checker computes
(Ethos and Logos accept `(step @p :rule …)`), so printing needs no checking.
The printer is not trusted: whoever reads the proof checks it.
-/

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

/-- Intern the SMT nodes even inside packed words and argument lists. -/
partial def internArg (a : PArg) : StateM InternState PArg := do
  match a with
  | .node n => return .node (← intern n)
  | .sort _ => return a
  | .nodes xs => return .nodes (← xs.mapM intern)
  | .list op nil xs => return .list op nil (← xs.mapM intern)
  | .bit i n => return .bit i (← intern n)
  | .word bits => return .word (← bits.mapM internArg)
  | .app op args => return .app op (← args.mapM internArg)

private partial def argNodes : PArg → List Node
  | .node n | .bit _ n => [n]
  | .sort _ => []
  | .nodes xs | .list _ _ xs => xs
  | .word args | .app _ args => args.flatMap argNodes

structure ShareState where
  /-- How many times each node occurs: as a root, or as a child of distinct
  parents. -/
  refs : Std.HashMap Key Nat := {}
  seen : Std.HashSet Key := {}
  generated : Array (String × TypeNode) := #[]

/-- Function skolem cache values are leading operands in the printed
application. Quantifier patterns are omitted. -/
private def printedChildren : Node → Array Node
  | .app (.node .APPLY_UF (.skolem _ vs)) cs => vs ++ cs
  | .app (.kind .FORALL) cs | .app (.kind .EXISTS) cs => cs.take 2
  | .skolem _ cs | .app _ cs => cs
  | _ => #[]

/-- Count the occurrences of the subterms of `n`, visiting each node once. -/
partial def countRefs (n : Node) : StateM ShareState Unit := do
  modify fun s => { s with refs := s.refs.insert ⟨n⟩ (s.refs.getD ⟨n⟩ 0 + 1) }
  if (← get).seen.contains ⟨n⟩ then return
  modify fun s => { s with seen := s.seen.insert ⟨n⟩ }
  if let .var name T := n then
    if name.startsWith "@ground_term." || name.startsWith "@ic." || name.startsWith "@ce." then
      modify fun s => { s with generated := s.generated.push (name, T) }
  for c in printedChildren n do countRefs c

/-- Enumeration and counterexample-guided instantiation introduce fresh
constants. A proof may first use one inside a shared definition, even
when it never occurs in an instantiation argument. -/
private def ShareState.declarations (s : ShareState) (N : Eunoia.Names)
    (decls : List String) : List String := Id.run do
  if s.generated.isEmpty || N.monomorphicDatatypes then return decls
  let mut extra := #[]
  for (name, T) in s.generated do
    let start := s!"(declare-const {Eunoia.symbol name} "
    if !decls.any (·.startsWith start) then
      extra := extra.push s!"{start}{Eunoia.printSort N T})"
  return decls ++ extra.toList

private structure PrintState where
  seen : Std.HashSet Key := {}
  names : Std.HashMap Key String := {}
  defs : Array String := #[]

/-- Define repeated closed nodes in dependency order. Inline nodes need no
cached body. Only a definition or an actual proof argument is rendered. -/
private partial def defineShared (N : Eunoia.Names) (refs : Std.HashMap Key Nat)
    (closed : Std.HashSet Key) (n : Node) : StateM PrintState Unit := do
  if (← get).seen.contains ⟨n⟩ then return
  modify fun s => { s with seen := s.seen.insert ⟨n⟩ }
  let cs := printedChildren n
  if cs.isEmpty then return
  for c in cs do defineShared N refs closed c
  if refs.getD ⟨n⟩ 0 < 2 || !closed.contains ⟨n⟩ || n.typeHint.isNone then return
  let name := s!"@t{(← get).defs.size + 1}"
  let body := Eunoia.printNode N n (← get).names
  modify fun s => { s with
    names := s.names.insert ⟨n⟩ name
    defs := s.defs.push s!"(define {name} () {body})" }

/-- Lists and packed words are proof syntax. An empty run is its terminator.
For nonempty runs the CPC parser supplies the terminator. -/
private partial def printArg (N : Eunoia.Names) (names : Std.HashMap Key String) : PArg → String
  | .node n => Eunoia.printNode N n names
  | .sort t => Eunoia.printSort N t
  | .nodes [] => "@list.nil"
  | .nodes xs => app "@list" (xs.map fun x => Eunoia.printNode N x names)
  | .list _ nil [] => Eunoia.printNode N nil
  | .list k _ xs => app k.smtLibName (xs.map fun x => Eunoia.printNode N x names)
  | .bit i n => s!"(@bit {i} {Eunoia.printNode N n names})"
  | .word [] => "@bv_empty"
  | .word bits => app "@from_bools" (bits.map (printArg N names))
  | .app (.node .APPLY_CONSTRUCTOR f) [] => Eunoia.printNode N f names
  | .app op args =>
    let head := Eunoia.appHead N (fun f => Eunoia.printNode N f names) op
    app head (args.map (printArg N names))
where
  app (f : String) (xs : List String) := "(" ++ " ".intercalate (f :: xs) ++ ")"

private def sharedArg (N : Eunoia.Names) (refs : Std.HashMap Key Nat)
    (closed : Std.HashSet Key) (a : PArg) : StateM PrintState String := do
  for n in argNodes a do defineShared N refs closed n
  return printArg N (← get).names a

/-- Print the proof `steps` of `(= t s)` as Eunoia commands: the given
declarations, the definitions of the shared terms, the assumption
`(not (= t s))`, the steps (without conclusions), and `false` by `contra`. -/
def renderShared (N : Eunoia.Names) (decls : List String) (steps : Array Step) (t s : Node) :
    String := Id.run do
  let (N, decls) := DatatypePrelude.prepare N decls steps (some (Node.eqNode t s))
  let ((goal, steps), _) := Profile.time "print" (fun _ => "intern") fun _ => (do
      let g ← intern (Node.mkNode .EQUAL #[t, s])
      let ss ← steps.mapM fun st => do return { st with args := ← st.args.mapM internArg }
      return (g, ss) : StateM InternState _).run {}
  let roots := #[goal] ++ steps.flatMap fun st => (st.args.flatMap argNodes).toArray
  let ((), sh) := Profile.time "print" (fun _ => "count") fun _ => (roots.forM countRefs).run {}
  let decls := sh.declarations N decls
  let closed := Profile.time "print" (fun _ => "closed") fun _ => closedNodes roots
  let mut ps : PrintState := {}
  let mut lines : Array String := #[]
  let pr (a : PArg) (ps : PrintState) : String × PrintState :=
    (sharedArg N sh.refs closed a).run ps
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
  let (N, decls) := DatatypePrelude.prepare N decls steps (concls := concls)
  let ((steps, concls), _) := Profile.time "print" (fun _ => "intern") fun _ => (do
      let ss ← steps.mapM fun st => do return { st with args := ← st.args.mapM internArg }
      let cs ← concls.toList.mapM fun (i, n) => do return (i, ← intern n)
      return (ss, (cs.foldl (fun m (i, n) => m.insert i n) {} : Std.HashMap Nat Node)) :
      StateM InternState _).run {}
  let roots := steps.flatMap (fun st => (st.args.flatMap argNodes).toArray) ++ concls.toArray.map (·.2)
  let ((), sh) := Profile.time "print" (fun _ => "count") fun _ => (roots.forM countRefs).run {}
  let decls := sh.declarations N decls
  let closed := Profile.time "print" (fun _ => "closed") fun _ => closedNodes roots
  let mut ps : PrintState := {}
  let mut lines : Array String := #[]
  let pr (a : PArg) (ps : PrintState) : String × PrintState :=
    (sharedArg N sh.refs closed a).run ps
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
