import Telos.Core.Proof.Eunoia
import Telos.Core.Proof.Emit

/-!
# Concrete datatype declarations in CPC proofs

The pinned Eunoia signature's `quant-dt-split` retrieves a parametric
datatype's uninstantiated constructors. A nullary constructor then has no
concrete result type. Logos already checks concrete datatype instances;
print those same blocks when a split proof uses parametric datatypes.
No proof rule or checker definition changes.
-/

namespace Telos.Proof.DatatypePrelude

private def members : DtDecl → List (String × Dt)
  | .nil => []
  | .cons s d ds => (s, d) :: members ds

private structure Collected where
  seen : Std.HashSet Key := {}
  blocksSeen : Std.HashSet DtDecl := {}
  blocks : Array DtDecl := #[]
  consts : Array (String × TypeNode) := #[]
  parametric : Bool := false

private partial def collectType : TypeNode → StateM Collected Unit
  | .array a b | .function a b | .tuple a b => collectType a *> collectType b
  | .sequence a | .set a => collectType a
  | .datatype _ block => do
    if (← get).blocksSeen.contains block then return
    modify fun s => { s with blocksSeen := s.blocksSeen.insert block }
    for (name, d) in members block do
      if (parInstanceOf name).isSome then modify fun s => { s with parametric := true }
      for c in d.toList do
        for F in c.toList do collectType (TypeNode.resolveIn block F)
    modify fun s => { s with blocks := s.blocks.push block }
  | _ => pure ()

/-- Follow the printed parts of the native proof DAG. The operator of a
datatype application or a function call carries its declaration. Patterns
on quantifiers are omitted from CPC proofs. -/
private partial def collect (n : Node) : StateM Collected Unit := do
  if (← get).seen.contains ⟨n⟩ then return
  modify fun s => { s with seen := s.seen.insert ⟨n⟩ }
  match n with
  | .var x T =>
    modify fun s => { s with consts := s.consts.push (x, T) }
    collectType T
  | .boundVar _ T | .const (.dtCons T _) | .const (.dtSel T _ _)
  | .const (.emptySet T) | .const (.emptySeq T) => collectType T
  | .const _ => pure ()
  | .app (.node _ f) cs => collect f *> cs.forM collect
  | .app (.kind .FORALL) cs | .app (.kind .EXISTS) cs => (cs.take 2).forM collect
  | .app _ cs | .skolem _ cs => cs.forM collect

private partial def collectArg : PArg → StateM Collected Unit
  | .node n | .bit _ n => collect n
  | .sort T => collectType T
  | .nodes ns _ => ns.forM collect
  | .list _ nil ns => ns.forM collect *> collect nil
  | .app (.node _ f) args => collect f *> args.forM collectArg
  | .app _ args | .word args => args.forM collectArg

private def sortName (decl : String) : Option String :=
  match readSexps decl with
  | .ok [.expr [.atom "declare-sort", .atom name, _]] => some name
  | .ok [.expr [.atom "declare-const", .atom name, .atom "Type"]] => some name
  | _ => none

private def printBlock (N : Eunoia.Names) (block : DtDecl) : String :=
  let ds := members block
  let types := ds.map fun (name, _) => s!"({Eunoia.symbol name} 0)"
  let bodies := ds.map fun (name, d) =>
    let cs := d.toList.zipIdx.map fun (c, i) =>
      let fs := c.toList.zipIdx.map fun (F, j) =>
        s!"({Eunoia.monomorphicSelName N name i j} {Eunoia.printSort N F})"
      "(" ++ " ".intercalate (Eunoia.monomorphicConsName N name i :: fs) ++ ")"
    "(" ++ " ".intercalate cs ++ ")"
  s!"(declare-datatypes ({" ".intercalate types}) ({" ".intercalate bodies}))"

/-- A split proof's concrete datatype declarations and the matching printer.
For other proofs, scan only the instantiation arguments. Enumerative
instantiation can supply a fresh constant for a sort without a ground term.
These constants must be declared before shared definitions can refer to them. -/
def prepare (N : Eunoia.Names) (decls : List String) (steps : Array Step)
    (goal : Option Node := none) (concls : Std.HashMap Nat Node := {}) :
    Eunoia.Names × List String := Id.run do
  let hasSplit := steps.any (fun st => st.rule matches .quant_dt_split)
  if !hasSplit && !steps.any (fun st => st.rule matches .instantiate) then return (N, decls)
  let scan : StateM Collected Unit := do
    if hasSplit then
      if let some n := goal then collect n
    for st in steps do
      if hasSplit || (st.rule matches .instantiate) then st.args.forM collectArg
    if hasSplit then
      for (_, n) in concls do collect n
  let ((), s) := scan.run {}
  if !hasSplit || !s.parametric then
    let mut extra := #[]
    for (name, T) in s.consts do
      if !name.startsWith "@ground_term." then continue
      let start := s!"(declare-const {Eunoia.symbol name} "
      if !decls.any (·.startsWith start) then
        extra := extra.push s!"{start}{Eunoia.printSort N T})"
    return (N, decls ++ extra.toList)
  let taken := decls.filterMap sortName ++ s.consts.toList.map (·.1) ++
    s.blocks.toList.flatMap (fun b => (members b).map (·.1))
  let mut next := 0
  while taken.any (·.startsWith s!"@telos.dt.{next}.") do next := next + 1
  let N := { N with monomorphicDatatypes := true, monomorphicPrefix := s!"@telos.dt.{next}." }
  let constants := s.consts.toList.map fun (name, T) =>
    s!"(declare-const {Eunoia.symbol name} {Eunoia.printSort N T})"
  return (N, decls.filter (fun d => (sortName d).isSome) ++ s.blocks.toList.map (printBlock N) ++ constants)

end Telos.Proof.DatatypePrelude
