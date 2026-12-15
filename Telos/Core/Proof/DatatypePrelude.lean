import Telos.Core.Proof.Eunoia

/-!
# Concrete datatype declarations in CPC proofs

The pinned Eunoia signature's `quant-dt-split` retrieves a parametric
datatype's uninstantiated constructors. A nullary constructor then has no
concrete result type. Logos already checks concrete datatype instances;
print those same blocks when a split proof uses parametric datatypes.
No proof rule or checker definition changes.
-/

open Eo

namespace Telos.Proof.DatatypePrelude

private def members : DtDecl → List (String × Dt)
  | .nil => []
  | .cons s d ds => (s, d) :: members ds

private structure Collected where
  seen : Std.HashSet Node.TermKey := {}
  blocksSeen : Std.HashSet DtDecl := {}
  blocks : Array DtDecl := #[]
  consts : Array (Nat × Term) := #[]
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

private partial def collect (t : Term) : StateM Collected Unit := do
  let key : Node.TermKey := ⟨t, Node.termHash t⟩
  if (← get).seen.contains key then return
  modify fun s => { s with seen := s.seen.insert key }
  match t with
  | .Apply a b | .Var a b | .DtcAppType a b => collect a *> collect b
  | .UOp1 _ a => collect a
  | .UOp2 _ a b => collect a *> collect b
  | .UOp3 _ a b c => collect a *> collect b *> collect c
  | .UConst i T =>
    modify fun s => { s with consts := s.consts.push (i, T) }
    collect T
  | .DatatypeType name block | .DtCons name block _ | .DtSel name block _ _ =>
    if let some T := TypeNode.ofEo (.DatatypeType name block) then collectType T
  | _ => pure ()

private def sortName (decl : String) : Option String :=
  match Logos.Sexp.Parser.sexp!.run decl with
  | .ok (.expr [.atom "declare-sort", .atom name, _]) => some name
  | .ok (.expr [.atom "declare-const", .atom name, .atom "Type"]) => some name
  | _ => none

private def printBlock (N : Eunoia.Names) (block : DtDecl) : String :=
  let ds := members block
  let types := ds.map fun (name, _) => s!"({Eunoia.symbol name} 0)"
  let bodies := ds.map fun (name, d) =>
    let cs := d.toList.zipIdx.map fun (c, i) =>
      let fs := c.toList.zipIdx.map fun (F, j) =>
        s!"({Eunoia.monomorphicSelName N name i j} {Eunoia.print N F.toEo})"
      "(" ++ " ".intercalate (Eunoia.monomorphicConsName N name i :: fs) ++ ")"
    "(" ++ " ".intercalate cs ++ ")"
  s!"(declare-datatypes ({" ".intercalate types}) ({" ".intercalate bodies}))"

/-- A split proof's concrete datatype declarations and the matching printer.
For other proofs, scan only the instantiation arguments. Enumerative
instantiation can supply a fresh constant for a sort without a ground term.
These constants must be declared before shared definitions can refer to them. -/
def prepare (N : Eunoia.Names) (decls : List String) (terms : Unit → List Term)
    (hasSplit : Bool) (instances : List Term := []) : Eunoia.Names × List String := Id.run do
  if !hasSplit && instances.isEmpty then return (N, decls)
  let ((), s) := ((if hasSplit then terms () else instances).forM collect).run {}
  if !hasSplit || !s.parametric then
    let mut extra := #[]
    for (i, T) in s.consts do
      let name := Node.constName i
      if !name.startsWith "@ground_term." then continue
      let start := s!"(declare-const {Eunoia.symbol name} "
      if !decls.any (·.startsWith start) then
        extra := extra.push s!"{start}{Eunoia.print N T})"
    return (N, decls ++ extra.toList)
  let taken := decls.filterMap sortName ++ s.consts.toList.map (fun (i, _) => Node.constName i) ++
    s.blocks.toList.flatMap (fun b => (members b).map (·.1))
  let mut next := 0
  while taken.any (·.startsWith s!"@telos.dt.{next}.") do next := next + 1
  let N := { N with monomorphicDatatypes := true, monomorphicPrefix := s!"@telos.dt.{next}." }
  let constants := s.consts.toList.map fun (i, T) =>
    s!"(declare-const {Eunoia.symbol (Node.constName i)} {Eunoia.print N T})"
  return (N, decls.filter (fun d => (sortName d).isSome) ++ s.blocks.toList.map (printBlock N) ++ constants)

end Telos.Proof.DatatypePrelude
