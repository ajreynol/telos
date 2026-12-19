import Lean

/-!
After building Telos, run `lake env lean --run scripts/LogosImports.lean [--files]`.
Count modules in the import closure of Telos. A reference is a constant from
the Logos package in a declaration's type or body, including proofs and
compiler-generated declarations. No solver inputs are needed.
-/

open Lean

private def logos (m : Name) : Bool :=
  m.getRoot == `Cpc || m.getRoot == `Logos

private def usesLogos (env : Environment) (c : ConstantInfo) : Bool := Id.run do
  for n in c.getUsedConstantsAsSet do
    let some idx := env.getModuleIdxFor? n | continue
    if logos env.header.moduleNames[idx.toNat]! then return true
  return false

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Telos}] {}
  -- Lean loads each module after its imports.
  let mut depends : NameSet := {}
  let mut rows := #[]
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    let md := env.header.moduleData[i]!
    let direct := md.imports.any fun d => logos d.module
    let reaches := direct || md.imports.any fun d => depends.contains d.module
    if reaches then depends := depends.insert m
    unless m.getRoot == `Telos && m != `Telos do continue
    let refs := md.constants.any (usesLogos env)
    rows := rows.push (m, direct, refs, reaches)
  IO.println "area\tmodules\tdirect imports\tdirect references\timport path"
  for area in [`Telos.Solver, `Telos.Rewriter, `Telos.Preprocess, `Telos.Core, `Telos.Frontend] do
    let group := rows.filter fun (m, _, _, _) => area.isPrefixOf m
    let imports := group.filter fun (_, d, _, _) => d
    let refs := group.filter fun (_, _, r, _) => r
    let paths := group.filter fun (_, _, _, p) => p
    IO.println s!"{area}\t{group.size}\t{imports.size}\t{refs.size}\t{paths.size}"
    if args.contains "--files" then
      for (m, d, r, p) in group do
        IO.println s!"  {m}\t-\t{d}\t{r}\t{p}"
