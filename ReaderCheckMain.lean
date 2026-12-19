import ReaderCheck.Logos

/-!
# `telos-reader-check`: the direct reader against Logos's parser

`telos-reader-check FILE…` reads the terms of each SMT-LIB script both
directly, as telos does (`Telos/Frontend/Elab.lean`), and through Logos's
parser (`ReaderCheck/Logos.lean`), and prints `FILE<TAB>agree`, `FILE<TAB>both
refuse: …`, `FILE<TAB>capture refused: …` when telos rejects a potential
capture, or `FILE<TAB>mismatch: …` with the first item read differently.
It exits with 1 if any file mismatches. telos does not link Logos's parser for
reading; this tool is how the two are kept in agreement
(`scripts/check/reader.sh` runs it over the test files).
-/

open Telos.ReaderCheck

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: telos-reader-check FILE..."
    return 2
  let mut status : UInt32 := 0
  for f in args do
    let input ← IO.FS.readFile f
    match check input with
    | .ok r => IO.println s!"{f}\t{r}"
    | .error e =>
      IO.println s!"{f}\tmismatch: {e}"
      status := 1
  return status
