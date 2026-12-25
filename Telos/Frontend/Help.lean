import Telos.Frontend.Cvc5Options

/-!
# The help on options

`telos --help` lists the cvc5 options telos supports, and `telos --help-cvc5`
sorts all that cvc5 accepts in safe mode into those telos implements, may support
and won't support. An option is implemented if `Cvc5Opt.apply` accepts a value
other than its default, and `Cvc5Opt.wontSupport` has the ones telos won't. `docs/cvc5-options.txt` records `--help-cvc5`, and CI checks it.
-/

namespace Telos.Frontend.Help

open Cvc5Opt

deriving instance BEq for Preprocess.UserOptions
deriving instance BEq for Applied

/-- `s` in lines of at most `width` characters, broken at spaces. -/
def wrap (width : Nat) (s : String) : List String :=
  let (lines, last) := (s.splitOn " ").foldl (init := (([] : List String), "")) fun (ls, l) w =>
    if l.isEmpty then (ls, w)
    else if l.length + 1 + w.length ≤ width then (ls, l ++ " " ++ w)
    else (l :: ls, w)
  (last :: lines).reverse

/-- An option and its description, in two columns. -/
def entry (syn help : String) : String :=
  let pad (n : Nat) := "".pushn ' ' n
  let col := 28
  let ls := wrap (80 - col) help
  let head := "  " ++ syn
  let (first, rest) :=
    if head.length + 2 ≤ col then (head ++ pad (col - head.length) ++ ls.headD "", ls.drop 1)
    else (head, ls)
  "\n".intercalate (first :: rest.map (pad col ++ ·)) ++ "\n"

/-- A heading and its options. -/
def group (title : String) (es : List (String × String)) : String :=
  title ++ ":\n" ++ String.join (es.map fun (s, h) => entry s h)

/-- The values to try for an option, other than its default. -/
def candidates (s : Spec) : List String :=
  (match s.type with
    | .bool => ["true", "false"]
    | .int _ _ => ["0", "1", "2"]
    | .real => ["0.5", "1.0"]
    | .string => ["ALL"]
    | .mode vs => vs).filter fun v => v != s.default && (normalize s v).isOk

/-- The candidate values telos accepts. -/
def accepted (s : Spec) : List String :=
  -- `Main` reads these two
  if s.key == "help" then ["true"]
  else if s.key == "output" then telosOutputTags
  else (candidates s).filter fun v => (apply #[{ key := s.key, value := v }]).isOk

/-- `Main` reads these, not `apply`. -/
def readByMain (s : Spec) : Bool := s.key == "help" || s.key == "output"

def implemented (s : Spec) : Bool := !(accepted s).isEmpty

/-- Every value accepted other than the default changes the run: none is
silently ignored. (`TelosTests/Cvc5Options.lean`) -/
def hasEffect (s : Spec) : Bool :=
  readByMain s || (accepted s).all fun v =>
    match apply #[{ key := s.key, value := v }] with
    | .ok a => a != {}
    | .error _ => false

/-- The option as written on the command line, with the values telos accepts. -/
def synopsis (s : Spec) : String :=
  let name := match s.type with
    | .bool => (if s.alternate then "--[no-]" else "--") ++ s.key
    | .int _ _ => s!"--{s.key}=N"
    | .real => s!"--{s.key}=X"
    | .string => s!"--{s.key}=VALUE"
    | .mode vs =>
      let ok := accepted s
      let vs := if s.key == "output" then ok
        else if ok.isEmpty then vs else vs.filter fun v => v == s.default || ok.contains v
      (if s.key == "output" then "-o " else s!"--{s.key}=") ++ "|".intercalate vs
  match s.short with
  | some c => if s.key == "output" then name else s!"{name}, -{c}"
  | none => name

private def regularMark (s : Spec) : String := if s.regular then " [r]" else ""

/-- The cvc5 options with an effect in telos, for `--help`. (A function: a
constant would be computed each time telos starts.) -/
def cvc5Supported (_ : Unit) : String :=
  let on := table.toList.filter fun s => implemented s && !readByMain s
  group "Options shared with cvc5 (also with set-option)"
    (on.map fun s =>
      -- cvc5's text can point to `--key=help`, which telos does not have
      (synopsis s, (s.help.splitOn s!", see --{s.key}=help").headD "" ++ regularMark s)) ++
  "\n[r] marks cvc5's regular options: as in cvc5's safe mode, at most one can be set.\n"

/-- cvc5's safe-mode options by how telos takes them, for `--help-cvc5`.
`scripts/testbed.py` reads the last section. -/
def cvc5Report (_ : Unit) : String :=
  let (on, off) := table.toList.partition implemented
  let (wont, maybe) := off.partition fun s => (wontSupport? s.key).isSome
  let line (s : Spec) : String :=
    let missing := match s.type with
      | .mode _ =>
        let ok := accepted s
        if ok.isEmpty then [] else (candidates s).filter (!ok.contains ·)
      | _ => []
    s!"  {synopsis s}{regularMark s}\n" ++
      if missing.isEmpty then "" else s!"      not implemented: {", ".intercalate missing}\n"
  let lines (os : List Spec) := String.join (os.map line)
  s!"cvc5's safe-mode options in telos (cvc5 {cvc5Rev})\n" ++
  "[r] marks regular options, of which safe mode allows one.\n\n" ++
  s!"Implemented ({on.length}):\n" ++ lines on ++
  s!"\nMay be supported in the future ({maybe.length}); until then, only cvc5's default is accepted\n(and no use of --incremental):\n" ++
  lines maybe ++
  s!"\nWon't be supported ({wont.length}); any use is an error:\n" ++
  String.join (wontSupport.map fun (why, keys) =>
    s!"\n {why}:\n" ++ lines (wont.filter (keys.contains ·.key)))

end Telos.Frontend.Help
