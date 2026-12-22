import Telos.Frontend.Cvc5Options

/-!
# The help on options

`telos --help` lists the cvc5 options telos supports, and `telos --help-cvc5`
compares them with all that cvc5 accepts in safe mode. Neither has a list of its
own: each option of cvc5's table is tried on `Cvc5Opt.apply`, which decides what
telos accepts. `docs/cvc5-options.txt` records `--help-cvc5`, and CI checks it.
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

/-- How telos takes a cvc5 option. -/
inductive Support where
  /-- Some value other than the default changes the run. -/
  | implemented
  /-- Other values are accepted, but change nothing. -/
  | noEffect
  /-- Only the default value is accepted. -/
  | unimplemented
  deriving BEq

/-- The values to try for an option, other than its default. -/
def candidates (s : Spec) : List String :=
  (match s.type with
    | .bool => ["true", "false"]
    | .int _ _ => ["0", "1", "2"]
    | .real => ["0.5", "1.0"]
    | .string => ["smt2"]
    | .mode vs => vs).filter fun v => v != s.default && (normalize s v).isOk

/-- The candidate values telos accepts. -/
def accepted (s : Spec) : List String :=
  -- `Main` reads these two
  if s.key == "help" then ["true"]
  else if s.key == "output" then telosOutputTags
  else (candidates s).filter fun v => (apply #[{ key := s.key, value := v }]).isOk

def support (s : Spec) : Support :=
  let vs := accepted s
  if vs.isEmpty then .unimplemented
  else if s.key == "help" || s.key == "output" then .implemented
  else if vs.any fun v => match apply #[{ key := s.key, value := v }] with
      | .ok a => a != {}
      | .error _ => false then .implemented
  else .noEffect

/-- The options cvc5 accepts in safe mode (`checkSafe`). -/
def safeOptions : List Spec :=
  table.toList.filter fun s => s.category == .common || (s.category == .regular && s.noSupport.isEmpty)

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

private def regularMark (s : Spec) : String := if s.category == .regular then " [r]" else ""

/-- The cvc5 options with an effect in telos, for `--help`. -/
def cvc5Supported : String :=
  let on := safeOptions.filter fun s => support s == .implemented && s.key != "help" && s.key != "output"
  group "Options shared with cvc5 (also with set-option)"
    (on.map fun s =>
      -- cvc5's text can point to `--key=help`, which telos does not have
      (synopsis s, (s.help.splitOn s!", see --{s.key}=help").headD "" ++ regularMark s)) ++
  "\n[r] marks cvc5's regular options: as in cvc5's safe mode, at most one can be set.\n"

/-- cvc5's safe-mode options by how telos takes them, for `--help-cvc5`. -/
def cvc5Report : String :=
  let sect (title : String) (k : Support) : String :=
    let os := safeOptions.filter (support · == k)
    s!"{title} ({os.length}):\n" ++ String.join (os.map fun s =>
      let missing := match s.type with
        | .mode _ =>
          let ok := accepted s
          if ok.isEmpty then [] else (candidates s).filter (!ok.contains ·)
        | _ => []
      s!"  {synopsis s}{regularMark s}\n" ++
        if missing.isEmpty then "" else s!"      not implemented: {", ".intercalate missing}\n")
  s!"cvc5's safe-mode options in telos (cvc5 {cvc5Rev})\n\n" ++
  sect "Implemented" .implemented ++ "\n" ++
  sect "Accepted, without effect" .noEffect ++ "\n" ++
  sect "Not implemented: only cvc5's default value is accepted" .unimplemented ++
  "\n[r] marks regular options, of which safe mode allows one. Not listed: the\n" ++
  s!"{table.size - safeOptions.length} options that safe mode excludes.\n"

end Telos.Frontend.Help
