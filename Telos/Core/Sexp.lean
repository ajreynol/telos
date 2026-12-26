/-! S-expression input shared by SMT-LIB scripts, theory traces and the proof printer. -/

namespace Telos

/-- Parsed syntax. Atoms retain their original spelling, including quotes. -/
inductive Sexp where
  | atom (text : String)
  | expr (items : List Sexp)
  deriving Repr, BEq, Inhabited

/-- Closes the termination goals of a recursion on the parts of an S-expression. -/
macro "sexp_decreasing" : tactic =>
  `(tactic| (simp_wf; (try have := List.sizeOf_lt_of_mem ‹_ ∈ _›); simp_all <;> omega))

/-- The spelling of an unquoted SMT-LIB symbol, before checking for
reserved words and literals such as `-5`. -/
def isSimpleSymbol (s : String) : Bool :=
  !s.isEmpty && !s.front.isDigit && s.all fun (c : Char) =>
    c.isAlphanum || "~!@$%^&*_-+=<>.?/".contains c

/-- Whether a symbol is read back as itself without bars. As cvc5's
`quoteSymbol`, `!`, `par` and what starts as a negative number (`-1`) are not:
proof readers take signed literals. -/
def isUnquotedSymbol (s : String) : Bool :=
  isSimpleSymbol s && s != "!" && s != "par" &&
    !(s.front == '-' && ((s.drop 1).front?.any Char.isDigit))

/-- A symbol, quoted with `|…|` unless it is read back without. -/
def Eunoia.symbol (s : String) : String :=
  if isUnquotedSymbol s then s
  -- (a name read as written, quoted already)
  else if 2 ≤ s.length && s.front == '|' && s.back == '|' then s
  else "|" ++ s ++ "|"

/-- Whether `c` ends a symbol or a literal without quotes. -/
def endsSymbol (c : Char) : Bool :=
  c.isWhitespace || c == '(' || c == ')' || c == ';' || c == '|' || c == '"'

/-- Read a sequence of S-expressions without recursing on nesting depth.
Each atom is copied once from the input, preserving the bars of quoted
symbols and the doubled quotes of string literals. Diagnostics use byte offsets. -/
def readSexps (input : String) : Except String (List Sexp) := do
  let mut parents : List (List Sexp) := []
  let mut items := []
  let mut pos := input.startPos
  while let some c := pos.get? do
    let start := pos
    pos := pos.next!
    if c.isWhitespace then continue
    match c with
    | ';' =>
      while let some d := pos.get? do
        pos := pos.next!
        if d == '\n' || d == '\r' then break
    | '(' =>
      parents := items :: parents
      items := []
    | ')' =>
      let prev :: rest := parents | throw s!"offset {start.offset.byteIdx}: expected end of input"
      parents := rest
      items := .expr items.reverse :: prev
    | _ =>
      if c == '"' || c == '|' then
        repeat
          let some d := pos.get? | throw s!"offset {pos.offset.byteIdx}: unexpected end of input"
          pos := pos.next!
          if d == c then
            if c == '"' && pos.get? == some '"' then pos := pos.next!
            else break
      else
        while let some d := pos.get? do
          if endsSymbol d then break
          pos := pos.next!
      items := .atom (input.extract start pos) :: items
  if !parents.isEmpty then throw s!"offset {pos.offset.byteIdx}: expected ')'"
  return items.reverse

end Telos
