import Telos.Core.Sexp
import Telos.Core.Node.Node

/-! SMT-LIB atoms and indexed literals. The reader constructs literal nodes
directly. Each input is checked even when elaboration skips a subterm. -/

namespace Telos.Frontend.Elab

private def digit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

/-- The position follows the backslash. Leave malformed escapes untouched.
Work in code points since a surrogate cannot be represented by a Lean Char. -/
private def escape? {s : String} (start : s.Pos) : Option (Nat × s.Pos) := do
  guard (start.get? == some 'u')
  let mut p := start.next!
  let braced := p.get? == some '{'
  if braced then p := p.next!
  let mut n := 0
  for i in [:if braced then 5 else 4] do
    let c ← p.get?
    if braced && i > 0 && c == '}' then break
    guard c.isHexDigit
    n := 16 * n + digit c
    p := p.next!
  if braced then
    guard (n < 0x30000 && p.get? == some '}')
    p := p.next!
  return (n, p)

private def stringCodes (body : String) : List Nat := Id.run do
  let mut p := body.startPos
  let mut codes := []
  while let some c := p.get? do
    p := p.next!
    if c == '\\' then
      if let some (n, rest) := escape? p then
        codes := n :: codes
        p := rest
        continue
    if c == '"' && p.get? == some '"' then p := p.next!
    codes := c.toNat :: codes
  return codes.reverse

private def bits (digits : String.Slice) (width : Nat) : Option Node := do
  guard (!digits.isEmpty)
  let mut v := 0
  for c in digits do
    guard (if width == 1 then c == '0' || c == '1' else c.isHexDigit)
    v := (v <<< width) + digit c
  return .const (.bitVector (width * digits.utf8ByteSize) v)

private def number (a : String) : Option Node := do
  if let some n := a.toInt? then return .const (.integer n)
  if let [num, den] := a.splitOn "/" then
    let d ← den.toInt?
    guard (d != 0)
    return .const (.rational ((← num.toInt? : Int) / (d : Rat)))
  let [whole, frac] := a.splitOn "." | none
  -- Lean's toNat? also accepts underscores between digits.
  guard (!a.contains '_')
  let sign : Int := if whole.startsWith "-" then -1 else 1
  let w ← (whole.dropPrefix "-").toNat?
  let f ← frac.toNat?
  let scale := 10 ^ frac.length
  return .const (.rational (mkRat (sign * (w * scale + f : Nat)) scale))

def literal (a : String) : Option Node := do
  guard (!a.isEmpty)
  if a.front.isDigit || a.front == '-' then number a
  else if a.startsWith "#b" then bits (a.drop 2) 1
  else if a.startsWith "#x" then bits (a.drop 2) 4
  else if a.front == '"' && a.back == '"' && a.length ≥ 2 then
    return .const (.string (stringCodes ((a.drop 1).dropEnd 1).toString))
  else none

private def numeral? (s : String) : Option Nat := do
  guard (s.all Char.isDigit && !(s.length > 1 && s.startsWith "0"))
  s.toNat?

/-- Indexed literals as in Logos's `readInputs`. Check the value fits before
constructing the node, without expanding a width into a string of bits. -/
def indexedLiteral? (name idx : String) : Except String (Option Node) := do
  if name == "char" then
    if idx.startsWith "#x" && idx.length ≤ 7 then
      if let some (.const (.bitVector _ n)) := literal idx then
        if n < 0x30000 then return some (.const (.string [n.toNat]))
    throw "char expects one to five hexadecimal digits in the range #x0 to #x2FFFF"
  unless name.startsWith "bv" do return none
  let some n := numeral? (name.drop 2).toString | return none
  let some w := numeral? idx | throw "expected a bit-vector width"
  if w == 0 then throw "a bit-vector width must be positive"
  if n.log2 ≥ w then throw s!"{n} does not fit in {w} bits"
  return some (.const (.bitVector w n))

def reserved (a : String) : Bool :=
  a == "!" || a == "Bool" || a == "par" || a == "let"

/-- A quoted name loses its bars only when it still denotes the same
symbol. A bare let in a proof names the symbol |let|. -/
def canon (a : String) : String := Id.run do
  if a == "let" then return "|let|"
  if a.startsWith "|" && a.endsWith "|" then
    let inner := ((a.drop 1).dropEnd 1).toString
    if isSimpleSymbol inner && !reserved inner && (literal inner).isNone then return inner
  return a

private def checkAtom (a : String) : Except String Unit := do
  if a.isEmpty then throw "Error: empty atom"
  if a.front == '"' then
    for c in a do
      if c.toNat < 32 || c.toNat > 126 then
        throw s!"Error: the string literal {a} contains the character with code \
                  {c.toNat}, which has to be written as an escape sequence such \
                  as \\u\{{String.ofList (Nat.toDigits 16 c.toNat)}}"
  else if a.front == '|' then
    for c in (a.drop 1).dropEnd 1 do
      if c == '\\' || c.toNat == 127 || (c.toNat < 32 && !"\t\r\n".contains c) then
        throw s!"Error: the quoted symbol {a} contains the character with code \
                  {c.toNat}, which a quoted symbol may not contain"
  else if a.front == ':' then
    unless isSimpleSymbol (a.drop 1).toString do throw s!"Error: {a} is not a keyword"
  else if a.startsWith "#b" && a.length > 2 then
    unless (a.drop 2).all (fun (c : Char) => c == '0' || c == '1') do
      throw s!"Error: {a} is not a binary literal"
  else if a.startsWith "#x" && a.length > 2 then
    unless (a.drop 2).all Char.isHexDigit do throw s!"Error: {a} is not a hexadecimal literal"
  else if a.front.isDigit then
    unless a.all (fun (c : Char) => c.isDigit || c == '.' || c == '/') && (number a).isSome do
      throw s!"Error: {a} is not a numeral, a decimal or a rational"
  else if a.startsWith "eo::" then
    throw s!"Error: {a} is not a symbol; as in Ethos, the Eunoia builtin symbols \
              (eo::) are not supported in proofs or reference files"
  else if !isSimpleSymbol a then
    throw s!"Error: {a} is not a symbol; a symbol with other characters has to \
              be quoted, as in |{a}|"

def checkAtoms : Logos.Sexp → Except String Unit
  | .atom a => checkAtom a
  | .expr ss => do for _h : s in ss do checkAtoms s

end Telos.Frontend.Elab
