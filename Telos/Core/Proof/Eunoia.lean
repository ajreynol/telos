import Telos.Core.Sexp
import Telos.Core.Node.Key
import Telos.Core.Node.Print
import Telos.Core.Node.ConstId

/-!
# Printing Telos nodes in Eunoia syntax

Use the reader's sort and datatype names, the operator names on `Kind` and
`SkolemId`, and the CPC conventions for binders, indices and literals.
The parser reconstructs the curried applications and list terminators.
-/

namespace Telos.Eunoia

/-- Concrete constructor names contain only simple symbol characters, even
when the datatype's source name contains spaces or quotation bars. -/
def monomorphicConsName (N : Names) (name : String) (i : Nat) : String :=
  s!"{N.monomorphicPrefix}{constId name}.c{i}"

def monomorphicSelName (N : Names) (name : String) (i j : Nat) : String :=
  s!"{monomorphicConsName N name i}.s{j}"

/-- An SMT-LIB string literal for a list of code points. -/
def stringLit (cs : List Nat) : String :=
  "\"" ++ String.join (cs.map fun c =>
    if c == 34 then "\"\""
    else if 32 ≤ c ∧ c ≤ 126 then (Char.ofNat c).toString
    else "\\u{" ++ String.ofList (Nat.toDigits 16 c) ++ "}") ++ "\""

/-- `#b…`: a bit-vector literal of the given width. -/
def binaryLit (w v : Int) : String :=
  let w := w.toNat
  let v := v.toNat
  "#b" ++ String.ofList ((List.range w).reverse.map fun i => if v.testBit i then '1' else '0')

/-- Print the reader's native sort arguments without rebuilding a Logos
datatype declaration for each occurrence. -/
def datatypeName (N : Names) (render : TypeNode → String) (s : String) : String :=
  if N.monomorphicDatatypes then symbol s else
  let d := symbol (DtNames.baseName s)
  match N.dt.instArgs s with
  | [] => d
  | args => "(" ++ " ".intercalate (d :: args.map render) ++ ")"

/-- A native sort in the CPC signature's syntax. -/
partial def printSort (N : Names) : TypeNode → String
  | .string => "(Seq Char)"
  | .bitVector w => s!"(BitVec {w})"
  | .array i e => s!"(Array {printSort N i} {printSort N e})"
  | .sequence e => s!"(Seq {printSort N e})"
  | .set e => s!"(Set {printSort N e})"
  | .function a r => s!"(-> {printSort N a} {printSort N r})"
  | .sort i => match N.dt.sort i with
    | none => s!"@sort{i}"
    | some (s, []) => symbol s
    | some (s, args) => "(" ++ " ".intercalate (symbol s :: args.map (printSort N)) ++ ")"
  | .datatype s _ => datatypeName N (printSort N) s
  | .typeRef s => symbol (if N.monomorphicDatatypes then s else DtNames.baseName s)
  | T@(.tuple ..) =>
    match T.tupleFields? with
    | some fs => "(" ++ " ".intercalate ("Tuple" :: fs.map (printSort N)) ++ ")"
    | none => T.toSmtLib
  | T => T.toSmtLib

/-- Applied constructors and tester indices use the bare symbol. A
standalone parametric constructor also needs its result sort. -/
private def constructorName (N : Names) (T : TypeNode) (i : Nat) : String :=
  match T with
  | .datatype s _ =>
    symbol (if N.monomorphicDatatypes then monomorphicConsName N s i else N.dt.consName T i)
  | _ => "<unprintable>"

private def printConst (N : Names) : Const → String
  | .boolean b => toString b
  | .integer i => toString i
  | .rational q => s!"{q.num}/{q.den}"
  | .string cs => stringLit cs
  | .bitVector w v => if w == 0 then "@bv_empty" else binaryLit w v
  | .emptySet T => s!"(as set.empty {printSort N (.set T)})"
  | .emptySeq T => s!"(as seq.empty {printSort N (.sequence T)})"
  | .dtCons T i =>
    let c := constructorName N T i
    if !N.monomorphicDatatypes && N.dt.isParametric T then s!"(as {c} {printSort N T})" else c
  | .dtSel T@(.datatype s _) i j =>
    symbol (if N.monomorphicDatatypes then monomorphicSelName N s i j else N.dt.selName T i j)
  | .dtSel .. => "<unprintable>"

/-- A tester's constructor is an opaque argument. Ethos needs the full
function type of an overloaded monomorphic constructor. -/
private def testerIndex (N : Names) (T : TypeNode) (i : Nat) : String := Id.run do
  let c := constructorName N T i
  if !N.overloaded.contains c || N.dt.isParametric T then return c
  let some fields := T.dtFields? i | return c
  return s!"(as {c} {printSort N (TypeNode.mkFunctionType fields T)})"

/-- An applied operator in a node or a packed proof argument. CPC takes
indices and function skolem cache values as leading operands. -/
def appHead (N : Names) (render : Node → String) : Op → String
  | .kind k => k.smtLibName
  | .indexed k is => is.foldl (fun s i => s ++ " " ++ toString i) k.smtLibName
  | .node .APPLY_TESTER (.const (.dtCons T i)) => "is " ++ testerIndex N T i
  | .node .APPLY_CONSTRUCTOR (.const (.dtCons T i)) => constructorName N T i
  | .node .APPLY_UPDATER f => "update " ++ render f
  | .node .APPLY_UF (.skolem id vals) =>
    vals.foldl (fun s v => s ++ " " ++ render v) id.name
  | .node _ f => render f

/-- Write the node directly in Eunoia syntax. The parser supplies the
terminators of n-ary operators and the typed list for `distinct`. Only
closed subterms may be shared across binders. -/
partial def printNode (N : Names) (n : Node) (names : Std.HashMap Key String := {}) : String :=
  write [] "" n
where
  write (bound : List Node) (out : String) (t : Node) : String := Id.run do
    if let some name := names.get? ⟨t⟩ then return out ++ name
    match t with
    | .const c => return out ++ printConst N c
    | .var x _ => return out ++ symbol x
    | .boundVar x T =>
      -- A nearer binder may hide a different variable with this name.
      if (bound.find? fun | .boundVar y _ => x == y | _ => false) == some t then
        return out ++ symbol x
      return out ++ s!"(@var {stringLit (x.toList.map Char.toNat)} {printSort N T})"
    | .skolem id cs => return app bound out id.name cs
    | .app (.kind .BOUND_VAR_LIST) vs =>
      if vs.isEmpty then return out ++ "@list.nil"
      return app bound out "@list" vs
    | .app (.kind k) cs =>
      if k == .FORALL || k == .EXISTS then
        let some (Node.app (.kind .BOUND_VAR_LIST) vs) := cs[0]? | return out ++ "<unprintable>"
        let some body := cs[1]? | return out ++ "<unprintable>"
        -- SMT-LIB has a separate namespace for sorts. An Eunoia binder
        -- would capture later uses of a sort of the same name. Apply the
        -- quantifier to its explicit variable list without opening a scope.
        if vs.any (fun | .boundVar x _ => N.sortNames.get.contains x | _ => false) then
          let start := out ++ s!"(_ (_ {k.smtLibName} (@list"
          let vars := vs.foldl (fun acc v => write [] (acc.push ' ') v) start
          return (write bound (vars ++ ")) ") body).push ')'
        let decls := vs.toList.map fun
          | .boundVar x T => s!"({symbol x} {printSort N T})"
          | _ => "<unprintable>"
        let start := out ++ s!"({k.smtLibName} ({" ".intercalate decls}) "
        return (write (vs.toList.reverse ++ bound) start body).push ')'
      if k == .TUPLE then
        -- A shared tail is still part of this tuple, never a field.
        return tuple bound (out ++ "(tuple") t
      return app bound out k.smtLibName cs
    | .app (.node .APPLY_CONSTRUCTOR f) #[] => return write bound out f
    | .app op cs => return app bound out (appHead N (write bound "") op) cs
  app (bound : List Node) (out head : String) (cs : Array Node) : String :=
    if cs.isEmpty then out ++ head else
    (cs.foldl (fun acc c => write bound (acc.push ' ') c) (out.push '(' ++ head)).push ')'
  tuple (bound : List Node) (out : String) : Node → String
    | .app (.kind .TUPLE) #[a, rest] => tuple bound (write bound (out.push ' ') a) rest
    | .app (.kind .TUPLE_UNIT) #[] => out.push ')'
    | _ => out ++ "<unprintable>)"

end Telos.Eunoia
