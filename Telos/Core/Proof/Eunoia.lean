import Cpc.Parser
import Telos.Core.Check.CheckType
import Telos.Core.Sexp
import Telos.Core.Native.TermOrder
import Telos.Core.Node.OfEo
import Telos.Core.Node.Print
import Telos.Core.Node.SmtTypeFast

/-!
# Printing Logos terms in Eunoia syntax

`Eunoia.print` writes a `Term` so that Logos's parser (and Ethos) reads it back
as the same term. Operator names come from the parser's own operator table
(`Eo.parserOps`), read in the other direction, so they stay in sync with
the signature.

The printer is not trusted: a printed proof is re-checked by whoever reads it,
and telos's tests check that Logos accepts the proofs it prints
(`TelosTests/Frontend.lean`).
-/

open Eo

namespace Telos.Eunoia

/-- What the printer needs to know about an operator of the signature. -/
structure OpInfo where
  name : String
  indexArity : Nat
  /-- Whether the parser appends a nil determined by the first element. -/
  typedNil : Bool
  /-- Whether the operator binds variables, like `forall`. -/
  isBinder : Bool
  /-- For an operator applied to a list built from its arguments, like
  `distinct`, how the parser builds that list. -/
  argList : Option UserOp := none

/-- The placeholder index used to look up an indexed operator. -/
def dummyIndex : Term := .Numeral 0

/-- The table key of an operator head: its indices replaced by `dummyIndex`. -/
def headKey : Term → Term
  | .UOp1 op _ => .UOp1 op dummyIndex
  | .UOp2 op _ _ => .UOp2 op dummyIndex dummyIndex
  | .UOp3 op _ _ _ => .UOp3 op dummyIndex dummyIndex dummyIndex
  | t => t

/-- The indices of an indexed operator head. -/
def headIndices : Term → List Term
  | .UOp1 _ i => [i]
  | .UOp2 _ i j => [i, j]
  | .UOp3 _ i j k => [i, j, k]
  | _ => []

/-- The signature's operators, by head term. The first declaration of a head
wins. Builtin literals and lists are printed directly. A definition expands
to a term that we print using its underlying operators. -/
def opTable : Std.TreeMap Term OpInfo NativeArithmetic.termCmp :=
  parserOps.foldl (init := {}) fun m d =>
    let head : Option Term := match d.head with
      | .funType => some .FunType
      | .uop op => some (.UOp op)
      | .uop1 op => some (.UOp1 op dummyIndex)
      | .uop2 op => some (.UOp2 op dummyIndex dummyIndex)
      | .uop3 op => some (.UOp3 op dummyIndex dummyIndex dummyIndex)
      | .bool | .boolFalse | .boolTrue | .listCons | .listNil | .defn _ => none
    match head with
    | none => m
    | some h =>
      if m.contains h then m else
      let argList := match d.arity with
        | .argList (.uop op) => some op
        | _ => none
      m.insert h { name := d.name, indexArity := d.indexArity,
                   typedNil := d.arity matches .rightAssocNil .typed,
                   isBinder := d.binder.isSome, argList }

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

/-- The elements and tail of `(op x₁ (op x₂ … (op xₙ tail)))`. -/
def rightAssocElems (h : Term) : Term → List Term × Term
  | .Apply (.Apply h' x) rest =>
    if h' == h then let (xs, t) := rightAssocElems h rest; (x :: xs, t) else ([], .Apply (.Apply h' x) rest)
  | t => ([], t)

/-- The variable `t` named `s` can be written by its name: the nearest binder
of that name binds `t`. Distinct variables may have one name (two quantifiers
that prenexing merges, for example), and then the others are hidden. -/
def isVisible (bound : List Term) (s : SmtEval.native_String) (t : Term) : Bool :=
  (bound.find? fun | .Var (.String s') _ => s' == s | _ => false) == some t

/-- Print the reader's native sort arguments without rebuilding a Logos
datatype declaration for each occurrence. -/
private def datatypeName (N : Names) (render : TypeNode → String) (s : String) : String :=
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

/-- Print a term in Eunoia syntax. `bound` are the variables of the enclosing
binders, the nearest first. -/
partial def printIn (N : Names) (bound : List Term) (t : Term) : String :=
  let print := fun (_ : Names) => printIn N bound
  match t with
  | .Boolean b => if b then "true" else "false"
  | .Numeral n => toString n
  | .Rational q => s!"{q.num}/{q.den}"
  | .String s => stringLit s
  -- The empty bit-vector has no `#b` literal; the signature names it `@bv_empty`.
  | .Binary w v => if w == 0 then "@bv_empty" else binaryLit w v
  | .Var (.String s) T =>
    let x := nativeStringToString s
    -- Declared constants are `UConst`s, so a variable is bound.
    if isVisible bound s t then symbol x
    else s!"(@var {stringLit s} {print N T})"
  | .Bool => "Bool"
  | .Type => "Type"
  | .FunType => "->"
  | .__eo_List => "@List"
  | .__eo_List_nil => "@list.nil"
  | .__eo_List_cons => "@list"
  | .USort i => printSort N (.sort i)
  -- An instance of a parametric datatype (`.par_k_D`) is written `(D T₁ … Tₙ)`.
  | .DatatypeType s _ => datatypeName N (printSort N) (nativeStringToString s)
  | .DatatypeTypeRef s =>
    symbol (if N.monomorphicDatatypes then nativeStringToString s else DtNames.baseName (nativeStringToString s))
  -- A nullary constructor of a parametric datatype is written with its type,
  -- `(as C (D T₁ … Tₙ))`, as cvc5 does, so that the parser can pick the
  -- instance; applied, or as the argument of a tester, it is bare (`consSym`,
  -- `printIndex`).
  | .DtCons s _ i =>
    let c := consSym s i
    let d := nativeStringToString s
    if N.monomorphicDatatypes || (N.dt.instArgs d).isEmpty then c
    else s!"(as {c} {datatypeName N (printSort N) d})"
  | .DtSel s _ i j =>
    let d := nativeStringToString s
    symbol (if N.monomorphicDatatypes then monomorphicSelName N d i j
      else (N.dt.sel (DtNames.baseName d) i j).getD s!"{d}.c{i}.s{j}")
  -- Constants whose (implicit) parameter is their type are written with `as`,
  -- as the signature does: `(as set.empty (Set Int))`.
  | .UOp1 UserOp1.set_empty T => s!"(as set.empty {print N T})"
  | .UOp1 UserOp1.seq_empty T => s!"(as seq.empty {print N T})"
  -- Declared constants are numbered by their names (`constId`).
  | .UConst i _ => symbol (Telos.Node.constName i)
  -- a list argument of a rule, `(@list x₁ … xₙ)`
  | .Apply (.Apply .__eo_List_cons x) rest =>
    let (xs, tail) := rightAssocElems .__eo_List_cons rest
    if tail == .__eo_List_nil then "(" ++ " ".intercalate ("@list" :: (x :: xs).map (print N)) ++ ")"
    else s!"(@list {print N x} {print N rest})"
  | .Apply .. =>
    let (h, xs) := eoSpine t
    match opTable.get? (headKey h) with
    | some info =>
      if info.isBinder then
        match xs with
        | [vs, body] =>
          match eoListElems vs with
          | some bvs =>
            let decls := bvs.map fun v => match v with
              | .Var (.String s) T => s!"({symbol (nativeStringToString s)} {print N T})"
              | v => s!"({print N v} ?)"
            s!"({info.name} ({" ".intercalate decls}) {printIn N (bvs.reverse ++ bound) body})"
          | none => curried h xs
        | _ => curried h xs
      else if let some op := info.argList then
        -- `(distinct (@tlist x₁ … xₙ))` is written `(distinct x₁ … xₙ)`.
        match xs with
        | [.Apply (.Apply lh x) rest] =>
          let (elems, tail) := rightAssocElems lh rest
          if lh == .UOp op && tail == __eo_nil lh (CheckType.inferType x).1 then
            app (headName info h) (x :: elems)
          else curried h xs
        | _ => curried h xs
      else if info.typedNil then
        let (elems, tail) := rightAssocElems h t
        match elems with
        | x :: _ =>
          if tail == __eo_nil h (CheckType.inferType x).1 then app (headName info h) elems
          else curried h xs
        | [] => curried h xs
      else
        -- An indexed operator takes its (opaque) indices as leading
        -- arguments, as the signature writes it: `(extract 1 0 x)`.
        if info.indexArity == 0 then app info.name xs
        else s!"({info.name} {" ".intercalate ((headIndices h).map printIndex ++ xs.map (print N))})"
    | none =>
      match h with
      | .DtCons s _ i => app (consSym s i) xs
      | .Var .. | .UConst .. | .DtSel .. => app (print N h) xs
      | _ => curried h xs
  | _ =>
    match opTable.get? (headKey t) with
    | some info => headName info t
    | none => s!"<unprintable>"
where
  print (_ : Names) (t : Term) : String := printIn N bound t
  /-- The name of a constructor, without its type. -/
  consSym (s : SmtEval.native_String) (i : Nat) : String :=
    let name := nativeStringToString s
    symbol (if N.monomorphicDatatypes then monomorphicConsName N name i
      else (N.dt.cons (DtNames.baseName name) i).getD s!"{name}.c{i}")
  /-- A tester's constructor is an opaque argument. If it is overloaded,
  Ethos needs its full type to select the correct monomorphic constructor. -/
  printIndex (t : Term) : String :=
    match t with
    | .DtCons s d i => Id.run do
      let c := consSym s i
      if !N.overloaded.contains c then return c
      let some T := TypeNode.ofEo (.DatatypeType s d) | return c
      if N.dt.isParametric T then return c
      let some fields := T.dtFields? i | return c
      return s!"(as {c} {printSort N (TypeNode.mkFunctionType fields T)})"
    | t => print N t
  headName (info : OpInfo) (h : Term) : String :=
    if info.indexArity == 0 then info.name
    -- a skolem function's indices are its arguments: `(@quantifiers_skolemize q 2)`
    else if info.name.startsWith "@" then s!"({info.name} {" ".intercalate ((headIndices h).map (print N))})"
    else s!"(_ {info.name} {" ".intercalate ((headIndices h).map printIndex)})"
  app (f : String) (xs : List Term) : String :=
    s!"({f} {" ".intercalate (xs.map (print N))})"
  /-- Explicit curried application, `(_ f x)`, for spines that are not a plain
  application of an operator. -/
  curried (h : Term) (xs : List Term) : String :=
    xs.foldl (fun acc x => s!"(_ {acc} {print N x})") (print N h)

/-- Print a closed term in Eunoia syntax. -/
def print (N : Names) (t : Term) : String := printIn N [] t

end Telos.Eunoia
