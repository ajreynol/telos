import Lean.Data.PersistentHashMap
import Logos.Parser.Core
import Telos.Core.Node.Key
import Telos.Core.Node.SmtTypeFast
import Telos.Frontend.SmtOpsGen

/-!
# Reading SMT-LIB terms into nodes

telos reads the terms of a script into nodes itself, without Logos's parser
and the CPC terms it builds: a node is built for each subterm as it is read.
The terms mean what Logos's parser makes of them, read back by `Node.ofEo`:
the symbols of CPC are those of Logos's parser table (`SmtOps.decls`, generated
from it), with the same arities and overloads (`resolveOp`), a declared symbol
shadows an operator, a `define` is a macro read in the scope of its definition,
and a datatype block is ordered as Logos orders it (`productiveOrder`).

Annotations of quantifiers (`:pattern`, `:no-pattern`, `:qid`) are read here
too, into the quantifier's pattern list; Logos's parser has none (CPC terms
have no patterns).

Not read here: parametric datatypes and sorts, `lambda`, and the CPC symbols
whose nodes telos does not have. A script declaring a parametric datatype or
sort is refused as a whole (`Unsupported`), and read through Logos's parser
instead (`Script.readScript`).
-/

namespace Telos.Frontend.Elab

open Telos.Frontend.SmtOps
open Logos

/-- What a symbol stands for. -/
inductive Entry where
  /-- A term: a declared constant, a bound variable, a `let`, a `define`
  without parameters, an argument of a macro. -/
  | term (n : Node)
  | sort (T : TypeNode)
  /-- Constructor `i` of the datatype `T`, and its node (built once: the hash
  and type of a node of a datatype cover the whole declaration). -/
  | cons (T : TypeNode) (i : Nat) (op : Node)
  /-- Selector `j` of constructor `i` of the datatype `T`, and its node. -/
  | sel (T : TypeNode) (i j : Nat) (op : Node)
  /-- A `define` with parameters, read where it is used. -/
  | macro (params : List String) (body : Sexp)
  deriving Inhabited

/-- The symbols bound in a term, in their canonical spelling (`canonicalAtom`). -/
abbrev Scope := Lean.PersistentHashMap String Entry

/-- The declared symbols, in their canonical spelling, each with its
declarations, the latest first: SMT-LIB allows overloading (as Logos's
parser, `resolve`). -/
abbrev Globals := Lean.PersistentHashMap String (List Entry)

/-- The SMT-LIB symbols of CPC, by name, in the order of Logos's table. -/
def opTable : Std.HashMap String (Array Decl) :=
  decls.foldl (fun m d => m.insert d.name ((m.getD d.name #[]).push d)) {}

structure State where
  /-- The declarations, `define`s and datatypes read so far. -/
  globals : Globals := {}
  /-- The number of uninterpreted sorts (Logos's `USort`, from `1`). -/
  sortCount : Nat := 0
  /-- The nodes built, so that equal nodes are shared. -/
  interned : Std.HashMap Key Node := {}
  /-- The bound variables built, by name and sort as written (built once, as
  `Entry.cons`). -/
  bvars : Std.HashMap (String × String) Node := {}

/-- The reader's monad. An `EStateM` keeps no copy of the state to restore on
an error (no `Backtrackable` instance), so the maps of the state are updated
in place: an error leaves only nodes built and cached. -/
abbrev M := EStateM String State

/-- The marker of a script this reader does not read: the caller reads it
through Logos's parser. -/
def unsupportedPrefix : String := "unsupported by the direct reader: "

def unsupported {α} (msg : String) : M α := throw (unsupportedPrefix ++ msg)

def intern (n : Node) : M Node := do
  -- (the map taken out of the state, so that it is updated in place)
  let interned ← modifyGet fun s => (s.interned, { s with interned := {} })
  let (m, interned) := match interned[(⟨n⟩ : Key)]? with
    | some m => (m, interned)
    | none => (n, interned.insert ⟨n⟩ n)
  modify fun s => { s with interned }
  return m

def mkApp (op : Op) (cs : Array Node) : M Node := intern (.app op cs)

/-- The canonical spelling of an atom (`Logos.Parser.canonicalAtom`). -/
def canon (a : String) : String := Logos.Parser.canonicalAtom a

/-- The name of a variable: a symbol written with bars that it needs names
what the bars enclose (as Logos's binders). -/
def varName (a : String) : String :=
  let v := canon a
  if v.length ≥ 2 && v.startsWith "|" && v.endsWith "|" then
    String.ofList (v.toList.drop 1).dropLast
  else v

/-- A name a declaration, a definition or a binder introduces: a symbol, not a
literal, a keyword or one of Ethos's keywords (Logos's `parseSymbol`). -/
def symbol (a : String) : M String := do
  if (Logos.Parser.Literal.ofString a).isSome || a.startsWith ":" || a.startsWith "\"" ||
      Logos.Parser.proofKeywords.contains a then
    throw s!"expected a symbol, got {a}"
  return a

/-- The meanings of a symbol: the bound one, or the declarations. -/
def lookup (locals : Scope) (a : String) : M (List Entry) := do
  let a := canon a
  match locals.find? a with
  | some e => return [e]
  | none => return ((← get).globals.find? a).getD []

/-- The meaning of a symbol, the latest, where no choice by type is made. -/
def lookup1 (locals : Scope) (a : String) : M (Option Entry) :=
  return (← lookup locals a).head?

/-- Logos's `resolve`: the first well-typed reading, else the first. -/
def resolve (ns : List Node) : Option Node :=
  match ns with
  | [n] => some n
  | ns => ns.find? (·.getTypeF.isSome) <|> ns.head?

/-- The node of a literal. -/
def literal (a : String) : Option Node :=
  (Logos.Parser.Literal.ofString a).map fun
    | .numeral n => .const (.integer n)
    | .rational num den => .const (.rational ((num : Rat) / (den : Rat)))
    | .string codes => .const (.string codes)
    | .binary w v => .const (.bitVector w v)

/-! ## Sorts -/

partial def readSort (locals : Scope) (s : Sexp) : M TypeNode := do
  match s with
  | .atom a =>
    match a with
    | "Bool" => return .boolean
    | "Int" => return .integer
    | "Real" => return .real
    | "String" => return .string
    | "RegLan" => return .regExp
    | "UnitTuple" => return .unitTuple
    | _ =>
      -- (sorts have a namespace of their own: a bound variable does not hide one)
      let isSort : Entry → Bool := fun | .sort _ => true | _ => false
      let k := canon a
      let e := (locals.find? k).filter isSort <|>
        (((← get).globals.find? k).getD []).find? isSort
      match e with
      | some (.sort T) => return T
      | _ => throw s!"unknown sort {a}"
  | .expr [.atom "_", .atom "BitVec", .atom w] =>
    match Logos.Parser.Literal.ofString w with
    | some (.numeral n) => return .bitVector n
    | _ => throw s!"bad sort {s.serialize}"
  | .expr [.atom "Array", i, e] => return .array (← readSort locals i) (← readSort locals e)
  | .expr [.atom "Seq", .atom "Char"] => return .string
  | .expr [.atom "Seq", e] => return .sequence (← readSort locals e)
  | .expr [.atom "Set", e] => return .set (← readSort locals e)
  | .expr (.atom "->" :: args@(_ :: _ :: _)) =>
    let ts ← args.mapM (readSort locals)
    return (ts.dropLast.foldr .function (ts.getLast!))
  | .expr (.atom "Tuple" :: args) =>
    let ts ← args.mapM (readSort locals)
    return ts.foldr .tuple .unitTuple
  | _ => unsupported s!"the sort {s.serialize}"

/-- The type of a function with arguments `args` and result `ret` (curried). -/
def funType (args : List TypeNode) (ret : TypeNode) : TypeNode := args.foldr .function ret

/-! ## Terms -/

/-- The integer index of an indexed operator. -/
def numeralIdx (s : Sexp) : M Int :=
  match s with
  | .atom a => match Logos.Parser.Literal.ofString a with
    | some (.numeral n) => pure n
    | _ => throw s!"expected a numeral index, got {a}"
  | _ => throw s!"expected a numeral index, got {s.serialize}"

/-- `args` combined by the arity. -/
def assemble (name : String) (ar : SmtOps.Arity) (k : Kind) (args : Array Node) : M Node := do
  match ar with
  | .exact n =>
    if args.size != n then throw s!"{name} applied to {args.size} arguments"
    mkApp (.kind k) args
  | .rightAssocNil | .argList =>
    if args.size < 2 then unsupported s!"{name} applied to {args.size} arguments"
    mkApp (.kind k) args
  | .leftAssoc =>
    let some a := args[0]? | throw s!"{name} applied to no arguments"
    if args.size < 2 then throw s!"{name} applied to 1 argument"
    (args.extract 1).foldlM (fun acc b => mkApp (.kind k) #[acc, b]) a
  | .rightAssoc =>
    let some z := args.back? | throw s!"{name} applied to no arguments"
    if args.size < 2 then throw s!"{name} applied to 1 argument"
    (args.pop).foldrM (fun a acc => mkApp (.kind k) #[a, acc]) z
  | .chainable =>
    if args.size < 2 then throw s!"{name} applied to {args.size} arguments"
    if args.size == 2 then return ← mkApp (.kind k) args
    let steps ← (List.range (args.size - 1)).toArray.mapM fun i =>
      mkApp (.kind k) #[args[i]!, args[i + 1]!]
    mkApp (.kind .AND) steps

/-- The skolem `id` applied to `args`: its cache values, then the arguments of
an `APPLY_UF` of it. -/
def skolemApp (id : SkolemId) (args : Array Node) : M Node := do
  let n := id.numCacheVals
  if args.size < n then throw s!"too few arguments for a skolem"
  let k ← intern (.skolem id (args.extract 0 n))
  if args.size == n then return k
  mkApp (.node .APPLY_UF k) (args.extract n)

/-- The application of a declared symbol (or a `let`, a bound variable). -/
def applyEntry (name : String) (e : Entry) (args : Array Node) : M Node := do
  match e with
  | .term n => if args.isEmpty then return n else mkApp (.node .APPLY_UF n) args
  | .cons _ _ op => mkApp (.node .APPLY_CONSTRUCTOR op) args
  | .sel _ _ _ op =>
    if args.size != 1 then throw s!"selector {name} applied to {args.size} arguments"
    mkApp (.node .APPLY_SELECTOR op) args
  | .sort _ => throw s!"the sort {name} used as a term"
  | .macro .. => throw "internal error: a macro"

/-- Logos's `resolveOp`: among the declarations with `numIdx` indices, one of
exactly `numArgs` arguments, or else the first that admits them. -/
def resolveOp (ds : Array Decl) (numIdx numArgs : Nat) : Option Decl :=
  let ds := ds.filter (·.indexArity == numIdx)
  let exact := ds.find? fun d => match d.arity with
    | .exact n => n == numArgs
    | _ => false
  exact <|> ds.find? fun d => match d.arity with
    | .exact n => numArgs ≤ n
    | .leftAssoc | .rightAssoc | .chainable => numArgs ≥ 2
    | .argList => numArgs > 0
    | .rightAssocNil => true

mutual

partial def readTerm (locals : Scope) (s : Sexp) : M Node := do
  match s with
  | .atom a => atom locals a
  | .expr [] => throw "empty term"
  | .expr [.atom "as", .atom name, ty] => ascribe locals name ty
  | .expr [.atom "let", .expr bs, body] =>
    let mut inner := locals
    let mut seen : List String := []
    for b in bs do
      let .expr [.atom x, t] := b | throw s!"bad let binding {b.serialize}"
      let x := canon (← symbol x)
      if seen.contains x then throw s!"repeated let binding {x}"
      seen := x :: seen
      inner := inner.insert x (.term (← readTerm locals t))
    readTerm inner body
  | .expr [.atom q, .expr vs, body] =>
    if q == "forall" || q == "exists" then
      if !(← lookup locals q).isEmpty then return ← app locals s
      return ← quant locals (if q == "forall" then .FORALL else .EXISTS) vs body
    if q == "lambda" then unsupported "lambda"
    app locals s
  | .expr [.atom "!", t, .atom ":named", .atom _] => readTerm locals t
  | .expr (.atom "!" :: _) => throw s!"unsupported annotation: {s.serialize}"
  | _ => app locals s

partial def atom (locals : Scope) (a : String) : M Node := do
  let es ← lookup locals a
  if let some (.macro ps _) := es.head? then
    throw s!"{a} takes {ps.length} arguments and cannot be used unapplied"
  let bound ← es.filterMapM fun e => do
    match e with
    | .sort _ | .macro .. => pure none
    | e => some <$> applyEntry a e #[]
  let op ← try
      match opTable[canon a]? with
      | some ds =>
        let ds := ds.filter (·.indexArity == 0)
        match ds.find? (fun d => d.arity == SmtOps.Arity.exact 0) <|> ds[0]? with
        | some d => some <$> opApp a d #[] #[]
        | none => pure none
      | none => pure none
    catch e => if bound.isEmpty then throw e else pure none
  if let some n := resolve (bound ++ op.toList) then return n
  if let some n := literal a then return ← intern n
  throw s!"unknown identifier {a}"

/-- `(as name ty)`: an empty sequence or set, or a constructor. -/
partial def ascribe (locals : Scope) (name : String) (ty : Sexp) : M Node := do
  let es ← lookup locals name
  if !es.isEmpty then
    let T ← readSort locals ty
    for e in es do
      if let .cons T' _ _ := e then
        if T' == T then return ← applyEntry name e #[]
    throw s!"{name} cannot be ascribed the sort {ty.serialize}"
  match canon name with
  | "seq.empty" =>
    match ← readSort locals ty with
    | .string => intern (.const (.string []))
    | .sequence T => intern (.const (.emptySeq T))
    | _ => throw s!"bad sort for seq.empty: {ty.serialize}"
  | "set.empty" =>
    match ← readSort locals ty with
    | .set T => intern (.const (.emptySet T))
    | _ => throw s!"bad sort for set.empty: {ty.serialize}"
  | _ => unsupported s!"(as {name} {ty.serialize})"

partial def app (locals : Scope) (s : Sexp) : M Node := do
  let .expr (f :: argsS) := s | throw s!"bad term {s.serialize}"
  match f with
  | .atom name =>
    let es ← lookup locals name
    if let some (.macro ps body) := es.head? then
      if argsS.length != ps.length then
        throw s!"{name} takes {ps.length} arguments but is applied to {argsS.length}"
      let args ← argsS.mapM (readTerm locals)
      -- the body, in the scope of its definition (the global one) with the
      -- parameters bound to the arguments
      let scope := (ps.zip args).foldl (fun m (p, a) => m.insert p (.term a)) ({} : Scope)
      return ← readTerm scope body
    let args ← argsS.toArray.mapM (readTerm locals)
    let bound ← es.filterMapM fun e => do
      match e with
      | .sort _ | .macro .. => pure none
      | e =>
        -- (an overload that does not take these arguments is no reading)
        try some <$> applyEntry name e args
        catch err => if es.length == 1 then throw err else pure none
    let op ← try
        match opTable[canon name]? with
        | none => pure none
        | some ds =>
          if let some d := resolveOp ds 0 args.size then
            some <$> opApp name d #[] args
          else
            -- the flat indexed form, `(extract 1 0 x)`
            let flat := ds.filter fun d => d.indexArity > 0 && d.indexArity ≤ args.size
            let exact := flat.find? fun d => d.arity == SmtOps.Arity.exact (args.size - d.indexArity)
            let some d := exact <|> flat[0]?
              | throw s!"no declaration of {name} takes {args.size} arguments"
            some <$> opApp name d (argsS.take d.indexArity).toArray (args.extract d.indexArity)
      catch e => if bound.isEmpty then throw e else pure none
    match resolve (bound ++ op.toList) with
    | some n => return n
    | none => throw s!"unknown function {name}"
  | .expr (.atom "_" :: .atom name :: idxs) =>
    let some ds := opTable[canon name]? | unsupported s!"the indexed symbol {name}"
    -- with no declaration of as many indices, `_` is a curried application
    -- (Logos's `parseUnderscoreApp`): `((_ divisible 2) x)` is `(divisible 2 x)`
    if !ds.any (·.indexArity == idxs.length) then
      return ← app locals (.expr (.atom name :: idxs ++ argsS))
    let args ← argsS.toArray.mapM (readTerm locals)
    let some d := resolveOp ds idxs.length args.size
      | throw s!"no declaration of {name} takes {idxs.length} indices and {args.size} arguments"
    opApp name d idxs.toArray args
  | _ => unsupported s!"the application {s.serialize}"

/-- The application of the CPC symbol `d` with indices `idxs` to `args`. -/
partial def opApp (name : String) (d : Decl) (idxs : Array Sexp) (args : Array Node) : M Node := do
  match d.head with
  | .bool b => if args.isEmpty then intern (.const (.boolean b)) else throw s!"{name} applied"
  | .kind k => assemble name d.arity k args
  | .nested k =>
    if args.isEmpty then throw s!"{name} applied to no arguments"
    let nil ← mkApp (.kind .TUPLE_UNIT) #[]
    args.foldrM (fun a acc => mkApp (.kind k) #[a, acc]) nil
  | .indexed k =>
    if args.size != (match d.arity with | .exact n => n | _ => args.size) then
      throw s!"{name} applied to {args.size} arguments"
    mkApp (.indexed k (← idxs.mapM numeralIdx)) args
  | .skolem id =>
    let idxNodes ← idxs.mapM (readTerm {})
    skolemApp id (idxNodes ++ args)
  | .tester =>
    let #[.atom c] := idxs | throw s!"bad tester {name}"
    let cs := ((← get).globals.find? (canon c)).getD []
    let cands ← cs.filterMapM fun
      | .cons _ _ op => some <$> mkApp (.node .APPLY_TESTER op) args
      | _ => pure none
    if args.size != 1 then throw s!"tester applied to {args.size} arguments"
    let some n := resolve cands | throw s!"{c} is not a constructor"
    return n
  | .updater =>
    let #[.atom c] := idxs | throw s!"bad updater {name}"
    if args.size != 2 then throw s!"updater applied to {args.size} arguments"
    let cs := ((← get).globals.find? (canon c)).getD []
    let cands ← cs.filterMapM fun
      | .sel _ _ _ op => some <$> mkApp (.node .APPLY_UPDATER op) args
      | _ => pure none
    let some n := resolve cands | throw s!"{c} is not a selector"
    return n
  | .seqEmpty | .setEmpty =>
    let #[ty] := idxs | throw s!"bad {name}"
    ascribe {} name ty
  | .none => unsupported s!"the symbol {name}"

/-- A quantifier, with its pattern list if annotated. -/
partial def quant (locals : Scope) (k : Kind) (vs : List Sexp) (body : Sexp) : M Node := do
  let mut inner := locals
  let mut bvs : Array Node := #[]
  for v in vs do
    let .expr [.atom x, ty] := v | throw s!"bad variable {v.serialize}"
    let x ← symbol x
    let key := (varName x, ty.serialize)
    let bv ← match (← get).bvars[key]? with
      | some bv => pure bv
      | none => do
        let bv ← intern (.boundVar key.1 (← readSort locals ty))
        let bvars ← modifyGet fun s => (s.bvars, { s with bvars := {} })
        modify fun s => { s with bvars := bvars.insert key bv }
        pure bv
    bvs := bvs.push bv
    inner := inner.insert (canon x) (.term bv)
  let bvl ← mkApp (.kind .BOUND_VAR_LIST) bvs
  match body with
  | .expr (.atom "!" :: b :: attrs) =>
    let b ← readTerm inner b
    let ps ← annotation inner attrs
    if ps.isEmpty then mkApp (.kind k) #[bvl, b]
    else mkApp (.kind k) #[bvl, b, ← mkApp (.kind .INST_PATTERN_LIST) ps]
  | _ => mkApp (.kind k) #[bvl, ← readTerm inner body]

/-- The elements of a quantifier's pattern list (`Script.readAttrs`). -/
partial def annotation (inner : Scope) : List Sexp → M (Array Node)
  | [] => pure #[]
  | .atom ":pattern" :: .expr [] :: rest => annotation inner rest
  | .atom ":pattern" :: .expr ts :: rest => do
    let p ← mkApp (.kind .INST_PATTERN) (← ts.toArray.mapM (readTerm inner))
    return #[p] ++ (← annotation inner rest)
  | .atom ":no-pattern" :: t :: rest => do
    let p ← mkApp (.kind .INST_NO_PATTERN) #[← readTerm inner t]
    return #[p] ++ (← annotation inner rest)
  | .atom ":qid" :: .atom n :: rest => do
    let str (s : String) : Node := .const (.string (s.toList.map Char.toNat))
    let p ← mkApp (.kind .INST_ATTRIBUTE) #[← intern (str "qid"), ← intern (str n)]
    return #[p] ++ (← annotation inner rest)
  | .atom ":named" :: .atom _ :: rest => annotation inner rest
  | .atom ":skolemid" :: _ :: rest | .atom ":weight" :: _ :: rest => annotation inner rest
  | a :: _ => throw s!"unsupported attribute: {a.serialize}"

end

/-! ## Declarations -/

def bind (name : String) (e : Entry) : M Unit := do
  let _ ← symbol name
  modify fun s =>
    let k := canon name
    { s with globals := s.globals.insert k (e :: (s.globals.find? k).getD []) }

/-- The name a datatype has in CPC (Logos's `sourceName`). -/
def sourceName (s : String) : String := if s.startsWith "." then "." ++ s else s

/-- Logos's `productiveOrder`: the datatypes of a block by decreasing rank of
witnessability, ties in the order written. -/
def productiveOrder (dts : List (String × List (List String))) : List Nat :=
  go dts.length [] dts.zipIdx []
where
  witnessableBy (placed : List String) (ctors : List (List String)) : Bool :=
    ctors.any fun refs => refs.all placed.contains
  go : Nat → List String → List ((String × List (List String)) × Nat) → List Nat → List Nat
    | 0, _, remaining, order => remaining.map (·.2) ++ order
    | fuel + 1, placed, remaining, order =>
      let (ready, rest) := remaining.partition fun d => witnessableBy placed d.1.2
      if ready.isEmpty then remaining.map (·.2) ++ order
      else go fuel (placed ++ ready.map (·.1.1)) rest (ready.map (·.2) ++ order)

/-- The constructors of a body: names, and selectors with their sorts. -/
def constructors (body : Sexp) : M (List (String × List (String × Sexp))) := do
  let .expr cs := body | throw s!"bad datatype body {body.serialize}"
  if let .atom "par" :: _ := cs then unsupported "parametric datatypes"
  cs.mapM fun
    | .atom c => pure (c, [])
    | .expr (.atom c :: sels) => do
      let sels ← sels.mapM fun
        | .expr [.atom s, ty] => pure (s, ty)
        | s => throw s!"bad selector {s.serialize}"
      pure (c, sels)
    | c => throw s!"bad constructor {c.serialize}"

/-- A block of (non-parametric) datatypes. -/
def declareDatatypes (heads : List String) (bodies : List Sexp) : M Unit := do
  let ctors ← bodies.mapM constructors
  -- in the block, its datatypes are references
  let refs : Scope := heads.foldl (fun m n => m.insert (canon n) (.sort (.typeRef (sourceName n)))) {}
  let fields ← ctors.mapM fun cs => cs.mapM fun (_, sels) => sels.mapM fun (_, ty) => readSort refs ty
  let refsOf (cs : List (String × List (String × Sexp))) : List (List String) :=
    cs.map fun (_, sels) => sels.filterMap fun
      | (_, .atom ty) => if heads.contains ty then some ty else none
      | _ => none
  let order := productiveOrder (heads.zip (ctors.map refsOf))
  let mkDt (fs : List (List TypeNode)) : Dt :=
    fs.foldr (fun c rest => .sum (c.foldr .cons .unit) rest) .null
  let block : DtDecl := order.foldr (fun i rest =>
    .cons (sourceName (heads.getD i "")) (mkDt (fields.getD i [])) rest) .nil
  for (name, cs) in heads.zip ctors do
    let T : TypeNode := .datatype (sourceName name) block
    bind name (.sort T)
    for ((c, sels), i) in cs.zipIdx do
      bind c (.cons T i (← intern (.const (.dtCons T i))))
      for ((sel, _), j) in sels.zipIdx do
        bind sel (.sel T i j (← intern (.const (.dtSel T i j))))

/-- An input of the reader: a command, or a term to read. -/
inductive Input where
  | cmd (s : Sexp)
  | term (t : Sexp)

/-- Read a command: a declaration or a definition. Others are ignored. A
declared constant is returned. -/
def command (s : Sexp) : M (Option Node) := do
  match s with
  | .expr [.atom "declare-const", .atom x, ty] =>
    if ty == .atom "Type" && ((← get).globals.find? "Type").isNone then
      let i := (← get).sortCount + 1
      modify fun st => { st with sortCount := i }
      bind x (.sort (.sort i))
      return none
    let n ← intern (.var x (← readSort {} ty))
    bind x (.term n)
    return some n
  | .expr [.atom "declare-fun", .atom x, .expr args, ret] =>
    let n ← intern (.var x (funType (← args.mapM (readSort {})) (← readSort {} ret)))
    bind x (.term n)
    return some n
  | .expr [.atom "declare-sort", .atom x, .atom k] =>
    if k != "0" then unsupported "sorts of positive arity"
    let i := (← get).sortCount + 1
    modify fun st => { st with sortCount := i }
    bind x (.sort (.sort i))
    return none
  | .expr [.atom "declare-datatypes", .expr ds, .expr bodies] =>
    let heads ← ds.mapM fun
      | .expr [.atom n, .atom "0"] => pure n
      | .expr [.atom _, _] => unsupported "parametric datatypes"
      | d => throw s!"bad datatype {d.serialize}"
    if heads.length != bodies.length then throw s!"bad datatype declaration {s.serialize}"
    declareDatatypes heads bodies
    return none
  | .expr [.atom "declare-datatype", .atom name, body] =>
    declareDatatypes [name] [body]
    return none
  | .expr [.atom "define-fun", .atom f, .expr [], _, body] =>
    bind f (.term (← readTerm {} body))
    return none
  | .expr [.atom "define-fun", .atom f, .expr ps, _, body] =>
    let ps ← ps.mapM fun
      | .expr [.atom p, _] => return canon (← symbol p)
      | p => throw s!"bad parameter {p.serialize}"
    bind f (.macro ps body)
    return none
  | _ => return none

/-- Read the inputs in order: the node of each term, and of each declared
constant, in order. The error of a term is its own; an unsupported
declaration fails the whole (`unsupportedPrefix`). -/
def run (inputs : Array Input) : Except String (Array (Except String Node)) := do
  let go : M (Array (Except String Node)) := do
    let mut out := #[]
    for i in inputs do
      -- (an atom Ethos's lexer refuses fails the script, as in Logos's parser)
      if let .error e := Logos.Parser.checkSexp (match i with | .cmd s | .term s => s) then
        throw e
      match i with
      | .cmd s => if let some n ← command s then out := out.push (.ok n)
      | .term t =>
        try
          let n ← readTerm {} t
          out := out.push (.ok n)
        catch e =>
          if e.startsWith unsupportedPrefix then throw e
          out := out.push (.error e)
    return out
  match go.run {} with
  | .ok out _ => .ok out
  | .error e _ => .error e

end Telos.Frontend.Elab
