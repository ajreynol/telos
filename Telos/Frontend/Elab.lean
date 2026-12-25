import Telos.Frontend.Atom
import Telos.Frontend.NameMap
import Telos.Frontend.Sexp
import Telos.Core.Node.Key
import Telos.Core.Node.CheckedType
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
A parametric datatype is a template (`Template`): each use at closed sorts is
instantiated as Logos instantiates it (`instanceOf`), with the instances it
needs, those in a cycle as one block, named `.par_N_D` in the order Logos
numbers them; a generic constructor takes its instance from its arguments'
sorts or an ascription, and a generic selector, tester or updater from its
argument's. A sort constructor gives a sort per application.
`telos-reader-check` (`ReaderCheck/`) checks the reader against Logos's parser.

Unlike Logos's `readInputs`, keep bound variables' names. As in cvc5, only a
binder that would capture a free variable of an enclosing `let` value gets a
fresh variable, with a warning (`State.warnings`). A binder that would capture
one of a macro's arguments is renamed too, without a warning, as cvc5 does when
it expands the macro.

Annotations of quantifiers (`:pattern`, `:no-pattern`, `:qid`) are read here
too, into the quantifier's pattern list. CPC terms omit patterns.

Not read: `lambda`, and the CPC symbols whose nodes telos does not have (an
error of the term).
-/

namespace Telos.Frontend.Elab

open Telos.Frontend.SmtOps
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
  /-- Datatype `k` (of positive arity) of the parametric block `tpl`
  (`State.templates`), and its constructors and selectors: generic, each use
  is of the instance its arguments or an ascription determine. -/
  | ptype (tpl k : Nat)
  | pcons (tpl k i : Nat)
  | psel (tpl k i j : Nat)
  /-- A sort constructor of positive arity, numbered as a sort (`USort`). -/
  | sortCons (id arity : Nat)
  deriving Inhabited

/-- A datatype of a parametric block: its name, parameters, and constructors
with their selectors' sorts as written. -/
structure Member where
  name : String
  params : List String
  ctors : List (String × List (String × Sexp))
  deriving Inhabited

/-- A parametric block (Logos's `Template`): its datatypes in the order
`productiveOrder` puts them in. -/
structure Template where
  members : Array Member
  deriving Inhabited

/-- Keep enclosing binders and substituted values even when their names
are hidden in the lookup table. -/
structure Scope where
  bindings : NameMap Entry := {}
  binders : Std.HashSet Key := {}
  /-- The values of the enclosing `let`s. -/
  lets : List Node := []
  /-- The arguments of the macro being expanded, and the variables renamed. -/
  args : List Node := []

def Scope.insert (s : Scope) (name : String) (e : Entry) : Scope :=
  { s with bindings := s.bindings.insert name e }

/-- Only values read under a binder can carry a bound variable. -/
def Scope.insertLet (s : Scope) (name : String) (n : Node) : Scope :=
  let s := s.insert name (.term n)
  if s.binders.isEmpty then s else { s with lets := n :: s.lets }

def Scope.insertArg (s : Scope) (name : String) (n : Node) : Scope :=
  let s := s.insert name (.term n)
  if s.binders.isEmpty then s else { s with args := n :: s.args }

/-- Does the variable `v` occur free in one of the terms? Visit each shared
subterm once, stopping at quantifiers that bind `v` within the term itself. -/
partial def occursFree (v : Node) (ns : List Node) : Bool :=
  (ns.anyM free).run' {}
where
  free (n : Node) : StateM (Std.HashSet Key) Bool := do
    if n == v then return true
    if (← get).contains ⟨n⟩ then return false
    modify (·.insert ⟨n⟩)
    match n with
    | .app (.kind k) cs =>
      if k.isQuantifier && cs[0]!.getChildren.contains v then return false
      cs.anyM free
    | .app (.node _ f) cs => return (← free f) || (← cs.anyM free)
    | .app _ cs | .skolem _ cs => cs.anyM free
    | _ => return false

/-- A variable of `v`'s sort, named after it, that no enclosing binder binds:
one of these names must be unused. -/
def Scope.fresh (s : Scope) (v : Node) : Node := Id.run do
  let .boundVar x T := v | return v
  for i in [1 : s.binders.size + 2] do
    let w := .boundVar s!"{x}!{i}" T
    if !s.binders.contains ⟨w⟩ then return w
  return v

/-- The declared symbols, in their canonical spelling, each with its
declarations, the latest first: SMT-LIB allows overloading (as Logos's
parser, `resolve`). -/
abbrev Globals := NameMap (List Entry)

/-- The SMT-LIB symbols of CPC, by name, in the order of Logos's table. -/
def opTable : Std.HashMap String (Array Decl) :=
  decls.foldl (fun m d => m.insert d.name ((m.getD d.name #[]).push d)) {}

structure State where
  /-- The declarations, `define`s and datatypes read so far. -/
  globals : Globals := {}
  /-- Sort declarations and applications share one numbering, from 1. -/
  sorts : Array (String × List TypeNode) := #[]
  /-- Only declarations of arity zero name a domain of the model. -/
  declaredSorts : Array (String × Nat) := #[]
  /-- The nodes built, so that equal nodes are shared. -/
  interned : Std.HashMap Key Node := {}
  /-- The bound variables built, by name and sort as written (built once, as
  `Entry.cons`). -/
  bvars : Std.HashMap (String × String) Node := {}
  /-- The parametric blocks. -/
  templates : Array Template := #[]
  /-- The instances of parametric datatypes built, by block, datatype and
  arguments; and the same by the instance's name. -/
  instances : Std.HashMap (Nat × Nat × List TypeNode) TypeNode := {}
  instOf : Std.HashMap String (Nat × Nat × List TypeNode) := {}
  /-- The number of instances named (`.par_{n}_D`, Logos's
  `datatypeInstanceCount`). -/
  instCount : Nat := 0
  /-- The sorts of the applications of sort constructors, by constructor and
  arguments. -/
  sortInsts : Std.HashMap (Nat × List TypeNode) TypeNode := {}
  /-- The constructors (`j = 0`) and selectors (`j = k + 1`) of instances, by
  instance name, built once. -/
  dtOps : Std.HashMap (String × Nat × Nat) Node := {}
  /-- Warnings about the terms read, each once. -/
  warnings : Array String := #[]
  /-- The values bound by the `let`s of the term being read, in the order read,
  each after the terms read before it (`before`); and those of each result of
  `readInputs`. Only for the order of node ids (`NodeOrder.ofInput`): cvc5's
  parser creates a value where it is bound. -/
  letValues : Array Node := #[]
  /-- The terms read since the last `let` value that the term being read has as
  its parts: arguments, and the variables of a quantifier. -/
  before : Array Node := #[]
  itemLets : Array (Array Node) := #[]

/-- The terms of the declared constructors without fields (of datatypes that are
not parametric). -/
def State.nullaryCons (s : State) : List Node :=
  s.globals.values.foldl (init := []) fun cs es => es.foldl (init := cs) fun cs e =>
    match e with
    | .cons T i op => if (T.dtConstructors?.bind (·[i]?)).any (·.toList.isEmpty) then
        .app (.node .APPLY_CONSTRUCTOR op) #[] :: cs else cs
    | _ => cs

/-- The reader's monad. An `EStateM` keeps no copy of the state to restore on
an error (no `Backtrackable` instance), so the maps of the state are updated
in place: an error leaves only nodes built and cached. -/
abbrev M := EStateM String State

/-- An error for what Logos's parser may read but this reader does not. -/
def unsupported {α} (msg : String) : M α := throw s!"unsupported: {msg}"

def intern (n : Node) : M Node := do
  -- (the map taken out of the state, so that it is updated in place)
  let interned ← modifyGet fun s => (s.interned, { s with interned := {} })
  let (m, interned) := match interned[(⟨n⟩ : Key)]? with
    | some m => (m, interned)
    | none => (n, interned.insert ⟨n⟩ n)
  modify fun s => { s with interned }
  return m

/-- cvc5's warning (`ParserState::bindBoundVarsCtx`), without its advice to set
`fresh-binders`, which safe mode refuses. -/
def warnFresh (x : String) : M Unit := modify fun s =>
  let w := s!"constructing a fresh variable for {x} since this symbol occurs in a let term that is present in the current context. Use -q to avoid this warning."
  if s.warnings.contains w then s else { s with warnings := s.warnings.push w }

def mkApp (op : Op) (cs : Array Node) : M Node := intern (.app op cs)

/-- The name of a variable: a symbol written with bars that it needs names
what the bars enclose (as Logos's binders). -/
def varName (a : String) : String :=
  let v := canon a
  if v.length ≥ 2 && v.startsWith "|" && v.endsWith "|" then
    String.ofList (v.toList.drop 1).dropLast
  else v

/-- A name a declaration, a definition or a binder introduces: a symbol, not a
literal, a keyword or one of Ethos's keywords (Logos's `keywords`, `parseSymbol`). -/
def symbol (a : String) : M String := do
  if a.startsWith ":" || a.startsWith "\"" || reserved a || (literal a).isSome then
    throw s!"expected a symbol, got {a}"
  return a

/-- The meanings of a symbol: the bound one, or the declarations. -/
def lookup (locals : Scope) (a : String) : M (List Entry) := do
  let a := canon a
  match locals.bindings.find? a with
  | some e => return [e]
  | none => return ((← get).globals.find? a).getD []

/-- The meaning of a symbol, the latest, where no choice by type is made. -/
def lookup1 (locals : Scope) (a : String) : M (Option Entry) :=
  return (← lookup locals a).head?

/-- Logos's `resolve`: the first well-typed reading, else the first. A function,
or a partial application of one, which SMT-LIB does not have, is no reading of
an overloaded symbol: `(f a)` is the unary `f`, even if a binary one is declared
after it. -/
def resolve (ns : List Node) : Option Node :=
  match ns with
  | [n] => some n
  | ns => ns.find? (fun n => match n.checkedType with
      | none | some (.function ..) => false
      | some _ => true) <|> ns.head?

/-! ## Sorts -/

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

/-- The datatype of the fields of its constructors. -/
def mkDt (fs : List (List TypeNode)) : Dt :=
  fs.foldr (fun c rest => .sum (c.foldr .cons .unit) rest) .null

/-- The meaning of a sort name: the bound one, or the latest declared (sorts
have a namespace of their own: a bound variable does not hide one). -/
def sortEntry (locals : Scope) (a : String) : M (Option Entry) := do
  let isSort : Entry → Bool := fun
    | .sort _ | .ptype .. | .sortCons .. => true
    | _ => false
  let k := canon a
  return (locals.bindings.find? k).filter isSort <|> (((← get).globals.find? k).getD []).find? isSort

/-- `T` with the datatype reference `q` replaced by `U`. -/
partial def substRef (q : String) (U : TypeNode) : TypeNode → TypeNode
  | .typeRef r => if r == q then U else .typeRef r
  | .array i e => .array (substRef q U i) (substRef q U e)
  | .sequence e => .sequence (substRef q U e)
  | .set e => .set (substRef q U e)
  | .function a r => .function (substRef q U a) (substRef q U r)
  | .tuple h r => .tuple (substRef q U h) (substRef q U r)
  | T => T

/-- The positions reachable from `i` along `edges`, `i` included (Logos's `reachable`). -/
def reachable (edges : Array (List Nat)) (i : Nat) : List Nat :=
  go (edges.size + 1) [i] [i]
where
  go : Nat → List Nat → List Nat → List Nat
    | 0, _, seen => seen
    | fuel + 1, frontier, seen =>
      let next := (frontier.flatMap (edges.getD · [])).eraseDups.filter (!seen.contains ·)
      if next.isEmpty then seen else go fuel next (seen ++ next)

/-- The instances one instantiation discovers, in the order found: each one's
datatype and arguments, its name, and the instances its fields refer to. -/
structure Explore where
  keys : Array (Nat × List TypeNode) := #[]
  names : Array String := #[]
  edges : Array (List Nat) := #[]

/-- The bound on the instances one instantiation may discover. -/
def maxInstances : Nat := 10000

/-- The sort of the application of the sort constructor `id` to `args`. -/
def sortInstance (id : Nat) (args : List TypeNode) : M TypeNode := do
  if let some T := (← get).sortInsts[(id, args)]? then return T
  let some (name, _) := (← get).sorts[id - 1]? | throw "unknown sort constructor"
  let i := (← get).sorts.size + 1
  modify fun st => { st with
    sorts := st.sorts.push (name, args),
    sortInsts := st.sortInsts.insert (id, args) (.sort i) }
  return .sort i

/-- What a field of instance `src` refers to with datatype `k` of block `t`
applied to `args` (Logos's `refInstance`): the instance, if built, and
otherwise a reference to the instance being discovered, numbered if new. -/
def refInstance (t : Nat) (tpl : Template) (ex : Explore) (src : Option Nat) (k : Nat)
    (args : List TypeNode) : M (Explore × TypeNode) := do
  if let some T := (← get).instances[(t, k, args)]? then return (ex, T)
  let (ex, idx) ← match ex.keys.findIdx? (· == (k, args)) with
    | some idx => pure (ex, idx)
    | none => do
      let id ← modifyGet fun st => (st.instCount + 1, { st with instCount := st.instCount + 1 })
      let name := s!".par_{id}_" ++ ((tpl.members[k]?).map (·.name)).getD ""
      pure ({ keys := ex.keys.push (k, args), names := ex.names.push name,
              edges := ex.edges.push [] }, ex.keys.size)
  let ex := match src with
    | some s => { ex with edges := ex.edges.modify s (idx :: ·) }
    | none => ex
  return (ex, .typeRef (ex.names[idx]?.getD ""))

mutual

/-- A sort. One that the script declares hides cvc5's of the same name: `Set` is
no name of SMT-LIB's, and `Int` is one only in the logics with integers. (cvc5
reads its own `Set`, `Seq` and `Tuple` even then.) -/
partial def readSort (locals : Scope) (s : Sexp) : M TypeNode := do
  match s with
  | .atom a =>
    match ← sortEntry locals a, a with
    | some (.sort T), _ => return T
    | some _, _ => throw s!"the sort {a} is used without arguments"
    | none, "Bool" => return .boolean
    | none, "Int" => return .integer
    | none, "Real" => return .real
    | none, "String" => return .string
    | none, "RegLan" => return .regExp
    | none, "UnitTuple" => return .unitTuple
    | none, _ => throw s!"unknown sort {a}"
  | .expr [.atom "_", .atom "BitVec", .atom w] =>
    match w.toInt? with
    | some n => return .bitVector n
    | _ => throw s!"bad sort {sexpText s}"
  | .expr (.atom h :: args@(_ :: _)) =>
    match ← sortEntry locals h with
    | some (.ptype t k) =>
      let arity := (((← get).templates[t]?).bind (·.members[k]?)).map (·.params.length)
      if arity != some args.length then
        throw s!"{h} is applied to {args.length} sorts"
      instanceOf t k (← args.mapM (readSort locals))
    | some (.sortCons id n) =>
      if n != args.length then throw s!"{h} is applied to {args.length} sorts"
      sortInstance id (← args.mapM (readSort locals))
    | some _ => throw s!"{h} is applied to {args.length} sorts"
    | none =>
      match h, args with
      | "Array", [i, e] => return .array (← readSort locals i) (← readSort locals e)
      | "Seq", [e] =>
        if e == .atom "Char" && (← sortEntry locals "Char").isNone then return .string
        return .sequence (← readSort locals e)
      | "Set", [e] => return .set (← readSort locals e)
      | "Tuple", _ => return (← args.mapM (readSort locals)).foldr .tuple .unitTuple
      | "->", _ :: _ :: _ =>
        let ts ← args.mapM (readSort locals)
        return ts.dropLast.foldr .function ts.getLast!
      | _, _ => unsupported s!"the sort {sexpText s}"
  | _ => unsupported s!"the sort {sexpText s}"

/-- The instance of datatype `k` of the parametric block `t` at the sorts
`args` (Logos's `instanceOf`). The instances it needs are discovered first;
those that refer to each other in a cycle are built together as one block,
ordered by `productiveOrder`, and blocks after the blocks they refer to. -/
partial def instanceOf (t k : Nat) (args : List TypeNode) : M TypeNode := do
  if let some T := (← get).instances[(t, k, args)]? then return T
  let some tpl := (← get).templates[t]? | throw "internal error: no such datatype"
  let (ex₀, _) ← refInstance t tpl {} none k args
  let mut ex := ex₀
  let mut fields : Array (List (List TypeNode)) := #[]
  let mut i := 0
  while i < ex.keys.size do
    if i ≥ maxInstances then throw "a parametric datatype needs too many instances"
    let (k', as) := ex.keys[i]!
    let m := tpl.members[k']!
    let env : Scope := (m.params.zip as).foldl (fun e (p, T) => e.insert (canon p) (.sort T)) {}
    let mut cs : List (List TypeNode) := []
    for (_, sels) in m.ctors do
      let mut fs : List TypeNode := []
      for (_, ty) in sels do
        let (ex', T) ← fieldSort t tpl env ex i ty
        ex := ex'
        fs := fs ++ [T]
      cs := cs ++ [fs]
    fields := fields.push cs
    i := i + 1
  let n := ex.keys.size
  let reach := (Array.range n).map (reachable ex.edges)
  let component (i : Nat) : List Nat :=
    (List.range n).filter fun k => (reach.getD i []).contains k && (reach.getD k []).contains i
  let name (i : Nat) : String := ex.names.getD i ""
  let mut built : Array (Option TypeNode) := Array.replicate n none
  for _ in [0:n] do
    for i' in [0:n] do
      let c := component i'
      let deps := (c.flatMap (ex.edges.getD · [])).filter (!c.contains ·)
      if c.all (built.getD · none |>.isNone) && deps.all (built.getD · none |>.isSome) then
        -- references to the instances of other blocks become their types
        let close (T : TypeNode) : TypeNode := deps.eraseDups.foldl (fun T d =>
          match built.getD d none with
          | some U => substRef (name d) U T
          | none => T) T
        let members := c.map fun m => (name m, (fields.getD m []).map (·.map close))
        let refs := members.map fun (m, cs) => (m, cs.map (·.filterMap fun
          | .typeRef q => if c.any (name · == q) then some q else none
          | _ => none))
        let block : DtDecl := (productiveOrder refs).foldr (fun j rest =>
          match members[j]? with
          | some (nm, cs) => .cons nm (mkDt cs) rest
          | none => rest) .nil
        for m in c do
          built := built.set! m (some (.datatype (name m) block))
  for j in [0:n] do
    let (k', as) := ex.keys[j]!
    if let some T := built.getD j none then
      modify fun st => { st with
        instances := st.instances.insert (t, k', as) T,
        instOf := st.instOf.insert (name j) (t, k', as) }
  let some T := built.getD 0 none | throw "internal error: an instance was not built"
  return T

/-- A field type of instance `src` of the block `t`, the parameters bound in
`env`: first each application of a datatype of the block becomes its instance
or a reference to it (Logos's `replaceRefs`), then the rest is read. -/
partial def fieldSort (t : Nat) (tpl : Template) (env : Scope) (ex : Explore) (src : Nat)
    (ty : Sexp) : M (Explore × TypeNode) := do
  let member (a : String) : Option Nat :=
    if (env.bindings.find? (canon a)).isSome then none
    else tpl.members.findIdx? (canon ·.name == canon a)
  -- (each instance is put in place of its application as a fresh name, which
  -- no symbol can be: it has a space)
  let rec go (st : Explore × Scope × Nat) (s : Sexp) : M ((Explore × Scope × Nat) × Sexp) := do
    let (ex, env, n) := st
    let place (k : Nat) (args : List TypeNode) : M ((Explore × Scope × Nat) × Sexp) := do
      let (ex, T) ← refInstance t tpl ex (some src) k args
      let x := s!" ref{n}"
      return ((ex, env.insert x (.sort T), n + 1), .atom x)
    match s with
    | .atom a =>
      match member a with
      | some k => place k []
      | none => return (st, s)
    | .expr (.atom h :: args) =>
      match member h with
      | some k => place k (← args.mapM (readSort env))
      | none =>
        let mut st := st
        let mut out := #[Sexp.atom h]
        for a in args do
          let (st', a') ← go st a
          st := st'
          out := out.push a'
        return (st, .expr out.toList)
    | .expr xs =>
      let mut st := st
      let mut out := #[]
      for a in xs do
        let (st', a') ← go st a
        st := st'
        out := out.push a'
      return (st, .expr out.toList)
  let ((ex, env, _), ty) ← go (ex, env, 0) ty
  return (ex, ← readSort env ty)

end

/-- The type of a function with arguments `args` and result `ret` (curried). -/
def funType (args : List TypeNode) (ret : TypeNode) : TypeNode := args.foldr .function ret

/-! ## Terms -/

/-- The integer index of an indexed operator. -/
def numeralIdx (s : Sexp) : M Int :=
  match s with
  | .atom a => match a.toInt? with
    | some n => pure n
    | _ => throw s!"expected a numeral index, got {a}"
  | _ => throw s!"expected a numeral index, got {sexpText s}"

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

/-- Constructor `i` (`j = none`) or selector `j` of constructor `i` of an
instance of a parametric datatype, built once. -/
def instOp (T : TypeNode) (i : Nat) (j : Option Nat) : M Node := do
  let .datatype nm _ := T | throw "internal error: not a datatype"
  let key := (nm, i, j.elim 0 (· + 1))
  if let some n := (← get).dtOps[key]? then return n
  let n ← intern (.const (match j with
    | none => .dtCons T i
    | some j => .dtSel T i j))
  modify fun st => { st with dtOps := st.dtOps.insert key n }
  return n

/-- The instance of datatype `k` of block `t` that is the type of `a`. -/
def instanceOfArg (t k : Nat) (a : Node) : M TypeNode := do
  match a.checkedType with
  | some T@(.datatype nm _) =>
    match (← get).instOf[nm]? with
    | some (t', k', _) => if t' == t && k' == k then return T else throw "an argument of another datatype"
    | none => throw "an argument of another datatype"
  | _ => throw "an argument of another sort"

/-- Match the field sort `s` of a datatype of block `t`, over its parameters
`params`, with the sort `A` (Logos's `matchFields`): the parameters bound. -/
partial def matchSort (t : Nat) (params : List String) (σ : Array (Option TypeNode)) (s : Sexp)
    (A : TypeNode) : M (Array (Option TypeNode)) := do
  let some tpl := (← get).templates[t]? | throw "internal error: no such datatype"
  let member (a : String) : Option Nat :=
    if params.any (canon · == canon a) then none
    else tpl.members.findIdx? (canon ·.name == canon a)
  -- the arguments of `A`, an instance of datatype `k'` of block `t'`
  let instArgs (t' k' : Nat) : M (List TypeNode) := do
    let .datatype nm _ := A | throw "a field of another sort"
    match (← get).instOf[nm]? with
    | some (t'', k'', as) => if t'' == t' && k'' == k' then return as else throw "a field of another datatype"
    | none => throw "a field of another datatype"
  let matchAll (σ : Array (Option TypeNode)) (ss : List Sexp) (As : List TypeNode) :
      M (Array (Option TypeNode)) := do
    if ss.length != As.length then throw "a field of another sort"
    (ss.zip As).foldlM (fun σ (s, A) => matchSort t params σ s A) σ
  match s with
  | .atom a =>
    if let some j := params.findIdx? (canon · == canon a) then
      match σ[j]?.join with
      | none => return σ.set! j (some A)
      | some B => if A == B then return σ else throw "a field of another sort"
    if let some k' := member a then
      let _ ← instArgs t k'
      return σ
    if (← readSort {} s) == A then return σ else throw "a field of another sort"
  | .expr (.atom h :: args) =>
    if let some k' := member h then return ← matchAll σ args (← instArgs t k')
    match ← sortEntry {} h, h, A with
    | some (.ptype t' k'), _, _ => matchAll σ args (← instArgs t' k')
    | none, "Array", .array i e => matchAll σ args [i, e]
    | none, "Seq", .sequence e => matchAll σ args [e]
    | none, "Set", .set e => matchAll σ args [e]
    | _, _, _ => if (← readSort {} s) == A then return σ else throw "a field of another sort"
  | _ => if (← readSort {} s) == A then return σ else throw "a field of another sort"

/-- The instance of datatype `k` of block `t` whose constructor `i` takes
`args` (Logos's `elaborateHead`): its parameters from the arguments' sorts. -/
def inferInstance (t k i : Nat) (args : Array Node) : M TypeNode := do
  let some m := ((← get).templates[t]?).bind (·.members[k]?) | throw "internal error: no such datatype"
  let some (c, sels) := m.ctors[i]? | throw "internal error: no such constructor"
  if sels.length != args.size then throw s!"{c} is applied to {args.size} arguments"
  let mut σ : Array (Option TypeNode) := Array.replicate m.params.length none
  for ((_, ty), a) in sels.zip args.toList do
    let some A := a.checkedType | throw s!"an ill-typed argument of {c}"
    σ ← matchSort t m.params σ ty A
  let some as := σ.toList.mapM id
    | throw s!"the sort of {c} is not determined by its arguments; ascribe it with as"
  instanceOf t k as

/-- The application of a declared symbol (or a `let`, a bound variable). -/
def applyEntry (name : String) (e : Entry) (args : Array Node) : M Node := do
  match e with
  | .term n => if args.isEmpty then return n else mkApp (.node .APPLY_UF n) args
  | .cons _ _ op => mkApp (.node .APPLY_CONSTRUCTOR op) args
  | .sel _ _ _ op =>
    if args.size != 1 then throw s!"selector {name} applied to {args.size} arguments"
    mkApp (.node .APPLY_SELECTOR op) args
  | .pcons t k i =>
    let T ← inferInstance t k i args
    mkApp (.node .APPLY_CONSTRUCTOR (← instOp T i none)) args
  | .psel t k i j =>
    let #[a] := args | throw s!"selector {name} applied to {args.size} arguments"
    let T ← instanceOfArg t k a
    mkApp (.node .APPLY_SELECTOR (← instOp T i (some j))) args
  | .sort _ | .ptype .. | .sortCons .. => throw s!"the sort {name} used as a term"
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
  | .expr [.atom "_", .atom name, .atom idx] =>
    match indexedLiteral? (canon name) idx with
    | .ok (some n) => intern n
    | .ok none => app locals s
    | .error e => throw e
  | .expr [.atom "as", .atom name, ty] => ascribe locals name ty
  | .expr [.atom "let", .expr bs, body] =>
    let mut inner := locals
    let mut seen : List String := []
    for b in bs do
      let .expr [.atom x, t] := b | throw s!"bad let binding {sexpText b}"
      let x := canon (← symbol x)
      if seen.contains x then throw s!"repeated let binding {x}"
      seen := x :: seen
      let v ← readTerm locals t
      modify fun s => { s with letValues := (s.letValues ++ s.before).push v, before := #[] }
      inner := inner.insertLet x v
    readTerm inner body
  | .expr [.atom q, .expr vs, body] =>
    if q == "forall" || q == "exists" then
      if !(← lookup locals q).isEmpty then return ← app locals s
      return ← quant locals (if q == "forall" then .FORALL else .EXISTS) vs body
    if q == "lambda" then unsupported "lambda"
    app locals s
  | .expr [.atom "!", t, .atom ":named", .atom _] => readTerm locals t
  | .expr (.atom "!" :: _) => throw s!"unsupported annotation: {sexpText s}"
  | _ => app locals s

partial def atom (locals : Scope) (a : String) : M Node := do
  let es ← lookup locals a
  if let some (.macro ps _) := es.head? then
    throw s!"{a} takes {ps.length} arguments and cannot be used unapplied"
  let bound ← es.filterMapM fun e => do
    match e with
    | .sort _ | .macro .. | .ptype .. | .sortCons .. => pure none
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

/-- `(as C S)` for a constructor `C`: the constructor of the datatype `S`
(for a generic constructor, of the instance `S`). -/
partial def ascribeCons (locals : Scope) (name : String) (ty : Sexp) : M Node := do
  let es ← lookup locals name
  let T ← readSort locals ty
  for e in es do
    match e, T with
    | .cons T' _ op, _ => if T' == T then return op
    | .pcons t k i, .datatype nm _ =>
      if let some (t', k', _) := (← get).instOf[nm]? then
        if t' == t && k' == k then return ← instOp T i none
    | _, _ => pure ()
  throw s!"{name} cannot be ascribed the sort {sexpText ty}"

/-- `(as name ty)`: an empty sequence or set, or a constructor. -/
partial def ascribe (locals : Scope) (name : String) (ty : Sexp) : M Node := do
  let es ← lookup locals name
  if !es.isEmpty then
    return ← mkApp (.node .APPLY_CONSTRUCTOR (← ascribeCons locals name ty)) #[]
  match canon name with
  | "seq.empty" =>
    match ← readSort locals ty with
    | .string => intern (.const (.string []))
    | .sequence T => intern (.const (.emptySeq T))
    | _ => throw s!"bad sort for seq.empty: {sexpText ty}"
  | "set.empty" =>
    match ← readSort locals ty with
    | .set T => intern (.const (.emptySet T))
    | _ => throw s!"bad sort for set.empty: {sexpText ty}"
  | _ => unsupported s!"(as {name} {sexpText ty})"

partial def app (locals : Scope) (s : Sexp) : M Node := do
  let .expr (f :: argsS) := s | throw s!"bad term {sexpText s}"
  match f with
  | .atom name =>
    let es ← lookup locals name
    if let some (.macro ps body) := es.head? then
      if argsS.length != ps.length then
        throw s!"{name} takes {ps.length} arguments but is applied to {argsS.length}"
      let args ← readArgs locals argsS.toArray
      -- the body, in the scope of its definition (the global one) with the
      -- parameters bound to the arguments
      let outer : Scope := { binders := locals.binders }
      let scope := (ps.zip args.toList).foldl (fun m (p, a) => m.insertArg p a) outer
      return ← readTerm scope body
    let args ← readArgs locals argsS.toArray
    let bound ← es.filterMapM fun e => do
      match e with
      | .sort _ | .macro .. | .ptype .. | .sortCons .. => pure none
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
    let args ← readArgs locals argsS.toArray
    let some d := resolveOp ds idxs.length args.size
      | throw s!"no declaration of {name} takes {idxs.length} indices and {args.size} arguments"
    opApp name d idxs.toArray args
  | .expr [.atom "as", .atom name, ty] =>
    -- `((as C S) a …)`
    let op ← ascribeCons locals name ty
    mkApp (.node .APPLY_CONSTRUCTOR op) (← readArgs locals argsS.toArray)
  | _ => unsupported s!"the application {sexpText s}"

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
    if args.size != 1 then throw s!"tester applied to {args.size} arguments"
    let cands ← cs.filterMapM fun
      | .cons _ _ op => some <$> mkApp (.node .APPLY_TESTER op) args
      | .pcons t k i => do
        let T ← instanceOfArg t k args[0]!
        some <$> mkApp (.node .APPLY_TESTER (← instOp T i none)) args
      | _ => pure none
    let some n := resolve cands | throw s!"{c} is not a constructor"
    return n
  | .updater =>
    let #[.atom c] := idxs | throw s!"bad updater {name}"
    if args.size != 2 then throw s!"updater applied to {args.size} arguments"
    let cs := ((← get).globals.find? (canon c)).getD []
    let cands ← cs.filterMapM fun
      | .sel _ _ _ op => some <$> mkApp (.node .APPLY_UPDATER op) args
      | .psel t k i j => do
        let T ← instanceOfArg t k args[0]!
        some <$> mkApp (.node .APPLY_UPDATER (← instOp T i (some j))) args
      | _ => pure none
    let some n := resolve cands | throw s!"{c} is not a selector"
    return n
  | .seqEmpty | .setEmpty =>
    let #[ty] := idxs | throw s!"bad {name}"
    ascribe {} name ty
  | .none => unsupported s!"the symbol {name}"

/-- Read arguments in order. cvc5's parser has created those before a `let` when
it reads the `let` (`State.before`). -/
partial def readArgs (locals : Scope) (ts : Array Sexp) : M (Array Node) := do
  let k := (← get).before.size
  let args ← ts.mapM fun t => do
    let n ← readTerm locals t
    modify fun s => { s with before := s.before.push n }
    return n
  modify fun s => { s with before := s.before.shrink k }
  return args

/-- A quantifier, with its pattern list if annotated. -/
partial def quant (locals : Scope) (k : Kind) (vs : List Sexp) (body : Sexp) : M Node := do
  let mut inner := locals
  let mut bvs : Array Node := #[]
  for v in vs do
    let .expr [.atom x, ty] := v | throw s!"bad variable {sexpText v}"
    let x ← symbol x
    let key := (varName x, sexpText ty)
    let bv ← match (← get).bvars[key]? with
      | some bv => pure bv
      | none => do
        let bv ← intern (.boundVar key.1 (← readSort locals ty))
        let bvars ← modifyGet fun s => (s.bvars, { s with bvars := {} })
        modify fun s => { s with bvars := bvars.insert key bv }
        pure bv
    -- only a repeated variable (same name and sort) can be captured
    let repeated := inner.binders.contains ⟨bv⟩
    let inArg := repeated && occursFree bv inner.args
    let inLet := repeated && !inArg && occursFree bv inner.lets
    if inLet then warnFresh x
    let bv ← if inArg || inLet then intern (inner.fresh bv) else pure bv
    -- an inner binder must not capture the renamed variable either
    if inArg || inLet then inner := { inner with args := bv :: inner.args }
    bvs := bvs.push bv
    inner := inner.insert (canon x) (.term bv)
    inner := { inner with binders := inner.binders.insert ⟨bv⟩ }
  let bvl ← mkApp (.kind .BOUND_VAR_LIST) bvs
  modify fun s => { s with before := s.before.push bvl }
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
  | a :: _ => throw s!"unsupported attribute: {sexpText a}"

end

/-! ## Declarations -/

def bind (name : String) (e : Entry) : M Unit := do
  let _ ← symbol name
  modify fun s =>
    let k := canon name
    { s with globals := s.globals.insert k (e :: (s.globals.find? k).getD []) }

/-- The name a datatype has in CPC (Logos's `sourceName`). -/
def sourceName (s : String) : String := if s.startsWith "." then "." ++ s else s

/-- The parameters and constructors of a body: names, and selectors with
their sorts. -/
def constructors (body : Sexp) : M (List String × List (String × List (String × Sexp))) := do
  let .expr cs := body | throw s!"bad datatype body {sexpText body}"
  let (params, cs) ← match cs with
    | [.atom "par", .expr ps, .expr cs] =>
      pure (← ps.mapM fun | .atom p => symbol p | p => throw s!"bad parameter {sexpText p}", cs)
    | .atom "par" :: _ => throw s!"bad parametric datatype {sexpText body}"
    | cs => pure ([], cs)
  if params.eraseDups.length != params.length then throw "the parameters of a datatype are not distinct"
  return (params, ← cs.mapM fun
    | .atom c => pure (c, [])
    | .expr (.atom c :: sels) => do
      let sels ← sels.mapM fun
        | .expr [.atom s, ty] => pure (s, ty)
        | s => throw s!"bad selector {sexpText s}"
      pure (c, sels)
    | c => throw s!"bad constructor {sexpText c}")

/-- A block of datatypes, with their arities. -/
def declareDatatypes (heads : List (String × Nat)) (bodies : List Sexp) : M Unit := do
  let names := heads.map (·.1)
  let bodies ← bodies.mapM constructors
  for ((name, arity), (params, _)) in heads.zip bodies do
    if params.length != arity then
      throw s!"datatype {name} is declared with arity {arity} but has {params.length} parameters"
  let ctors := bodies.map (·.2)
  let refsOf (cs : List (String × List (String × Sexp))) : List (List String) :=
    cs.map fun (_, sels) => sels.filterMap fun
      | (_, .atom ty) => if names.contains ty then some ty else none
      | _ => none
  -- the block is in an order that witnesses its datatypes (Logos's)
  let order := productiveOrder (names.zip (ctors.map refsOf))
  let bindOps (name : String) (cs : List (String × List (String × Sexp))) (T : TypeNode) : M Unit := do
    bind name (.sort T)
    for ((c, sels), i) in cs.zipIdx do
      bind c (.cons T i (← intern (.const (.dtCons T i))))
      for ((sel, _), j) in sels.zipIdx do
        bind sel (.sel T i j (← intern (.const (.dtSel T i j))))
  if heads.all (·.2 == 0) then
    -- in the block, its datatypes are references
    let refs : Scope := names.foldl (fun m n => m.insert (canon n) (.sort (.typeRef (sourceName n)))) {}
    let fields ← ctors.mapM fun cs => cs.mapM fun (_, sels) => sels.mapM fun (_, ty) => readSort refs ty
    let block : DtDecl := order.foldr (fun i rest =>
      .cons (sourceName (names.getD i "")) (mkDt (fields.getD i [])) rest) .nil
    for i in order do
      let name := names.getD i ""
      bindOps name (ctors.getD i []) (.datatype (sourceName name) block)
    return
  -- (Logos reads the fields first, as sorts: the closed applications in them
  -- of datatypes declared before, and of sort constructors, are instantiated
  -- then, in the order written)
  let local_ := (names ++ bodies.flatMap (·.1)).map canon
  let rec closed : Sexp → Bool
    | .atom x => !local_.contains (canon x)
    | .expr xs => xs.attach.all fun ⟨x, _⟩ => closed x
  let rec instantiate : Sexp → M Unit
    | .atom _ => pure ()
    | e@(.expr xs) => do
      for ⟨x, _⟩ in xs.attach do instantiate x
      if let .atom h :: args@(_ :: _) := xs then
        if !local_.contains (canon h) && args.all closed then
          match ← sortEntry {} h with
          | some (.ptype ..) | some (.sortCons ..) => let _ ← readSort {} e
          | _ => pure ()
  for (_, cs) in bodies do
    for (_, sels) in cs do
      for (_, ty) in sels do instantiate ty
  -- a parametric block is a template; each datatype of arity zero has one
  -- instance, built here
  let members : Array Member := (order.filterMap fun i => do
    let (params, cs) ← bodies[i]?
    return { name := ← names[i]?, params, ctors := cs }).toArray
  let t := (← get).templates.size
  modify fun st => { st with templates := st.templates.push ⟨members⟩ }
  for (m, k) in members.toList.zipIdx do
    if m.params.isEmpty then
      bindOps m.name m.ctors (← instanceOf t k [])
    else
      bind m.name (.ptype t k)
      for ((c, sels), i) in m.ctors.zipIdx do
        bind c (.pcons t k i)
        for ((sel, _), j) in sels.zipIdx do
          bind sel (.psel t k i j)

/-- An input of the reader: a command, or a term to read. -/
inductive Input where
  | cmd (s : Sexp)
  | term (t : Sexp)

/-- Record the actual number of the declaration, including any earlier
applications of sort constructors in the count. -/
private def declareSort (x : String) (k : Nat) : M Unit := do
  let i := (← get).sorts.size + 1
  modify fun st => { st with
    sorts := st.sorts.push (x, []),
    declaredSorts := if k == 0 then st.declaredSorts.push (x, i) else st.declaredSorts }
  bind x (if k == 0 then .sort (.sort i) else .sortCons i k)

/-- Read a command: a declaration or a definition. Others are ignored. A
declared constant is returned. -/
def command (s : Sexp) : M (Option Node) := do
  match s with
  | .expr [.atom "declare-const", .atom x, ty] =>
    if (ty matches .atom "Type") && ((← get).globals.find? "Type").isNone then
      declareSort x 0
      return none
    let n ← intern (.var x (← readSort {} ty))
    bind x (.term n)
    return some n
  | .expr [.atom "declare-fun", .atom x, .expr args, ret] =>
    let n ← intern (.var x (funType (← args.mapM (readSort {})) (← readSort {} ret)))
    bind x (.term n)
    return some n
  | .expr [.atom "declare-sort", .atom x, .atom k] =>
    let some k := k.toNat? | throw s!"bad sort arity {k}"
    declareSort x k
    return none
  | .expr [.atom "declare-datatypes", .expr ds, .expr bodies] =>
    let heads ← ds.mapM fun
      | .expr [.atom n, .atom k] => match k.toNat? with
        | some k => pure (n, k)
        | none => throw s!"bad datatype arity {k}"
      | d => throw s!"bad datatype {sexpText d}"
    if heads.length != bodies.length then throw s!"bad datatype declaration {sexpText s}"
    declareDatatypes heads bodies
    return none
  | .expr [.atom "declare-datatype", .atom name, body] =>
    let arity := match body with
      | .expr [.atom "par", .expr ps, _] => ps.length
      | _ => 0
    declareDatatypes [(name, arity)] [body]
    return none
  | .expr [.atom "define-fun", .atom f, .expr [], _, body] =>
    bind f (.term (← readTerm {} body))
    return none
  | .expr [.atom "define-fun", .atom f, .expr ps, _, body] =>
    let ps ← ps.mapM fun
      | .expr [.atom p, _] => return canon (← symbol p)
      | p => throw s!"bad parameter {sexpText p}"
    bind f (.macro ps body)
    return none
  | _ => return none

/-- Read the inputs in order: the node of each term, and of each declared
constant, in order. The error of a term is its own; the error of a
declaration fails the whole script. -/
def readInputs (inputs : Array Input) : M (Array (Except String Node)) := do
  let mut out := #[]
  let endItem : M Unit := modify fun s =>
    { s with itemLets := s.itemLets.push s.letValues, letValues := #[], before := #[] }
  for i in inputs do
    match i with
    | .cmd s =>
      if let .error e := checkAtoms s then throw e
      let n ← tryCatch (command s) fun e =>
        let src := sexpText s
        let src := if src.length ≤ 200 then src else (src.take 200).toString ++ "…"
        throw s!"failed to parse command {src}: {e}"
      if let some n := n then
        out := out.push (.ok n)
        endItem
    | .term t =>
      try
        if let .error e := checkAtoms t then throw e
        let n ← readTerm {} t
        out := out.push (.ok n)
      catch e =>
        out := out.push (.error e)
      endItem
  return out

/-- A definition (`define-fun`) as cvc5's parser reads it: the symbol, its
parameters, and the terms built for the body: the values of its `let`s, then
the body, with the defined symbols in it not expanded. -/
structure Definition where
  fn : Node
  params : Array Node
  terms : Array Node
  deriving Inhabited

/-- Read the inputs again, after `readInputs`, as cvc5's parser does: the
defined symbols as declared ones, which it expands only after parsing (but not
those `inlined`, the named terms). The definitions, each with the number of
terms read before it; and for each term, the values of its `let`s, then itself.
Only for the order of node ids (`Frontend.definitionOrder`). -/
def readParsed (inputs : Array Input) (inlined : String → Bool) :
    M (Array (Nat × Definition) × Array (Array Node)) := do
  let mut defs := #[]
  let mut terms := #[]
  let read (t : Sexp) : M (Array Node × Node) := do
    modify fun s => { s with letValues := #[], before := #[] }
    let n ← readTerm {} t
    return ((← get).letValues, n)
  for i in inputs do
    match i with
    | .cmd (.expr [.atom "define-fun", .atom f, .expr ps, ret, body]) =>
      if inlined f then continue
      let sorts := ps.filterMap fun | .expr [_, ty] => some ty | _ => none
      modify fun s => { s with globals := s.globals.erase (canon f) }
      let some fn ← command (.expr [.atom "declare-fun", .atom f, .expr sorts, ret]) | throw "a definition"
      if ps.isEmpty then
        let (lets, b) ← read body
        defs := defs.push (terms.size, { fn, params := #[], terms := lets.push b })
      else
        -- (in a quantifier over the parameters, which reads them as variables)
        let (lets, q) ← read (.expr [.atom "forall", .expr ps, .expr [.atom "=", body, body]])
        let .app _ #[.app _ params, .app _ sides] := q | throw "a definition"
        let some b := sides[0]? | throw "a definition"
        defs := defs.push (terms.size, { fn, params, terms := lets.push b })
    | .cmd _ => continue
    | .term t =>
      let (lets, n) ← read t
      terms := terms.push (lets.push n)
  return (defs, terms)

/-- Read just the nodes when no names are needed for printing. -/
def run (inputs : Array Input) : Except String (Array (Except String Node)) :=
  match (readInputs inputs).run {} with
  | .ok out _ => .ok out
  | .error e _ => .error e

end Telos.Frontend.Elab
