import Telos.Core.Node.ToEo
import Telos.Core.Node.TermTyCache
import Telos.Core.Node.Key
import Telos.Core.Node.TermHash
import Std.Data.HashSet

/-!
# From Logos terms back to nodes

`Node.ofEo` is a partial inverse of `Node.toEo`. It reads the right-hand side of a
CPC rule's conclusion back as a node.

It is **not** part of the specification and needs no proof. Every use is checked:
a rewrite step only accepts `m := ofEo r` after checking that `m.toEo = r`
(`Telos/Core/Step/Certified.lean`). So a gap here (a term it cannot read back)
only means that a rewrite does not apply.

Variables are read back as the matching variable of the node being rewritten,
when there is one, which keeps bound variables bound. Otherwise they become free
variables.
-/

open Eo
open Smtm
open SmtEval

namespace Telos

/-- A string of Logos, as a Lean string. -/
def nativeStr (s : native_String) : String := String.ofList (s.map Char.ofNat)

namespace TypeNode

private structure TypeReader (m : Type → Type) where
  type : Term → (Unit → m TypeNode) → m TypeNode
  decl : DatatypeDecl → (Unit → m DtDecl) → m DtDecl

private def TypeReader.uncached : TypeReader Option :=
  ⟨fun _ read => read (), fun _ read => read ()⟩

mutual

private partial def readType [Monad m] [Alternative m] (r : TypeReader m) (t : Term) : m TypeNode :=
  r.type t fun _ => match t with
    | .Bool => pure .boolean
    | .UOp UserOp.Int => pure .integer
    | .UOp UserOp.Real => pure .real
    | .UOp UserOp.RegLan => pure .regExp
    | .Apply (.UOp UserOp.Seq) (.UOp UserOp.Char) => pure .string
    | .Apply (.UOp UserOp.BitVec) (.Numeral w) => pure (.bitVector w)
    | .Apply (.Apply (.UOp UserOp.Array) i) e => .array <$> readType r i <*> readType r e
    | .Apply (.UOp UserOp.Seq) e => .sequence <$> readType r e
    | .Apply (.UOp UserOp.Set) e => .set <$> readType r e
    | .Apply (.Apply .FunType a) b => .function <$> readType r a <*> readType r b
    | .USort i => pure (.sort i)
    | .DatatypeType s d => .datatype (nativeStr s) <$> readDecl r d
    | .DatatypeTypeRef s => pure (.typeRef (nativeStr s))
    | .UOp UserOp.UnitTuple => pure .unitTuple
    | .Apply (.Apply (.UOp UserOp.Tuple) h) t => .tuple <$> readType r h <*> readType r t
    | _ => failure

private partial def readDecl [Monad m] [Alternative m] (r : TypeReader m) (d : DatatypeDecl) : m DtDecl :=
  r.decl d fun _ => match d with
    | .nil => pure .nil
    | .cons s d rest => .cons (nativeStr s) <$> readDt r d <*> readDecl r rest

private partial def readDt [Monad m] [Alternative m] (r : TypeReader m) : Datatype → m Dt
  | .null => pure .null
  | .sum c rest => .sum <$> readCons r c <*> readDt r rest

private partial def readCons [Monad m] [Alternative m] (r : TypeReader m) : DatatypeCons → m DtCons
  | .unit => pure .unit
  | .cons f rest => .cons <$> readType r f <*> readCons r rest

end

/-- The inverse of `TypeNode.toEo`. -/
def ofEo (T : Term) : Option TypeNode := readType .uncached T

def dtDeclOfEo (d : DatatypeDecl) : Option DtDecl := readDecl .uncached d

def dtOfEo (d : Datatype) : Option Dt := readDt .uncached d

def dtConsOfEo (c : DatatypeCons) : Option DtCons := readCons .uncached c

end TypeNode

namespace Const

/-- The inverse of `Const.toEo`. -/
def ofEo : Term → Option Const
  | .Boolean b => some (.boolean b)
  | .Numeral n => some (.integer n)
  | .Rational q => some (.rational q)
  | .Binary w v => some (.bitVector w v)
  | .String s => some (.string s)
  | .UOp1 UserOp1.seq_empty (.Apply (.UOp UserOp.Seq) T) =>
    if T == .UOp UserOp.Char then some (.string []) else .emptySeq <$> TypeNode.ofEo T
  | .UOp1 UserOp1.set_empty (.Apply (.UOp UserOp.Set) T) => .emptySet <$> TypeNode.ofEo T
  | _ => none

end Const

/-- The head and arguments of an application spine `(… ((h x₁) x₂) … xₙ)`. -/
def eoSpine : Term → Term × List Term
  | .Apply f x => let (h, xs) := eoSpine f; (h, xs ++ [x])
  | t => (t, [])

/-- The elements of `(op x₁ (op x₂ … (op xₙ nil)))`. -/
def eoRightAssocNilElems (op : UserOp) (nil : Term) : Term → Option (List Term)
  | .Apply (.Apply (.UOp o) x) rest =>
      if o == op then (x :: ·) <$> eoRightAssocNilElems op nil rest else none
  | t => if t == nil then some [] else none

/-- The elements of an Eunoia list `(@list x₁ … xₙ)`. -/
def eoListElems : Term → Option (List Term)
  | .Apply (.Apply .__eo_List_cons x) rest => (x :: ·) <$> eoListElems rest
  | .__eo_List_nil => some []
  | _ => none

/-! ### Pattern lists

A quantifier read from SMT-LIB may carry a pattern list (`INST_PATTERN_LIST`,
from `(! body :pattern …)`), which CPC terms do not have. The reader of terms
(`Telos/Frontend/Elab.lean`) writes it as a third argument of the quantifier's
term, `(forall vs body ps)`, which is no CPC term: `ps` is the list of its
elements, each the list of the number of its kind (`patternKinds`) and its
terms. -/

/-- The kinds of the elements of a pattern list, by number. -/
def patternKinds : Array Kind := #[.INST_PATTERN, .INST_NO_PATTERN, .INST_ATTRIBUTE]

/-- The term of a pattern list with these elements (`patternKinds`). -/
def patternListEo (elems : List (Kind × List Term)) : Term :=
  eoList (elems.map fun (k, ts) => eoList (.Numeral (patternKinds.idxOf k : Int) :: ts))

/-- A string literal of Logos, as a Lean string. -/
def nativeStringToString (s : native_String) : String :=
  String.ofList (s.map Char.ofNat)

/-- The `:right-assoc-nil` kind of an operator, for the bit-vector operators
(the others are read back explicitly in `ofEo`). -/
def naryKindOf : UserOp → Option Kind
  | UserOp.concat => some .BITVECTOR_CONCAT
  | UserOp.str_concat => some .STRING_CONCAT
  | UserOp.re_concat => some .REGEXP_CONCAT
  | UserOp.re_inter => some .REGEXP_INTER
  | UserOp.re_union => some .REGEXP_UNION
  | UserOp.bvand => some .BITVECTOR_AND
  | UserOp.bvor => some .BITVECTOR_OR
  | UserOp.bvxor => some .BITVECTOR_XOR
  | UserOp.bvadd => some .BITVECTOR_ADD
  | UserOp.bvmul => some .BITVECTOR_MULT
  | _ => none

/-- The kind of an operator with one index. -/
def indexedKindOf : UserOp1 → Option Kind
  | UserOp1.re_exp => some .REGEXP_REPEAT
  | UserOp1.int_to_bv => some .INT_TO_BITVECTOR
  | UserOp1.repeat => some .BITVECTOR_REPEAT
  | UserOp1.zero_extend => some .BITVECTOR_ZERO_EXTEND
  | UserOp1.sign_extend => some .BITVECTOR_SIGN_EXTEND
  | UserOp1.rotate_left => some .BITVECTOR_ROTATE_LEFT
  | UserOp1.rotate_right => some .BITVECTOR_ROTATE_RIGHT
  | UserOp1.tuple_select => some .TUPLE_SELECT
  | _ => none

/-- Kinds read back from their spine shape (`Kind.eoShape`). -/
def shapeKinds : List Kind := [.TUPLE, .TUPLE_UNIT, .STRING_LENGTH, .STRING_SUBSTR, .STRING_UPDATE, .STRING_CHARAT, .STRING_CONTAINS, .STRING_LT, .STRING_LEQ, .STRING_INDEXOF, .STRING_INDEXOF_RE, .STRING_REPLACE, .STRING_REPLACE_ALL, .STRING_REPLACE_RE, .STRING_REPLACE_RE_ALL, .STRING_PREFIX, .STRING_SUFFIX, .STRING_IS_DIGIT, .STRING_ITOS, .STRING_STOI, .STRING_TO_CODE, .STRING_FROM_CODE, .STRING_TO_LOWER, .STRING_TO_UPPER, .STRING_REV, .SEQ_UNIT, .SEQ_NTH, .STRING_TO_REGEXP, .STRING_IN_REGEXP, .REGEXP_NONE, .REGEXP_ALL, .REGEXP_ALLCHAR, .REGEXP_DIFF, .REGEXP_STAR, .REGEXP_PLUS, .REGEXP_OPT, .REGEXP_RANGE, .REGEXP_COMPLEMENT, .SELECT, .STORE, .SET_SINGLETON, .SET_UNION, .SET_INTER, .SET_MINUS, .SET_MEMBER, .SET_SUBSET, .SET_CHOOSE, .SET_IS_EMPTY, .SET_IS_SINGLETON, .SET_INSERT, .POW2, .INTS_LOG2, .INTS_ISPOW2, .BITVECTOR_UBV_TO_INT, .BITVECTOR_SBV_TO_INT, .BITVECTOR_NOT, .BITVECTOR_NEG, .BITVECTOR_REDOR, .BITVECTOR_REDAND, .BITVECTOR_NEGO, .BITVECTOR_SIZE, .BITVECTOR_NAND, .BITVECTOR_NOR, .BITVECTOR_XNOR, .BITVECTOR_COMP, .BITVECTOR_SUB, .BITVECTOR_UDIV, .BITVECTOR_UREM, .BITVECTOR_SDIV, .BITVECTOR_SREM, .BITVECTOR_SMOD, .BITVECTOR_SHL, .BITVECTOR_LSHR, .BITVECTOR_ASHR, .BITVECTOR_ULT, .BITVECTOR_ULE, .BITVECTOR_UGT, .BITVECTOR_UGE, .BITVECTOR_SLT, .BITVECTOR_SLE, .BITVECTOR_SGT, .BITVECTOR_SGE, .BITVECTOR_ULTBV, .BITVECTOR_SLTBV, .BITVECTOR_UADDO, .BITVECTOR_SADDO, .BITVECTOR_UMULO, .BITVECTOR_SMULO, .BITVECTOR_USUBO, .BITVECTOR_SSUBO, .BITVECTOR_SDIVO, .BITVECTOR_ITE]

/-- The head operator of a skolem's CPC term (`SkolemId.eoShape`). -/
def skolemHead? (id : SkolemId) : Option UserOp :=
  match id.eoShape with
  | .spine (.UOp op) _ => some op
  | _ => none

namespace Node

/-- The variables (free and bound) and skolems occurring in a node, each once,
in order of first occurrence. A skolem's cache values are included: its meaning
depends on them. Each distinct subterm is visited once (a node is a DAG, and
skolems nest the terms they purify). -/
partial def vars (n : Node) : List Node := (go n ({}, #[])).2.toList
where
  go (n : Node) (st : Std.HashSet Node × Array Node) : Std.HashSet Node × Array Node :=
    match n with
    | .const _ => st
    | .app _ cs =>
      if cs.isEmpty then visitOp n st else
      if st.1.contains n then st else visitOp n (st.1.insert n, st.2)
    | _ =>
      if st.1.contains n then st else
      let st := (st.1.insert n, st.2.push n)
      match n with
      | .skolem _ cs => cs.foldl (fun st c => go c st) st
      | _ => st
  visitOp (n : Node) (st : Std.HashSet Node × Array Node) : Std.HashSet Node × Array Node :=
    match n with
    | .app op cs =>
      let st := match op with
        | .node _ f => go f st
        | _ => st
      cs.foldl (fun st c => go c st) st
    | _ => st

/--
The name of the declared constant numbered `n` (the inverse of `constId`).

An ASCII name, numbered in bijective base `128`, is decoded eight characters at
a time (`asciiName`), as `constIdChunked` encodes it. Decoding one character at
a time divides a big number at each character, which on the long names of
generated scripts was a third of reading their terms back (`ofEo`). A name with
other characters is decoded one character at a time (`go`).
-/
def constName (n : Nat) : String :=
  if n % 2 == 0 then asciiName (n / 2) else go 0x110000 (n / 2) []
where
  /-- The name numbered `n` in bijective base `base`, before the characters `acc`. -/
  go (base n : Nat) (acc : List Char) : String :=
    if h : n = 0 then String.ofList acc
    else
      let d := (n - 1) % base + 1
      go base ((n - d) / base) (Char.ofNat (d - 1) :: acc)
  termination_by n
  decreasing_by exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  /-- The last `k` digits of `w` in base `128`, as characters, before `acc`. -/
  small (w : UInt64) : Nat → List Char → List Char
    | 0, acc => acc
    | k + 1, acc => small (w >>> 7) k (Char.ofNat (w &&& 127).toNat :: acc)
  /-- The `k` digits of `m` in base `128`, as characters, before `acc`: eight
  at a time, `128 ^ 8 = 2 ^ 56`. -/
  digits (m k : Nat) (acc : List Char) : List Char :=
    if h : k ≤ 8 then small m.toUInt64 k acc
    else digits (m >>> 56) (k - 8) (small (m % 2 ^ 56).toUInt64 8 acc)
  termination_by k
  /-- The name numbered `n` in bijective base `128`. A name of `k` characters
  has a number from `R k` to `R (k + 1) - 1`, where `R k = (128 ^ k - 1) / 127`
  (a digit is a character's code plus one), so `k` is the number of digits of
  `n` in base `128` or one less, and the codes are the `k` digits of `n - R k`. -/
  asciiName (n : Nat) : String :=
    if n = 0 then "" else
      let R (k : Nat) : Nat := ((1 <<< (7 * k)) - 1) / 127
      let k := n.log2 / 7 + 1
      let k := if R k ≤ n then k else k - 1
      String.ofList (digits (n - R k) k [])

/-- Equality of terms, immediate for terms that are the same in memory
(`withPtrEqDecEq`, from Lean's core library). -/
def termEq (a b : Term) : Bool :=
  @decide (a = b) (withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => inferInstance)

/-- Equality of variables (as `==`): by name, then by type, each immediate when
it is the same in memory; the parser shares a declared type, whose term for a
datatype is its whole block. -/
def varEq (a b : Term) : Bool :=
  match a, b with
  | .Var x T, .Var y U => termEq x y && termEq T U
  | a, b => termEq a b

/-- The node a Logos variable stands for: the variable of `env` with this
translation, or a free variable. -/
def varOfEo (env : List (Term × Node)) (t : Term) (bound : Bool) : Option Node :=
  match env.find? (varEq ·.1 t) with
  | some (_, v) => some v
  | none =>
    match t with
    | .Var (.String s) T =>
      (if bound then Node.boundVar else Node.var) (nativeStringToString s) <$> TypeNode.ofEo T
    | _ => none

/-- `ofEoIn`'s nodes built once and shared, so that the type each node keeps
(`Node.kept`) is computed once, not at each occurrence: for datatypes it reads
the whole declaration (`varTy`, `dtConsTy`, `selTy`, `testerTy`). Nothing here
changes which node a term is read as; equal nodes are only shared. -/
structure OfEoCache where
  /-- The declared constants, by number (`constId`); the numbers must name
  declarations, each with one type. -/
  consts : Std.HashMap Nat Node := {}
  /-- The other constants read, by number: the type term of each and its node
  (decoding a long name is a division by `128` per character). -/
  uconsts : Std.HashMap Nat (Term × Node) := {}
  /-- The bound variables read, by name: the term of each and its node. -/
  bvars : Std.HashMap String (Array (Term × Node)) := {}
  /-- The constructors (`j = 0`) and selectors (`j = k + 1`, of field `k`)
  read, by datatype name: the declaration of each and its node. -/
  dtOps : Std.HashMap (String × Nat × Nat) (DatatypeDecl × Node) := {}
  /-- The datatypes whose name was read with two declarations (not shared). -/
  dtBad : Std.HashSet String := {}
  /-- The applications of datatype operators read, by kind, operator (as
  `dtOps`, of a datatype not in `dtBad`) and arguments. -/
  dtApps : Std.HashMap (Kind × String × Nat × Nat × Array Node) Node := {}
  /-- The nodes of the applications read, by the scope they are read in
  (`scope`): the parser shares the terms of `let`s, which a tree walk unfolds.
  Valid within one read only, with its environment, so it is emptied before
  and after each (`ofEoWith`). -/
  memo : Std.HashMap (Nat × TermKey) Node := {}
  /-- The hashes of the terms read, emptied with `memo`. -/
  hashes : TermHashes := {}
  /-- The scope being read: `0` outside binders, and a number of its own for
  the body of each binder read (`scopes` of them so far). A binder's variables
  extend the environment, the same for the whole of its body, so a shared
  subterm is read once in each scope, not once per path to it. -/
  scope : Nat := 0
  scopes : Nat := 0
  /-- The nodes read, each once: equal nodes read are the same in memory, so
  comparing them is immediate (`Node.decEq`), where structurally equal copies
  would be compared through all their (shared) subterms. -/
  interned : Std.HashMap Key Node := {}
  /-- The types read: a type read again is the same in memory, so its CPC term
  (`TypeNode.eo`, for a datatype that of its whole block) is built once. -/
  types : Std.HashMap TermKey TypeNode := {}
  /-- The datatype blocks read, by the names of their datatypes. -/
  dtDecls : Std.HashMap (List native_String) (Array (DatatypeDecl × DtDecl)) := {}

/-- Computing a typed terminator must preserve sharing in its first element. -/
private def readTypedNil (op : UserOp) (first : Term) : Term :=
  typedNilOfType op (termTyCached first)

/-- Reading with an `OfEoCache`. -/
abbrev OfEoM := StateT OfEoCache Option

/-- The value of an option, failing on `none`. -/
def OfEoM.lift {α : Type} : Option α → OfEoM α
  | some a => pure a
  | none => failure

/-- The key of `t` in the caches of terms read. -/
private def OfEoM.key (t : Term) : OfEoM TermKey :=
  modifyGet fun c =>
    let hashes := c.hashes
    let c := { c with hashes := {} }
    let (k, hashes) := (termKey t).run hashes
    (k, { c with hashes })

private def declNames : DatatypeDecl → List native_String
  | .nil => []
  | .cons s _ d => s :: declNames d

/-- Equality of datatype blocks, immediate for those that are the same in memory. -/
private def declEq (d e : DatatypeDecl) : Bool :=
  @decide (d = e) (withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) d e fun _ => inferInstance)

private def cachedTypeReader : TypeNode.TypeReader OfEoM where
  type T read := do
    let k ← OfEoM.key T
    if let some n := (← get).types[k]? then return n
    let n ← read ()
    modify fun c => { c with types := c.types.insert k n }
    return n
  decl d read := do
    let k := declNames d
    if let some (_, block) := ((← get).dtDecls.getD k #[]).find? (declEq ·.1 d) then return block
    let block ← read ()
    modify fun c => { c with dtDecls := c.dtDecls.insert k ((c.dtDecls.getD k #[]).push (d, block)) }
    return block

/-- Read a type, sharing its components and datatype blocks across the script. -/
def typeOfEoC (T : Term) : OfEoM TypeNode := TypeNode.readType cachedTypeReader T

mutual

/-- `ofEo`, with the translation of each variable of the environment, sharing
the nodes of `OfEoCache`: a subterm is read once in each scope
(`OfEoCache.memo`). -/
partial def ofEoC (env : List (Term × Node)) (t : Term) : OfEoM Node := do
  -- (the rest is read at once, or has its own cache)
  unless t matches .Apply .. do return ← intern (← ofEoCBody env t)
  let k := ((← get).scope, ← OfEoM.key t)
  if let some n := (← get).memo[k]? then return n
  let n ← intern (← ofEoCBody env t)
  modify fun c => { c with memo := c.memo.insert k n }
  return n
where
  intern (n : Node) : OfEoM Node := do
    if let some m := (← get).interned[(⟨n⟩ : Key)]? then return m
    modify fun c => { c with interned := c.interned.insert ⟨n⟩ n }
    return n

/-- `ofEoC`, for one term. -/
partial def ofEoCBody (env : List (Term × Node)) (t : Term) : OfEoM Node := do
  -- A nullary constructor is an `APPLY_CONSTRUCTOR` application, as in cvc5,
  -- not the constructor symbol.
  if let .DtCons s d i := t then return ← dtApp .APPLY_CONSTRUCTOR (← dtCons s d i) []
  if let some c := Const.ofEo t then return .const c
  if let .Var .. := t then return ← OfEoM.lift (varOfEo env t false)
  if let .UConst i T := t then return ← uconst i T
  let (h, xs) := eoSpine t
  if let .UOp op := h then
    if let some id := SkolemId.all.find? (skolemHead? · == some op) then
      return ← skolemApp id xs
  match h, xs with
  | .UOp UserOp.and, [x, _] => nary .AND x
  | .UOp UserOp.or, [x, _] => nary .OR x
  | .UOp UserOp.plus, [x, _] => nary .ADD x
  | .UOp UserOp.mult, [x, _] => nary .MULT x
  | .UOp UserOp.neg, [_, _] => app .SUB xs
  | .UOp UserOp.__eoo_neg_2, [_] => app .NEG xs
  | .UOp UserOp.qdiv, [_, _] => app .DIVISION xs
  | .UOp UserOp.div, [_, _] => app .INTS_DIVISION xs
  | .UOp UserOp.mod, [_, _] => app .INTS_MODULUS xs
  | .UOp UserOp.qdiv_total, [_, _] => app .DIVISION_TOTAL xs
  | .UOp UserOp.div_total, [_, _] => app .INTS_DIVISION_TOTAL xs
  | .UOp UserOp.mod_total, [_, _] => app .INTS_MODULUS_TOTAL xs
  | .UOp UserOp.abs, [_] => app .ABS xs
  | .UOp UserOp.lt, [_, _] => app .LT xs
  | .UOp UserOp.leq, [_, _] => app .LEQ xs
  | .UOp UserOp.gt, [_, _] => app .GT xs
  | .UOp UserOp.geq, [_, _] => app .GEQ xs
  | .UOp UserOp.to_real, [_] => app .TO_REAL xs
  | .UOp UserOp.to_int, [_] => app .TO_INTEGER xs
  | .UOp UserOp.is_int, [_] => app .IS_INTEGER xs
  | .UOp UserOp.divisible, [_, _] => app .DIVISIBLE xs
  | .UOp UserOp.eq, [_, _] => app .EQUAL xs
  | .UOp UserOp.not, [_] => app .NOT xs
  | .UOp UserOp.imp, [_, _] => app .IMPLIES xs
  | .UOp UserOp.xor, [_, _] => app .XOR xs
  | .UOp UserOp.ite, [_, _, _] => app .ITE xs
  | .UOp UserOp.distinct, [l@(.Apply (.Apply _ first) _)] => do
    let cons := UserOp._at__at_TypedList_cons
    let elems ← OfEoM.lift (eoRightAssocNilElems cons (readTypedNil cons first) l)
    if elems.length < 2 then failure
    app .DISTINCT elems
  | .UOp UserOp.forall, [vs, body] => binder .FORALL vs body
  | .UOp UserOp.exists, [vs, body] => binder .EXISTS vs body
  | .UOp UserOp.forall, [vs, body, ps] => binder .FORALL vs body (some ps)
  | .UOp UserOp.exists, [vs, body, ps] => binder .EXISTS vs body (some ps)
  | .UOp3 UserOp3._at_re_unfold_pos_component s r i, [] =>
      return .skolem .RE_UNFOLD_POS_COMPONENT #[← ofEoC env s, ← ofEoC env r, ← ofEoC env i]
  | .UOp2 UserOp2._at_quantifiers_skolemize q i, [] =>
      return .skolem .QUANTIFIERS_SKOLEMIZE #[← ofEoC env q, ← ofEoC env i]
  | .UOp2 UserOp2.re_loop (.Numeral i) (.Numeral j), [x] =>
      return .app (.indexed .REGEXP_LOOP #[i, j]) #[← ofEoC env x]
  | .UOp2 UserOp2.extract (.Numeral i) (.Numeral j), [x] =>
      return .app (.indexed .BITVECTOR_EXTRACT #[i, j]) #[← ofEoC env x]
  | .DtCons s d i, _ => dtApp .APPLY_CONSTRUCTOR (← dtCons s d i) xs
  | .DtSel s d i j, [_] => dtApp .APPLY_SELECTOR (← dtSel s d i j) xs
  | .UOp1 UserOp1.is (.DtCons s d i), [_] => dtApp .APPLY_TESTER (← dtCons s d i) xs
  | .UOp1 UserOp1.update (.DtSel s d i j), [_, _] => dtApp .APPLY_UPDATER (← dtSel s d i j) xs
  | .UOp1 op (.Numeral i), [x] =>
    match indexedKindOf op with
    | some k => return .app (.indexed k #[i]) #[← ofEoC env x]
    | none => failure
  | .UOp1 UserOp1.tuple_update (.Numeral i), [x, y] =>
    return .app (.indexed .TUPLE_UPDATE #[i]) #[← ofEoC env x, ← ofEoC env y]
  | .UOp op, [x, _] =>
    match naryKindOf op with
    | some k => nary k x
    | none => byShape op xs
  | .UOp op, _ => byShape op xs
  | f@(.Var ..), _ :: _ =>
      return .app (.node .APPLY_UF (← OfEoM.lift (varOfEo env f false))) (← xs.mapM (ofEoC env)).toArray
  | .UConst i T, _ :: _ =>
      return .app (.node .APPLY_UF (← uconst i T)) (← xs.mapM (ofEoC env)).toArray
  | _, _ => failure
where
  /-- The constant numbered `i`, of type `T`. -/
  uconst (i : Nat) (T : Term) : OfEoM Node := do
    let consts := (← get).consts
    match (if i == 0 then none else consts.get? i) with
    | some n => return n
    | none =>
      if let some (U, n) := (← get).uconsts.get? i then
        if termEq U T then return n
      let n := Node.var (constName i) (← typeOfEoC T)
      modify fun c => { c with uconsts := c.uconsts.insert i (T, n) }
      return n
  /-- The skolem `id` applied to `xs`: its cache values first, then (for a
  function skolem) the arguments of an `APPLY_UF`. -/
  skolemApp (id : SkolemId) (xs : List Term) : OfEoM Node := do
    let n := id.numCacheVals
    if xs.length < n then failure
    let k := Node.skolem id (← (xs.take n).mapM (ofEoC env)).toArray
    match xs.drop n with
    | [] => return k
    | args => return .app (.node .APPLY_UF k) (← args.mapM (ofEoC env)).toArray
  app (k : Kind) (xs : List Term) : OfEoM Node := do
    return .app (.kind k) (← xs.mapM (ofEoC env)).toArray
  /-- The constructor (`j = 0`) or selector (`j = k + 1`) of `dtOps`, built by
  `mk` if it is not there. -/
  dtOp (s : native_String) (d : DatatypeDecl) (i j : Nat) (mk : DtDecl → Const) : OfEoM Node := do
    let name := nativeStr s
    let c ← get
    if let some (d', n) := c.dtOps.get? (name, i, j) then
      if d' == d then return n
      modify fun c => { c with dtBad := c.dtBad.insert name }
      return .const (mk (← TypeNode.readDecl cachedTypeReader d))
    let n := Node.const (mk (← TypeNode.readDecl cachedTypeReader d))
    if !c.dtBad.contains name then
      modify fun c => { c with dtOps := c.dtOps.insert (name, i, j) (d, n) }
    return n
  dtCons (s : native_String) (d : DatatypeDecl) (i : Nat) : OfEoM Node :=
    dtOp s d i 0 fun dd => .dtCons (.datatype (nativeStr s) dd) i
  dtSel (s : native_String) (d : DatatypeDecl) (i j : Nat) : OfEoM Node :=
    dtOp s d i (j + 1) fun dd => .dtSel (.datatype (nativeStr s) dd) i j
  /-- The application of the datatype operator `f` to `xs`, shared by
  `dtApps` when `f` is one of `dtOps`. -/
  dtApp (k : Kind) (f : Node) (xs : List Term) : OfEoM Node := do
    let args := (← xs.mapM (ofEoC env)).toArray
    let key? : Option (String × Nat × Nat) := match f with
      | .const (.dtCons (.datatype s _) i) => some (s, i, 0)
      | .const (.dtSel (.datatype s _) i j) => some (s, i, j + 1)
      | _ => none
    let some (s, i, j) := key? | return .app (.node k f) args
    let c ← get
    if c.dtBad.contains s then return .app (.node k f) args
    if let some n := c.dtApps.get? (k, s, i, j, args) then return n
    let n := Node.app (.node k f) args
    modify fun c => { c with dtApps := c.dtApps.insert (k, s, i, j, args) n }
    return n
  /-- The bound variable `v`, shared by `bvars`. -/
  boundVar (v : Term) : OfEoM Node := do
    if let some (_, n) := env.find? (varEq ·.1 v) then return n
    let .Var (.String s) T := v | failure
    let name := nativeStringToString s
    let vs := ((← get).bvars.get? name).getD #[]
    if let some (_, n) := vs.find? (varEq ·.1 v) then return n
    let n := Node.boundVar name (← typeOfEoC T)
    modify fun c => { c with bvars := c.bvars.insert name (vs.push (v, n)) }
    return n
  nary (k : Kind) (first : Term) : OfEoM Node := do
    let .rightAssocNil op nil := k.eoShape | failure
    let terminator := match nil with
      | .const v => v
      | .typed => readTypedNil op first
    let elems ← OfEoM.lift (eoRightAssocNilElems op terminator t)
    if elems.length < 2 then failure
    app k elems
  /-- A kind of `shapeKinds` whose shape is a spine with head `op` taking
  `xs.length` arguments. -/
  byShape (op : UserOp) (xs : List Term) : OfEoM Node := do
    let k ← OfEoM.lift <| shapeKinds.find? fun k => match k.eoShape with
      | .spine (.UOp op') ar => op' == op && ar.accepts xs.length
      | _ => false
    app k xs
  /-- A quantifier, with its pattern list `ps` if it has one (`patternListEo`). -/
  binder (k : Kind) (vs body : Term) (ps : Option Term := none) : OfEoM Node := do
    let xs ← OfEoM.lift (eoListElems vs)
    let bvs ← xs.mapM boundVar
    -- The body is read with the bound variables in scope, so that their
    -- occurrences are the same `boundVar`s. (By the terms read, which share
    -- their types with the occurrences, so that `varEq` finds them at once.)
    -- So are the patterns.
    let inner := xs.zip bvs ++ env
    let outer := (← get).scope
    modify fun c => { c with scopes := c.scopes + 1, scope := c.scopes + 1 }
    let b ← ofEoC inner body
    let patterns ← ps.mapM fun ps => do
      let elems ← (← OfEoM.lift (eoListElems ps)).mapM fun e => do
        match ← OfEoM.lift (eoListElems e) with
        | .Numeral i :: ts =>
          let k ← OfEoM.lift patternKinds[i.toNat]?
          return Node.app (.kind k) (← ts.mapM (ofEoC inner)).toArray
        | _ => failure
      return Node.app (.kind .INST_PATTERN_LIST) elems.toArray
    modify fun c => { c with scope := outer }
    return .app (.kind k) (#[.app (.kind .BOUND_VAR_LIST) bvs.toArray, b] ++ patterns.toList)

end

/-- `ofEoC` from an empty cache, but for the declared constants `consts`. -/
def ofEoIn (env : List (Term × Node)) (t : Term) (consts : Std.HashMap Nat Node := {}) : Option Node :=
  (ofEoC env t).run' { consts }

/-- The translations of the variables of `env`, for `ofEoIn`. -/
def ofEoEnv (env : List Node) : List (Term × Node) :=
  -- (only variables are looked up: translate each once, not the skolems)
  let vs := (env.foldl (fun (acc : Std.HashSet Node × Array Node) v => match v with
      | .var .. | .boundVar .. => if acc.1.contains v then acc else (acc.1.insert v, acc.2.push v)
      | _ => acc) ({}, #[])).2
  vs.toList.map fun v => (v.toEo, v)

/-- `ofEo` with the cache `c`, returning the updated cache.
With `keepCacheOnError := false`, a failed read retains only the declared
constants. This lets a script update its cache in place when it owns it. -/
def ofEoWith (c : OfEoCache) (env : List Node) (t : Term) (keepCacheOnError : Bool := true) :
    Option Node × OfEoCache :=
  let fallback : OfEoCache := if keepCacheOnError then c else { consts := c.consts }
  match (ofEoC (ofEoEnv env) t).run { c with memo := {}, hashes := {}, scope := 0, scopes := 0 } with
  | some (n, c') => (some n, { c' with memo := {}, hashes := {}, scope := 0, scopes := 0 })
  | none => (none, fallback)

/-- A partial inverse of `toEo`, for the kinds `toEo` translates. Variables are
looked up in `env` first (see the module doc). -/
def ofEo (env : List Node) (t : Term) (consts : Std.HashMap Nat Node := {}) : Option Node :=
  ofEoIn (ofEoEnv env) t consts

end Node

end Telos
