import Std.Data.HashSet
import Std.Data.HashMap
import Std.Data.TreeMap
import Telos.Core.Node.Key
import Telos.Core.Node.Order

/-!
# cvc5's order of node ids, approximated

cvc5 orders some things by node id: the monomials of a sum
(`LeafNodeComparator`), the sides of an equality, the disjuncts of some lemmas.
A node's id is its creation order (`NodeManager`, hash-consed: a node built
again keeps its id). The structural order `Node.lt` cannot reproduce it: cvc5
puts `(g z z)` before `(f w)` when the input mentions it first.

`NodeOrder` approximates the ids as cvc5's parser creates them: the declared
constants in their order of declaration, then the terms of the input
assertions in the order of their first occurrence (the value of a `let` occurs
where it is bound), children before parents and left to right. A term not in the table was created later, by preprocessing or
solving: it comes after the terms of the table, and two such terms are compared
by `Node.lt`.

Untrusted: like `Node.lt`, the order only decides which normal form telos
builds, and every normal form is certified whatever the order.
-/

namespace Telos

/-- A term in the tables of the order, known by its hash (kept in each node).
Two terms with the same hash of 64 bits would share an id, which is as good as
any (the order is untrusted); telling them apart would compare each term looked
up with the copy of it in the table. -/
structure HashKey where
  node : Node

instance : BEq HashKey := ⟨fun a b => a.node.hash == b.node.hash⟩
instance : Hashable HashKey := ⟨fun k => k.node.hash⟩

/-- Ids of terms. -/
abbrev IdTable := Std.HashMap HashKey Nat

/-- The order of the keys of `FreshIds`: by hash, as `HashKey`. -/
def keyCmp (a b : HashKey) : Ordering := compare a.node.hash b.node.hash

/-- The ids of the terms created during solving. A persistent map (a balanced
tree): orders taken during solving (by lemmas, models, contexts) share it, and
a later insert copies only a path of it, not the whole table, as a shared
`Std.HashMap` would be. (Not `Lean.PersistentHashMap`: see
`Telos/Frontend/NameMap.lean`.) -/
structure FreshIds where
  map : Std.TreeMap HashKey Nat keyCmp := {}
  /-- The number of entries: the next id (ids are only added, never changed). -/
  size : Nat := 0
  /-- Some keys are of terms that contain a product (`nlKey`). -/
  nl : Bool := false
  deriving Inhabited

namespace FreshIds

@[inline] def find? (m : FreshIds) (k : HashKey) : Option Nat := m.map.get? k
@[inline] def contains (m : FreshIds) (k : HashKey) : Bool := m.map.contains k
/-- Add `k` with id `v` (`k` is not in `m`, as at every use). -/
@[inline] def insert (m : FreshIds) (k : HashKey) (v : Nat) : FreshIds :=
  { m with map := m.map.insert k v, size := m.size + 1 }

end FreshIds

/-- cvc5's node ids, approximated (see the module docstring). The empty order
is `Node.lt`. -/
structure NodeOrder where
  /-- The constants declared before all terms, by name, in order of declaration. -/
  decl : Std.HashMap String Nat := {}
  /-- The nullary constructors, as terms, with the place of their names in the
  declarations: cvc5's parser creates their terms with their datatypes. -/
  declNodes : IdTable := {}
  /-- The other terms: of the input, in order of first occurrence, then those
  numbered after (`add`). -/
  ids : IdTable := {}
  /-- More terms of `ids`, numbered after them one at a time (`addShared`).
  Persistent: a certificate made in between keeps the order (see `overlay`), and
  would keep a copy of all of `ids` alive for each of them. -/
  added : FreshIds := {}
  /-- The number of terms of the input (the first ids). -/
  inputSize : Nat := 0
  /-- `ids` has keys of terms that contain a product (`nlKey`). -/
  nl : Bool := false
  /-- Terms created after all those of `ids`, numbered after them (`withLocal`):
  a small table, so that extending the order does not copy `ids`. -/
  fresh : FreshIds := {}
  /-- Terms numbered after those of `fresh` by `extend`: those the rewriter
  created (`Cache.created`). Persistent, as `fresh`: the certificates of
  arithmetic keep the order they were made with (`StaticProc.arithNorm`), so a
  hash table would be copied whole at the next insertion. -/
  overlay : FreshIds := {}
  /-- The instances of `define-fun`s in the input, expanded, each with the
  instance of the rewritten body, where they differ: cvc5 rewrites the body of a
  definition before it is instantiated (`Pipeline.rewriteInstances`). -/
  instances : Std.HashMap Key Node := {}
  deriving Inhabited

instance : Repr NodeOrder := ⟨fun o _ => s!"<NodeOrder: {o.decl.size} declared, {o.ids.size} terms>"⟩

namespace NodeOrder

/-- The order without ids: `Node.lt`. -/
@[inline] def isStructural (o : NodeOrder) : Bool := o.decl.isEmpty && o.ids.isEmpty

/-- Whether `t` has an integral real constant (`cvx` changes it). -/
def hasIntegralRat (t : Node) : Bool := t.intRat

/-- Whether `op` applies a term (an uninterpreted function, a constructor...),
whose arguments have the types of its signature: a real argument stays a real
constant (`(u 1.0)`). -/
def appliesTerm : Op → Bool
  | .node _ _ => true
  | _ => false

/-- Conversions of shared subterms within a traversal of the order's nodes. -/
abbrev CvxCache := Std.HashMap HashKey Node

/-- The stateful conversion used by `cvx` and by the certificate traversal. -/
partial def cvxM (t : Node) : StateM CvxCache Node := do
  if !hasIntegralRat t then return t
  if let some result := (← get).get? ⟨t⟩ then return result
  let result ← match t with
    | .const (.rational q) => pure (if q.den == 1 then .const (.integer q.num) else t)
    | .app op cs => do
      let ds ← if appliesTerm op then cs.mapM fun c => if c.isConst then pure c else cvxM c
        else cs.mapM cvxM
      pure (if ds == cs then t else .app op ds)
    | _ => pure t
  modify (·.insert ⟨t⟩ result)
  return result

/-- The node cvc5's rewriter builds for the rewritten node `t`: its arithmetic
is mixed, so an integral constant of a real term is an integer (`(>= s 2)`,
where the parser's `(>= s 2.0)` is another node). Constant arguments of
functions retain their types. Reuse the conversion of shared subterms. -/
def cvx (t : Node) : Node := (cvxM t).run' {}

/-- Whether the arithmetic rewriter builds nodes of `t`'s shape: an arithmetic
relation, its negation, or an arithmetic term (decided by the operator, not
the type, to be cheap; not, say, a conjunction a pass built). -/
def rewriterShape : Node → Bool
  | .app (.kind k) cs =>
    k == .GEQ || k == .GT || k == .LEQ || k == .LT || k == .ADD || k == .MULT ||
      k == .NEG || k == .SUB || k == .TO_REAL || k == .DIVISION ||
      (k == .NOT && cs.size == 1 && match cs[0]! with
        | .app (.kind k') _ => k' == .GEQ || k' == .EQUAL
        | _ => false) ||
      (k == .EQUAL && cs.any fun c => match c with
        | .const (.rational _) => true
        | .app (.kind k') _ => k' == .ADD || k' == .MULT || k' == .TO_REAL
        | _ => false)
  | .const (.rational _) => true
  | _ => false

/-- Whether cvc5's rewriter makes `cvx t`, another node, of the rewritten term
`t`: a term of arithmetic (`rewriterShape`) with an integral real constant, or a
term with such an argument (`(f (+ 3.0 x))`), which it builds again. -/
def isConverted (t : Node) : Bool :=
  hasIntegralRat t && (rewriterShape t || match t with
    | .app _ cs => cs.any fun c => !c.isConst && hasIntegralRat c
    | _ => false)

/-- Whether `t` is a product of non-constants, which cvc5's rewriter builds as
a `NONLINEAR_MULT`: another node than the input's `MULT` of the same factors,
created when the rewriter first builds it. -/
def isProduct : Node → Bool
  | .app (.kind .MULT) cs => cs.size ≥ 2 && cs.all (!·.isConst)
  | _ => false

/-- A node no term has, which marks the keys of `nlKey`. -/
def nlTag : Node := .boundVar "@nonlinear_mult" .boolean

/-- The key under which the table numbers the `NONLINEAR_MULT` of the product
`t`: its factors in a fixed order (that of `Node.lt`, so that the products of
the same factors in any order share it), marked by `nlTag`. For another term `t`
of the input, the key of the node that the rewriter builds for it with the
`NONLINEAR_MULT`s of the products in it. -/
def nlKey (t : Node) : Node :=
  if isProduct t then
    .app (.kind .MULT) ((t.getChildren.toList.mergeSort fun a b => !Node.lt b a).toArray.push nlTag)
  else .app (.kind .MULT) #[t, nlTag]

/-- Whether `k` is the `nlKey` of a term that is not a product. -/
def isNlKey (k : Node) : Bool :=
  match k with
  | .app (.kind .MULT) #[_, .boundVar "@nonlinear_mult" _] => true
  | _ => false

/-- The number of a term in `ids`, or in `added`, which continues it. -/
@[inline] def number? (o : NodeOrder) (k : HashKey) : Option Nat :=
  match o.ids.get? k with
  | some i => some i
  | none => if o.added.size == 0 then none else (o.added.find? k).map (· + o.ids.size)

/-- Whether `ids` or `added` has the term. -/
@[inline] def hasNumber (o : NodeOrder) (k : HashKey) : Bool :=
  o.ids.contains k || (o.added.size != 0 && o.added.contains k)

/-- The id of a term created during solving: in `fresh`, then in `overlay`. -/
def freshId? (o : NodeOrder) (t : Node) : Option Nat :=
  let base := o.decl.size + o.ids.size + o.added.size
  match o.fresh.find? ⟨t⟩ with
  | some i => some (i + base)
  | none => (o.overlay.find? ⟨t⟩).map (· + base + o.fresh.size)

/-- The id of the node that the rewriter built for a term `t` of the input that
contains a product and is not one (`nlKey`). -/
def rebuiltId? (o : NodeOrder) (t : Node) : Option Nat :=
  let k := nlKey t
  match o.number? ⟨k⟩ with
  | some i => some (i + o.decl.size)
  | none => o.freshId? k

/-- Whether the rewriter builds another node for the term `t` of the input,
which it leaves unchanged and is not a product: `t` is the unit sequence of a
constant, in cvc5 a constant (`rewriteSeqUnit`), or one of its children is a
product or such a term. -/
def isRebuilt (o : NodeOrder) (t : Node) : Bool :=
  match t with
  | .app op cs =>
    cs.any (fun c => isProduct c || (c.isConst && op matches .kind .SEQ_UNIT) ||
        ((o.nl || o.overlay.nl) && (o.rebuiltId? c).isSome)) &&
      (o.number? ⟨t⟩).any (· < o.inputSize)
  | _ => false

/-- The approximate id of `t`, if it is in the table: of the node cvc5's
rewriter builds for it (`cvx`; a node with an integral real constant is not a
pass's node of the same shape), or else, for a term of the input, its own
(the rewrite of an unchanged input atom has no node in a certificate). -/
def id? (o : NodeOrder) (t : Node) : Option Nat :=
  match t with
  | .var name _ => match o.decl.get? name with
    | some i => some i
    | none => ((o.number? ⟨t⟩).map (· + o.decl.size)) <|> o.freshId? t
  | _ =>
    if let some i := o.declNodes.get? ⟨t⟩ then some i else
    -- a product: of its `NONLINEAR_MULT`, if the rewriter has built it,
    -- otherwise of the input's `MULT`
    let nl : Option Nat := if isProduct t then
        let k := nlKey t
        match o.number? ⟨k⟩ with
        | some i => some (i + o.decl.size)
        | none => o.freshId? k
      else none
    if nl.isSome then nl else
    let nl := if o.nl || o.overlay.nl || o.fresh.nl then o.rebuiltId? t else none
    if nl.isSome then nl else
    let r := if hasIntegralRat t then
        (o.number? ⟨cvx t⟩) <|> ((o.number? ⟨t⟩).filter (· < o.inputSize))
      else o.number? ⟨t⟩
    match r with
    | some i => some (i + o.decl.size)
    | none => o.freshId? t

/-- `a` has a smaller id than `b` (cvc5: `a.getId() < b.getId()`). -/
def lt (o : NodeOrder) (a b : Node) : Bool :=
  if o.decl.isEmpty && o.ids.isEmpty then Node.lt a b else ltIds a b (o.id? a) (o.id? b)
where
  /-- `lt`, given the ids of `a` and `b`: for a sort that looks them up once. -/
  ltIds (a b : Node) : Option Nat → Option Nat → Bool
    | some i, some j => i < j
    | some _, none => true
    | none, some _ => false
    | none, none => Node.lt a b

/-- `lt`, without the ids of the terms created during solving (`fresh`), which
change as more are created: for an order that must not change during solving,
as that of the factors of a product, whose node would otherwise change. A
skolem keeps its id: it is numbered when it is introduced, before any term has
it (`Preprocess.numberIntegerSkolems`). So does a constant created during
solving, as an instantiation constant (`registerCbqiLemma`). -/
def ltStable (o : NodeOrder) (a b : Node) : Bool :=
  if o.isStructural then Node.lt a b else
  let id (t : Node) : Option Nat := match t with
    | .skolem .. | .var .. => o.id? t
    | _ => { o with fresh := {}, overlay := {} }.id? t
  lt.ltIds a b (id a) (id b)

/-- `ids` with the `NONLINEAR_MULT` of `t` numbered, if `t` is a product whose
one is not numbered yet (`nlKey`). -/
def numberNl (ids : IdTable) (t : Node) (other : IdTable := {}) : IdTable :=
  if !isProduct t then ids else
  let k := nlKey t
  if ids.contains ⟨k⟩ || other.contains ⟨k⟩ then ids else ids.insert ⟨k⟩ ids.size

/-- Number the subterms of `t` not numbered yet, children first, left to right
(the order in which cvc5's parser creates them). With `nl`, of nodes cvc5's
rewriter built, also the `NONLINEAR_MULT` of their products (`numberNl`),
which the parser's `MULT`s are not. -/
partial def visit (ids : IdTable) (t : Node) (nl : Bool := false) : IdTable :=
  if ids.contains ⟨t⟩ then (if nl then numberNl ids t else ids) else
  let ids := match t with
    | .app op cs =>
      let ids := match op with
        | .node _ f => visit ids f nl
        | _ => ids
      cs.foldl (visit · · nl) ids
    | .skolem _ cs => cs.foldl (visit · · nl) ids
    | _ => ids
  let ids := ids.insert ⟨t⟩ ids.size
  if nl then numberNl ids t else ids

/-- Number `t`'s subterms not numbered yet (`visit`), as a node created after
the ones numbered (by preprocessing, which creates its subterms first). `built`
as in `extend`. (Not after `addShared`.) -/
def add (o : NodeOrder) (t : Node) (built : Bool := true) : NodeOrder :=
  { o with ids := visit o.ids t built, nl := o.nl || isNlKey t }

/-- The order with the node that the rewriter builds for `t` numbered
(`isRebuilt`), after the others. -/
def extendRebuilt (o : NodeOrder) (t : Node) : NodeOrder :=
  let k : HashKey := ⟨nlKey t⟩
  if o.hasNumber k || o.fresh.contains k || o.overlay.contains k then o else
  let ov := o.overlay
  { o with overlay := { ov.insert k (o.fresh.size + ov.size) with nl := true } }

/-- `fresh` with the subterms of `t` that neither `o` nor `fresh` numbers, after
them: the nodes of a term built during solving (a lemma, before its rewrite),
created after all the others, children first, as cvc5's node ids are. -/
partial def numberFresh (o : NodeOrder) (fresh : FreshIds) (t : Node) : FreshIds :=
  if o.decl.isEmpty && o.ids.isEmpty then fresh else
  -- (`numberNl`, on the persistent map)
  let nl (m : FreshIds) (t : Node) : FreshIds :=
    if !isProduct t then m else
    let k := nlKey t
    if m.contains ⟨k⟩ || o.hasNumber ⟨k⟩ then m else m.insert ⟨k⟩ m.size
  let rec go (m : FreshIds) (t : Node) : FreshIds :=
    if m.contains ⟨t⟩ || o.hasNumber ⟨t⟩ then nl m t else
    let m := match t with
      | .app op cs =>
        let m := match op with
          | .node _ f => go m f
          | _ => m
        cs.foldl go m
      | .skolem _ cs => cs.foldl go m
      | _ => m
    let m := match t with
      | .var name _ => if o.decl.contains name then m else m.insert ⟨t⟩ m.size
      | _ => m.insert ⟨t⟩ m.size
    nl m t
  go fresh t

/-- `add`, for terms added one at a time with rewrites in between: to `added`. -/
def addShared (o : NodeOrder) (t : Node) : NodeOrder :=
  let m := o.added
  let o := { o with added := {} }
  { o with added := o.numberFresh m t, nl := o.nl || isNlKey t }

/-- The nodes cvc5's arithmetic rewriter creates on the way to the rewrite of
`t`, in order: for `(> a c)` (`c` an integer), `(<= a c)`, `(not (<= a c))`,
then, rewriting the former, `(>= a c+1)` and `(not (>= a c+1))`. -/
partial def rewriteIntermediates (t : Node) : Array Node :=
  (go t (#[], {})).1
where
  /-- With the applications visited, each of which adds its nodes once. -/
  go (t : Node) : Array Node × Std.HashSet Key → Array Node × Std.HashSet Key
  | (acc, seen) => match t with
    | .app (.kind k) cs =>
      if seen.contains ⟨t⟩ then (acc, seen) else
      let (acc, seen) := cs.foldl (fun s c => go c s) (acc, seen.insert ⟨t⟩)
      match k, cs with
      | .GT, #[a, .const (.integer c)] =>
        let le := Node.app (.kind .LEQ) #[a, .const (.integer c)]
        let ge := Node.app (.kind .GEQ) #[a, .const (.integer (c + 1))]
        (acc ++ #[le, .app (.kind .NOT) #[le], ge, .app (.kind .NOT) #[ge]], seen)
      | _, _ => (acc, seen)
    | _ => (acc, seen)

/-- `numberFresh` of `t`, then of the nodes its rewrite creates
(`rewriteIntermediates`). -/
def numberFreshRewrite (o : NodeOrder) (fresh : FreshIds) (t : Node) : FreshIds :=
  (rewriteIntermediates t).foldl o.numberFresh (o.numberFresh fresh t)

/-- The order with the subterms of `t` that it does not number yet numbered
after the others (`numberFresh`), as nodes a rewrite creates: children first,
left to right. With `built`, the rewriter built `t`, so its products are
`NONLINEAR_MULT`s (`nlKey`), and numbered; otherwise they are `MULT`s that it has
not visited yet. `numbered` tells of some nodes that they need no number any more,
faster than the tables do. -/
@[specialize] partial def extend (o : NodeOrder) (t : Node) (built : Bool := true)
    (numbered : Node → Bool := fun _ => false) : NodeOrder :=
  -- the new terms go to `overlay`, after `fresh`, which is not changed (it is
  -- shared with the solver, so an insert would copy it); `overlay` is taken
  -- out of `o` first, as `go` keeps `o`
  if o.decl.isEmpty && o.ids.isEmpty then o else
  let ov := o.overlay
  let o := { o with overlay := {} }
  let known (k : Node) : Bool := o.hasNumber ⟨k⟩ || o.fresh.contains ⟨k⟩
  let base := o.fresh.size
  let nl (m : FreshIds) (t : Node) : FreshIds :=
    if !built || !isProduct t then m else
    let k := nlKey t
    if m.contains ⟨k⟩ || known k then m else m.insert ⟨k⟩ (base + m.size)
  let rec go (m : FreshIds) (t : Node) : FreshIds :=
    if numbered t then m else
    if known t || m.contains ⟨t⟩ then nl m t else
    let m := match t with
      | .app op cs =>
        let m := match op with
          | .node _ f => go m f
          | _ => m
        cs.foldl go m
      | .skolem _ cs => cs.foldl go m
      | _ => m
    let m := match t with
      | .var name _ => if o.decl.contains name then m else m.insert ⟨t⟩ (base + m.size)
      | _ => m.insert ⟨t⟩ (base + m.size)
    nl m t
  { o with overlay := go ov t }

/-- The order with the subterms of `t` numbered after its own (`numberFresh`
from none). -/
def withLocal (o : NodeOrder) (t : Node) : NodeOrder := { o with fresh := o.numberFresh {} t, overlay := {} }

/-- The constants cvc5's theories create when they are built, which it does when
the first assertion is processed (after it is parsed, before the next): the
integers `0` to `8`, as their orientation in shared equalities shows, and the
empty string. -/
def solverConstants : List Node :=
  (List.range 9).map (fun (i : Nat) => Node.const (.integer (Int.ofNat i))) ++ [.const (.string [])]

/-- The order of the declared constants, in order. -/
def ofDecls (decls : List String) : NodeOrder :=
  { decl := decls.zipIdx.foldl (fun m (x, i) => if m.contains x then m else m.insert x i) {} }

/-- Number the subterms of `t` that are not (`visit`), as terms of the input. -/
def parse (o : NodeOrder) (t : Node) : NodeOrder :=
  let { decl, declNodes, ids, added, inputSize := _, fresh, overlay, nl, instances } := o
  let ids := visit ids t
  { decl, declNodes, inputSize := ids.size, ids, added, fresh, overlay, nl, instances }

/-- The order with the nullary constructors at their names' places: those
declared, `cons`, and those of the input (of instances of parametric datatypes). -/
def withConstructors (o : NodeOrder) (cons : List Node) (consName : Node → Option String) : NodeOrder :=
  let insert (m : IdTable) (c : Node) : IdTable :=
    match (consName c).bind o.decl.get? with
    | some i => m.insert ⟨c⟩ i
    | none => m
  let declNodes := o.ids.fold (init := cons.foldl insert {}) fun m k _ =>
    match k.node with
    | .app (.node .APPLY_CONSTRUCTOR _) #[] => insert m k.node
    | _ => m
  { o with declNodes }

/-- The order of an input: the declared constants `decls`, in order, and the
assertions, in order, with the solvers' constants (`solverConstants`) after the
first. Each assertion is given as the terms the parser creates for it, in order:
the values of its `let`s, then itself. `late` are the symbols declared after the
first assertion, each with the number of assertions before it. -/
def ofInput (decls : List String) (as : List (List Node)) (late : Array (Nat × List Node) := #[])
    (cons : List Node := []) (consName : Node → Option String := fun _ => none) : NodeOrder := Id.run do
  let mut o := ofDecls decls
  let mut k := 0
  for (a, i) in as.zipIdx do
    while k < late.size && late[k]!.1 ≤ i do
      o := late[k]!.2.foldl parse o
      k := k + 1
    o := a.foldl parse o
    if i == 0 then o := solverConstants.foldl parse o
  return o.withConstructors cons consName

end NodeOrder

end Telos
