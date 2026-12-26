import Telos.Core.Node.CheckedType
import Std.Data.DHashMap
import Std.Data.HashMap
import Telos.Core.Step.Certified
import Telos.Core.Node.Key
import Telos.Core.Node.NodeOrder

/-!
# Rewriter

Modelled on cvc5's `Rewriter` (`src/theory/rewriter.cpp`) and `TheoryRewriter`
(`src/theory/theory_rewriter.h`). Each theory supplies `preRewrite` and
`postRewrite`, which return a `RewriteResponse`. The driver, `rewriteWith`, does
what cvc5's `Rewriter::rewriteTo` does:

1. pre-rewrite the node with the rewriter of its theory (`theoryOf`), until it is
   `REWRITE_DONE` and stays in the same theory;
2. rewrite its children;
3. post-rewrite it, again with the rewriter of its theory. On `REWRITE_AGAIN` it
   post-rewrites again; on `REWRITE_AGAIN_FULL`, or when the result belongs to
   another theory, it rewrites the result from step 1.

Differences from cvc5:

* The driver takes **fuel** and returns its input when the fuel runs out. That is
  sound, since the identity is an equivalence, and it avoids `partial def`, which
  proofs cannot see through. Fuel bounds the recursion depth, not the work.
* Recursion instead of cvc5's explicit stack. The rewrite cache (`Cache`) lasts
  for one call of `rewriteWith`, where cvc5's lasts for the whole run; the
  rewrites a theory rewriter asks for meanwhile can read it (`Cache.known`).
  `rewriteCertCached` keeps it between calls, as preprocessing passes do, and
  the solver keeps its rewrites for the whole run (`RwCache.memo`).
* Children are rewritten only when each is well typed: for the operators of
  `Op.childrenTypedOfParent` this is proved (`ChildTyping.children_wellTyped`),
  and for the others it is checked at run time. Under a quantifier the body is
  rewritten, and then its patterns (`rewritePatterns`).
* A `RewriteResponse n` carries a certificate that its node is CPC-provably equal
  to `n` (`Certified`). Theory rewriters therefore cannot return an unjustified
  result, and need no proof of their own. The driver chains these certificates
  (`Rw`), so its result is certified too, and can be printed as a CPC proof.

Correctness is `Telos.rewrite_correct` in `verification/TelosProofs/Rewriter/Rewriter.lean`.
-/

namespace Telos

/-- cvc5's `RewriteStatus`. -/
inductive RewriteStatus where
  /-- The node is in normal form for this theory. -/
  | REWRITE_DONE
  /-- Rewrite the result again at the top level. -/
  | REWRITE_AGAIN
  /-- Rewrite the result again, including its children. -/
  | REWRITE_AGAIN_FULL
  deriving DecidableEq, Repr, Inhabited

/-- cvc5's `RewriteResponse`, for a rewrite of `n`. It also carries a
certificate that `n` rewrites to `node` by CPC-checked steps. -/
structure RewriteResponse (n : Node) where
  status : RewriteStatus
  node : Node
  cert : Certified n node

/-- `n` is in normal form. -/
def RewriteResponse.done (n : Node) : RewriteResponse n :=
  ⟨.REWRITE_DONE, n, .refl n⟩

/-- cvc5's `TheoryRewriter` interface. -/
structure TheoryRewriter where
  preRewrite : (n : Node) → RewriteResponse n
  postRewrite : (n : Node) → RewriteResponse n

namespace TheoryRewriter

/-- A theory rewriter that leaves every node unchanged. -/
def trivial : TheoryRewriter where
  preRewrite := .done
  postRewrite := .done

end TheoryRewriter

/-- cvc5's `Theory::theoryOf` in its default, type-based mode: a variable belongs
to the theory of its type, an equality to the theory of the type of its
arguments, and anything else to the theory of its kind. -/
def theoryOf : Node → TheoryId
  | .var _ T | .boundVar _ T => T.theoryId
  -- A skolem is a variable in cvc5.
  | n@(.skolem ..) => ((n.typeHint).map TypeNode.theoryId).getD .THEORY_BUILTIN
  | n@(.app (.kind .EQUAL) cs) =>
      match Profile.time "types" (fun _ => "theoryOf: type of equality") fun _ => cs[0]?.bind Node.typeHint with
      | some T => T.theoryId
      | none => n.getKind.theoryId
  | n => n.getKind.theoryId

/-- The response as a certified rewrite. -/
def RewriteResponse.toRw {n : Node} (r : RewriteResponse n) : Rw n := ⟨r.node, r.cert⟩

/-- Pre-rewrite at the top, until the node is done and stays in its theory. -/
def preRewriteLoop (R : TheoryId → TheoryRewriter) : Nat → (n : Node) → Rw n
  | 0, n => .id n
  | fuel + 1, n =>
    let r := (R (theoryOf n)).preRewrite n
    match r.status with
    | .REWRITE_DONE =>
      if theoryOf r.node == theoryOf n then r.toRw
      else r.toRw.trans (preRewriteLoop R fuel r.node)
    | _ => r.toRw.trans (preRewriteLoop R fuel r.node)

/-- The rewrites of some nodes. (Dependent, so that a lookup compares its node
with the one in the table once, not again for the type of the rewrite.) -/
abbrev CacheMap := Std.DHashMap Key fun k => Rw k.node

/-- One copy in memory of each of some nodes. -/
abbrev SharedNodes := Std.DHashMap Key fun k => {m : Node // m = k.node}

/-- The rewrite cache: the rewrite of each node rewritten so far, as cvc5's
rewriter caches the result of `rewriteTo`; the numbers of the nodes these
rewrites created, in the order of their creation, as cvc5 numbers them
(`NodeOrder.overlay`), with the copy of each that was numbered (`Cache.number`);
and, in a rewrite that is a sub-step of others, the
tables of those, from the innermost, which are only read (so that they are not
copied). -/
structure Cache where
  map : CacheMap := {}
  created : FreshIds := {}
  nodes : SharedNodes := {}
  known : List CacheMap := []
  deriving Inhabited

namespace Cache

def isEmpty (c : Cache) : Bool := c.map.isEmpty

/-- `c` with the rewrite `r` of `n`. -/
@[inline] def insert (c : Cache) (n : Node) (r : Rw n) : Cache :=
  let ⟨map, created, nodes, known⟩ := c
  ⟨map.insert ⟨n⟩ r, created, nodes, known⟩

/-- The rewrite of `n` in a table, if any. -/
@[inline] def findIn (m : CacheMap) (n : Node) : Option (Rw n) := m.get? ⟨n⟩

/-- The cached rewrite of `n`, if any. -/
def find (c : Cache) (n : Node) : Option (Rw n) :=
  match findIn c.map n with
  | some r => some r
  | none => c.known.findSome? (findIn · n)

/-- Number the subterms of `t` that neither the order `o` nor `c` numbers, as
nodes created now. The order of the monomials of a sum must not change once the
sum is built: a node compared before it has a number could get another place
when it gets one, and the same sum would then be two terms.

The result is `t`, as the copy in memory that was numbered first. The rewriter
goes on with that one: it builds the same node from many terms, and two copies
are equal only by a comparison in full, at each lookup of a node above them.

Without `built`, `t` is the result of a pre-rewrite, whose products are numbered
when they are visited (`NodeOrder.extend`). -/
def number (c : Cache) (o : NodeOrder) (t : Node) (built : Bool := true) : {m : Node // m = t} × Cache :=
  if o.isStructural then (⟨t, rfl⟩, c) else
  let ⟨map, created, nodes, known⟩ := c
  match nodes.get? ⟨t⟩ with
  | some m => (m, ⟨map, created, nodes, known⟩)
  | none =>
    let created := ({ o with overlay := created }.extend t built (nodes.contains ⟨·⟩)).overlay
    -- (a product that is still to be numbered is not entered)
    let nodes := if built || !NodeOrder.isProduct t then nodes.insert ⟨t⟩ ⟨t, rfl⟩ else nodes
    (⟨t, rfl⟩, ⟨map, created, nodes, known⟩)

/-- The order `o`, with the nodes created so far after its own. -/
def order (c : Cache) (o : NodeOrder) : NodeOrder :=
  if o.isStructural then o else { o with overlay := c.created }

/-- Number what cvc5's rewriter creates for a term `t` it leaves unchanged. That
is a new node for a product, a `NONLINEAR_MULT`, for a term that contains one
(`NodeOrder.isRebuilt`), and for a term of arithmetic with an integral real constant
(`NodeOrder.isConverted`), which it builds as an integer (`NodeOrder.cvx`): the
latter is noted by numbering `t` itself, whose id in `o` stays the one in use,
and `PassOrder.addCreated` numbers the converted term at its place. -/
def numberUnchanged (c : Cache) (o : NodeOrder) (t : Node) : Cache :=
  if o.isStructural then c
  else if NodeOrder.isProduct t then (c.number o t).2
  else if (c.order o).isRebuilt t then
    let ⟨map, created, nodes, known⟩ := c
    ⟨map, ({ o with overlay := created }.extendRebuilt t).overlay, nodes, known⟩
  else if NodeOrder.isConverted t then
    let ⟨map, created, nodes, known⟩ := c
    if created.contains ⟨t⟩ then ⟨map, created, nodes, known⟩
    else ⟨map, created.insert ⟨t⟩ (o.fresh.size + created.size), nodes, known⟩
  else c

end Cache

/-- The rewriter's monad: a computation with the rewrite cache. -/
abbrev RwM := StateM Cache

/-- The rewrite `r` of `n`, whose result is numbered (`Cache.number`) unless it
is `n`, which is numbered already. -/
def numberRw (o : NodeOrder) {n : Node} (r : Rw n) (built : Bool := true) : RwM (Rw n) := do
  if h : r.1 = n then return ⟨n, cast (congrArg (Certified n) h) r.2⟩
  let ⟨m, h⟩ ← modifyGet (·.number o r.1 built)
  return ⟨m, cast (congrArg (Certified n) h.symm) r.2⟩

/-- `mapChildren`'s loop: `acc` holds the rewrites of the children before
`cs`, the last first. The recursive call is the last step, so that a node with
many children does not overflow the stack. -/
def mapChildrenAux {m : Type → Type} [Monad m] (f : (c : Node) → m (Rw c)) (cs₀ : List Node) :
    (cs : List Node) → (acc : List ((c : Node) × Rw c)) → acc.reverse.map (·.1) ++ cs = cs₀ →
    m {rs : List ((c : Node) × Rw c) // rs.map (·.1) = cs₀}
  | [], acc, h => pure ⟨acc.reverse, by simpa using h⟩
  | c :: cs, acc, h => do
    let r ← f c
    mapChildrenAux f cs₀ cs (⟨c, r⟩ :: acc) (by simpa using h)

/-- The rewrites of `cs` by `f`, in order. -/
def mapChildren {m : Type → Type} [Monad m] (f : (c : Node) → m (Rw c)) (cs : List Node) :
    m {rs : List ((c : Node) × Rw c) // rs.map (·.1) = cs} :=
  mapChildrenAux f cs cs [] (by simp)

/-- `mapChildrenRev`'s loop: `rcs` is the children not yet visited, the last
first, and `acc` the rewrites of the others, in order. -/
def mapChildrenRevAux {m : Type → Type} [Monad m] (f : (c : Node) → m (Rw c)) (cs₀ : List Node) :
    (rcs : List Node) → (acc : List ((c : Node) × Rw c)) → rcs.reverse ++ acc.map (·.1) = cs₀ →
    m {rs : List ((c : Node) × Rw c) // rs.map (·.1) = cs₀}
  | [], acc, h => pure ⟨acc, by simpa using h⟩
  | c :: rcs, acc, h => do
    let r ← f c
    mapChildrenRevAux f cs₀ rcs (⟨c, r⟩ :: acc) (by simpa using h)

/-- `mapChildren`, with `f` run on the children from the last to the first, as
cvc5's traversals with an explicit stack visit them. -/
def mapChildrenRev {m : Type → Type} [Monad m] (f : (c : Node) → m (Rw c)) (cs : List Node) :
    m {rs : List ((c : Node) × Rw c) // rs.map (·.1) = cs} :=
  mapChildrenRevAux f cs cs.reverse [] (by simp)

/-- Rewrite the children of a node with `f` (in any monad: the rewriter's, or the
preprocessor's), from the first to the last, or with `reverse` from the last to
the first. -/
def rewriteChildren {m : Type → Type} [Monad m] (f : (c : Node) → m (Rw c)) (n : Node)
    (reverse : Bool := false) : m (Rw n) :=
  match hn : n with
  | .app op cs =>
    if hop : op.isChildCongruent then
      let typed := op.childrenTypedOfParent = true ∨ Profile.time "types"
        (fun _ => "driver: children well typed") (fun _ => Node.allChecked cs.toList) = true
      if hwt : typed then do
        let ⟨rs, hrs⟩ ← if reverse then mapChildrenRev f cs.toList else mapChildren f cs.toList
        -- Keep the original DAG node when the children have the same result.
        -- The congruence certificate still records their intermediate steps.
        return Rw.congrList op cs rs hrs hop hwt (original := some ⟨n, hn⟩)
      else return .id _
    else
      match hop' : op, hcs : cs with
      | .kind k, ⟨vs :: body :: pats⟩ =>
        if hq : Profile.time "types" (fun _ => "driver: quantifier body well typed")
            (fun _ => k.isQuantifier && body.checkedType.isSome) = true then do
          let b ← f body
          have hq := Bool.and_eq_true_iff.mp hq
          if h : b.1 = body then
            have hn' : n = .app (.kind k) ⟨vs :: body :: pats⟩ := by
              simpa only [hop', hcs] using hn
            let tail := cast (congrArg (fun src => Certified src n) hn') (.refl n)
            let cert := cast (congrArg (Certified body) h) b.2
            return ⟨n, .congrBody hq.1 hq.2 cert tail⟩
          let result := Node.app (.kind k) ⟨vs :: b.1 :: pats⟩
          return ⟨result, .congrBody hq.1 hq.2 b.2 (.refl result)⟩
        else return .id _
      | _, _ => return .id _
  | _ => return .id _

/-- The quantifier `n` with the terms of its patterns rewritten by `f`, as cvc5
rewrites all the children of a node: E-matching compares them with rewritten
terms. The CPC term of `n` does not have the patterns, so the step needs no proof
of these rewrites (`QuantRewrite.Rule.patterns`). -/
def rewritePatterns {m : Type → Type} [Monad m] (f : (c : Node) → m (Rw c)) (n : Node) : m (Rw n) := do
  let .app (.kind k) #[vs, body, .app (.kind .INST_PATTERN_LIST) ps] := n | return .id n
  let ps' ← ps.mapM fun p => match p with
    | .app (.kind pk) ts => do
      if pk != .INST_PATTERN && pk != .INST_NO_PATTERN then return p
      return .app (.kind pk) (← ts.mapM fun t => return (← f t).1)
    | p => return p
  if ps' == ps then return .id n
  let r := Node.app (.kind k) #[vs, body, .app (.kind .INST_PATTERN_LIST) ps']
  if h : QuantRewrite.check .patterns n r = true then
    return ⟨r, .static (.quantRewrite .patterns) h (.refl r)⟩
  else return .id n

/-- Post-rewrite at the top. `full` rewrites a node from the start, for
`REWRITE_AGAIN_FULL` and for results that belong to another theory. -/
def postRewriteLoop (R : NodeOrder → List CacheMap → TheoryId → TheoryRewriter) (o : NodeOrder)
    (full : (n : Node) → RwM (Rw n)) : Nat → (n : Node) → RwM (Rw n)
  | 0, n => return .id n
  | fuel + 1, n => do
    let tid := theoryOf n
    let r ← do
      let c ← get
      pure ((R (c.order o) (c.map :: c.known) tid).postRewrite n)
    let ⟨node, cert⟩ ← numberRw o r.toRw
    let r : RewriteResponse n := ⟨r.status, node, cert⟩
    match r.status with
    | .REWRITE_DONE =>
      if theoryOf r.node == tid then return r.toRw else return r.toRw.trans (← full r.node)
    | .REWRITE_AGAIN =>
      if theoryOf r.node == tid then return r.toRw.trans (← postRewriteLoop R o full fuel r.node)
      else return r.toRw.trans (← full r.node)
    | .REWRITE_AGAIN_FULL => return r.toRw.trans (← full r.node)

/-- Whether `n` is a sum with a sum among its terms. -/
def isNestedSum (n : Node) : Bool :=
  match n with
  | .app (.kind .ADD) cs => cs.any (·.getKind == .ADD)
  | _ => false

/-- The terms of the nested sum `n`, each once, from the last created: the order
in which cvc5 rewrites them, as its pre-rewrite flattens the sum into them
(`flattenAndCollectSum`, which takes the node with the largest id first). -/
def sumTerms (o : NodeOrder) (n : Node) : Array Node :=
  (collect n ({}, #[])).2.qsort fun a b => o.lt b a
where
  collect (t : Node) (acc : Std.HashSet Key × Array Node) : Std.HashSet Key × Array Node :=
    let ⟨seen, out⟩ := acc
    if seen.contains ⟨t⟩ then (seen, out) else
    let seen := seen.insert ⟨t⟩
    match t with
    | .app (.kind .ADD) cs => cs.attach.foldl (fun acc ⟨c, _⟩ => collect c acc) (seen, out)
    | .const _ => (seen, out)
    | _ => (seen, out.push t)

/-- cvc5's `Rewriter::rewriteTo`, with the theory rewriters `R` for an order of
node ids, the order `o` of the nodes that exist, and fuel, and the rewrite
cache. `R` gets the tables of the cache, for the rewrites the theory rewriters do
as sub-steps (`rewriteWith`). Each node is numbered when cvc5 creates it: the result of a pre-rewrite,
the node with its children rewritten, the result of a post-rewrite. The terms of
a nested sum are rewritten before it, so that they are numbered in cvc5's order
(`sumTerms`); in a sum inside it (`inSum`), they already are. So are the sides of
`(> a b)`: cvc5 goes on with `(not (<= a b))` and visits `a` first, where the rule
gives `(not (>= b a))`. -/
def rewriteWithM (R : NodeOrder → List CacheMap → TheoryId → TheoryRewriter) (o : NodeOrder) :
    Nat → (n : Node) → (inSum : Bool := false) → RwM (Rw n)
  | 0, n, _ => return .id n
  | fuel + 1, n, inSum => do
    -- (a rewrite kept from an earlier call is of nodes this one has not numbered)
    if let some r := (← get).find n then return ← numberRw o r
    let full := fun m => rewriteWithM R o fuel m
    let pre ← do
      let c ← get
      pure (preRewriteLoop (R (c.order o) (c.map :: c.known)) fuel n)
    let pre ← numberRw o pre (built := false)
    if n.getKind == .GT && !o.isStructural then
      for t in n.getChildren do let _ ← full t
    let nested := inSum || (!o.isStructural && isNestedSum pre.1)
    if nested && !inSum then
      for t in sumTerms ((← get).order o) pre.1 do let _ ← full t
    let child := fun m => rewriteWithM R o fuel m (nested && m.getKind == .ADD)
    let mid ← numberRw o (← rewriteChildren child pre.1)
    let mid := mid.trans (← numberRw o (← rewritePatterns full mid.1))
    let post ← postRewriteLoop R o full fuel mid.1
    -- (unchanged, or left as the pre-rewrite gave it: `p`, of `(ite c p p)`)
    if post.1 == pre.1 then modify (·.numberUnchanged o pre.1)
    let r := pre.trans (mid.trans post)
    modify (·.insert n r)
    return r

/-- cvc5's `Rewriter::rewriteTo`, with the given theory rewriters and fuel, and
the tables `known` of the rewrites done so far, which are looked up and not
changed (in cvc5, all rewrites share one cache). The result is certified, so it
is correct by construction (`Certified.equiv`). -/
def rewriteWith (R : List CacheMap → TheoryId → TheoryRewriter) (fuel : Nat) (known : List CacheMap)
    (n : Node) : Rw n :=
  (rewriteWithM (fun _ => R) {} fuel n).run' { known }

end Telos
