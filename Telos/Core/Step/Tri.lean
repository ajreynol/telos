import Telos.Core.Theory.Quantifiers.FreeVars
import Telos.Core.Node.DecEq

/-!
# Triangular substitution steps

The data and side conditions of `Certified.tri` (`Telos/Core/Step/Certified.lean`),
the step of non-clausal simplification that substitutes the sides of equations
in the conjuncts of a conjunction.

A step relates `n = (and c₁ … cₖ)` to `k = (and d₁ … dₖ)` conjunct by conjunct:
`cᵢ` is rewritten to `dᵢ` by a chain of steps, each a certified rewrite, or a
substitution justified by the **entries**: equations `l ↦ r` read off conjuncts
`dⱼ` of the result with `j > i` (`(= l r)`, `(= r l)`, `l` for `l ↦ true`,
`(not l)` for `l ↦ false`). Because an entry used for `cᵢ` comes from a later
conjunct of the result, `n` holds in a model iff `k` does: by induction from the
last conjunct down, each `dⱼ` with `j > i` holds, so the entries for `cᵢ` hold,
so `cᵢ` and `dᵢ` are equal (`verification/TelosProofs/Core/Step/Tri.lean`).

The certificate shares substitutions and ground checks across the term DAG.
Substitutions are given as an array of **justifications** (`Just`), each a pair
`(a, b)` related by reflexivity, an entry, or congruence, whose premises are
earlier justifications given by index; and the conjuncts the entries come from
are shown closed (`Ground`) by an array of nodes, children first, with the
indices of their children. Quantified nodes use a closure check on the entire
quantifier.

Congruence is used below the operators whose congruence holds model by model,
and whose children are well typed when they are (`Op.substOk`): all but binders.
Below a quantifier, the body is substituted (`JustKind.body`), and the
instantiation patterns, which CPC terms do not have, may change with it:
its congruence holds model by model too, since the entries are closed, so they
hold whatever the values of the bound variables.
-/

namespace Telos

instance : LawfulBEq Node where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

/-- Operators whose applications, when well typed, have well-typed children
(`verification/TelosProofs/Core/ChildTyping.lean`), so congruence under them needs no
run-time check of the children: every operator kind and indexed operator but
the binders, and the applications of declared functions, of datatype
constructors and selectors, and of testers and updaters. (Operators without a CPC
counterpart are never well typed, so they are included.) -/
def Op.childrenTypedOfParent : Op → Bool
  | .kind k => !k.isQuantifier && k != .BOUND_VAR_LIST
  | .indexed _ _ => true
  | .node .APPLY_UF (.var _ _) => true
  | .node .APPLY_UF (.skolem id cs) => id.isFn && cs.size == id.numCacheVals
  | .node .APPLY_CONSTRUCTOR (.const (.dtCons (.datatype _ _) _)) => true
  | .node .APPLY_SELECTOR (.const (.dtSel (.datatype _ _) _ _)) => true
  | .node .APPLY_TESTER _ | .node .APPLY_UPDATER _ => true
  | _ => false

/-- Rewriting descends into term arguments. Binders have a separate rule,
and a distinct list is rewritten as a whole. -/
def Op.isChildCongruent : Op → Bool
  | .kind k => !k.isQuantifier && k != .BOUND_VAR_LIST && k != .DISTINCT
  | _ => true

/-- Every operator with the child-typing guarantee also admits
substitution. In particular, no translation of a function is needed. -/
def Op.substOk (op : Op) : Bool := op.childrenTypedOfParent

/-! ## Closed nodes -/

/-- Operator nodes store their head separately from their children. -/
def Op.groundHead : Op → Bool
  | .node _ (.var ..) => true
  | .node _ (.const c) => QuantFreeVars.constOk c
  | .node _ f => QuantFreeVars.closed f
  | _ => true

/-- On a well-typed application, the implicit list terminator is closed.
Check only the operator here and reuse the children's groundness checks. -/
def Node.groundLocal : Node → Bool
  | .const c => QuantFreeVars.constOk c
  | .var .. => true
  | .boundVar .. | .skolem .. => false
  | .app op _ => op.substOk && op.groundHead

/-- A node with the indices of its children in a `GroundOrder`. Nodes for which
local checks do not suffice are checked for closure as a whole. -/
structure GroundItem where
  node : Node
  kids : Array Nat

/-- A local check uses the children's earlier entries. A whole subterm
can also be supplied without child entries and scanned for free variables. -/
def groundItemOk (order : Array GroundItem) (g : Nat) : Bool :=
  match order[g]? with
  | none => false
  | some it =>
    if !it.node.groundLocal || (it.kids.isEmpty && !it.node.getChildren.isEmpty) then
      it.kids.isEmpty && QuantFreeVars.closed it.node
    else
      it.kids.size == it.node.getChildren.size &&
        (List.range it.kids.size).all fun t =>
          match it.kids[t]?, it.node.getChildren[t]? with
          | some k, some c => k < g && (order[k]?.map (·.node == c)).getD false
          | _, _ => false

/-! ## Justifications -/

/-- An equation `lhs ↦ rhs` read off the conjunct at `pos` of the result. -/
structure Entry where
  lhs : Node
  rhs : Node
  pos : Nat
  /-- The item of the `GroundOrder` that is the conjunct. -/
  ground : Nat

inductive JustKind where
  /-- `a = b`. -/
  | refl
  /-- `a ↦ c` is the entry `e`, and the justification `k` relates `c` to `b`. -/
  | entry (e k : Nat)
  /-- Rebuilding a term by congruence can expose a further substitution. -/
  | trans (j k : Nat)
  /-- `a` and `b` apply the same operator, and the justifications `ks` relate
  their children. -/
  | congr (ks : Array Nat)
  /-- `a` and `b` are the same quantifier, with the same variables and
  instantiation patterns, and the justification `k` relates their bodies. -/
  | body (k : Nat)

/-- A justification that `a` and `b` are equal in a model where the entries
with position at least `minPos` hold. -/
structure Just where
  a : Node
  b : Node
  minPos : Nat
  kind : JustKind

/-- How the conjunct `i` is rewritten, step by step. -/
inductive ChainStep where
  /-- A substitution, by the justification of that index. -/
  | subst (j : Nat)
  /-- A certified rewrite, the one of that index (`TriPlan.rws`). -/
  | rw (r : Nat)

/-- The data of a `Certified.tri` step. -/
structure TriPlan where
  entries : Array Entry
  justs : Array Just
  ground : Array GroundItem
  /-- The certified rewrites the chains use: their endpoints. -/
  rws : Array (Node × Node)
  /-- The chain of each conjunct. -/
  chains : Array (Array ChainStep)

/-- `a` and `b` are the same quantifier, with the same variables, and bodies
the sides of `K` (`JustKind.body`). Their instantiation patterns may differ
(substitution reaches them too): CPC terms have none. -/
def Just.bodyOk (a b : Node) (K : Just) : Bool :=
  match a, b with
  | .app (.kind q) cs, .app (.kind q') ds =>
    (q == .FORALL || q == .EXISTS) && q == q' && cs.size == ds.size && cs[0]? == ds[0]? &&
      cs[1]? == some K.a && ds[1]? == some K.b
  | _, _ => false

namespace TriPlan

/-- The conjunct of the result at `pos`. -/
def conj (k : Node) (pos : Nat) : Option Node := k.getChildren[pos]?

/-- The entry `e` is read off the conjunct it names, which is ground. -/
def entryOk (P : TriPlan) (k : Node) (e : Entry) : Bool :=
  match conj k e.pos, P.ground[e.ground]? with
  | some d, some g =>
    g.node == d && (
      d == .app (.kind .EQUAL) #[e.lhs, e.rhs] ||
      d == .app (.kind .EQUAL) #[e.rhs, e.lhs] ||
      (e.lhs == d && e.rhs == .const (.boolean true)) ||
      (d == .app (.kind .NOT) #[e.lhs] && e.rhs == .const (.boolean false)))
  | _, _ => false

/-- The justification `j` is well formed: its premises are earlier ones, valid
at least as far down as it is. -/
def justOk (P : TriPlan) (j : Nat) : Bool :=
  match P.justs[j]? with
  | none => false
  | some J =>
    match J.kind with
    | .refl => J.a == J.b
    | .entry e k =>
      match P.entries[e]?, P.justs[k]? with
      | some E, some K =>
        k < j && E.lhs == J.a && K.a == E.rhs && K.b == J.b &&
          J.minPos ≤ E.pos && J.minPos ≤ K.minPos
      | _, _ => false
    | .trans l r =>
      match P.justs[l]?, P.justs[r]? with
      | some L, some R =>
        l < j && r < j && L.a == J.a && L.b == R.a && R.b == J.b &&
          J.minPos ≤ L.minPos && J.minPos ≤ R.minPos
      | _, _ => false
    | .congr ks =>
      match J.a, J.b with
      | .app op cs, .app op' ds =>
        op == op' && op.substOk && cs.size == ds.size && ks.size == cs.size &&
          (List.range ks.size).all fun t =>
            match ks[t]?, cs[t]?, ds[t]? with
            | some k, some c, some d =>
              k < j && (P.justs[k]?.map fun K => K.a == c && K.b == d && J.minPos ≤ K.minPos).getD false
            | _, _, _ => false
      | _, _ => false
    | .body k =>
      match P.justs[k]? with
      | some K => k < j && J.minPos ≤ K.minPos && Just.bodyOk J.a J.b K
      | none => false

/-- The endpoints of a chain step. -/
def stepEnds (P : TriPlan) (i : Nat) : ChainStep → Option (Node × Node)
  | .subst j => P.justs[j]?.bind fun J => if i + 1 ≤ J.minPos then some (J.a, J.b) else none
  | .rw r => P.rws[r]?

/-- The chain of conjunct `i` leads from `c` to `d`. -/
def chainOk (P : TriPlan) (i : Nat) (c d : Node) : Bool :=
  match P.chains[i]? with
  | none => false
  | some steps =>
    match steps.foldl (fun acc s => acc.bind fun cur =>
        (P.stepEnds i s).bind fun (a, b) => if a == cur then some b else none) (some c) with
    | some e => e == d
    | none => false

/-- The side condition of `Certified.tri n k`. -/
def Ok (P : TriPlan) (n k : Node) : Bool :=
  match n, k with
  | .app (.kind .AND) cs, .app (.kind .AND) ds =>
    2 ≤ cs.size && cs.size == ds.size && P.chains.size == cs.size &&
      (List.range P.ground.size).all (groundItemOk P.ground) &&
      P.entries.toList.all (P.entryOk k) &&
      (List.range P.justs.size).all P.justOk &&
      (List.range cs.size).all fun i =>
        match cs[i]?, ds[i]? with
        | some c, some d => P.chainOk i c d
        | _, _ => false
  | _, _ => false

end TriPlan

end Telos
