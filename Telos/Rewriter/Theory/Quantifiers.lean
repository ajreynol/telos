import Telos.Core.Node.Walk
import Telos.Core.Node.CheckedType
import Telos.Rewriter.Theory.Common
import Telos.Rewriter.Rewriter
import Telos.Rewriter.Theory.Nnf
import Telos.Core.Proof.Shared
import Telos.Rewriter.Theory.Arith
import Telos.Rewriter.Theory.BVInvert

/-!
# The quantifiers rewriter

A port of cvc5's `QuantifiersRewriter` (`src/theory/quantifiers/quantifiers_rewriter.cpp`),
in stages. Ported so far:

* `exists` is `(not (forall vs (not F)))` (`postRewrite`, `exists-elim`);
* nested quantifiers of the same kind are merged (`mergePrenex`, in pre- and
  post-rewriting; `quant-merge-prenex`), when no variable is shadowed;
* a quantifier with a constant body is the body (`quant-unused-vars`);
* miniscoping (`computeMiniscoping`, cvc5's default `CONJ_AND_FV`):
  `(forall vs (and F₁ … Fₙ))` is `(and (forall vs F₁) … (forall vs Fₙ))`, with
  the conjuncts that use none of `vs` left unquantified
  (`quant-miniscope-and`, then `quant-unused-vars`), and likewise for an `ite`
  whose condition uses none of `vs` (`quant-miniscope-ite`);
* `(forall vs (or …))` is split by classes of disjuncts connected by shared
  variables (`computeSplit`; `quant_var_reordering`, `aci_norm` and
  `quant-miniscope-or`);
* otherwise, the variables that do not occur in the body are removed
  (`quant-unused-vars`);
* before miniscoping, the body is put in negation normal form (cvc5's
  `COMPUTE_ELIM_SYMBOLS`, `Telos/Rewriter/Theory/Nnf.lean`);
* variable elimination (`computeVarElimination`): by equalities, Boolean
  variables, solved linear equations and bit-vector inversion (`varElim`),
  and by bounds of one direction (`getVarElimIneq`, `ineqElim`);
* datatype variable expansion (`computeDtVarExpand`): split a variable with a
  negated constructor tester among the body's disjuncts (`quant-dt-split`);
* conditional splitting (`computeCondSplit`, `condSplit`);
* reads over stores as `ite`s, and `ite`s lifted over equalities
  (`computeProcessTerms`, `processTerms`);
* prenexing (`computePrenex`, cvc5's default `SIMPLE` mode, `prenex`): the
  quantifiers in positive positions of the body are pulled into the quantifier,
  certified by miniscoping backwards (`prenexRev`) and `quant-merge-prenex`.

cvc5's steps run in order, the first that changes the quantifier winning
(`computeOperation`). Eliminating shadowed variables is not ported yet.

cvc5 gives the quantifiers created by miniscoping new bound variables
(`BoundVarManager`), printed with the same names, and the variables pulled by
prenexing new ones (`BOUND_VARIABLE_n`). telos, like Logos, identifies bound
variables by name and type, so a new one is a new name (`v_1`, `freshVar`): new in
the order of node ids, which decides the order of the terms with it. In the
structural order, telos renames a pulled variable only when it clashes.

Deviations from cvc5: instantiation patterns (which have no CPC counterpart) are kept or
dropped as cvc5's steps do (`rewriteForallPats`).
-/

namespace Telos

namespace QuantifiersRewriter

open Node

/-- A quantifier without patterns: its kind, bound variables and body. -/
def quant? : Node → Option (Kind × Array Node × Node)
  | .app (.kind k) #[.app (.kind .BOUND_VAR_LIST) vs, body] =>
    if k == .FORALL || k == .EXISTS then some (k, vs, body) else none
  | _ => none

def mkQuant (k : Kind) (vs : Array Node) (body : Node) : Node :=
  mkNode k #[mkNode .BOUND_VAR_LIST vs, body]

/-- Whether `v` occurs in `n`. -/
def occursIn (v n : Node) : Bool := n.vars.contains v

/-- `(forall vs F)`, or `F` itself when no variable of `vs` occurs in it. -/
def mkForall (vs : Array Node) (body : Node) : Node :=
  if vs.isEmpty then body else
  let vars := body.vars
  let active := vs.filter vars.contains
  if active.isEmpty then body else mkQuant .FORALL active body

/-- Rewrite the body of a quantifier by `f` (`Certified.congrBody`). -/
def congrBody? : (n : Node) → ((b : Node) → Rw b) → Option (Rw n)
  | .app (.kind k) ⟨vs :: body :: pats⟩, f =>
    if hq : k.isQuantifier = true ∧ body.checkedType.isSome then
      let b := f body
      if b.1 == body then none
      else
        some ⟨.app (.kind k) ⟨vs :: b.1 :: pats⟩, .congrBody hq.1 hq.2 b.2 (.refl _)⟩
    else none
  | _, _ => none

/-! ### Patterns

A quantifier may have a pattern list (`INST_PATTERN_LIST`), which its CPC term
does not have. A step that keeps it, or drops it, as cvc5's does, is the step
on the quantifier without it, between steps that remove and put back the list:
the two quantifiers have the same CPC term, so `refl` proves them equal
(`QuantRewrite.sameModuloPatterns`). -/

/-- The pattern list of a quantifier. -/
def pats? : Node → Option Node
  | .app (.kind k) #[_, _, p] =>
    if (k == .FORALL || k == .EXISTS) && p.getKind == .INST_PATTERN_LIST then some p else none
  | _ => none

/-- The quantifier without its pattern list. -/
def stripPats : Node → Node
  | n@(.app op #[vs, body, _]) => if (pats? n).isSome then .app op #[vs, body] else n
  | n => n

/-- The list has a pattern, or a term excluded from patterns
(`QuantAttributes::hasPattern`). -/
def hasPattern (ipl : Node) : Bool :=
  ipl.getChildren.any fun p => p.getKind == .INST_PATTERN || p.getKind == .INST_NO_PATTERN

/-- `m` with the pattern list `ipl` put back on its quantifier, the result of
a step that keeps it: `(forall vs F)` or `(not (forall vs F))`. -/
def withPats (ipl : Node) : Node → Option Node
  | .app (.kind .FORALL) #[vs, body] => some (.app (.kind .FORALL) #[vs, body, ipl])
  | .app (.kind .NOT) #[.app (.kind .FORALL) #[vs, body]] =>
    some (.app (.kind .NOT) #[.app (.kind .FORALL) #[vs, body, ipl]])
  | _ => none

/-- The step `f` on the quantifier `n` without its pattern list, the list put
back on the results that `keep` accepts. -/
def viaStripped (n : Node) (keep : Node → Bool) (f : (m : Node) → Option (Rw m)) : Option (Rw n) := do
  let ipl ← pats? n
  let s := stripPats n
  let r₀ ← f s
  let c ← byQuantRewrite .patterns n s
  let r ← c.next? fun m => if h : s = m then some (h ▸ r₀) else none
  if !keep r.1 then return r
  r.next? fun m => match withPats ipl m with
    | some m' => byQuantRewrite .patterns m m'
    | none => some (Rw.id m)

def respond {n : Node} (st : RewriteStatus) : Option (Rw n) → RewriteResponse n
  | some ⟨m, h⟩ => ⟨st, m, h⟩
  | none => .done n

/-- cvc5's `mergePrenex` (without removing duplicates, which telos does not
prove yet): `(Q xs (Q ys F))` is `(Q (xs ys) F)`. -/
def mergePrenex (n : Node) : Option (Rw n) := do
  -- (a quantifier with patterns is not merged into; an inner one's patterns
  -- become those of the merged quantifier)
  let (k, vs, body) ← quant? n
  let rec collect (fuel : Nat) (vs : Array Node) (body : Node) : Array Node × Node × Option Node :=
    match fuel, quant? body, pats? body with
    | fuel + 1, some (k', ws, b), _ => if k' == k then collect fuel (vs ++ ws) b else (vs, body, none)
    | _ + 1, none, some ipl =>
      match quant? (stripPats body) with
      | some (k', ws, b) => if k' == k then (vs ++ ws, b, some ipl) else (vs, body, none)
      | none => (vs, body, none)
    | _, _, _ => (vs, body, none)
  let (vs', body', ipl) := collect 1000 vs body
  if vs'.size == vs.size then none
  -- Shadowed variables would have to be renamed.
  if vs'.toList.eraseDups.length != vs'.size then none
  let r ← byQuantRewrite .mergePrenex n (mkQuant k vs' body')
  match ipl with
  | none => return r
  | some ipl => r.next? fun m => byQuantRewrite .patterns m (.app (.kind k) #[mkNode .BOUND_VAR_LIST vs', body', ipl])

/-- `(forall vs F)` for `F` none of `vs` occurs in is `F` (`quant-unused-vars`). -/
def dropUnused (n : Node) : Option (Rw n) := do
  let (_, vs, body) ← quant? n
  let m := mkForall vs body
  if m == n then none
  byQuantRewrite .unusedVars n m

/-- cvc5's `computeSplit`: the disjuncts of `(or l₁ … lₙ)` that use none of
`vs`, then, for each class of disjuncts connected by shared variables of `vs`,
the class's variables (in the order of `vs`) and its disjuncts. `none` when
nothing would change: one class with all of `vs`, and no ground disjunct. -/
def computeSplit (vs : Array Node) (lits : Array Node) :
    Option (Array Node × Array (Array Node × Array Node)) :=
  -- classes: (id, variables, literals), in order of creation
  let step (st : Array Node × Array (Nat × Array Node × Array Node) × Nat) (l : Node) :=
    let (ground, classes, next) := st
    let vars := l.vars
    let lvs := vs.filter vars.contains
    if lvs.isEmpty then (ground.push l, classes, next)
    else
      -- the classes of the literal's variables, in the order of its variables
      let ids := lvs.foldl (init := (#[] : Array Nat)) fun ids v =>
        match classes.find? (·.2.1.contains v) with
        | some (i, _, _) => if ids.contains i then ids else ids.push i
        | none => ids
      let newVs := lvs.filter fun v => !classes.any (·.2.1.contains v)
      match ids[0]? with
      | none => (ground, classes.push (next, newVs, #[l]), next + 1)
      | some z =>
        -- merge the other classes into `z`, in order
        let (zvs, zls) := ids.foldl (init := (#[], #[])) fun (zvs, zls) i =>
          match classes.find? (·.1 == i) with
          | some (_, cvs, cls) => (zvs ++ cvs, zls ++ cls)
          | none => (zvs, zls)
        let classes := classes.filter fun c => c.1 == z || !ids.contains c.1
        let classes := classes.map fun c =>
          if c.1 == z then (z, zvs ++ newVs, zls.push l) else c
        (ground, classes, next)
  let (ground, classes, _) := lits.foldl step (#[], #[], 0)
  let used := classes.foldl (init := 0) fun n c => n + c.2.1.size
  if classes.size > 1 || !ground.isEmpty || used != vs.size then
    some (ground, classes.map fun (_, cvs, cls) => (vs.filter cvs.contains, cls))
  else none

/-- The free-variable miniscoping of `(forall vs (or l₁ … lₙ))` (cvc5's
`computeSplit`, as part of `computeMiniscoping`): the unused variables dropped
(`quant-unused-vars`), the variables reordered by class
(`quant_var_reordering`), the disjuncts regrouped (`aci_norm`), and the
quantifier distributed over them (`quant-miniscope-or`). -/
def splitOr (n : Node) : Option (Rw n) := do
  let (_, vs, body) ← quant? n
  let (ground, classes) ← computeSplit vs body.getChildren
  let group (ls : Array Node) : Node := if ls.size == 1 then ls[0]! else mkNode .OR ls
  let disjuncts := ground ++ classes.map (group ·.2)
  let target := ground ++ classes.map fun (cvs, ls) => mkQuant .FORALL cvs (group ls)
  let orderedVs := classes.foldl (init := #[]) fun acc (cvs, _) => acc ++ cvs
  -- drop the unused variables, then reorder
  let r := (dropUnused n).getD (Rw.id n)
  let vars := body.vars
  let r ← if orderedVs == vs.filter vars.contains then some r
    else r.next? fun m => byQuantRewrite .varReordering m (mkQuant .FORALL orderedVs body)
  -- regroup the disjuncts, as one disjunction per class
  let arranged := if target.size == 1 then group disjuncts else mkNode .OR disjuncts
  let r ← if arranged == body then some r
    else r.next? fun m => congrBody? m fun b => (byAci b arranged).getD (Rw.id b)
  if target.size == 1 then some r
  else r.next? fun m => byQuantRewrite .miniscopeOr m (mkNode .OR target)

/-- `n` with the bound variable `x` replaced by `t`, except under binders of `x`. -/
partial def substitute (x t : Node) : Node → Node
  | n@(.boundVar ..) => if n == x then t else n
  | n@(.app op cs) =>
    match quant? n with
    | some (_, vs, _) => if vs.contains x then n else .app op (cs.map (substitute x t))
    | none => .app op (cs.map (substitute x t))
  | n => n

/-- cvc5's `computeDtVarExpand`: a negated constructor tester in the body's
disjunction selects its quantified variable for constructor splitting. Each
branch quantifies the remaining binders and fresh constructor fields. -/
def dtVarExpand (n : Node) : Option (Rw n) := do
  let (_, vs, body) ← quant? (stripPats n)
  let lits := if body.getKind == .OR then body.getChildren else #[body]
  let i ← lits.toList.findSome? fun
    | .app (.kind .NOT) #[.app (.node .APPLY_TESTER (.const (.dtCons _ _))) #[x@(.boundVar ..)]] =>
      (List.range vs.size).find? fun j => vs[j]! == x
    | _ => none
  let x := vs[i]!
  let T ← x.typeHint
  let constructors ← T.dtConstructors?
  if constructors.isEmpty then none
  let fields ← (List.range constructors.length).mapM (T.dtFields? ·)
  let names := n.vars.foldl (fun (ns : Std.HashSet String) v => match v with
    | .var name _ | .boundVar name _ => ns.insert name
    | _ => ns) {}
  let mut next := 0
  let mut fresh : Array Node := #[]
  for F in fields.flatten do
    while names.contains s!"@dtexpand.{next}" do next := next + 1
    fresh := fresh.push (mkBoundVar s!"@dtexpand.{next}" F)
    next := next + 1
  let others := vs.eraseIdx! i
  let mut branches := #[]
  let mut start := 0
  for (fs, c) in fields.zipIdx do
    let args := fresh.extract start (start + fs.length)
    let term := Node.app (.node .APPLY_CONSTRUCTOR (.const (.dtCons T c))) args
    let b := substitute x term body
    let binders := others ++ args
    let branch := if binders.isEmpty then b else
      match pats? n with
      | some p => mkNode .FORALL #[mkNode .BOUND_VAR_LIST binders, b, substitute x term p]
      | none => mkQuant .FORALL binders b
    branches := branches.push branch
    start := start + fs.length
  let rhs := if branches.size == 1 then branches[0]! else mkNode .AND branches
  if i == 0 then byQuantRewrite .dtSplit n rhs
  else do
    let reordered := mkQuant .FORALL (#[x] ++ others) body
    let r ← byQuantRewrite .varReordering n reordered
    r.next? fun m => byQuantRewrite .dtSplit m rhs

/-- Whether `s` can replace a variable in `body` without capture: none of its
bound variables is bound in `body` (cvc5's `isSafeSubsTerm`). -/
partial def bindsAny (vs : List Node) : Node → Bool
  | n@(.app _ cs) =>
    match quant? n with
    | some (_, ws, b) => ws.any vs.contains || bindsAny vs b
    | none => cs.any (bindsAny vs)
  | _ => false

/-- `t` negated, cvc5's `negate`: `(not t)`, or `u` for `t = (not u)`. -/
def negate (t : Node) : Node :=
  match t.getKind, t.getChildren with
  | .NOT, #[u] => u
  | _, _ => notNode t

inductive VarElimProof where
  | rewrite
  | arith (coeff : Rat)
  | bv (atom : Node) (inversion : Rw atom)

/-- cvc5's `getVarElimLit`, for equalities and Boolean variables: whether `lit`
with polarity `pol` (not a negation) eliminates a variable of `vs` in `body`,
with the variable, its substitution, and the proof method for the literal. -/
def varElimLit (vs : Array Node) (body lit : Node) (pol : Bool) :
    Option (Node × Node × VarElimProof) :=
  let isVar (v : Node) : Bool := vs.contains v
  let safe (s : Node) : Bool := !bindsAny (s.vars.filter (·.getKind == .BOUND_VARIABLE)) body
  match lit.getKind, lit.getChildren with
  | .EQUAL, #[a, b] =>
    if pol || a.typeHint == some .boolean then
      -- solve for either side, preferring the smaller variable
      let solve (side other : Node) : Option (Node × Node) :=
        let (v, tpol) := match side.getKind, side.getChildren with
          | .NOT, #[v] => (v, !pol)
          | _, _ => (side, pol)
        if isVar v && !occursIn v other && v.typeHint == other.typeHint then
          some (v, if tpol then other else negate other)
        else none
      let r := match solve a b, solve b a with
        | some (v₀, s₀), some (v₁, s₁) => some (if v₁.lt v₀ then (v₁, s₁) else (v₀, s₀))
        | some r, none | none, some r => some r
        | none, none => none
      match r.bind fun (v, s) => if safe s then some (v, s, .rewrite) else none with
      | some r => some r
      | none =>
        -- cvc5's `getVarElimEqReal`: solve a linear equation for a variable
        -- with coefficient 1 or -1 that occurs in no other monomial
        if pol && (Arith.isInt a || Arith.isReal a) then
          let p := Arith.polyOf (mkNode .SUB #[a, b])
          let cands := p.filterMap fun (m, c) => match m with
            | [v] => if isVar v && (c == 1 || c == -1) &&
                p.all (fun (m', _) => m' == [v] || !m'.contains v) then some (v, c) else none
            | _ => none
          match cands.mergeSort (fun x y => x.1.lt y.1) with
          | (v, c) :: _ =>
            let rest := p.filter (·.1 != [v])
            let s := (Arith.Poly.scale rest (-1 / c)).toNode (Arith.isReal v)
            if safe s && !occursIn v s then some (v, s, .arith c) else none
          | [] => none
        else if pol && (BvNorm.width? a).isSome then
          vs.findSome? fun v => do
            if v.typeHint != a.typeHint then none else
              let r ← BvInvert.solve v lit
              let #[_, t] := r.1.getChildren | none
              if safe t then some (v, t, .bv lit r) else none
        else none
    else none
  | .BOUND_VARIABLE, _ => if isVar lit then some (lit, mkBool pol, .rewrite) else none
  | _, _ => none

/-- cvc5's `getVarElimInternal`: a literal of `n` with polarity `pol`, under
negations, conjunctions (`pol`) and disjunctions (not `pol`), that eliminates a
variable of `vs` in `body`. -/
partial def varElimIn (vs : Array Node) (body : Node) (n : Node) (pol : Bool) :
    Option (Node × Node × VarElimProof) :=
  match n.getKind, n.getChildren with
  | .NOT, #[m] => varElimIn vs body m (!pol)
  | .AND, cs => if pol then cs.findSome? (varElimIn vs body · pol) else varElimLit vs body n pol
  | .OR, cs => if !pol then cs.findSome? (varElimIn vs body · pol) else varElimLit vs body n pol
  | _, _ => varElimLit vs body n pol

/-- The disjunct of the body (in NNF, so that eliminating literals are its
disjuncts) that eliminates a variable of `vs`, with the elimination. -/
def findVarElim (vs : Array Node) (body : Node) : Option (Nat × Node × Node × VarElimProof) :=
  let disjuncts := if body.getKind == .OR then body.getChildren else #[body]
  (List.range disjuncts.size).findSome? fun i =>
    let d := disjuncts[i]!
    let (lit, pol) := match d.getKind, d.getChildren with
      | .NOT, #[l] => (l, true)
      | _, _ => (d, false)
    (varElimLit vs body lit pol).map fun (v, s, c) => (i, v, s, c)

/-- cvc5's `computeCondSplit`, in its default mode: an `ite` body whose condition
eliminates a variable (under either polarity) is
`(and (or (not c) t) (or c e))` (`ite-expand`), and a binary disjunction with a
conjunction that has an eliminating literal is distributed over it (that
disjunct moved first by `aci_norm`, then `bool-or-and-distrib`). -/
def condSplit (n : Node) : Option (Rw n) := do
  let (_, vs, body) ← quant? n
  match body.getKind, body.getChildren with
  | .ITE, #[c, _, _] =>
    if (varElimIn vs c c true).isSome || (varElimIn vs c c false).isSome then
      congrBody? n fun b => (byRule "ite-expand" b).getD (Rw.id b)
    else none
  | .OR, #[d₀, d₁] =>
    let splits (d : Node) : Bool := d.getKind == .AND && d.getChildren.any fun l =>
      let (a, pol) := match l.getKind, l.getChildren with
        | .NOT, #[a] => (a, true)
        | _, _ => (l, false)
      (varElimLit vs body a pol).isSome
    if splits d₀ then congrBody? n fun b => (byRule "bool-or-and-distrib" b).getD (Rw.id b)
    else if splits d₁ then
      -- move it first; the distribution follows in the next rewrite
      congrBody? n fun b => (byAci b (mkNode .OR #[d₁, d₀])).getD (Rw.id b)
    else none
  | _, _ => none

/-- cvc5's `computeVarElimination`, for equalities and Boolean variables:
`(forall vs F)` with a disjunct of `F` giving `x = t` is `(forall vs' F')`, with
`x` eliminated. Certified as cvc5's proofs do: `x` moved last
(`quant_var_reordering`) and split off (`quant-merge-prenex`, reversed), the
disjunct moved first (`aci_norm`) and written `(not (= x t))` using its
equality certificate, then `quant-var-elim-eq`. Only an `eligible` variable is
eliminated. -/
def varElim (rw : (m : Node) → Rw m) (n : Node) (eligible : Node → Bool := fun _ => true) :
    Option (Rw n) := do
  let (_, vs, body) ← quant? n
  let (i, x, t, proof) ← findVarElim (vs.filter eligible) body
  let others := vs.filter (· != x)
  let disjuncts := if body.getKind == .OR then body.getChildren else #[body]
  let d := disjuncts[i]!
  let rest := disjuncts.eraseIdx! i
  let lit := notNode (eqNode x t)
  -- NNF moves a negation into a Boolean equality. Reverse that step in
  -- either orientation before passing the literal to quant-var-elim-eq.
  let undoBoolNnf (m : Node) : Option (Rw m) :=
    (byTemplateRev .boolNotEqElim1 [x, t] m).orElse fun _ =>
      (byTemplateRev .boolNotEqElim2 [x, t] m).orElse fun _ => do
        let .app (.kind .NOT) #[a] := t | none
        if m != eqNode x a then none else
          let r ← Rw.congrArg m 1 (byTemplateRev .boolDoubleNotElim [a])
          r.next? (byTemplateRev .boolNotEqElim2 [x, t])
  -- the disjunct, written `(not (= x t))`
  let normLit (m : Node) : Option (Rw m) :=
    if m == lit then some (Rw.id m)
    else match proof, m.getChildren with
      | .arith c, #[l] =>
        -- `(= a b)` is `(= x t)` by `arith_poly_norm_rel`: `c (x - t) = a - b`
        Rw.congrArg m 0 fun l' => match l'.getChildren with
          | #[a, b] => Arith.polyNormRel l' 1 c (mkNode .SUB #[a, b]) (mkNode .SUB #[x, t]) (eqNode x t)
          | _ => none
        |>.filter fun _ => l.getKind == .EQUAL
      | .bv a r, #[_] =>
        Rw.congrArg m 0 fun l => if h : l = a then some (h ▸ r) else none
      | .rewrite, _ =>
        let direct := if m.getKind == .EQUAL && x.typeHint == some .boolean then
          (undoBoolNnf m).orElse fun _ => (byRule "eq-symm" m).bind (·.next? undoBoolNnf)
        else none
        direct.orElse fun _ => Rw.reverse m (rw lit)
      | _, _ => Rw.reverse m (rw lit)
  -- the inner `(forall (x) F)` to `F` without `x`
  let elim (q : Node) : Option (Rw q) := do
    let r ← if rest.isEmpty then
        if d == lit then some (Rw.id q)
        else congrBody? q fun b => (normLit b).getD (Rw.id b)
      else do
        let arranged := mkNode .OR (#[d] ++ rest)
        let r := if arranged == body then Rw.id q
          else (congrBody? q fun b => (byAci b arranged).getD (Rw.id b)).getD (Rw.id q)
        if d == lit then some r
        else r.next? fun m => congrBody? m fun b =>
          (Rw.congrArg b 0 normLit).getD (Rw.id b)
    let rest' := rest.map (substitute x t)
    let result := if rest'.isEmpty then mkFalse else if rest'.size == 1 then rest'[0]! else mkNode .OR rest'
    r.next? fun m => byQuantRewrite .varElimEq m result
  if others.isEmpty then elim n
  else
    let r := if vs == others.push x then Rw.id n
      else (byQuantRewrite .varReordering n (mkQuant .FORALL (others.push x) body)).getD (Rw.id n)
    if r.1 == n && vs != others.push x then none
    let split := mkQuant .FORALL others (mkQuant .FORALL #[x] body)
    let r ← r.next? fun m => byQuantRewrite .splitPrenex m split
    r.next? fun m => congrBody? m fun q => (elim q).getD (Rw.id q)

/-- `(forall (v) L)` is `false`, for a value `t` of `v` that makes `L` false,
as cvc5's proofs of `getVarElimIneq` do (`ensureProofMacroQuantVarElimIneq`),
without assumptions (`L` and `t` may use other bound variables, which Logos's
checker does not allow in an assumption). With `g` the guard `(= v t)`, `L` is
`(and (or (not g) L) (or g L))` (`bool-or-and-distrib`, `bool-and-conf2` and
`aci_norm`, reversed), the quantifier is distributed
over the conjunction (`quant-miniscope-and`), its first conjunct is `L[v := t]`
(`quant-var-elim-eq`), which `falsify` rewrites to `false`, and the conjunction
is `false` (`absorb`). -/
def refute (falsify : (m : Node) → Option (Rw m)) (v t lit : Node) (q : Node) : Option (Rw q) := do
  let (_, #[v'], body) ← quant? q | none
  if v' != v || body != lit then none
  let g := eqNode v t
  let conf := mkNode .AND #[notNode g, g]
  let d₁ := mkNode .OR #[notNode g, lit]
  let d₂ := mkNode .OR #[g, lit]
  -- `L` to `(and (or (not g) L) (or g L))`, as the reverse of the rewrite of
  -- the latter to `L` (a rewrite read back has only the variables of its
  -- left side, and `false` has none)
  let split (b : Node) : Option (Rw b) := do
    let dc := mkNode .AND #[d₁, d₂]
    let r ← Rw.reverse dc (← byRule "bool-or-and-distrib" (mkNode .OR #[conf, lit]))
    let r ← r.next? fun m => Rw.congrArg m 0 (byRule "bool-and-conf2")
    let r ← r.next? fun m => byAci m lit
    Rw.reverse b r
  let r ← congrBody? q fun b => (split b).getD (Rw.id b)
  let r ← r.next? fun m =>
    byQuantRewrite .miniscopeAnd m (mkNode .AND #[mkQuant .FORALL #[v] d₁, mkQuant .FORALL #[v] d₂])
  -- the first conjunct to `false`
  let r ← r.next? fun m => Rw.congrArg m 0 fun q₁ => do
    let r ← byQuantRewrite .varElimEq q₁ (substitute v t lit)
    r.next? falsify
  r.next? fun m => byAbsorb m mkFalse

/-- A disjunct of the body that bounds a variable `v` (cvc5's `getVarElimIneq`):
`(>= a b)`, `(not (>= a b))` or a positive arithmetic `(= a b)`, where `a - b`
is `c v + rest`, with `v` in no other monomial. -/
structure IneqBound where
  /-- the position of the disjunct -/
  idx : Nat
  lit : Node
  neg : Bool
  isEq : Bool
  /-- the coefficient `c` of `v` -/
  coeff : Rat
  /-- the value of `v` at which `a - b` is zero, `-rest / c` -/
  root : Arith.Poly
  /-- `some true` when the disjunct is false for small values of `v` (cvc5's
  upper bounds), `some false` for large ones, `none` for an equation (cvc5's
  disequalities, false for all values but one) -/
  small : Option Bool
  deriving Inhabited

/-- cvc5's `getVarElimIneq`: the first variable of `vs` (in the term order) that
occurs only in disjuncts that bound it, in one direction (or are equations), with
the direction (`true` when they are false for small values of the variable) and
those disjuncts. A variable is ineligible when it occurs in a disjunct that is no
such bound, in a monomial other than itself, or (for an integer variable) with a
coefficient other than `1` or `-1`. -/
def ineqVar (vs : Array Node) (lits : Array Node) : Option (Node × Bool × List IneqBound) := Id.run do
  let ofVs (n : Node) : Array Node := (n.vars.filter vs.contains).toArray
  let mut inelig : Array Node := #[]
  let mut bounds : Array (Node × IneqBound) := #[]
  for i in [0:lits.size] do
    let l := lits[i]!
    let (atom, neg) := match l.getKind, l.getChildren with
      | .NOT, #[a] => (a, true)
      | _, _ => (l, false)
    let canSolve := match atom.getKind, atom.getChildren with
      | .GEQ, #[_, _] => true
      | .EQUAL, #[a, _] => !neg && (Arith.isInt a || Arith.isReal a)
      | _, _ => false
    match canSolve, atom.getChildren with
    | true, #[a, b] =>
      let p := Arith.polyOf (mkNode .SUB #[a, b])
      for (m, c) in p do
        match m with
        | [] => pure ()
        | [w] =>
          if inelig.contains w then pure ()
          else if vs.contains w then
            if c != 0 && (Arith.isReal w || c == 1 || c == -1) then
              let small := if atom.getKind == .EQUAL then none else some (neg != decide (c > 0))
              let root := Arith.Poly.scale (p.filter (·.1 != [w])) (-1 / c)
              bounds := bounds.push (w, ⟨i, l, neg, atom.getKind == .EQUAL, c, root, small⟩)
            else inelig := inelig.push w
          else inelig := inelig ++ ofVs w
        | m => inelig := inelig ++ m.foldl (fun acc a => acc ++ ofVs a) #[]
    | _, _ => inelig := inelig ++ ofVs l
  for v in vs.toList.mergeSort (fun a b => a.lt b) do
    if inelig.contains v then continue
    let bs := (bounds.filter (·.1 == v)).toList.map (·.2)
    if bs.isEmpty then continue
    if !bs.any (·.small == some true) then return some (v, false, bs)
    if !bs.any (·.small == some false) then return some (v, true, bs)
  return none

/-- For one bound, a value of `v` that makes it false: `a - b` is `-1` for
`(>= a b)`, `0` for `(not (>= a b))` and `1` for `(= a b)`. -/
def falsifier (real : Bool) (bd : IneqBound) : Node :=
  let k : Rat := if bd.isEq then 1 else if bd.neg then 0 else -1
  (Arith.Poly.add bd.root (Arith.Poly.const (k / bd.coeff))).toNode real

/-- The proof that the disjunction `E[v := t]` of the bounds `bds` of `v`, which
all are false for small values of `v` (`small`) or all for large ones, is
`false`, for `t` the least (or greatest) of their limits, as cvc5's
`ensureProofMacroQuantVarElimIneq` does. A bound's limit `B` is its root `r`,
less (more) `1` for a strict bound (`(>= a b)` and `(= a b)`, which are false
for `v < r`, or `v ≠ r`, when `c > 0`). `t` is `T₁ = B₁`,
`Tₖ = (ite (< Bₖ Tₖ₋₁) Bₖ Tₖ₋₁)` (or `(ite (>= Bₖ Tₖ₋₁) Bₖ Tₖ₋₁)`). Each
`(<= t Bₖ)` (or `(<= Bₖ t)`) is `arith-min-lt1`, `arith-min-lt2` (or
`arith-max-geq1`, `arith-max-geq2`) and transitivity (`arith_sum_ub` and
`arith_poly_norm_rel`); for a strict bound, `(< t r)` (or `(< r t)`) follows
by adding `(< 0 1)`. Each bound, at `t`, is written with `t` alone on one side
(`arith_poly_norm_rel`), and is `false` by that fact (`arith-elim-lt`,
`arith-elim-leq`, and `arith-eq-elim-*` and `absorb` for an equation). -/
structure IneqChain where
  /-- the value of `v` -/
  t : Node
  /-- the proof of `(= E[v := t] false)`, from `E[v := t]` -/
  falsify : (m : Node) → Option (Rw m)

/-- An arithmetic bound together with the proof that it holds. -/
private structure BoundFact where
  pred : Node
  cert : Certified pred mkTrue

private def BoundFact.ofRw {p : Node} (r : Rw p) : Option BoundFact :=
  if h : r.1 = mkTrue then some ⟨p, h ▸ r.2⟩ else none

private def BoundFact.prove (f : BoundFact) (p : Node) : Option (Rw p) :=
  if h : f.pred = p then some ⟨mkTrue, h ▸ f.cert⟩ else none

/-- Add two bounds and normalize the sum to the requested relation.
This gives both transitivity and strengthening by adding `0 < 1`. -/
private def sumBound (l r : BoundFact) (target : Node) : Option BoundFact := do
  let #[a, b] := l.pred.getChildren | none
  let #[c, d] := r.pred.getChildren | none
  let #[x, y] := target.getChildren | none
  let s : ArithSum := ⟨a, b, c, d, r.pred.getKind == .LT⟩
  if hl : l.pred = s.left then
    if hr : r.pred = s.right then
      if h : s.check = true then
        let sum : BoundFact := ⟨s.result, .arithSum s h (hl ▸ l.cert) (hr ▸ r.cert) (.refl _)⟩
        let diff := mkNode .SUB #[mkNode .ADD #[a, c], mkNode .ADD #[b, d]]
        let norm ← Arith.polyNormRel target 1 1 (mkNode .SUB #[x, y]) diff s.result
        return ← BoundFact.ofRw (← norm.next? sum.prove)
  none

/-- Given successive minima (or maxima) `ts` of limits `bs`, walk backwards
from the final value `t`. Share the proof comparing `t` to each intermediate
value between its two branches. -/
private def limitBounds (small : Bool) (bs ts : Array Node) (t : Node) :
    Option (Array BoundFact) := do
  let mut outer : Option BoundFact := none
  let mut facts := #[]
  for j in [0:bs.size - 1] do
    let k := bs.size - 1 - j
    let b := bs[k]!
    let prev := ts[k - 1]!
    let cur := ts[k]!
    let le (a b : Node) := mkNode .LEQ #[a, b]
    let extend (side : Node) (minRule maxRule : TRule) : Option BoundFact := do
      let f ← if small then
          (byTemplate minRule [b, prev] (le cur side)).bind BoundFact.ofRw
        else do
          let r ← byTemplate .arithElimLeq [side, cur] (le side cur)
          BoundFact.ofRw (← r.next? (byTemplate maxRule [b, prev]))
      let some g := outer | return f
      if small then sumBound g f (le t side) else sumBound f g (le side t)
    facts := facts.push (← extend b .arithMinLt1 .arithMaxGeq1)
    outer := some (← extend prev .arithMinLt2 .arithMaxGeq2)
  return (facts.push (← outer)).reverse

/-- Rewrite one literal at `t` to false using its certified limit. -/
private def falsifyBound (v t : Node) (small : Bool) (bd : IneqBound) (f : BoundFact) :
    Option (Rw (substitute v t bd.lit)) := do
  let real := Arith.isReal v
  let root := bd.root.toNode real
  let tOnLeft := if bd.isEq then small else decide (bd.coeff > 0)
  let (x, y) := if tOnLeft then (t, root) else (root, t)
  let atom := mkNode (if bd.isEq then .EQUAL else .GEQ) #[x, y]
  let cy := if tOnLeft then bd.coeff else -bd.coeff
  let norm (a : Node) : Option (Rw a) := do
    let #[p, q] := a.getChildren | none
    Arith.polyNormRel a 1 cy (mkNode .SUB #[p, q]) (mkNode .SUB #[x, y]) atom
  let lit := substitute v t bd.lit
  if bd.neg then
    let r ← Rw.congrArg lit 0 fun a => do
      let r ← norm a
      let r ← r.next? (byTemplateRev .arithElimLeq [y, x])
      r.next? f.prove
    return ← r.next? RuleSpec.evalStatic
  let z ← RuleSpec.evalStatic (mkNode .LT #[Arith.constNode real 0, Arith.constNode real 1])
  let lt ← sumBound f (← BoundFact.ofRw z) (mkNode .LT #[x, y])
  let geFalse (a : Node) := byNegation a fun neg => do
    let r ← byTemplateRev .arithElimLt [x, y] neg
    r.next? lt.prove
  let r ← norm lit
  if !bd.isEq then return ← r.next? geFalse
  let r ← r.next? (byTemplate (if real then .arithEqElimReal else .arithEqElimInt) [x, y])
  let r ← r.next? fun a => Rw.congrArg a 0 geFalse
  r.next? fun a => byAbsorb a mkFalse

def ineqChain (v : Node) (small : Bool) (bds : List IneqBound) : Option IneqChain := do
  let real := Arith.isReal v
  let limit (bd : IneqBound) : Node :=
    if bd.neg then bd.root.toNode real
    else (Arith.Poly.add bd.root (Arith.Poly.const (if small then -1 else 1))).toNode real
  let bs := bds.toArray.map limit
  let first ← bs[0]?
  let mut ts := #[first]
  for b in bs[1:] do
    let prev := ts.back!
    ts := ts.push (iteNode (mkNode (if small then .LT else .GEQ) #[b, prev]) b prev)
  let t := ts.back!
  let falsify (m : Node) : Option (Rw m) := do
    let facts ← limitBounds small bs ts t
    let rs ← (bds.zip facts.toList).mapM fun (bd, f) => do
      let r ← falsifyBound v t small bd f
      return (⟨_, r⟩ : (c : Node) × Rw c)
    let cs := (rs.map (·.1)).toArray
    if h : mkNode .OR cs = m then
      let r := Rw.congrList (.kind .OR) cs rs (by simp [cs]) rfl (.inl rfl)
      let r ← r.next? RuleSpec.evalStatic
      if r.1 == mkFalse then return h ▸ r
    none
  return ⟨t, falsify⟩

/-- cvc5's `getVarElimIneq`: `(forall vs (or L₁ … Lₙ K))`, for the disjuncts
`Lᵢ` bounding a variable `v` of `vs` (`ineqVar`), is `(forall vs' K)`.
Certified as cvc5's proofs do: `v` split off as for variable elimination, the
`Lᵢ` moved first and grouped (`aci_norm`), `(forall (v) (or E K))` to
`(or (forall (v) E) K)` (`quant-miniscope-or`), `(forall (v) E)` to `false` by
`refute`, and `(or false K)` to `K` (`aci_norm`). For one bound, the value of
`v` makes it constant (`falsifier`, and `rw` rewrites it to `false`); for
several, it is `ineqChain`. Only an `eligible` variable is eliminated. -/
def ineqElim (rw : (m : Node) → Rw m) (n : Node) (eligible : Node → Bool := fun _ => true) :
    Option (Rw n) := do
  let (_, vs, body) ← quant? n
  let disjuncts := if body.getKind == .OR then body.getChildren else #[body]
  let (v, small, bds) ← ineqVar (vs.filter eligible) disjuncts
  let real := Arith.isReal v
  let elim := bds.map (·.idx)
  let lits := (bds.map (·.lit)).toArray
  let lit := if lits.size == 1 then lits[0]! else mkNode .OR lits
  let (t, falsify) ← match bds with
    | [bd] =>
      let t := falsifier real bd
      some (t, fun m => let r := rw m; if r.1 == mkFalse then some r else none)
    | _ => (ineqChain v small bds).map fun c => (c.t, c.falsify)
  -- `t` replaces `v` in the bounds, which must not capture its variables
  if occursIn v t || bindsAny (t.vars.filter (·.getKind == .BOUND_VARIABLE)) lit then none
  let keep := (List.range disjuncts.size).filter (!elim.contains ·) |>.map (disjuncts[·]!) |>.toArray
  let inner (q : Node) : Option (Rw q) :=
    if keep.isEmpty then
      let r := if lit == body then Rw.id q
        else (congrBody? q fun b => (byAci b lit).getD (Rw.id b)).getD (Rw.id q)
      r.next? (refute falsify v t lit)
    else do
      let kd := if keep.size == 1 then keep[0]! else mkNode .OR keep
      let arranged := mkNode .OR #[lit, kd]
      let r := if arranged == body then Rw.id q
        else (congrBody? q fun b => (byAci b arranged).getD (Rw.id b)).getD (Rw.id q)
      let r ← r.next? fun m => byQuantRewrite .miniscopeOr m (mkNode .OR #[mkQuant .FORALL #[v] lit, kd])
      let r ← r.next? fun m => Rw.congrArg m 0 (refute falsify v t lit)
      r.next? fun m => byAci m kd
  let others := vs.filter (· != v)
  if others.isEmpty then inner n
  else
    let r := if vs == others.push v then Rw.id n
      else (byQuantRewrite .varReordering n (mkQuant .FORALL (others.push v) body)).getD (Rw.id n)
    if r.1 == n && vs != others.push v then none
    let split := mkQuant .FORALL others (mkQuant .FORALL #[v] body)
    let r ← r.next? fun m => byQuantRewrite .splitPrenex m split
    r.next? fun m => congrBody? m fun q => (inner q).getD (Rw.id q)

/-- Whether a variable exists already, in the order `o` of node ids: one that a
rewrite makes must be another, since a variable is its name and type. (In the
structural order all variables are new.) -/
def isOld (o : NodeOrder) (v : Node) : Bool :=
  !o.isStructural && ((o.id? v).isSome || match v with
    | .boundVar name _ => o.decl.contains name
    | _ => false)

/-- A variable of `v`'s type that is not `taken`: `v_1`, `v_2`, … -/
def freshVar (v : Node) (taken : Node → Bool) : Node := match v with
  | .boundVar name T => Id.run do
    let mut k := 1
    let mut w := Node.boundVar s!"{name}_{k}" T
    for _ in [0:10000] do
      if !taken w then break
      k := k + 1
      w := Node.boundVar s!"{name}_{k}" T
    return w
  | _ => v

/-- The quantifiers at the children `which` of `n` with new variables, as cvc5 gives the
quantifiers of a conjunction, so that they do not share variables. (In the
structural order they stay as they are.) -/
def freshChildren (o : NodeOrder) (n : Node) (which : Array Bool) : Rw n :=
  if o.isStructural then Rw.id n else
  ((List.range n.getNumChildren).foldl (init := (Rw.id n, (n.vars.foldl (·.insert ·) {} : Std.HashSet Node)))
    fun (r, used) i =>
      match if which.getD i false then (r.1.getChildren[i]?).bind quant? else none with
      | none => (r, used)
      | some (_, vs, _) =>
        let (ws, used') := vs.foldl (init := (#[], used)) fun (ws, used) v =>
          let w := freshVar v fun w => used.contains w || isOld o w
          (ws.push w, used.insert w)
        match r.next? fun m => Rw.congrArg m i fun q => Rw.alpha q vs.toList ws.toList with
        | some r => (r, used')
        | none => (r, used)).1

/-- cvc5's `computeMiniscoping`. -/
def miniscope (o : NodeOrder) (n : Node) : Option (Rw n) := do
  let (_, vs, body) ← quant? n
  let uses (c : Node) : Bool :=
    let vars := c.vars
    vs.any vars.contains
  let freshIn (which : Array Bool) (r : Rw n) : Rw n := r.trans (freshChildren o r.1 which)
  match body.getKind, body.getChildren with
  | .AND, cs =>
    -- `(and (forall vs F₁) …)`, then each conjunct without `vs` unquantified
    let r ← byQuantRewrite .miniscopeAnd n (mkNode .AND (cs.map (mkQuant .FORALL vs)))
    let r ← (List.range cs.size).foldlM (init := r) fun r i =>
      if uses cs[i]! then some r
      else r.next? fun m => Rw.congrArg m i dropUnused
    return freshIn (cs.map uses) r
  | .ITE, #[c, t, e] =>
    if uses c then dropUnused n
    else
      let r ← byQuantRewrite .miniscopeIte n (iteNode c (mkQuant .FORALL vs t) (mkQuant .FORALL vs e))
      let r ← [1, 2].foldlM (init := r) fun r i =>
        if uses #[c, t, e][i]! then some r
        else r.next? fun m => Rw.congrArg m i dropUnused
      return freshIn (#[c, t, e].map uses) r
  | .OR, _ => (splitOr n).orElse fun _ => dropUnused n
  | _, _ => dropUnused n

/-! ### Prenexing (`COMPUTE_PRENEX`, cvc5's default `SIMPLE` mode) -/

/-- Whether `n` contains a quantifier (cvc5's `hasClosure`). -/
def hasQuant (n : Node) : Bool := n.anySubterm (fun t => (quant? t).isSome) (· matches .skolem ..)

/-- The bound variables occurring free in `n`, and how many quantifiers of `n`
bind each variable (as a tree). -/
partial def binderInfo (n : Node) (bound : List Node := []) :
    StateM (Std.HashSet Node × Std.HashMap Node Nat) Unit := do
  match n with
  | .boundVar .. =>
    if !bound.contains n then modify fun (f, c) => (f.insert n, c)
  | .app _ cs =>
    match quant? n with
    | some (_, vs, b) =>
      for v in vs do modify fun (f, c) => (f, c.insert v (c.getD v 0 + 1))
      binderInfo b (vs.toList ++ bound)
    | none => for c in cs do binderInfo c bound
  | _ => pure ()

structure PrenexSt where
  /-- The variables of the quantifier so far: its own, then those pulled. -/
  args : Array Node
  /-- Variables that a pulled variable must not be named as. -/
  taken : Std.HashSet Node
  /-- All the variables of the quantifier, for fresh names. -/
  all : Std.HashSet Node
  /-- Whether a variable exists elsewhere (`isOld`). -/
  old : Node → Bool
  /-- Whether a quantifier was pulled from below a negation (not certified). -/
  underNot : Bool := false

/-- A pulled variable: itself if it is not taken, else a new variable of the
same type (`freshVar`), as cvc5 gives each pulled variable a new one. -/
def PrenexSt.fresh (v : Node) : StateM PrenexSt Node := do
  let st ← get
  let v' := if !st.taken.contains v && !st.old v then v
    else freshVar v fun w => st.all.contains w || st.taken.contains w || st.old w
  set { st with args := st.args.push v', taken := st.taken.insert v', all := st.all.insert v' }
  return v'

/-- cvc5's `computePrenex` with `pol` and not aggressive: the quantifiers in
positive positions (below `and`, `or`, the branches of `ite` and negations)
replaced by their bodies, their variables (renamed) added to the state. -/
partial def computePrenex (pol : Bool) (b : Node) : StateM PrenexSt Node := do
  if !hasQuant b then return b
  match quant? b with
  | some (.FORALL, vs, body) =>
    if !pol then return b
    let mut body := body
    for v in vs do
      let v' ← PrenexSt.fresh v
      if v' != v then body := substitute v v' body
    return body
  | some _ => return b
  | none =>
    let k := b.getKind
    let cs := b.getChildren
    let pols : Array (Option Bool) := match k with
      | .AND | .OR => cs.map fun _ => some pol
      | .NOT => #[some !pol]
      | .ITE => #[none, some pol, some pol]
      | .IMPLIES => #[some !pol, some pol]
      | _ => cs.map fun _ => none
    if b.typeHint != some .boolean || pols.size != cs.size then return b
    let before := (← get).args.size
    let mut cs' := #[]
    for i in [0:cs.size] do
      match pols[i]! with
      | some p => cs' := cs'.push (← computePrenex p cs[i]!)
      | none => cs' := cs'.push cs[i]!
    if cs' == cs then return b
    if k != .AND && k != .OR && k != .ITE && (← get).args.size != before then
      modify fun st => { st with underNot := true }
    if k == .NOT then
      if let .app (.kind .NOT) #[u] := cs'[0]! then return u
    return .app (.kind k) cs'

/-- `(forall ys b₂) = b₁`, for `b₂` the prenexed form of `b₁` whose pulled
variables are `ys`, as cvc5 elaborates `MACRO_QUANT_PRENEX`: through an `or`,
`quant-miniscope-or` gives each disjunct its variables; through an `and` or the
branches of an `ite`, `quant-miniscope-and` (`-ite`) gives each all of them, and
`quant-unused-vars` keeps its own; a pulled quantifier is itself, or for
renamed variables its `alpha_equiv` renaming. -/
partial def prenexRev (ys : Array Node) (b₁ b₂ : Node) : Option (Rw (mkQuant .FORALL ys b₂)) := do
  let n := mkQuant .FORALL ys b₂
  if n == b₁ then return Rw.id n
  let own (c : Node) : Array Node :=
    let vars := c.vars
    ys.filter vars.contains
  match quant? b₁ with
  | some (.FORALL, vs, body) =>
    -- a pulled quantifier, its variables renamed (the same quantifier is `Rw.id`)
    if vs.size != ys.size then none
    if body == b₂ && vs == ys then none
    let r ← Rw.alpha b₁ vs.toList ys.toList
    Rw.reverse n r
  | _ =>
    match b₁.getKind, b₁.getChildren, b₂.getChildren with
    | .OR, cs, cs' =>
      if cs.size != cs'.size then none
      let gs := cs'.map fun c => let zs := own c; if zs.isEmpty then c else mkQuant .FORALL zs c
      let r ← byQuantRewrite .miniscopeOr n (mkNode .OR gs)
      (List.range cs.size).foldlM (init := r) fun r i => do
        let zs := own cs'[i]!
        if zs.isEmpty then (if cs[i]! == cs'[i]! then some r else none)
        else r.next? fun m => Rw.congrArg m i fun q =>
          if h : q = mkQuant .FORALL zs cs'[i]! then (prenexRev zs cs[i]! cs'[i]!).map fun s => h ▸ s
          else none
    | .AND, cs, cs' =>
      if cs.size != cs'.size then none
      let r ← byQuantRewrite .miniscopeAnd n (mkNode .AND (cs'.map (mkQuant .FORALL ys)))
      (List.range cs.size).foldlM (init := r) fun r i => do
        let zs := own cs'[i]!
        r.next? fun m => Rw.congrArg m i fun q => do
          let tgt := if zs.isEmpty then cs'[i]! else mkQuant .FORALL zs cs'[i]!
          let r₁ : Rw q ← if q == tgt then some (Rw.id q) else byQuantRewrite .unusedVars q tgt
          if zs.isEmpty then (if r₁.1 == cs[i]! then some r₁ else none)
          else r₁.next? fun q' => if h : q' = mkQuant .FORALL zs cs'[i]! then
            (prenexRev zs cs[i]! cs'[i]!).map fun s => h ▸ s else none
    | .ITE, #[a, t, e], #[a', t', e'] =>
      if a != a' then none
      let r ← byQuantRewrite .miniscopeIte n (iteNode a (mkQuant .FORALL ys t') (mkQuant .FORALL ys e'))
      [(1, t, t'), (2, e, e')].foldlM (init := r) fun r (i, c, c') => do
        let zs := own c'
        r.next? fun m => Rw.congrArg m i fun q => do
          let tgt := if zs.isEmpty then c' else mkQuant .FORALL zs c'
          let r₁ : Rw q ← if q == tgt then some (Rw.id q) else byQuantRewrite .unusedVars q tgt
          if zs.isEmpty then (if r₁.1 == c then some r₁ else none)
          else r₁.next? fun q' => if h : q' = mkQuant .FORALL zs c' then
            (prenexRev zs c c').map fun s => h ▸ s else none
    | _, _, _ => none

/-- The quantifiers that `computePrenex` pulls, without annotations that are not
patterns (a `:qid`): cvc5 pulls a quantifier unless it has a pattern
(`QuantAttributes::hasPattern`), and the annotations go. -/
partial def stripPulled (pol : Bool) (b : Node) : Node :=
  match pats? b with
  | some ipl => if pol && b.getKind == .FORALL && !hasPattern ipl then stripPats b else b
  | none =>
    let sub := fun (p : Bool) (i : Nat) (cs : Array Node) => cs.modify i (stripPulled p)
    match b with
    | .app (.kind .AND) cs => .app (.kind .AND) (cs.map (stripPulled pol))
    | .app (.kind .OR) cs => .app (.kind .OR) (cs.map (stripPulled pol))
    | .app (.kind .NOT) cs => .app (.kind .NOT) (sub (!pol) 0 cs)
    | .app (.kind .ITE) cs => .app (.kind .ITE) (sub pol 2 (sub pol 1 cs))
    | .app (.kind .IMPLIES) cs => .app (.kind .IMPLIES) (sub pol 1 (sub (!pol) 0 cs))
    | b => b

/-- `COMPUTE_PRENEX`: `(forall xs F)` is `(forall xs ys F')`, for `F'` the
prenexed `F` and `ys` its pulled variables: `F = (forall ys F')`
(`prenexRev`, reversed) below the quantifier, then `quant-merge-prenex`. -/
def prenexBare (old : Node → Bool) (n : Node) : Option (Rw n) := do
  let (_, xs, b₁) ← quant? n
  if !hasQuant b₁ then none
  let ((), (free, counts)) := (binderInfo n).run ({}, {})
  let multi := counts.toList.filterMap fun (v, k) => if k > 1 then some v else none
  let taken := (multi.foldl (·.insert ·) free).insertMany xs
  let all : Std.HashSet Node := (n.vars.foldl (·.insert ·) {})
  let (b₂, st) := (computePrenex true b₁).run { args := xs, taken, all, old }
  let ys := st.args.extract xs.size st.args.size
  if ys.isEmpty || st.underNot then none
  let rev ← prenexRev ys b₁ b₂
  let fwd ← Rw.reverse b₁ rev
  let r ← congrBody? n fun b => if h : b = b₁ then h ▸ fwd else Rw.id b
  r.next? fun m => byQuantRewrite .mergePrenex m (mkQuant .FORALL (xs ++ ys) b₂)

/-- `prenexBare`, once the annotations of the quantifiers it pulls are gone (which
have no CPC counterpart: the same CPC term). The pulled variables are new in the
order `o`, or if that cannot be certified, only distinct. -/
def prenex (o : NodeOrder) (n : Node) : Option (Rw n) := do
  let (k, xs, b₁) ← quant? n
  let b := stripPulled true b₁
  let pull (m : Node) : Option (Rw m) := (prenexBare (isOld o) m).orElse fun _ =>
    if o.isStructural then none else prenexBare (fun _ => false) m
  if b == b₁ then return ← pull n
  (byQuantRewrite .patterns n (mkQuant k xs b)).bind (·.next? pull)

/-- The variables that occur in the body of a quantifier. -/
def bodyVars (n : Node) : List Node := ((quant? n).map (·.2.2.vars)).getD []

/-- `(forall vs F)` with those of its variables that are `used`, or `F` itself
when none is (`computeArgVec2`). Certified by moving the others last
(`quant_var_reordering`) and splitting them off (`quant-merge-prenex`,
reversed). -/
def dropUnusedPats (used : Node → Bool) (n : Node) : Option (Rw n) := do
  let (_, vs, body) ← quant? n
  let (active, unused) := vs.partition used
  if unused.isEmpty then none
  if active.isEmpty then return ← dropUnused n
  let vs' := active ++ unused
  let r ← if vs == vs' then some (Rw.id n)
    else byQuantRewrite .varReordering n (mkQuant .FORALL vs' body)
  let r ← r.next? fun m =>
    byQuantRewrite .splitPrenex m (mkQuant .FORALL active (mkQuant .FORALL unused body))
  r.next? fun m => congrBody? m fun q => (dropUnused q).getD (Rw.id q)

/-- `COMPUTE_VAR_ELIMINATION` on a quantifier with the pattern list `ipl`. The
patterns are kept as written while the body has a variable: substituting into
them could make them unusable. So when the variable eliminated occurs in them,
one that does not is eliminated instead, if there is one. The attributes alone
(a `:qid`) are dropped.

For an equality, cvc5 looks for variables in the body with the solved literal
`(not (= t t))` still there, so in effect in the body before the step. -/
def varElimPats (rw : (m : Node) → Rw m) (n ipl : Node) : Option (Rw n) :=
  if !hasPattern ipl then
    let drop (_ : Node) := false
    (viaStripped n drop (varElim rw)).orElse fun _ => viaStripped n drop (ineqElim rw)
  else
    let iplVars := ipl.vars
    let absent (v : Node) : Bool := !iplVars.contains v
    let before := bodyVars (stripPats n)
    let hasVar (used : List Node) (m : Node) : Bool :=
      ((quant? m).map (·.2.1.any used.contains)).getD false
    let dropFrom (used : List Node) {m : Node} (r : Rw m) : Rw m :=
      if !hasVar used r.1 then (r.next? dropUnused).getD r
      else (r.next? (dropUnusedPats fun v => used.contains v || iplVars.contains v)).getD r
    match viaStripped n (hasVar before) (varElim rw) with
    | none => viaStripped n (fun m => hasVar (bodyVars m) m) (ineqElim rw · absent)
    | some r =>
      let left := ((stripPats r.1).getChildren[0]?.map (·.getChildren)).getD #[]
      let vs := ((quant? (stripPats n)).map (·.2.1)).getD #[]
      if (pats? r.1).isNone || vs.all (fun v => absent v || left.contains v) then some r
      else
        (viaStripped n (hasVar before) fun m => (varElim rw m absent).map (dropFrom before)).orElse
          fun _ => viaStripped n (fun m => hasVar (bodyVars m) m) fun m =>
            (ineqElim rw m absent).map fun r => dropFrom (bodyVars r.1) r

/-- A `select` over a `store`. -/
def isSelectOverStore : Node → Bool
  | .app (.kind .SELECT) #[.app (.kind .STORE) _, _] => true
  | _ => false

/-- An equality of `t` with an `ite` that becomes simpler lifted over it (the
mode `simple` of `ite-lift-quant`): one of its branches is `t`, or is a constant
as `t` is. -/
def liftsIte (t ite : Node) : Bool :=
  match ite with
  | .app (.kind .ITE) #[_, a, b] =>
    t.getKind != .ITE && (t == a || t == b || (t.isConst && (a.isConst || b.isConst)))
  | _ => false

/-- An equality with an `ite` to lift on its left (`liftsIte`). -/
def liftsLeft : Node → Bool
  | .app (.kind .EQUAL) #[a, b] => liftsIte b a
  | _ => false

/-- An equality with an `ite` to lift on its right. -/
def liftsRight : Node → Bool
  | .app (.kind .EQUAL) #[a, b] => liftsIte a b
  | _ => false

/-- The step of `computeProcessTerms` on a term whose children are processed: a
`select` over a `store` is split on the equality of the indices
(`array-read-over-write-split`), and with `lift` an `ite` is lifted over an
equality (`eq-ite-lift`). -/
def processTerm (lift : Bool) (n : Node) : Option (Rw n) :=
  if isSelectOverStore n then byRule "array-read-over-write-split" n
  else if lift && liftsLeft n then byRule "eq-ite-lift" n
  else if lift && liftsRight n then (byRule "eq-symm" n).bind (·.next? (byRule "eq-ite-lift"))
  else none

/-- `processTerm` on the terms of `n`, below quantifiers too. -/
partial def processBody (lift : Bool) (n : Node) : StateM CacheMap (Rw n) := do
  if let some r := Cache.findIn (← get) n then return r
  let r ← rewriteChildren (processBody lift) n
  let r ← match processTerm lift r.1 with
    -- (the `select` from the array below the `store` may be over a `store`)
    | some s => pure (r.trans (s.trans (← rewriteChildren (processBody lift) s.1)))
    | none => pure r
  modify (·.insert ⟨n⟩ r)
  return r

/-- cvc5's `computeProcessTerms`: the reads over stores of the body as `ite`s, so
that its patterns and instances are reads of the arrays themselves, and the
`ite`s over equalities, for standard quantifiers. -/
def processTerms (n : Node) (standard : Bool := true) : Option (Rw n) :=
  let applies (t : Node) : Bool := isSelectOverStore t || (standard && (liftsLeft t || liftsRight t))
  if !n.anySubterm applies then none else
  congrBody? n fun b => ((processBody standard b).run' {}).run

/-- `rewriteForall` on a quantifier with patterns (cvc5's `doOperation`): the
steps that keep them (`COMPUTE_ELIM_SYMBOLS`, `COMPUTE_PROCESS_TERMS`, `COMPUTE_COND_SPLIT`, variable
elimination: `varElimPats`), those that drop them; no miniscoping or prenexing with a pattern
(`miniscope-quant-user`, `prenex-quant-user` off), unless the body has no
variable. -/
def rewriteForallPats (o : NodeOrder) (rw : (m : Node) → Rw m) (n : Node) (ipl : Node)
    (strictUserPatterns : Bool := false) : RewriteResponse n :=
  let n0 := stripPats n
  match quant? n0 with
  | none => .done n
  | some (_, vs, body) =>
    if body.isConst && body.getKind == .CONST_BOOLEAN then
      respond .REWRITE_DONE ((byQuantRewrite .patterns n n0).bind (·.next? fun m => byQuantRewrite .unusedVars m body))
    else
      let patterned := hasPattern ipl
      let strict := strictUserPatterns && patterned
      let structural := if strict then !(Proof.hasBound body).run' {}
        else !patterned || (let vars := body.vars; !vs.any vars.contains)
      respond .REWRITE_AGAIN_FULL <| firstOf [
        fun _ => congrBody? n Nnf.nnf,
        -- (the list is kept when only unused variables go, a quantifier the
        -- result: `computeArgVec2`, `mkForAll`; a split drops it)
        fun _ => if structural then viaStripped n (fun _ => true) (miniscope o) else none,
        fun _ => processTerms n,
        fun _ => if structural && !strict then viaStripped n (fun _ => false) (prenex o) else none,
        fun _ => if strict then none else varElimPats rw n ipl,
        fun _ => if strict then none else dtVarExpand n,
        fun _ => if strict then none else viaStripped n (fun _ => true) condSplit]

def rewriteForall (o : NodeOrder) (rw : (m : Node) → Rw m) (n : Node)
    (strictUserPatterns : Bool := false) : RewriteResponse n :=
  match quant? n with
  | none => match pats? n with
    | some ipl => rewriteForallPats o rw n ipl strictUserPatterns
    | none => .done n
  | some (_, _, body) =>
    -- one the theory of strings made is not standard (`isStandard`)
    if n.isBoundedForall && !body.isConst then
      respond .REWRITE_AGAIN_FULL <| firstOf [fun _ => congrBody? n Nnf.nnf,
        fun _ => processTerms n (standard := false), fun _ => condSplit n]
    else
    match mergePrenex n with
    | some ⟨m, h⟩ => ⟨.REWRITE_AGAIN_FULL, m, h⟩
    | none =>
      if body.isConst && body.getKind == .CONST_BOOLEAN then
        respond .REWRITE_DONE (byQuantRewrite .unusedVars n body)
      else
        -- cvc5's steps, in order (`computeOperation`), the first that applies
        respond .REWRITE_AGAIN_FULL <| firstOf [
          fun _ => congrBody? n Nnf.nnf,  -- COMPUTE_ELIM_SYMBOLS
          fun _ => miniscope o n,         -- COMPUTE_MINISCOPING
          fun _ => processTerms n,        -- COMPUTE_PROCESS_TERMS
          fun _ => prenex o n,            -- COMPUTE_PRENEX
          fun _ => varElim rw n,          -- COMPUTE_VAR_ELIMINATION
          fun _ => ineqElim rw n,         -- (its inequality part)
          fun _ => dtVarExpand n,         -- COMPUTE_DT_VAR_EXPAND
          fun _ => condSplit n]           -- COMPUTE_COND_SPLIT

/-- `(exists vs F)` is `(not (forall vs (not F)))` (`exists-elim`). -/
def rewriteExists (n : Node) : RewriteResponse n :=
  match quant? n with
  | some (_, vs, body) =>
    respond .REWRITE_AGAIN_FULL
      (byQuantRewrite .existsElim n (notNode (mkQuant .FORALL vs (notNode body))))
  | none =>
    -- with patterns, kept (`EXISTS_ELIM`)
    if (pats? n).isSome then
      respond .REWRITE_AGAIN_FULL (viaStripped n (fun _ => true) fun m => match quant? m with
        | some (_, vs, body) => byQuantRewrite .existsElim m (notNode (mkQuant .FORALL vs (notNode body)))
        | none => none)
    else .done n

def preRewrite (n : Node) : RewriteResponse n :=
  match n.getKind with
  | .FORALL | .EXISTS => respond .REWRITE_AGAIN_FULL (mergePrenex n)
  | _ => .done n

def postRewrite (o : NodeOrder) (rw : (m : Node) → Rw m) (n : Node) (strictUserPatterns : Bool := false) : RewriteResponse n :=
  match n.getKind with
  | .EXISTS => rewriteExists n
  | .FORALL => rewriteForall o rw n strictUserPatterns
  | _ => .done n

end QuantifiersRewriter

/-- cvc5's `QuantifiersRewriter`, in part (see the module documentation), with
`rw` the rewriter for the literals of variable elimination and `o` the order of
node ids, which tells the variables that exist. -/
def TheoryRewriter.quantifiers (rw : (m : Node) → Rw m) (o : NodeOrder) (strictUserPatterns : Bool := false) :
    TheoryRewriter where
  preRewrite := QuantifiersRewriter.preRewrite
  postRewrite := fun n => QuantifiersRewriter.postRewrite o rw n strictUserPatterns

end Telos
