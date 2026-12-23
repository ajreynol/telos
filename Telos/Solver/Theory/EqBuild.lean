import Std.Data.HashMap
import Telos.Solver.Theory.Uf.EqualityEngine
import Telos.Solver.Theory.Uf.EqPath
import Telos.Solver.Expr.DType
import Telos.Solver.Theory.Strings.InferProofCons
import Telos.Solver.Theory.Arrays.LemmaProof
import Telos.Solver.Theory.Datatypes.LemmaProof

/-!
# Equality proofs from the equality engine

The certificate (`EqProof`, `Telos/Solver/Theory/Uf/EqProof.lean`) of an equality that
the equality engine derived: a path in its equality graph, each edge justified
by its reason.
- An edge asserted with a reason is that assumption, possibly flipped (`symm`).
- A congruence edge between two applications is `cong` of the arguments'
  proofs. The engine curries applications: `f(a₁, …, aₙ)` is the application of
  the node of `f(a₁, …, aₙ₋₁)` to `aₙ`, and those internal nodes are merged by
  congruence too. So the proof of the `i`-th arguments follows the path between
  the internal nodes, position by position (`congArgs`).
- A reflexivity edge, of `(= a b)` with `true` once `a` and `b` are merged, is
  `eqTrue` of the proof of `(a, b)`.
- Edges between constants evaluated from interpreted applications are not
  supported (no theory uses them yet): the builder fails.
- An edge asserted by a theory, an internal fact, is proven by its inference
  (`proveFact`), from the proofs of its premises in the engine and a
  certificate of the inference on nodes.

The builder is not trusted: the checker checks what it builds, and the
engine answers `unsat` only if the check succeeds.

cvc5's counterpart is its `eq::EqProof` and `ProofEqEngine`
(`src/theory/uf/eq_proof.cpp`, `src/theory/uf/proof_equality_engine.cpp`).
-/

namespace Telos.Solver.Uf.EE

open Telos.Solver
open _root_.Telos.Solver.LemmaProof (rwEq)

/-- What the builder knows: the engine, the index of each assumption, all the
asserted literals, and, for each of their subterms, a literal it occurs in. -/
structure BuildCtx where
  ee : EqualityEngine
  index : Std.HashMap Key Nat
  lits : Array Node
  owner : Std.HashMap Key Nat
  /-- The internal facts whose proofs are being built: a premise proved by the
  fact itself has no proof (the engine's graph may have such a path). -/
  active : List Node := []
  /-- Leave a placeholder, `hole F`, for the proof of an internal fact of strings. -/
  holes : Bool := false

/-- The assumptions so far, and a path to each of their subterms. A congruence
may relate a term that occurs in none of the explanation's literals, only in
another asserted literal: that literal is then added to the assumptions. -/
structure BuildState where
  A : Array Node
  paths : Std.HashMap Key SubPath
  /-- The proofs made so far, by the ends of their paths (the cache of cvc5's
  `getExplanation`), outside the proofs of internal facts. -/
  proofs : Std.HashMap (Nat × Nat) EqProof := {}

/-- The solver's caches for its certificates, kept for the whole run (in the
engine's state): the rewrite cache, and the CPC proofs of the internal facts of
strings (`Strings.InferProofCons.prove`), by formula and inference. -/
structure ProofCache where
  rw : RwCache := {}
  facts : Std.HashMap (Key × String) (Option (Node × EqProof)) := {}
  deriving Inhabited

/-- A computation with the proof cache. -/
abbrev PCM := StateM ProofCache

instance : MonadRwCache PCM where
  modifyGetRw f := modifyGet fun pc =>
    -- (the cache taken out first, so that it is updated in place)
    let c := pc.rw
    let pc := { pc with rw := {} }
    let (a, c) := f c
    (a, { pc with rw := c })

instance : MonadLift RwS PCM where
  monadLift x := MonadRwCache.modifyGetRw x.run

/-- The certificate of the internal fact `lit` of strings, `(=> h lit)` by the
inference `id` from the premises `P` (`Strings.InferProofCons.prove`), made once. -/
def factProof (id : String) (P : Array Node) (lit : Node) : PCM (Option (Node × EqProof)) := do
  let F : Key := ⟨Node.mkNode .IMPLIES #[Strings.InferProofCons.premiseFormula P, lit]⟩
  if let some r := (← get).facts.get? (F, id) then return r
  let r ← Strings.InferProofCons.prove id P lit
  modify fun pc => { pc with facts := pc.facts.insert (F, id) r }
  return r

abbrev BuildM := StateT BuildState (ExceptT String PCM)

/-- Compose two argument proofs: `none` is the identity. -/
def composeArg : Option EqProof → Option EqProof → Option EqProof
  | none, q => q
  | p, none => p
  | some p, some q => some (.trans p q)

/-- The literals of `lits` that each subterm occurs in, the first. -/
def subtermOwners (lits : Array Node) : Std.HashMap Key Nat :=
  (subtermPaths lits).fold (fun m k p => m.insert k p.root) {}

/-- A path to `t` from the assumptions, adding the asserted literal it occurs
in if needed. -/
def pathTo (C : BuildCtx) (t : Node) : BuildM SubPath := do
  if let some p := (← get).paths.get? ⟨t⟩ then return p
  let some j := C.owner.get? ⟨t⟩ | throw "a congruence term is in no asserted literal"
  let lit := C.lits[j]!
  modify fun st =>
    let A := st.A.push lit
    { st with A, paths := subtermPaths A st.paths (A.size - 1) }
  let some p := (← get).paths.get? ⟨t⟩ | throw "a congruence term is not below its literal"
  return p

/-- The number of arguments of the application node `i` (its spine's length). -/
def spineDepth (ee : EqualityEngine) (i : Nat) : Nat := Id.run do
  let mut i := i
  let mut d := 0
  for _ in [0:ee.nodes.size] do
    match ee.apps[i]! with
    | some (f, _) =>
      i := f.a
      d := d + 1
    | none => break
  return d

/-- The term of a node: its label, but for a partial application of an
operator (which the engine labels by the whole) to two arguments or more, the
application to those. An n-ary operator has it as a term: `(* a b)` is the
prefix of `(* a b c)`, and the engine merges the two nodes by congruence. -/
def nodeTerm (ee : EqualityEngine) (i : Nat) : Node :=
  let t := ee.nodes[i]!
  match t with
  | .app (.kind k) cs =>
    -- (the spine of an equality is its sides', not its own)
    if k == .EQUAL || cs.size ≤ 2 then t else
    let d := spineDepth ee i
    if 2 ≤ d && d < cs.size then Node.mkNode k (cs.extract 0 d) else t
  | _ => t

/-- The associative operators that the engine curries: a prefix of their
arguments is a term, which may be merged with others. -/
def assocKind : Kind → Bool
  | .STRING_CONCAT | .MULT | .BITVECTOR_ADD | .BITVECTOR_MULT | .BITVECTOR_CONCAT => true
  | _ => false

mutual
  /-- A proof of `(nodes[t₁], nodes[t₂])`, or `none` if they are the same node;
  fails if the builder cannot justify an edge. -/
  partial def proveIds (C : BuildCtx) (t₁ t₂ : Nat) : BuildM (Option EqProof) := do
    if t₁ == t₂ then return none
    let cached := C.active.isEmpty
    if cached then
      if let some p := (← get).proofs.get? (t₁, t₂) then return some p
    let some path := findPath C.ee t₁ t₂ | throw "no path in the equality graph"
    let mut acc : Option EqProof := none
    for (cur, next, edge) in path do
      let p ← proveEdge C cur next edge
      acc := composeArg acc (some p)
    if cached then
      if let some p := acc then
        modify fun st => { st with proofs := st.proofs.insert (t₁, t₂) p }
    return acc

  /-- A proof of `(nodes[cur], nodes[next])` for one edge. -/
  partial def proveEdge (C : BuildCtx) (cur next : Nat) (edge : Edge) : BuildM EqProof := do
    let ee := C.ee
    let a := nodeTerm ee cur
    let b := nodeTerm ee next
    match edge.type with
    | .equality =>
      let asAssumption : Option EqProof := match C.index.get? ⟨edge.reason⟩ with
        | some i =>
          let (x, y) := EqProof.assumptionEq edge.reason
          if x == a && y == b then some (.assume i)
          else if x == b && y == a then some (.symm (.assume i))
          else none
        | none => match edge.reason with
          -- (an assumption with the sides swapped)
          | .app (.kind .EQUAL) #[l, r] => match C.index.get? ⟨Node.eqNode r l⟩ with
            | some i =>
              if r == a && l == b then some (.assume i)
              else if r == b && l == a then some (.symm (.assume i))
              else none
            | none => none
          | _ => none
      match asAssumption with
      | some p => return p
      | none =>
        -- an internal fact of a theory (whose explanation may be an assumption)
        let predicates (t v : Node) : List Node :=
          if v == Node.mkTrue then [t] else if v == Node.mkFalse then [Node.notNode t] else []
        let cands := [Node.eqNode a b, Node.eqNode b a] ++ predicates a b ++ predicates b a
        -- (the conclusion as an assumption: a fact that is also a literal)
        for conc in cands do
          if let some i := C.index.get? ⟨conc⟩ then
            let p : EqProof := .assume i
            let (x, y) := EqProof.assumptionEq conc
            if x == a && y == b then return p
            if x == b && y == a then return .symm p
        -- (the derivation that made the edge, in either orientation: its premises
        -- are the edge's reason; else any)
        let derivs := cands.flatMap fun conc =>
          (ee.dt.facts.getD ⟨conc⟩ [] ++ ee.sets.facts.getD ⟨conc⟩ [] ++
            ee.arrays.facts.getD ⟨conc⟩ [] ++ ee.strings.facts.getD ⟨conc⟩ []).map (conc, ·)
        let ordered := derivs.filter (·.2.2 == edge.reason) ++ derivs.filter (·.2.2 != edge.reason)
        if let some (conc, id, exp) := ordered.head? then
          let p ← proveFact C conc id exp
          let (x, y) := EqProof.assumptionEq conc
          if x == a && y == b then return p
          if x == b && y == a then return .symm p
        -- (not printing the reason: the message is mostly dropped, and a printed
        -- term grows with its tree size)
        throw "a reason is not an assumption"
    | .congruence =>
      -- a concatenation or a product, whose prefix (a partial application, which
      -- the engine has as the application to the prefix) was merged as a term
      let byPrefix (always : Bool) : BuildM (Option EqProof) :=
        match a, b with
        | .app (.kind k) cs, .app (.kind k') ds =>
          if k == k' && assocKind k then assocPrefix C cur next k cs ds always else pure none
        | _, _ => pure none
      if let some p ← byPrefix false then return p
      -- (a shorter prefix may be the one merged as a term: then the arguments
      -- are not equal in turn)
      let args ← try appArgs C cur next
        catch e => match ← byPrefix true with
          | some p => return p
          | none => throw e
      -- a term no asserted literal has (a theory's): its typing is checked
      match ← (try (some <$> pathTo C a) catch _ => pure none) with
      | some src => return .cong src args
      | none => return .congAt a args
    | .reflexivity =>
      let eqId := if cur == ee.trueId then next else cur
      let some (f, _) := ee.apps[eqId]! | throw "a reflexivity edge without an equality"
      let some p ← proveIds C f.a f.b | throw "a reflexivity of identical terms"
      let q := EqProof.eqTrue p
      return if cur == ee.trueId then .symm q else q
    | .constants =>
      -- an application whose arguments are equal to constants is its value: by
      -- congruence, then the rewriter
      let (t, v, tFirst) := if a.isConst then (b, a, false) else (a, b, true)
      let evaluated : BuildM (Option EqProof) := do
        let .app _ cs := t | return none
        if !v.isConst then return none
        let mut args : Array (Option EqProof) := #[]
        let mut ds : Array Node := #[]
        for c in cs do
          let some i := ee.nodeIds.get? ⟨c⟩ | return none
          let r := find ee i
          let rc := ee.nodes[r]!
          if !rc.isConst then return none
          args := args.push (← proveIds C i r)
          ds := ds.push rc
        let .app op _ := t | return none
        let t' := Node.app op ds
        if (← rewriteC t') != v then return none
        let p : EqProof ← if args.all (·.isNone) then rwEq t else pure (.trans (.congAt t args) (← rwEq t'))
        return some (if tFirst then p else .symm p)
      if let some p ← evaluated then return p
      -- an equality whose sides are equal to distinct constructor constants is
      -- false (`dt-cons-eq-clash`)
      let (e, eFirst) := if b == Node.mkFalse then (a, true) else (b, false)
      let .app (.kind .EQUAL) #[x, y] := e | throw "merges of evaluated constants are not supported"
      let some ix := ee.nodeIds.get? ⟨x⟩ | throw "a term is not in the engine"
      let some iy := ee.nodeIds.get? ⟨y⟩ | throw "a term is not in the engine"
      let cx := ee.nodes[find ee ix]!
      let cy := ee.nodes[find ee iy]!
      -- distinct values (strings, numbers): the rewriter evaluates the
      -- equality to `false`
      let values ← if cx.isConst && cy.isConst then
          pure ((← rewriteC (Node.eqNode cx cy)) == Node.mkFalse) else pure false
      if !values && ((DType.consApp? cx).isNone || (DType.consApp? cy).isNone) then
        throw "merges of evaluated constants are not supported"
      let px ← proveIds C ix (find ee ix)
      let py ← proveIds C iy (find ee iy)
      let eq := Node.eqNode cx cy
      let v ← if values then rwEq eq
        else
          let some r := byDtRewrite .consClash eq Node.mkFalse | throw "constructor terms do not clash"
          pure (EqProof.ofRw r)
      let p := if px.isNone && py.isNone then v else .trans (.congAt e #[px, py]) v
      return if eFirst then p else .symm p

  /-- A proof of `(nodes[cur], nodes[next])` for two applications of the
  associative operator `k` merged by congruence, when their prefixes are not
  merged argument by argument (or `always`): the prefixes as terms, by
  associativity (the rewriter). -/
  partial def assocPrefix (C : BuildCtx) (cur next : Nat) (k : Kind) (cs ds : Array Node)
      (always : Bool) : BuildM (Option EqProof) := do
    let ee := C.ee
    let some (f₁, _) := ee.apps[cur]! | return none
    let some (f₂, _) := ee.apps[next]! | return none
    if f₁.a == f₂.a || cs.size < 2 || ds.size < 2 then return none
    if cs.size < 3 && ds.size < 3 then return none
    -- (both prefixes congruent argument by argument: the usual case)
    let byArgs ← if always || cs.size != ds.size then pure false else do
      let some path := findPath ee f₁.a f₂.a | pure false
      pure (path.all fun (_, _, e) => match e.type with | .congruence => true | _ => false)
    if byArgs then return none
    if cs.size < 3 || ds.size < 3 then return none
    let pre₁ := nodeTerm ee f₁.a
    let pre₂ := nodeTerm ee f₂.a
    let some q ← proveIds C f₁.a f₂.a | return none
    let last ← proveIds C f₁.b f₂.b
    let t₁ := Node.mkNode k #[pre₁, cs.back!]
    let t₂ := Node.mkNode k #[pre₂, ds.back!]
    let a := nodeTerm ee cur
    let b := nodeTerm ee next
    if (← rewriteC t₁) != (← rewriteC a) then return none
    if (← rewriteC t₂) != (← rewriteC b) then return none
    let p := EqProof.trans (← rwEq a) (.symm (← rwEq t₁))
    let p := EqProof.trans p (.congAt t₁ #[some q, last])
    return some (.trans p (.trans (← rwEq t₂) (.symm (← rwEq b))))

  /-- The argument proofs of two applications merged by one congruence edge. -/
  partial def appArgs (C : BuildCtx) (cur next : Nat) : BuildM (Array (Option EqProof)) := do
    let ee := C.ee
    let some (f₁, _) := ee.apps[cur]! | throw "a congruence edge without an application"
    let some (f₂, _) := ee.apps[next]! | throw "a congruence edge without an application"
    let last ← proveIds C f₁.b f₂.b
    match f₁.type with
    | .equality =>
      let first ← proveIds C f₁.a f₂.a
      return #[first, last]
    | _ =>
      let k := match nodeTerm ee cur with
        | .app (.kind _) cs => cs.size
        | _ => (children ee.nodes[cur]!).size
      let prefixArgs ← congArgs C f₁.a f₂.a (k - 1)
      return prefixArgs.push last

  /-- The argument proofs of two internal application nodes with `k` arguments
  that the engine merged, along the path between them. -/
  partial def congArgs (C : BuildCtx) (x y : Nat) (k : Nat) : BuildM (Array (Option EqProof)) := do
    if x == y then return Array.replicate k none
    if k == 0 then throw "different operators merged"
    let some path := findPath C.ee x y | throw "no path between applications"
    let mut acc : Array (Option EqProof) := Array.replicate k none
    for (cur, next, edge) in path do
      if edge.type != .congruence then throw "internal nodes merged other than by congruence"
      let some (f₁, _) := C.ee.apps[cur]! | throw "no application"
      let some (f₂, _) := C.ee.apps[next]! | throw "no application"
      let last ← proveIds C f₁.b f₂.b
      let pre ← congArgs C f₁.a f₂.a (k - 1)
      let step := pre.push last
      acc := (acc.zip step).map fun (p, q) => composeArg p q
    return acc

  /-- A proof of `(t₁, t₂)` for terms of the engine. -/
  partial def proveT (C : BuildCtx) (t₁ t₂ : Node) : BuildM (Option EqProof) := do
    if t₁ == t₂ then return none
    -- an assumption that states it (the premise of an internal fact, which the
    -- explanation has as a literal, as it was asserted: the path in the engine
    -- may have reasons that are not assumptions)
    let preds (t v : Node) : List Node :=
      if v == Node.mkTrue then [t] else if v == Node.mkFalse then [Node.notNode t] else []
    for L in [Node.eqNode t₁ t₂, Node.eqNode t₂ t₁] ++ preds t₁ t₂ ++ preds t₂ t₁ do
      if let some i := C.index.get? ⟨L⟩ then
        let (x, y) := EqProof.assumptionEq L
        if x == t₁ && y == t₂ then return some (.assume i)
        if x == t₂ && y == t₁ then return some (.symm (.assume i))
    let ids := (C.ee.nodeIds.get? ⟨t₁⟩).bind fun i₁ => (C.ee.nodeIds.get? ⟨t₂⟩).map (i₁, ·)
    match ids with
    | some (i₁, i₂) =>
      if EE.find C.ee i₁ == EE.find C.ee i₂ then return ← proveIds C i₁ i₂
      byComponents C t₁ t₂
    | none => byComponents C t₁ t₂

  /-- Two concatenations of the same length whose components are equal in
  turn, by congruence (as cvc5 explains the equality of two normal forms). -/
  partial def byComponents (C : BuildCtx) (t₁ t₂ : Node) : BuildM (Option EqProof) := do
    let .app (.kind .STRING_CONCAT) cs := t₁ | throw "no path in the equality graph"
    let .app (.kind .STRING_CONCAT) ds := t₂ | throw "no path in the equality graph"
    if cs.size != ds.size then throw "no path in the equality graph"
    let mut args : Array (Option EqProof) := #[]
    for i in [0:cs.size] do
      args := args.push (← proveT C cs[i]! ds[i]!)
    if args.all Option.isNone then return none
    return some (.congAt t₁ args)

  /-- A proof of what the internal fact `conc` gives as an assumption, from its
  inference `id` and explanation `exp` (the datatypes theory's). -/
  partial def proveFact (C : BuildCtx) (conc : Node) (id : String) (exp : Node) : BuildM EqProof := do
    if C.active.contains conc then throw "an internal fact that its own premises need"
    let C := { C with active := conc :: C.active }
    -- `(c, true)` from the implication `(=> exp c)` that the rule `r` proves
    -- under the assumption `exp` (`Arrays.LemmaProof.underRule`), and the proof of
    -- `exp` in the engine: the implication with `exp` replaced by `true`,
    -- rewritten, is the rewrite of `c`
    let byRule (r : Arrays.LemmaProof.Rule) : BuildM EqProof := do
      let some pL := Arrays.LemmaProof.underRule exp conc r | throw s!"an internal fact of {id} without a proof"
      let L := Node.mkNode .IMPLIES #[exp, conc]
      let ph ← proveLitTrue C exp
      let t := Node.mkNode .IMPLIES #[Node.mkTrue, conc]
      if (← rewriteC t) != (← rewriteC conc) then throw s!"an internal fact of {id} the rewriter does not decide"
      -- `(t, true)`, then `(rewrite t, true)`, then `(conc, true)`
      let tTrue : EqProof := .trans (.symm (.congAt L #[some ph, none])) pL
      return .fromTrue (.trans (← rwEq conc) (.trans (.symm (← rwEq t)) tTrue))
    -- `(conc, true)` by rewriting (`MACRO_SR_PRED_INTRO`)
    let byRewrite : BuildM EqProof := do
      if (← rewriteC conc) != Node.mkTrue then throw s!"an internal fact of {id} the rewriter does not prove"
      return .fromTrue (← rwEq conc)
    match id with
    | "ARRAYS_READ_OVER_WRITE_1" =>
      -- `(= (select (store a i e) i) e)`
      let some p := Arrays.LemmaProof.row1 conc | throw "a read over a write without a proof"
      return p
    | "ARRAYS_EQ_TAUTOLOGY" => byRewrite
    | "ARRAYS_READ_OVER_WRITE" =>
      -- `(= (select (store a i e) j) (select a j))` from `(not (= i j))`, or by
      -- rewriting when the indices are distinct constants
      if exp == Node.mkTrue then byRewrite else byRule .row
    | "ARRAYS_READ_OVER_WRITE_CONTRA" =>
      -- `(= j i)` from `(not (= (select (store a i e) j) (select a j)))`
      if exp == Node.mkTrue then byRewrite else byRule .rowContra
    | "ARRAYS_EXT" =>
      -- `(not (= (select a k) (select b k)))` from `(not (= a b))`
      byRule .ext
    | "DATATYPES_UNIF" =>
      -- `(= c₁ c₂)` and `dt-cons-eq` give the equalities of the arguments
      let .app (.kind .EQUAL) #[c₁, c₂] := exp | throw "a unification without an equality"
      let some (_, _, as) := DType.consApp? c₁ | throw "a unification of a non-constructor"
      let some (_, _, bs) := DType.consApp? c₂ | throw "a unification of a non-constructor"
      let eqs := (as.zip bs).map fun (a, b) => Node.eqNode a b
      let B := if eqs.size == 1 then eqs[0]! else .app (.kind .AND) eqs
      let some r := byDtRewrite .consEq exp B | throw "constructor equality does not match its fields"
      let v := EqProof.ofRw r
      let some p ← proveT C c₁ c₂ | throw "a unification of identical terms"
      let q := EqProof.trans (.symm v) (.eqTrue p)
      if eqs.size == 1 then return .fromTrue q
      let some k := eqs.findIdx? (· == conc) | throw "a unification without its equality"
      return .fromTrue (.andElim k q)
    | "DATATYPES_COLLAPSE_SEL" =>
      -- the selector of a term equal to a constructor term is its argument
      let .app (.kind .EQUAL) #[s, r] := conc | throw "a collapse without an equality"
      let some (T, i, j, s₀) := DType.selApp? s | throw "a collapse of a non-selector"
      let .app (.kind .EQUAL) #[_, c] := exp | throw "a collapse without its explanation"
      let some (_, _, cs) := DType.consApp? c | throw "a collapse without a constructor"
      if cs[j]? != some r then throw "a collapse to another term"
      let selc := DType.mkSel T i j c
      let some collapsed := byDtRewrite .collapseSelector selc r | throw "selector does not match its constructor"
      let v := EqProof.ofRw collapsed
      match ← proveT C s₀ c with
      | some p => return .trans (.congAt s #[some p]) v
      | none => return v
    | "DATATYPES_INST" =>
      -- a tester and `dt-inst`
      if exp == Node.mkTrue then
        -- a constructor term and the instantiation of its skolem
        let some p := Datatypes.LemmaProof.prove id conc | throw "an instantiation of a constructor term is not supported"
        return .fromTrue p
      let some v := Datatypes.LemmaProof.testerInst exp conc | throw "invalid tester instantiation"
      let some p ← proveT C exp Node.mkTrue | throw "a tester that is true"
      return .fromTrue (.trans (.symm v) p)
    | "DATATYPES_SPLIT" =>
      -- the tester of the only constructor
      let some r := DatatypesRewriter.byDtTester false conc Node.mkTrue | throw "tester needs one constructor"
      return EqProof.ofRw r
    | "DATATYPES_LABEL_EXH" =>
      -- the split of the term, and the other testers false
      let some (k, targ) := DType.isTester? conc | throw "an exhaustion without a tester"
      let some T := DType.dtType? targ | throw "an exhaustion of a non-datatype"
      let parts := match exp with
        | .app (.kind .AND) ps => ps
        | e => #[e]
      let split := DType.mkSplit targ T
      let .app (.kind .OR) ls := split | throw "an exhaustion of one constructor"
      let some v := Datatypes.LemmaProof.split targ split | throw "invalid constructor case split"
      let mut qs : Array EqProof := #[]
      for i in [0:ls.size] do
        if i == k then continue
        -- the label `(not (is-Cᵢ x))`, with `x` equal to `targ`
        let lab? := parts.find? fun l => match l with
          | .app (.kind .NOT) #[a] => (DType.isTester? a).map (·.1) == some i
          | _ => false
        let some (.app (.kind .NOT) #[a]) := lab? | throw "an exhaustion without a label"
        let some (_, x) := DType.isTester? a | throw "a label without a tester"
        let some pa ← proveT C a Node.mkFalse | throw "a label that is false"
        match ← proveT C x targ with
        | some e => qs := qs.push (.trans (.symm (.congAt a #[some e])) pa)
        | none => qs := qs.push pa
      return .orElim k v qs.toList
    | "SETS_SINGLETON_EQ" =>
      -- `{x} = {y}`: `x` is in `{x}`, so in `{y}`, which is `(= x y)`
      let .app (.kind .EQUAL) #[s₁@(.app (.kind .SET_SINGLETON) #[x]), s₂] := exp
        | throw "a singleton equality without singletons"
      let some p ← proveT C s₁ s₂ | throw "a singleton equality of identical terms"
      let m₁ := Node.mkNode .SET_MEMBER #[x, s₁]
      let m₂ := Node.mkNode .SET_MEMBER #[x, s₂]
      if (← rewriteC m₁) != Node.mkTrue then
        throw "a singleton equality the rewriter does not decide"
      if (← rewriteC conc) != (← rewriteC m₂) then
        throw "a singleton equality the rewriter does not decide"
      let t : EqProof := .trans (← rwEq conc) (.trans (.symm (← rwEq m₂)) (.trans (.symm (.congAt m₁ #[none, some p])) (← rwEq m₁)))
      return .fromTrue t
    | "SETS_MEM_EQ" | "SETS_EQ_MEM" =>
      -- `(set.member x s)` with `s` equal to `{e}`: `(set.member x {e})`, which is
      -- `(= x e)`
      let parts := match exp with
        | .app (.kind .AND) ps => ps
        | e => #[e]
      let some atom := parts.find? fun l => match l with | .app (.kind .SET_MEMBER) _ => true | _ => false
        | throw "a membership fact without its membership"
      let .app (.kind .SET_MEMBER) #[x, s] := atom | throw "a membership fact without its membership"
      let some (.app (.kind .EQUAL) #[_, sg]) := parts.find? fun l => match l with
          | .app (.kind .EQUAL) _ => true
          | _ => false
        | throw "a membership fact without its singleton"
      let some pa ← proveT C atom Node.mkTrue | throw "a membership that is true"
      let m' := Node.mkNode .SET_MEMBER #[x, sg]
      if (← rewriteC conc) != (← rewriteC m') then throw "a membership fact the rewriter does not decide"
      let q : EqProof := match ← proveT C s sg with
        | some ps => .trans (.symm (.congAt atom #[none, some ps])) pa
        | none => pa
      return .fromTrue (.trans (← rwEq conc) (.trans (.symm (← rwEq m')) q))
    | _ =>
      if id.startsWith "STRINGS_" then
        -- a core inference of strings: its premises from the engine, and its
        -- certificate (`Telos/Solver/Theory/Strings/InferProofCons.lean`)
        let P := match exp with
          | .app (.kind .AND) ps => ps
          | e => if e == Node.mkTrue then #[] else #[e]
        let P := P.filter (· != Node.mkTrue)
        let ps ← P.mapM (proveLitTrue C)
        if !Strings.InferProofCons.provable id P then throw s!"an internal fact of {id} without a proof"
        let F := Node.mkNode .IMPLIES #[Strings.InferProofCons.premiseFormula P, conc]
        let proof : Option (Node × EqProof) ← match (C.ee.strings.factProofs.getD ⟨F⟩ []).find? (·.1 == id) with
          -- (a hole, filled if the clause is used: `fillHoles`)
          | some (_, P', lit') =>
            if C.holes then pure (some (F, .hole F))
            else factProof id P' lit'
          | none => factProof id P conc
        let some q ← Strings.InferProofCons.proveFromProof proof P ps | throw s!"an internal fact of {id} without a proof"
        return .fromTrue q
      throw s!"an internal fact of {id} is not supported"

  /-- A proof of `(l, true)` for a literal `l` that the engine entails. -/
  partial def proveLitTrue (C : BuildCtx) (l : Node) : BuildM EqProof := do
    -- `((not x), true)` from `(x, false)`
    let notTrue (x : Node) (p : EqProof) : EqProof :=
      .trans (.congAt (Node.notNode x) #[some p]) (.rw (Node.notNode Node.mkFalse))
    -- an assumption (in either orientation): the engine may know it otherwise
    if let some i := C.index.get? ⟨l⟩ then
      match l with
      | .app (.kind .NOT) #[x] => return notTrue x (.assume i)
      | .app (.kind .EQUAL) #[_, _] => return .eqTrue (.assume i)
      | _ => return .assume i
    if let .app (.kind .EQUAL) #[a, b] := l then
      if let some i := C.index.get? ⟨Node.eqNode b a⟩ then return .eqTrue (.symm (.assume i))
    match l with
    | .app (.kind .NOT) #[e@(.app (.kind .EQUAL) #[a, b])] =>
      let p ← try proveDiseq C a b catch _ => do
        let some p ← proveT C e Node.mkFalse | throw "a disequality that is false"
        pure p
      return notTrue e p
    | .app (.kind .EQUAL) #[a, b] =>
      match ← proveT C a b with
      | some p => return .eqTrue p
      | none => return .rw (Node.eqNode a a)
    | .app (.kind .NOT) #[x] =>
      let some p ← proveT C x Node.mkFalse | throw "a literal that is false"
      return notTrue x p
    | x =>
      let some p ← proveT C x Node.mkTrue | throw "a literal that is true"
      return p

  /-- A proof of `((= a b), false)`, from the reasons of the propagated
  disequality of `a` and `b`. Only a disequality propagated by a trigger (whose
  reason is the merge of the equality with `false`) is supported, in either
  orientation (by `rw`, the two having the same rewrite). -/
  partial def proveDiseq (C : BuildCtx) (a b : Node) : BuildM EqProof := do
    let some i := C.ee.nodeIds.get? ⟨a⟩ | throw "a term is not in the engine"
    let some j := C.ee.nodeIds.get? ⟨b⟩ | throw "a term is not in the engine"
    let some (lo, hi) := C.ee.diseqReasons.get? (i, j) | throw "no reasons for a disequality"
    if hi != lo + 1 then
      -- several reasons: `a` and `b` are equal to the sides of an equality
      -- merged with `false`; congruence, then that merge
      let side (s t : Node) : BuildM (Option EqProof) := do
        if s == t then return none
        let some i := C.ee.nodeIds.get? ⟨s⟩ | throw "a term is not in the engine"
        let some j := C.ee.nodeIds.get? ⟨t⟩ | throw "a term is not in the engine"
        proveIds C i j
      let some k := (List.range (hi - lo)).find? fun k => (C.ee.deducedReasons[lo + k]!).2 == C.ee.falseId
        | do
          -- no merge with false: the reasons are `a` and `b` equal to distinct
          -- constants (`(a, c₁)`, `(b, c₂)`), whose equality the rewriter
          -- evaluates to false
          let pairs := (List.range (hi - lo)).map fun k => C.ee.deducedReasons[lo + k]!
          let some i := C.ee.nodeIds.get? ⟨a⟩ | throw "a term is not in the engine"
          let some j := C.ee.nodeIds.get? ⟨b⟩ | throw "a term is not in the engine"
          let constOf (t : Nat) : Option (Nat × Nat) :=
            pairs.findSome? fun (u, v) =>
              if u == t && C.ee.nodes[v]!.isConst then some (u, v)
              else if v == t && C.ee.nodes[u]!.isConst then some (v, u) else none
          let some (_, ia) := constOf i | throw "a disequality without a merge with false"
          let some (_, ib) := constOf j | throw "a disequality without a merge with false"
          let ec := Node.eqNode C.ee.nodes[ia]! C.ee.nodes[ib]!
          if (← rewriteC ec) != Node.mkFalse then throw "a disequality of constants the rewriter does not decide"
          let pa ← proveIds C i ia
          let pb ← proveIds C j ib
          return .trans (.congAt (Node.eqNode a b) #[pa, pb]) (← rwEq ec)
      let (x, _) := C.ee.deducedReasons[lo + k]!
      let some p ← proveIds C x C.ee.falseId | throw "an empty disequality reason"
      let .app (.kind .EQUAL) #[l, r] := C.ee.nodes[x]! | throw "a disequality reason that is not an equality"
      let e := Node.eqNode a b
      return ← try
          let pa ← side a l
          let pb ← side b r
          pure (EqProof.trans (.congAt e #[pa, pb]) p)
        catch _ => do
          let pa ← side a r
          let pb ← side b l
          let e' := Node.eqNode r l
          if (← rewriteC e') != (← rewriteC (Node.eqNode l r)) then throw "a disequality reason for the other orientation"
          pure (.trans (.congAt e #[pa, pb]) (.trans (← rwEq e') (.trans (.symm (← rwEq (Node.eqNode l r))) p)))
    let (x, y) := C.ee.deducedReasons[lo]!
    if y != C.ee.falseId then throw "a disequality reason is not a merge with false"
    let some p ← proveIds C x y | throw "an empty disequality reason"
    let e := Node.eqNode a b
    if C.ee.nodes[x]! == e then return p
    -- the other orientation: the two equalities have the same rewrite
    let e' := C.ee.nodes[x]!
    -- (rewritten only for the other orientation)
    if e' == Node.eqNode b a then
      if (← rewriteC e) == (← rewriteC e') then
        return .trans (← rwEq e) (.trans (.symm (← rwEq e')) p)
    throw "a disequality reason for the other orientation"


  /-- The arguments of a term, as the builder counts them. -/
  partial def children : Node → Array Node
    | .app _ cs => cs
    | _ => #[]
end

/-- The builder's context for the assumptions `A`, the explanation, among the
asserted literals `lits`. -/
def buildCtx (ee : EqualityEngine) (A : Array Node) (lits : Array Node) : BuildCtx :=
  { ee, index := A.zipIdx.foldl (fun m (l, i) => if m.contains ⟨l⟩ then m else m.insert ⟨l⟩ i) {},
    lits, owner := subtermOwners lits }

/-- Run the builder from the assumptions `A`: the assumptions it ends with. -/
def build (A : Array Node) (x : BuildM EqProof) : PCM (Except String (Array Node × EqProof)) := do
  match ← (x.run { A, paths := subtermPaths A }).run with
  | .ok (p, st) => return .ok (st.A, p)
  | .error e => return .error e

/-- A proof of `(t₁, t₂)` for terms of the engine. -/
def proveTerms (C : BuildCtx) (t₁ t₂ : Node) : BuildM EqProof := do
  let some i₁ := C.ee.nodeIds.get? ⟨t₁⟩ | throw "a term is not in the engine"
  let some i₂ := C.ee.nodeIds.get? ⟨t₂⟩ | throw "a term is not in the engine"
  let some p ← proveIds C i₁ i₂ | throw "identical terms"
  return p


mutual
/-- Fill the holes of a proof (`BuildCtx.holes`) with the certificates of the
internal facts: none if one has no proof. -/
def fillHoles (proofs : Std.HashMap Key (List (String × Array Node × Node))) :
    EqProof → OptionT PCM EqProof
  | .hole F => do
    for (id, P, lit) in proofs.getD ⟨F⟩ [] do
      if let some c ← OptionT.lift (factProof id P lit) then return c.2
    failure
  | .symm p => .symm <$> fillHoles proofs p
  | .trans p q => do return .trans (← fillHoles proofs p) (← fillHoles proofs q)
  | .cong src args => do return .cong src (← fillArgs proofs args.toList).toArray
  | .eqTrue p => .eqTrue <$> fillHoles proofs p
  | .fromTrue p => .fromTrue <$> fillHoles proofs p
  | .andElim i p => .andElim i <$> fillHoles proofs p
  | .multAbs plan qs => do return .multAbs plan (← fillList proofs qs)
  | .orElim k p qs => do return .orElim k (← fillHoles proofs p) (← fillList proofs qs)
  | .congAt t args => do return .congAt t (← fillArgs proofs args.toList).toArray
  | p => pure p

def fillArgs (proofs : Std.HashMap Key (List (String × Array Node × Node))) :
    List (Option EqProof) → OptionT PCM (List (Option EqProof))
  | [] => pure []
  | none :: l => do return none :: (← fillArgs proofs l)
  | some p :: l => do return some (← fillHoles proofs p) :: (← fillArgs proofs l)

def fillList (proofs : Std.HashMap Key (List (String × Array Node × Node))) :
    List EqProof → OptionT PCM (List EqProof)
  | [] => pure []
  | p :: l => do return (← fillHoles proofs p) :: (← fillList proofs l)
end

/-- A certificate that a literal `lit`, explained by `E`, and the assumption
`neg` that makes it false are contradictory: assumptions (`E`, `neg`, and the
literals added by `pathTo`) and a proof of `(true, false)` from them. -/
def conflictOfPropagation (ee : EqualityEngine) (lits : Array Node) (E : Array Node) (lit neg : Node)
    (holes : Bool := false) : PCM (Except String (Array Node × EqProof)) :=
  -- the premises of internal facts reach other asserted literals; the
  -- explanation's reasons that are internal facts are not assumptions
  let noFacts := ee.dt.facts.isEmpty && ee.sets.facts.isEmpty && ee.arrays.facts.isEmpty &&
    ee.strings.facts.isEmpty
  let E := if noFacts then E else E.filter lits.contains
  let A := E.push neg
  let A := if noFacts then A else A ++ lits.filter (fun l => !A.contains l)
  let C := { buildCtx ee A lits with holes }
  let n := E.size
  build A do
    match lit with
    | .app (.kind .NOT) #[.app (.kind .EQUAL) #[a, b]] =>
      -- the asserted (= a b), against the disequality
      let d ← proveDiseq C a b
      return EqProof.trans (.symm (.eqTrue (.assume n))) d
    | .app (.kind .NOT) #[x] =>
      -- x is asserted, and propagated false
      let q ← proveTerms C x Node.mkFalse
      return EqProof.trans (.symm (.assume n)) q
    | .app (.kind .EQUAL) #[a, b] =>
      let q ← proveTerms C a b
      return EqProof.trans (.symm (.eqTrue q)) (.assume n)
    | x =>
      let q ← proveTerms C x Node.mkTrue
      return EqProof.trans (.symm q) (.assume n)

/-- A certificate of the conflict of a merge of the constants `t₁` and `t₂`
(`true` and `false`), or of other terms whose equality rewrites to `false`,
explained by `E`. -/
def conflictOfConstants (ee : EqualityEngine) (lits : Array Node) (E : Array Node) (t₁ t₂ : Node) :
    PCM (Except String (Array Node × EqProof)) :=
  let C := buildCtx ee E lits
  build E do
    let p ← match t₁ with
      -- (an equality that is false: from a disequality of terms equal to its sides)
      | .app (.kind .EQUAL) #[a, b] =>
        if t₂ == Node.mkFalse then
          try proveTerms C t₁ t₂ catch _ => proveDiseq C a b
        else proveTerms C t₁ t₂
      | _ => proveTerms C t₁ t₂
    if t₁ == Node.mkTrue && t₂ == Node.mkFalse then return p
    if t₁ == Node.mkFalse && t₂ == Node.mkTrue then return .symm p
    -- distinct values (strings, numbers): the rewriter evaluates their
    -- equality to `false`
    let e := Node.eqNode t₁ t₂
    if (← rewriteC e) == Node.mkFalse then
      return .trans (.symm (.eqTrue p)) (← rwEq e)
    throw "a merge of constants that are not distinct values"

/-- A proof of `(true, false)` from a proof `p` of `(x, b)` and one `q` of
`(x, c)`, for distinct Boolean constants `b` and `c`. -/
def contra (b : Bool) (p q : EqProof) : EqProof :=
  if b then .trans (.symm p) q else .trans (.symm q) p

/-- Lift the equality for a cycle's child through one constructor, recording
the path in the rebuilt term. The theory numbers tuple fields from the left,
while congruence and the certificate follow the nested binary tuple nodes. -/
private def liftCycle (cons : Node) (i : Nat) (t : Node) (p : Option EqProof) (path : List Nat) :
    Option (Node × Option EqProof × List Nat) := do
  let .app op cs := cons | none
  let (j, t, p, path) ← match op, i with
    | .kind .TUPLE, k + 1 => do
      let (u, q, js) ← liftCycle (← cs[1]?) k t p path
      pure (1, u, q, js)
    | _, _ => pure (i, t, p, path)
  if h : j < cs.size then
    let q := p.map fun e =>
      EqProof.congAt cons ((Array.replicate cs.size none).set j (some e) (by simpa using h))
    some (.app op (cs.set j t), q, j :: path)
  else none

/-- A certificate of a conflict of the theory of datatypes, from the asserted
literals `lits` (its assumptions). -/
def conflictOfDt (ee : EqualityEngine) (lits : Array Node) (cf : Datatypes.Conflict) :
    PCM (Except String (Array Node × EqProof)) :=
  let C := buildCtx ee lits lits
  build lits do
    let litProof (l : Node) : BuildM (Node × Bool × EqProof) := do
      let (atom, pol) := match l with
        | .app (.kind .NOT) #[a] => (a, false)
        | a => (a, true)
      let some p ← proveT C atom (Node.mkBool pol) | throw "a literal that is a constant"
      return (atom, pol, p)
    match cf.id with
    | "DATATYPES_CLASH_CONFLICT" =>
      let some e := cf.conf[0]? | throw "a clash without an equality"
      let .app (.kind .EQUAL) #[c₁, c₂] := e | throw "a clash without an equality"
      let some p ← proveT C c₁ c₂ | throw "a clash of identical terms"
      let some r := byDtRewrite .consClash e Node.mkFalse | throw "constructor terms do not clash"
      return .trans (.symm (.eqTrue p)) (EqProof.ofRw r)
    | "DATATYPES_TESTER_CONFLICT" =>
      -- a tester of a term equal to a constructor term
      let some t := cf.conf[0]? | throw "a tester conflict without a tester"
      let some eq := cf.conf[1]? | throw "a tester conflict without an equality"
      let .app (.kind .EQUAL) #[x, c] := eq | throw "a tester conflict without an equality"
      let (atom, pol, p) ← litProof t
      let some (idx, _) := DType.isTester? atom | throw "a tester conflict without a tester"
      let some (T, ci, _) := DType.consApp? c | throw "a tester conflict without a constructor"
      let b := ci == idx
      if b == pol then throw "a tester conflict that is not one"
      let tc := DType.mkTester c T idx
      let some r := byDtRewrite .collapseTester tc (Node.mkBool b) | throw "tester does not match its constructor"
      let v := EqProof.ofRw r
      let q := match ← proveT C x c with
        | some e => EqProof.trans (.congAt atom #[some e]) v
        | none => v
      return contra pol p q
    | "DATATYPES_TESTER_MERGE_CONFLICT" =>
      let some l₁ := cf.conf[0]? | throw "a tester conflict without testers"
      let some l₂ := cf.conf[1]? | throw "a tester conflict without testers"
      let (a₁, p₁, q₁) ← litProof l₁
      let (a₂, p₂, q₂) ← litProof l₂
      let some (i₁, x₁) := DType.isTester? a₁ | throw "a tester conflict without testers"
      let some (i₂, x₂) := DType.isTester? a₂ | throw "a tester conflict without testers"
      let e ← proveT C x₂ x₁
      if i₁ == i₂ then
        -- the same tester, with both values
        if p₁ == p₂ then throw "a tester conflict that is not one"
        let c := match e with
          | some e => EqProof.congAt a₂ #[some e]
          | none => EqProof.assume 0
        let q₂' := match e with
          | some _ => EqProof.trans (.symm c) q₂
          | none => q₂
        return contra p₁ q₁ q₂'
      -- two testers of different constructors, both true: instantiate the first
      if !p₁ || !p₂ then throw "a tester conflict that is not one"
      let some T := DType.dtType? x₁ | throw "a tester of a non-datatype"
      let I := DType.getInstCons x₁ T i₁
      let some v := Datatypes.LemmaProof.testerInst a₁ (Node.eqNode x₁ I) | throw "invalid tester instantiation"
      let xI := EqProof.fromTrue (.trans (.symm v) q₁)
      let e₂ := match e with
        | some e => EqProof.trans e xI
        | none => xI
      let tI := DType.mkTester I T i₂
      let some r := byDtRewrite .collapseTester tI Node.mkFalse | throw "tester does not match its constructor"
      let vC := EqProof.ofRw r
      return contra true q₂ (.trans (.congAt a₂ #[some e₂]) vC)
    | "DATATYPES_CYCLE" =>
      -- the term equal to a constructor term in which it occurs
      let some (on, _, _) := cf.cycle.back? | throw "a cycle without its path"
      let some (_, consIn, iIn) := cf.cycle[0]? | throw "a cycle without its path"
      let some cIn := DType.consArgs consIn |>.bind (·[iIn]?) | throw "a cycle without its child"
      -- from the inside: a proof of `(child, Tⱼ)`
      let mut T := on
      let mut P : Option EqProof ← proveT C cIn on
      let mut path := []
      for (n, cons, i) in cf.cycle do
        let some (T', Q, path') := liftCycle cons i T P path | throw "invalid cycle edge"
        P := composeArg (← proveT C n cons) Q
        T := T'
        path := path'
      let some P0 := P | throw "a cycle of a term with itself"
      let some r := byDtRewrite (.cycle path) (Node.eqNode on T) Node.mkFalse
        | throw "invalid datatype cycle"
      return .trans (.symm (.eqTrue P0)) (EqProof.ofRw r)
    | id => throw s!"a conflict of {id} is not supported"

/-- A certificate of a conflict of the theory of sets, `conf` sent with the
identifier `id` (`Telos/Solver/Theory/Sets/TheorySetsPrivate.lean`), from the literals `lits`. In
each, a membership is true of a set equal to one in which the rewriter decides
it false: `{x}` equal to the empty set (`SETS_EQ_CONFLICT`); a member of a set
equal to the empty set (`SETS_MEM_EQ_CONFLICT`, `SETS_EQ_MEM_CONFLICT`); a
member of a set whose membership rewrites to `false` (`SETS_DOWN_CLOSURE`). -/
def conflictOfSets (ee : EqualityEngine) (lits : Array Node) (id : String) (conf : Node) :
    PCM (Except String (Array Node × EqProof)) :=
  let C := buildCtx ee lits lits
  build lits do
    let parts := match conf with
      | .app (.kind .AND) ps => ps
      | e => #[e]
    -- `(set.member x s)` true, `s` equal to `t`, and `(set.member x t)` false
    let memberConflict (atom t : Node) (pa : EqProof) : BuildM EqProof := do
      let .app (.kind .SET_MEMBER) #[x, s] := atom | throw "a conflict without a membership"
      let m' := Node.mkNode .SET_MEMBER #[x, t]
      if (← rewriteC m') != Node.mkFalse then throw "a conflict the rewriter does not decide"
      let q : EqProof := match ← proveT C s t with
        | some ps => .trans (.symm (.congAt atom #[none, some ps])) pa
        | none => pa
      return .trans (.symm q) (← rwEq m')
    match id with
    | "SETS_EQ_CONFLICT" =>
      let .app (.kind .EQUAL) #[a, b] := conf | throw "a conflict without an equality"
      let (sg, e) := match a with
        | .app (.kind .SET_SINGLETON) _ => (a, b)
        | _ => (b, a)
      let .app (.kind .SET_SINGLETON) #[x] := sg | throw "a conflict without a singleton"
      let atom := Node.mkNode .SET_MEMBER #[x, sg]
      if (← rewriteC atom) != Node.mkTrue then throw "a conflict the rewriter does not decide"
      memberConflict atom e (← rwEq atom)
    | "SETS_MEM_EQ_CONFLICT" | "SETS_EQ_MEM_CONFLICT" | "SETS_DOWN_CLOSURE" =>
      let some atom := parts.find? fun l => match l with | .app (.kind .SET_MEMBER) _ => true | _ => false
        | throw "a conflict without a membership"
      let some (.app (.kind .EQUAL) #[_, t]) := parts.find? fun l => match l with
          | .app (.kind .EQUAL) _ => true
          | _ => false
        | throw "a conflict without an equality"
      let some pa ← proveT C atom Node.mkTrue | throw "a membership that is true"
      memberConflict atom t pa
    | id => throw s!"a conflict of {id} is not supported"

/-- A proof of `(true, false)` from the `distinct` `d`, at the path `src` (`pd`
proves `(d, true)`), and a proof `e` of `(a, b)`, for members `a` and `b` of
`d`: by congruence, `d` is equal to `d` with `b` in place of `a`, in which `b`
repeats, so that it is `false` (`distinctDup`). (cvc5's
`DistinctProofGenerator::getConflictProof`.) -/
def distinctRefutation (d : Node) (src : SubPath) (pd : EqProof) (a b : Node) (e : EqProof) :
    Except String EqProof := do
  let .app (.kind .DISTINCT) cs := d | throw "a conflict of a distinct without one"
  let some i := cs.findIdx? (· == a) | throw "a member of a distinct that is not one"
  let some j := cs.findIdx? (· == b) | throw "a member of a distinct that is not one"
  if i == j then throw "a conflict of a member of a distinct with itself"
  let args : Array (Option EqProof) := (Array.replicate cs.size none).set! i (some e)
  let some r := distinctDup (.app (.kind .DISTINCT) (cs.set! i b)) (min i j) (max i j)
    | throw "a distinct without a repeated member"
  return .trans (.symm pd) (.trans (.cong src args) (EqProof.ofRw r))

/-- A certificate of the conflict `UF_DISTINCT_DEQ` of the asserted `distinct`
`d` whose members `a` and `b` are equal in the engine, from the asserted
literals `lits` (its assumptions). -/
def conflictOfDistinct (ee : EqualityEngine) (lits : Array Node) (a b d : Node) :
    PCM (Except String (Array Node × EqProof)) :=
  let C := buildCtx ee lits lits
  build lits do
    let some iD := lits.findIdx? (· == d) | throw "the distinct of a conflict is not an assumption"
    let e ← proveTerms C a b
    match distinctRefutation d ⟨iD, []⟩ (.assume iD) a b e with
    | .ok p => return p
    | .error msg => throw msg

/-- The certificate of the lemma `UF_DISTINCT_DEQ_MODEL`, `(not (and (= a b)
d))`, as the SAT solver gets it, `lemF`: `(not (and E d))`, with `E` the
equality rewritten in the order `o` (and oriented). Its clause is the negation
of `E` and `d`, which are refuted as in a conflict (`SatProof.Just.theory`). -/
def distinctModelCert (lemF : Node) (a b d : Node) (o : NodeOrder) : Option (Array Node × EqProof) := do
  let .app (.kind .NOT) #[.app (.kind .AND) A] := lemF | none
  if A.size != 2 then none
  let iD ← A.findIdx? (· == d)
  let iE := 1 - iD
  let eq := Node.eqNode a b
  -- `(a, b)` from `E`: as it is, flipped, or by its rewrite
  let candidates : List EqProof :=
    [.assume iE, .symm (.assume iE),
     .fromTrue (.trans (.rw eq) (.eqTrue (.assume iE))),
     .fromTrue (.trans (.rwAt o eq) (.eqTrue (.assume iE)))]
  let e ← candidates.find? fun p => EqProof.check A p == some (a, b)
  let p ← (distinctRefutation d ⟨iD, []⟩ (.assume iD) a b e).toOption
  some (A, p)

/-- A proof of `(lem, true)` for the lemma `UF_NOT_DISTINCT_ELIM`, `lem = (=> B
d)` with `B` the `distinct` `d` blasted: congruence with `(d, B)`
(`distinctElim`) gives `(=> B B)`, which `scope` proves. -/
def notDistinctElimProof (lem : Node) : Option EqProof := do
  let .app (.kind .IMPLIES) #[B, d] := lem | none
  let r ← distinctElim d
  if r.1 != B then none
  let q ← LemmaProof.implies B B (.assume 0)
  some (.trans (.congAt lem #[none, some (EqProof.ofRw r)]) q)

/-- A certificate of a conflict of the theory of strings, from the asserted
literals `lits` (its assumptions): its premises from the engine, and the CPC
proof of its inference `id` (`Telos/Solver/Theory/Strings/InferProofCons.lean`). -/
def conflictOfStrings (ee : EqualityEngine) (lits : Array Node) (id : String) (premises : Array Node) :
    PCM (Except String (Array Node × EqProof)) :=
  let C := buildCtx ee lits lits
  build lits do
    let ps ← premises.mapM (proveLitTrue C)
    let some q ← Strings.InferProofCons.proveFrom id premises ps Node.mkFalse
      | throw s!"a conflict of {id} without a proof"
    -- `(false, true)`, as `(true, false)`
    return .symm q

/-- The formulas of the holes of a proof (`BuildCtx.holes`), as `fillHoles`
finds them. -/
partial def holesOf : EqProof → List Node → List Node
  | .hole F, acc => F :: acc
  | .symm p, acc | .eqTrue p, acc | .fromTrue p, acc | .andElim _ p, acc => holesOf p acc
  | .trans p q, acc => holesOf q (holesOf p acc)
  | .cong _ args, acc | .congAt _ args, acc =>
    args.foldl (fun a o => match o with | some p => holesOf p a | none => a) acc
  | .multAbs _ qs, acc => qs.foldl (fun a q => holesOf q a) acc
  | .orElim _ p qs, acc => qs.foldl (fun a q => holesOf q a) (holesOf p acc)
  | _, acc => acc

/-- The proofs of a lemma's premises from its explanation, with holes for the
internal facts of strings, and the (lazy) proofs of those facts. -/
abbrev PremiseProofs :=
  Array Node × Array Node × Array EqProof ×
    Std.HashMap Key (List (String × Array Node × Node))

/-- The part of `lemmaOfStrings` that needs the engine: the proofs of the
premises (but `true`) from the explanation, with the assumptions they use. It
is made when the lemma is sent, so that the engine is not kept (a copy of it
for each lemma, once it changes); it leaves holes for internal facts and
keeps the data needed to build their proofs on demand. The rest
(`lemmaOfStringsFrom`) is made when a refutation uses the lemma. -/
def lemmaPremiseProofs (ee : EqualityEngine) (lem : Node) (premises : Array Node) :
    PCM (Except String PremiseProofs) := ExceptT.run do
  let .app (.kind .IMPLIES) #[h, _] := lem | throw "a lemma without premises"
  let E := match h with
    | .app (.kind .AND) cs => cs
    | l => #[l]
  let C := { buildCtx ee E E with holes := true }
  let premises := premises.filter (· != Node.mkTrue)
  let (ps, st) ← (premises.mapM (proveLitTrue C)).run { A := E, paths := subtermPaths E }
  let facts := ee.strings.factProofs
  let H := (ps.foldl (fun a p => holesOf p a) []).foldl
    (fun m F => m.insert ⟨F⟩ (facts.getD ⟨F⟩ [])) {}
  return (st.A, premises, ps, H)

/-- `lemmaOfStrings` from the proofs of its premises (`lemmaPremiseProofs`). -/
def lemmaOfStringsFrom (lem : Node) (id : String) (pp : PremiseProofs) :
    PCM (Except String EqProof) := ExceptT.run do
  let .app (.kind .IMPLIES) #[h, conc] := lem | throw "a lemma without premises"
  let E := match h with
    | .app (.kind .AND) cs => cs
    | l => #[l]
  let (A, premises, ps, H) := pp
  let some ps ← (ps.mapM (fillHoles H)).run | throw "an internal fact without a proof"
  let some q ← Strings.InferProofCons.proveFrom id premises ps conc
    | throw s!"a lemma of {id} without a proof"
  if A.size != E.size then throw "an assumption that is not a premise"
  let some c ← Strings.InferProofCons.discharge E h conc q | throw "a lemma whose proof does not check"
  return c.2

/-- A proof of `(lem, true)` for the lemma `lem = (=> h conc)` of the theory of
strings, from the premises of its inference `id` before their explanation `h`:
the inference (`Strings.InferProofCons.prove`), and each premise from `h` in the engine,
under the assumption of `h`. -/
def lemmaOfStrings (ee : EqualityEngine) (lem : Node) (id : String) (premises : Array Node) :
    PCM (Except String EqProof) := do
  match ← lemmaPremiseProofs ee lem premises with
  | .ok pp => lemmaOfStringsFrom lem id pp
  | .error e => return .error e

end Telos.Solver.Uf.EE
