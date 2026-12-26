import Telos.Rewriter.Theory.Common
import Telos.Preprocess.Conjunctions
import Telos.Core.Node.Order

/-!
# The assertion pipeline

A port of cvc5's `AssertionPipeline` (`src/preprocessing/assertion_pipeline.cpp`),
the list of assertions that preprocessing passes transform.

The pipeline is one node: the conjunction of its assertions, `(and a₁ … aₙ)`, as
a certified rewrite (`Rw`) of the conjunction of the input assertions. A pass is
then a rewrite of the conjunction, made of CPC-checked steps (rewriting an
assertion is congruence below `and`; splitting a conjunction is `aci_norm`;
adding a lemma `L` is `aci_norm` to add a conjunct `true`, then a rewrite
`true → L`, `pushLemmas`; the reorganizations are semantic steps,
`SemProc.reorg`), and
the preprocessed assertions are equivalent to the input ones by the theorem that
covers every certified rewrite (`Certified.equiv`). No pass needs a proof of its
own.

As in cvc5, the input is followed by the assertion `true` (`ProcessAssertions`
pushes it as a placeholder for new assertions). The last conjunct is not an
assertion but the **definitions** slot: cvc5's top-level substitutions
(`TopLevelSubstitutions`), the equations `(= x t)` of the variables solved by
non-clausal simplification, as `true` (none), the equation, or their
conjunction. They are part of the conjunction, so that the preprocessed
assertions and the definitions together are equivalent to the input
(`Telos.preprocess_correct`), and they are printed as `define-fun`s. A
conflict, an assertion that is `false`, makes the pipeline the single assertion
`false` (`markConflict`), followed by the definitions: the conjunction is then
`(and false slot)`, or the node `false` if there are none. As cvc5 keeps its
top-level substitutions in conflict, they are printed.
-/

namespace Telos.Preprocess

open Node

/-- The conjunction of the input assertions, `true` (the placeholder) and `true`
(the empty definitions slot): the node that preprocessing rewrites. -/
def inputNode (as : List Node) : Node := mkNode .AND (as ++ [mkTrue, mkTrue]).toArray

/-- cvc5's `AssertionPipeline`: the conjunction of the assertions, certified
equivalent to the input `input`. -/
abbrev Pipeline (input : Node) := Rw input

/-- The assertions that `AssertionPipeline::push_back` adds for `n`: its
conjuncts, flattened, in order. -/
partial def flattenAnd (n : Node) : List Node := go n []
where
  /-- The conjuncts of `n`, then `acc`. -/
  go : Node → List Node → List Node
    | .app (.kind .AND) cs, acc => cs.foldr go acc
    | n, acc => n :: acc

namespace Pipeline

/-- The assertions, in order: the conjuncts but the definitions slot. -/
def assertions {input : Node} (p : Pipeline input) : Array Node :=
  match p.1 with
  | .app (.kind .AND) cs => cs.pop
  | n => #[n]

/-- The definitions slot: the last conjunct (`true` in conflict). -/
def slot {input : Node} (p : Pipeline input) : Node :=
  match p.1 with
  | .app (.kind .AND) cs => cs.back?.getD mkTrue
  | _ => mkTrue

/-- The definitions, the equations `(= x t)` of the solved variables. -/
def defs {input : Node} (p : Pipeline input) : List Node :=
  (flattenAnd (slot p)).filter (· != mkTrue)

/-- Whether the pipeline is in conflict (`isInConflict`). -/
def inConflict {input : Node} (p : Pipeline input) : Bool :=
  p.1 == mkFalse || assertions p == #[mkFalse]

/-- The pipeline in conflict with definitions `slot`: `(and false slot)`, or
`false` if `slot` is `true`. -/
def conflictNode (slot : Node) : Node :=
  if slot == mkTrue then mkFalse else mkNode .AND #[mkFalse, slot]

/-- `false` rewritten to `conflictNode slot`: `absorb` gives
`(= (and false slot) false)`, then `symm` (`StaticProc.absorb`). -/
def withSlot (slot : Node) : Option (Rw mkFalse) :=
  if slot == mkTrue then some (Rw.id _)
  else if h : Absorb.check (conflictNode slot) mkFalse = true then
    some ⟨_, .static .absorb (Absorb.Ok.of_check_symm h) (.refl _)⟩
  else none

/-- A conflict found from `p`, a certified rewrite `q` of `p` to `false`: the
pipeline `conflictNode (slot p)`, which keeps `p`'s definitions. -/
def toConflict {input : Node} (p : Pipeline input) (q : Pipeline input) : Pipeline input :=
  if h : q.1 = mkFalse then ((withSlot (slot p)).map fun s => q.trans (h ▸ s)).getD q else q

/-- The pipeline with the assertions `as` in place of the current ones, if the
two conjunctions have the same conjuncts, up to nested conjunctions, `true` and
duplicates, checked on nodes by `andReorg`. -/
def rearrange {input : Node} (p : Pipeline input) (as : List Node) : Option (Pipeline input) :=
  let target := mkNode .AND (as ++ [slot p]).toArray
  if target == p.1 then some p
  else Profile.time "pipeline" (fun _ => "rearrange") fun _ =>
    p.next? fun m => andReorg m target

/-- `markConflict` for `p`, a pipeline reached from `p₀`: if an assertion is
`false`, the pipeline is `false` (`absorb`), with the definitions of `p₀`.
(cvc5's non-clausal simplification returns in conflict before it adds its
substitutions.) -/
def conflictFrom? {input : Node} (p₀ p : Pipeline input) : Pipeline input :=
  if !inConflict p && (assertions p).contains mkFalse then
    Profile.time "pipeline" (fun _ => "conflict") fun _ =>
      ((p.next? fun m => byAbsorb m mkFalse).map (toConflict p₀)).getD p
  else p

/-- `markConflict`: if an assertion is `false`, the pipeline is `false`
(`absorb`), with its definitions. -/
def conflict? {input : Node} (p : Pipeline input) : Pipeline input := conflictFrom? p p

/-- The conjunct at each position `i` rewritten by `g i`, in one congruence
step below the conjunction. -/
def mapConjuncts {input : Node} (p : Pipeline input) (g : Nat → (c : Node) → Rw c) :
    Pipeline input :=
  match h : p.1 with
  | .app (.kind .AND) cs =>
    let f : Node × Nat → (c : Node) × Rw c := fun (c, i) => ⟨c, g i c⟩
    let rs := cs.toList.zipIdx.map f
    have hrs : rs.map (·.1) = cs.toList := by
      simp only [rs, List.map_map]
      exact List.zipIdx_map_fst 0 _
    Profile.time "pipeline" (fun _ => "mapConjuncts") fun _ =>
      p.trans (h ▸ Rw.congrList (.kind .AND) cs rs hrs rfl (.inl rfl))
  | _ => p

/-- The number of conjuncts, with the definitions slot. -/
def numConjuncts {input : Node} (p : Pipeline input) : Nat := p.1.getNumChildren

/-- Replace each assertion `a` by its rewrite `f a` (`AssertionPipeline::replace`,
for every assertion), by congruence below the conjunction; an assertion that
becomes `false` is a conflict. The definitions are not rewritten. -/
def mapAssertions {input : Node} (p : Pipeline input) (f : (c : Node) → Rw c) : Pipeline input :=
  if inConflict p then p
  else
    let last := numConjuncts p - 1
    conflict? (mapConjuncts p fun i c => if i < last then f c else Rw.id c)

/-- Apply rewrites computed in assertion order by a stateful pass. -/
def applyAssertionRewrites {input : Node} (p : Pipeline input) (rs : Array ((a : Node) × Rw a)) :
    Pipeline input :=
  p.mapConjuncts fun i c =>
    match rs[i]? with
    | some ⟨a, r⟩ => if h : a = c then h ▸ r else Rw.id c
    | none => Rw.id c

/-- The `true` assertions from position `k` on replaced by the lemmas `lems`,
certified rewrites of `true`, in one congruence step below the conjunction. -/
def setLemmas {input : Node} (p : Pipeline input) (k : Nat) (lems : Array (Rw mkTrue)) :
    Pipeline input :=
  mapConjuncts p fun i c =>
    if hi : k ≤ i ∧ i - k < lems.size then
      if hc : c = mkTrue then hc ▸ lems[i - k] else Rw.id c
    else Rw.id c

/-- `pushBackTrusted` for each lemma, in order: a lemma, a certified rewrite of
`true`, is added after the last assertion. The lemmas are given split into
their conjuncts, as `push_back` splits them (`splitLemma`). The conjunction gets
a `true` per lemma (`andReorg`), and they are rewritten to the lemmas (one
congruence step). A lemma that is still a conjunction is split by a second
`andReorg` step. -/
def pushLemmas {input : Node} (p : Pipeline input) (lems : List (Rw mkTrue)) : Pipeline input :=
  if lems.isEmpty || inConflict p then p
  else
    let as := (assertions p).toList
    match rearrange p (as ++ lems.map fun _ => mkTrue) with
    | none => p
    | some q =>
      let q := setLemmas q as.length lems.toArray
      let bs := (assertions q).toList
      let q := if (bs.drop as.length).any (·.getKind == .AND) then
          let flat := bs.take as.length ++ (bs.drop as.length).flatMap flattenAnd
          (rearrange q flat).getD q
        else q
      conflict? q

end Pipeline

/-- The pipeline of cvc5's `ProcessAssertions`, before the passes: the input
assertions pushed one by one (`push_back`, which splits conjunctions), then
`true`. -/
def Pipeline.init (as : List Node) : Pipeline (inputNode as) :=
  let p : Pipeline (inputNode as) := Rw.id _
  let pushed := as.flatMap flattenAnd ++ [mkTrue]
  Pipeline.conflict? ((Pipeline.rearrange p pushed).getD p)

/-- A Boolean connective other than `not`: its applications are not compared
by id. -/
def connective : Op → Bool
  | .kind k => k == .AND || k == .OR || k == .IMPLIES || k == .XOR || k == .ITE
  | _ => false

/-- The state of `certNodesS`: the nodes, their number, the products visited,
the rewrites visited, and the shared conversions for ordering. The count
can be read without keeping an earlier version of the array alive. Terms are known
by their hashes, as in the order. -/
structure CertNodesS where
  acc : Array Node
  cnt : Nat
  seen : Std.HashSet HashKey
  certs : Std.HashMap (HashKey × HashKey) Bool
  cvxs : NodeOrder.CvxCache

/-- `s` with `t`. -/
@[inline] def CertNodesS.push (s : CertNodesS) (t : Node) : CertNodesS :=
  let ⟨acc, cnt, seen, certs, cvxs⟩ := s
  ⟨acc.push t, cnt + 1, seen, certs, cvxs⟩

/-- `s` with `cvx t` when the rewriter builds `t` (`NodeOrder.cvx`). With
`created`, `t` is known to be a node of the rewriter's (`NodeOrder.isConverted`);
otherwise it is, if its shape is of arithmetic. -/
@[inline] def CertNodesS.cvx (s : CertNodesS) (t : Node) (created : Bool := false) : CertNodesS :=
  if NodeOrder.hasIntegralRat t && (NodeOrder.rewriterShape t || (created && NodeOrder.isConverted t)) then
    let ⟨acc, cnt, seen, certs, cvxs⟩ := s
    let (t', cvxs) := (NodeOrder.cvxM t).run cvxs
    ⟨acc.push t', cnt + 1, seen, certs, cvxs⟩
  else s

/-- `s` with the products of `t` (`NodeOrder.isProduct`), children first, left
to right: cvc5's rewriter builds a `NONLINEAR_MULT` for each, even for a
product it leaves unchanged. The subterms in `seen` are skipped (each shared
subterm is visited once, in all of `certNodesS`). -/
partial def pushProducts (s : CertNodesS) : Node → CertNodesS
  | t@(.app _ cs) =>
    let ⟨acc, cnt, seen, certs, cvxs⟩ := s
    if seen.contains ⟨t⟩ then ⟨acc, cnt, seen, certs, cvxs⟩ else
    let s := cs.foldl pushProducts ⟨acc, cnt, seen.insert ⟨t⟩, certs, cvxs⟩
    if NodeOrder.isProduct t then s.push t else s
  | _ => s

mutual

/-- The nodes a certified rewrite creates, in order (as cvc5's rewriter would
create them): the result of each step, and for a rewrite below an operator,
the children's nodes, then the rebuilt application. They approximate cvc5's
node ids of the nodes preprocessing creates (`PassOrder`). The rewriter
shares certificates, and has one for a given rewrite: each rewrite `(n, m)` is
visited once, its nodes numbered at its first occurrence (`NodeOrder.add`
numbers a node once). With whether it added nodes, at its first visit. -/
partial def certNodesS {n m : Node} (s : CertNodesS) (c : Certified n m) : CertNodesS × Bool :=
  let k : HashKey × HashKey := (⟨n⟩, ⟨m⟩)
  let ⟨acc, cnt, seen, certs, cvxs⟩ := s
  match certs[k]? with
  | some grew => (⟨acc, cnt, seen, certs, cvxs⟩, grew)
  | none =>
    let ⟨acc, cnt', seen, certs, cvxs⟩ := certNodesBody ⟨acc, cnt, seen, certs, cvxs⟩ c
    let grew := cnt' != cnt
    (⟨acc, cnt', seen, certs.insert k grew, cvxs⟩, grew)

/-- `certNodesS`, for one certificate. -/
partial def certNodesBody {n m : Node} (s : CertNodesS) (c : Certified n m) : CertNodesS :=
  let go {n m : Node} (s : CertNodesS) (c : Certified n m) : CertNodesS := (certNodesS s c).1
  match c with
  | .refl _ => s
  | @Certified.symm _ k _ _ _ r => go ((s.push k).cvx k) r
  | @Certified.static _ k _ _ _ r => go ((s.push k).cvx k) r
  | @Certified.prem _ k _ _ _ _ _ _ _ r => go ((s.push k).cvx k) r
  | .containsConcat c _ _ r => go ((s.push c.rhs).cvx c.rhs) r
  | .containsSplitChar c _ _ r => go ((s.push c.rhs).cvx c.rhs) r
  | .substrConcatTail c _ _ r => go ((s.push c.rhs).cvx c.rhs) r
  | .substrInclude c _ _ r => go ((s.push c.rhs).cvx c.rhs) r
  | .numericList c _ _ r => go ((s.push c.rhs).cvx c.rhs) r
  | .strConcat c _ _ r => go ((s.push c.rhs).cvx c.rhs) r
  | .seqEmpty c _ _ r => go ((s.push c.rhs).cvx c.rhs) r
  | .reConstElim c _ _ r => go ((s.push c.rhs).cvx c.rhs) r
  | .reInterConflict _ _ _ r => go ((s.push ReInterConflict.rhs).cvx ReInterConflict.rhs) r
  | .reConcatNullable c _ _ r => go ((s.push c.rhs).cvx c.rhs) r
  | .indexofStrip c _ _ _ _ _ r => go ((s.push c.rhs).cvx c.rhs) r
  | .lenUnify c _ _ _ _ r => go ((s.push c.rhs).cvx c.rhs) r
  | @Certified.semantic _ k _ _ _ r => go (s.push k) r
  | @Certified.tri _ k _ _ _ _ r => go (s.push k) r
  | @Certified.congrArg op cs _ i c' _ _ _ hc r =>
    let s := (go s hc).cvx c'
    -- a rebuilt conjunction (of the pipeline, say) has no id of interest, and
    -- building it again for each conjunct would be quadratic
    go (if connective op then s else s.push (.app op (cs.set i c'))) r
  | @Certified.congr op cs ds _ hsize _ _ hc r =>
    -- each child rewritten, then the node cvc5's rewriter builds for it
    -- (`cvx`), if it changed; then the application, if a child changed (an
    -- unchanged child's certificate is not looked up, only its products are
    -- added, `pushProducts`)
    let (s, changed) := (List.finRange cs.size).foldl (fun (s, changed) j =>
      let d := ds[j.1]'(hsize ▸ j.2)
      if cs[j.1].hash == d.hash then (pushProducts s d, changed) else
      let (s, grew) := certNodesS s (hc j.1 j.2)
      if grew then (s.cvx d, true) else (s, changed)) (s, false)
    go (if connective op || !changed then s else s.push (.app op ds)) r
  | @Certified.andElim cs _ j hj _ r => go ((s.push cs[j]).cvx cs[j]) r
  | @Certified.ofEq _ b _ _ r => go ((s.push b).cvx b) r
  | .setNe _ _ _ _ r | .seqNe _ _ _ _ r => go ((s.push mkFalse).cvx mkFalse) r
  | .arithSum _ _ _ _ r => go ((s.push mkTrue).cvx mkTrue) r
  | @Certified.congrBody k vs _ body' _ pats _ _ hc r =>
    go ((go s hc).push (.app (.kind k) ⟨vs :: body' :: pats⟩)) r

end

/-- The order of node ids between passes: the order of the input, with the
nodes that the pipeline's certificate has created so far after its own, as
cvc5's node ids of the nodes the passes before created. With the state of the
walk of the certificate (`certNodesS`), whose `acc` is empty: a pass only
extends the certificate, so the walk after it goes through what the pass added. -/
structure PassOrder where
  order : NodeOrder
  walk : CertNodesS := ⟨#[], 0, {}, {}, {}⟩

/-- `s` with the nodes created since: those of `p`'s certificate. -/
def PassOrder.update {input : Node} (s : PassOrder) (p : Pipeline input) : PassOrder :=
  if s.order.isStructural then s else
  Profile.time "order" (fun _ => "certNodes") fun _ =>
    let ⟨order, walk⟩ := s
    let ⟨acc, cnt, seen, certs, cvxs⟩ := (certNodesS walk p.2).1
    ⟨acc.foldl NodeOrder.add order, ⟨#[], cnt, seen, certs, cvxs⟩⟩

/-- `s` without the nodes that `p`'s certificate has so far: `update` will not
number them. -/
def PassOrder.skip {input : Node} (s : PassOrder) (p : Pipeline input) : PassOrder :=
  if s.order.isStructural then s else
  let ⟨order, walk⟩ := s
  let ⟨_, cnt, _, certs, cvxs⟩ := (certNodesS walk p.2).1
  ⟨order, ⟨#[], cnt, {}, certs, cvxs⟩⟩

/-- `s` with the nodes `created` by the rewriter in a pass, in the order of their
creation, which has the `NONLINEAR_MULT`s at their places. (`update`, after it,
finds the other nodes of the pass: the certificate does not tell the order in
which the terms of a nested sum were rewritten, `sumTerms`.) -/
def PassOrder.addCreated (s : PassOrder) (created : FreshIds) : PassOrder :=
  if s.order.isStructural then s else
  let ts := created.map.foldl (fun acc k i => acc.push (i, k.node)) (#[] : Array (Nat × Node))
  let ts := ts.qsort fun a b => a.1 < b.1
  let ⟨order, walk⟩ := s
  let ⟨acc, cnt, seen, certs, cvxs⟩ := ts.foldl (fun s (_, t) => (s.push t).cvx t true) walk
  ⟨acc.foldl (·.add · (built := false)) order, ⟨#[], cnt, seen, certs, cvxs⟩⟩

/-- `s` with the nodes that the rewriter created in a pass (`addCreated`), and the
rewrite cache for the next pass. -/
def PassOrder.takeCreated (s : PassOrder) (c : Cache) : PassOrder × Cache :=
  let ⟨map, created, nodes, known⟩ := c
  (s.addCreated created, (⟨map, {}, nodes, known⟩ : Cache))

/-- `s` with the nodes `ts` numbered after its own. -/
def PassOrder.add (s : PassOrder) (ts : Array Node) : PassOrder :=
  if ts.isEmpty then s else
  let ⟨order, walk⟩ := s
  ⟨ts.foldl NodeOrder.add order, walk⟩

end Telos.Preprocess
