import Telos.Preprocess.Passes.Rewrite
import Telos.Preprocess.Passes.StaticRewrite
import Telos.Preprocess.Passes.TheoryPreprocess
import Telos.Preprocess.Passes.NonClausalSimp
import Telos.Preprocess.Passes.StaticLearning

/-!
# The preprocessor

A port of cvc5's `ProcessAssertions::apply` (`src/smt/process_assertions.cpp`):
the preprocessing passes, in cvc5's order, on the pipeline of the input
assertions. The plan is `docs/preprocessor-plan.md`.

Ported: the pipeline (`Pipeline.init`, which splits conjunctions), `rewrite`,
`non-clausal-simp` (twice with `--repeat-simp`, as `simplifyAssertions` does, and
again after static learning), `static-learning`, `static-rewrite` in part, and
`theory-preprocess` with term formula removal and the `ppRewrite` of arithmetic,
bit-vectors, datatypes and strings. The options are cvc5's, with the defaults of
the logic (`Telos/Preprocess/Options.lean`). `define-fun`s are expanded when the
script is read, with the bodies as written; `apply-substs` replaces them by the
rewritten bodies, with which cvc5 expands them.

Every result is equivalent to the input: the pipeline is a certified rewrite of
the conjunction `inputNode as` of the input assertions and `true`
(`Telos.preprocess_correct`).
-/

namespace Telos.Preprocess

/-- cvc5's `ProcessAssertions::apply`, on the assertions `as`, with `o` the
order of node ids of the rewriter (`NodeOrder`). Also the order of the last pass
(`PassOrder`), with the integer purification skolems it introduced, in the order
of their creation: the caller updates it with the result, if it needs it. -/
def preprocessCertWithOrder (as : List Node) (opts : PPOptions := {}) (o : NodeOrder := {}) :
    Pipeline (inputNode as) × PassOrder :=
  let pass {α : Type} (name : String) (f : Unit → α) : α := Profile.time "pass" (fun _ => name) f
  let p := pass "init" fun _ => Pipeline.init as
  let p := pass "apply-substs" fun _ => Pipeline.rewriteInstances p o opts.strictUserPatterns
  -- (cvc5 does not create the nodes of this rewrite)
  let po := PassOrder.skip { order := { o with instances := {} } } p
  let o := po.order
  -- (the passes share the rewrite cache `rw`. Each pass after the first sees the
  -- nodes the passes before it created, after the input's: cvc5's node ids)
  let (p, rw) := Profile.time "pass" (fun _ => "rewrite") fun _ =>
    Pipeline.rewrite p o opts.strictUserPatterns
  let (po, rw) := po.takeCreated rw
  -- `simplifyAssertions`: non-clausal simplification, twice with `repeat-simp`
  let simplify (p : Pipeline (inputNode as)) (po : PassOrder) (rw : Cache) :
      Pipeline (inputNode as) × PassOrder × Cache × Array Node :=
    let po := po.update p
    let (p, lits, rw) := Profile.time "pass" (fun _ => "non-clausal-simp") fun _ =>
      Pipeline.nonClausalSimpB p opts.termBased po.order opts.strictUserPatterns rw
    let (po, rw) := po.takeCreated rw
    (p, po, rw, lits)
  let simplifyAssertions (p : Pipeline (inputNode as)) (po : PassOrder) (rw : Cache) :
      Pipeline (inputNode as) × PassOrder × Cache × Array Node :=
    if !opts.simplification then (p, po, rw, #[]) else
    let (p, po, rw, lits) := simplify p po rw
    if !opts.repeatSimp then (p, po, rw, lits) else
    let (p, po, rw, lits') := simplify p po rw
    (p, po, rw, lits ++ lits')
  let (p, po, rw, lits) := simplifyAssertions p po rw
  let (p, po, rw) := if opts.staticLearning then
      let po := po.update p
      let (p, rw) := Profile.time "pass" (fun _ => "static-learning") fun _ =>
        Pipeline.staticLearning p opts lits po.order rw
      let (po, rw) := po.takeCreated rw
      (p, po, rw)
    else (p, po, rw)
  let (p, po, rw) := if opts.repeatSimp then
      let (p, po, rw, _) := simplifyAssertions p po rw
      (p, po, rw)
    else (p, po, rw)
  let po := po.update p
  let (p, rw) := Profile.time "pass" (fun _ => "rewrite (2)") fun _ =>
    Pipeline.rewrite p po.order opts.strictUserPatterns rw
  let (po, rw) := po.takeCreated rw
  let po := po.update p
  let p := pass "static-rewrite" fun _ => Pipeline.staticRewrite p opts po.order
  let po := po.update p
  let (p, skolems, rw) := Profile.time "pass" (fun _ => "theory-preprocess") fun _ =>
    Pipeline.theoryPreprocess p po.order opts.strictUserPatterns opts.eagerArithBvConv rw
  (p, (po.add skolems).addCreated rw.created)

/-- The certified result of preprocessing. -/
def preprocessCert (as : List Node) (opts : PPOptions := {}) (o : NodeOrder := {}) :
    Pipeline (inputNode as) :=
  (preprocessCertWithOrder as opts o).1

/-- The preprocessed assertions, and the definitions of the solved variables. -/
def preprocess (as : List Node) (opts : PPOptions := {}) (o : NodeOrder := {}) :
    Array Node × List Node :=
  let p := preprocessCert as opts o
  (Pipeline.assertions p, Pipeline.defs p)

end Telos.Preprocess
