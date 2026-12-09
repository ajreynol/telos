# cvc5: theory-event traces in main

Three pull requests to cvc5, staged from the patches telos keeps for its
differential testing of the theory engine (`docs/theory-engine-plan.md`,
"Differential testing by events"; `scripts/fuzz/solve.py`;
`test/theory-events/`). Once they are merged, the cvc5 that telos's traces are
recorded with is a commit of cvc5 main, so telos can pin a single cvc5 commit,
with no fork and no patches on top.

| PR | Patch in telos | Depends on | Changes cvc5's behaviour |
|---|---|---|---|
| 1. `-o theory-events`, `-o theory-events-ee` | `cvc5-theory-events.patch` (= branch `telos-tevents` of `ajreynol/cvc5`) | none | no: output only |
| 2. `-o theory-events-ids` | `cvc5-theory-events-ids.patch` | PR 1 | no: output only |
| 3. Order of `checkSplit` and `getExplanation` | `cvc5-deterministic-order.patch` | none | yes |

Status: PR 1 is staged as branch `theoryEvents-1` of `ajreynol/cvc5`
(`e3d9c1adc9`, one commit on cvc5 main `e77d6770c8`), and is the reference build
of telos's cvc5 pin (`cvc5.toml`). PRs 2 and 3 apply to `e77d6770c8` but are
not staged; telos's recorded traces use neither the `node-id` events nor the
order of PR 3. None of them has been built or run against that commit yet.

Staging:

```bash
git -C ~/cvc5-pr-ajr fetch cvcm main
git -C ~/cvc5-pr-ajr switch -c theory-events cvcm/main
git -C ~/cvc5-pr-ajr apply -3 <telos>/cvc5-theory-events.patch      # PR 1
# build, run regress0/printer/theory-events.smt2, ./contrib/run-clang-format
git -C ~/cvc5-pr-ajr switch -c theory-events-ids theory-events
git -C ~/cvc5-pr-ajr apply <telos>/cvc5-theory-events-ids.patch       # PR 2
git -C ~/cvc5-pr-ajr switch -c deterministic-order cvcm/main
git -C ~/cvc5-pr-ajr apply <telos>/cvc5-deterministic-order.patch     # PR 3
```

---

## PR 1: Output tags for the events at the interface of the theory solvers

**Title:** Add output tags `theory-events` and `theory-events-ee`

**Body:**

> Adds two output tags that print the events at the boundary of the theory
> solvers, one line each, as an s-expression whose first argument is the SAT
> context level when the event happens.
>
> `-o theory-events`:
>
> - inputs to a theory: `(prereg k t)` (`TheoryEngine::preRegister`),
>   `(assert k T lit)` (`Theory::assertFact`), `(check k T effort)` (on entry to
>   `Theory::check`, before the early exit), `(pop k)` (a `ContextNotifyObj` on
>   the SAT context, printing the level after the pop);
> - outputs of a theory: `(fact k T id lit exp)`
>   (`TheoryInferenceManager::processInternalFact`), `(lemma k T id lem)`,
>   `(conflict k T id conf)`, `(propagate k T lit)`, `(explain k lit exp)`
>   (`TheoryEngine::lemma`, `conflict`, `propagate`, `getExplanation`),
>   `(phase k lit pol)` (`OutputChannel::preferPhase`), `(model-unsound k T id)`
>   and `(refutation-unsound k T id)`.
>
> `-o theory-events-ee`, with `--ee-mode=central`: the central equality engine's
> notifications to the theories: `(ee-new-class k t)`, `(ee-merge k t1 t2)` and
> `(ee-diseq k t1 t2 reason)`.
>
> The purpose is differential testing: a reimplementation of cvc5's theory
> engine, or a change to it, can be compared event by event with cvc5, which is
> far more precise than comparing answers. It is how telos (a Lean port of
> parts of cvc5) tests its theory engine against cvc5's.
>
> When the tags are off, the cost is one `isOutputOn` check at each site, and
> one `ContextNotifyObj`, created only when `theory-events` is on.
> `Theory::assertFact` moves from `theory.h` to `theory.cpp` so that
> `theory.h` does not include `base_options.h`.
>
> Includes the regression `regress0/printer/theory-events.smt2`, which is also
> the option's `example-file`.

**Files:** `src/options/base_options.toml`,
`src/theory/{theory.h,theory.cpp,theory_engine.h,theory_engine.cpp,theory_inference_manager.cpp,output_channel.cpp,ee_manager_central.cpp}`,
`test/regress/cli/CMakeLists.txt`,
`test/regress/cli/regress0/printer/theory-events.smt2`.

**Points reviewers are likely to raise:**

- *Is the format stable?* No, and it shouldn't be promised. Like
  `-o post-asserts` or `-o lemmas`, it is for debugging and testing. Say so in
  the option's `description`.
- *Should it be a `Trace` rather than an output tag?* No: a `Trace` exists
  only in debug builds, while telos records its traces with production builds.

---

## PR 2: Node ids of the terms in the central equality engine

**Title:** Add output tag `theory-events-ids`

**Body:**

> Adds `-o theory-events-ids`, which prints `(node-id t id)` when the term `t`
> gets a class in the central equality engine (`--ee-mode=central`) and when
> the atom `t` is registered (`TheoryEngine::preRegister`).
>
> Some of cvc5's choices follow node ids, such as the rewriter's orientation of
> equalities and the order of `std::set<Node>` iterations. A tool that replays a
> trace of `-o theory-events` can make the same choices only if it knows the
> ids. The tag is separate from `theory-events` so that those traces stay
> independent of node ids, and so remain comparable between two runs.

**Files:** `src/options/base_options.toml`, `src/theory/ee_manager_central.cpp`,
`src/theory/theory_engine.cpp`.

**Likely objection:** node ids are internal. That is the argument for keeping
this tag apart from PR 1. If PR 2 is declined, telos keeps it as its only
patch, applied to the pinned commit, and PR 1 still removes the fork.

---

## PR 3: Order `checkSplit` and `getExplanation` by discovery, not by node id

**Title:** Datatypes split and theory explanations in the order terms are found

**Body:**

> - `TheoryDatatypes::checkSplit` collects the datatype equivalence classes in
>   a `std::set<Node>`, so it splits in node-id order. It now keeps them in
>   a `std::vector`, in the equality engine's iteration order.
> - `TheoryEngine::getExplanation` collects the literals of an explanation in a
>   `std::set<TNode>`, so the conjunction it returns is in node-id order. It now
>   keeps them in a `std::vector`, in the order they are found, with an
>   `std::unordered_set` for membership tests.
>
> A node's id reflects every node created before it, including nodes created
> by preprocessing and by other theories. So these two orders change with
> changes unrelated to datatypes or to the explanation at hand. The order the
> terms are found in depends only on what the theory sees.

**Files:** `src/theory/datatypes/theory_datatypes.cpp`,
`src/theory/theory_engine.cpp`.

**Before opening:**

- Run cvc5's regressions and a performance comparison. The split order changes
  datatypes search, and the order of conjunctions in explanations changes the
  conflicts and lemmas the SAT solver learns, and the proofs cvc5 produces.
- Avoid the word "deterministic" in the PR. Node-id order is deterministic for
  a given input and build, and reviewers will say so. The argument is
  stability under unrelated changes, and that the order can be reproduced from
  the theory's own inputs.
- Compare with the old `cvc5-node-id-determinism-12711` branch (2026-06), which
  dealt with a similar issue.

---

## After merging: telos's cvc5 pin

Telos pins cvc5 in `cvc5.toml` (README, "cvc5"). Its `[reference]` is the
branch of PR 1. Once PR 1 is merged, `[reference]` becomes the merge commit of
cvc5 main, and the fork is no longer needed.
