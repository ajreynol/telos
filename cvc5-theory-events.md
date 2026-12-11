# cvc5: theory-event traces in main

The changes to cvc5 that telos's differential testing of the theory engine
uses (`docs/theory-engine-plan.md`, "Differential testing by events";
`scripts/fuzz/solve.py`; `test/theory-events/`). Once they are in cvc5 main,
telos can pin a single cvc5 commit, with no fork and no patches on top.

## Status (2026-12-10)

**Merged:** `-o theory-events` and `-o theory-events-ee`, as cvc5 #13308
(`6fa7acce2b`, "Add theory events tracing for Telos"). It is the reference
build's commit (`e3d9c1adc9`, `cvc5.toml`) with these changes from review:

- a new event, `(conflict-clause k T id cl)`: the clause sent to the SAT
  solver for a conflict, printed by `TheoryEngine::lemma` (the reference build
  printed nothing there for conflicts). `scripts/fuzz/solve.py` reads only the
  kinds in its `INPUTS` and `OUTPUTS`, so it skips these lines;
- `(lemma …)` is printed after conflict processing (`--conflict-process`, off
  by default) instead of before;
- `Theory::assertFact` is inline again, with the tag's state cached in the
  theory (`d_outputTheoryEvents`);
- a second regression, `regress0/printer/theory-events-ee.smt2`.

The branch `theoryEvents-1` of `ajreynol/cvc5` is deleted. The commit is
still in `~/cvc5-pr-ajr`.

**Not in main**, as patches on cvc5 main `99e5f3e066` (`git format-patch`,
apply with `git am`, in this order or each on its own):

| PR | Patch in telos | Changes cvc5's behaviour | Used by telos |
|---|---|---|---|
| 1. `(decide …)` in `-o theory-events` | `cvc5-theory-events-decide.patch` | no: output only | for reading traces side by side: telos prints the same with `--trace-events` (`PropEngine`, `notifyDecision`); `solve.py` skips them. From commit `6858d49669` (`/local/ajreynol/cvc5-tevents-wt`) |
| 2. `-o theory-events-ids` | `cvc5-theory-events-ids.patch` | no: output only | not yet |
| 3. Order of `checkSplit` and `getExplanation` | `cvc5-deterministic-order.patch` | yes | not yet |

`cvc5-theory-events.patch` (on cvc5 `eb203989c3`) is superseded by #13308.

Checked on `99e5f3e066` (unrestricted build), on the 53 benchmarks of
`test/theory-events/`, against the fork's build (`6858d49669`):

- With PRs 1 and 2, every trace is the same, decisions included, except for the
  new `(conflict-clause …)` lines. The regressions of #13308 and PR 1's pass.
- PR 3 changes 7 traces: the order of explanations in 3, and facts or the
  datatypes search in 4 (`sat-dt-lemmas`, `sat-dt-lemmas-2`,
  `sat-dtlia-needcheck`, `sat-dtlia-fresh-dependent`). cvc5's regressions and
  its performance with PR 3 have not been run.

```bash
git -C ~/cvc5-pr-ajr fetch cvcm main
git -C ~/cvc5-pr-ajr switch -c theory-events-decide cvcm/main
git -C ~/cvc5-pr-ajr am <telos>/cvc5-theory-events-decide.patch      # PR 1
git -C ~/cvc5-pr-ajr switch -c theory-events-ids cvcm/main
git -C ~/cvc5-pr-ajr am <telos>/cvc5-theory-events-ids.patch         # PR 2
git -C ~/cvc5-pr-ajr switch -c deterministic-order cvcm/main
git -C ~/cvc5-pr-ajr am <telos>/cvc5-deterministic-order.patch       # PR 3
```

---

## PR 1: SAT decisions in `-o theory-events`

**Title:** Print SAT decisions with `-o theory-events`

**Body:**

> Adds `(decide k sat lit)` and `(decide k theory lit)` to `-o theory-events`,
> printed in MiniSat's `pickBranchLit`: a decision of the SAT solver, or one
> requested by a theory or the decision engine. With them, a replay of the
> trace can follow cvc5's decisions, not only the theories' events.

**Files:** `src/options/base_options.toml`, `src/prop/minisat/core/Solver.cc`,
`test/regress/cli/CMakeLists.txt`,
`test/regress/cli/regress0/printer/theory-events-decide.smt2`.

**Points reviewers are likely to raise:**

- *Cost when off?* One `isOutputOn` check per decision, much less often than
  `assertFact`, whose check #13308 cached.
- *Other SAT solvers?* Only MiniSat (`--sat-solver=minisat`) prints them; the
  option's description says so.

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
this tag apart from `-o theory-events`. If PR 2 is declined, telos keeps it as a
patch on the pinned commit; it has no use for it yet.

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

## Telos's cvc5 pin

Telos pins cvc5 in `cvc5.toml` (README, "cvc5"). Since 2026-12-11, `commit`
and `[reference]` are one commit of cvc5 main, `7499df5118` (after #13308,
`6fa7acce2b`), which pins Logos `82b5d70`; before, `[reference]` was the
deleted branch `theoryEvents-1` (`e3d9c1adc9`). None of the PRs above was
needed for that. What was recorded from cvc5 has not been recorded again.

Moving the pin means regenerating what `scripts/check/cvc5-pin.py` lists as
stale, and `test/theory-events/*.cvc5`. Most of these traces were recorded with
cvc5 `7ad5bafeb4`. Against the fork's build, and equally against main, telos
differs on 8 of 52 (`dt-clash`, `dt-cycle`, `dt-tester`, `sat-dt-lemmas`,
`sat-dt-lemmas-2`, `sat-dtlia-constant-fact`, `sat-dtlia-fresh-dependent`,
`sat-dtlia-needcheck`), all with datatypes. In `dt-clash`, `dt-cycle` and
`dt-tester`, cvc5 now asserts an equality to datatypes that the recorded trace
does not have; the cause has not been looked into. (`ematch-cons-expand` also
differs unless cvc5 is run with `--no-cbqi`, as it was recorded.)
