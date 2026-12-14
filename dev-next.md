# What to do next for telos performance

December 11, 2026: written at commit `d8de6bb`, measured again at `6b47016`,
next steps updated at `fb85276`. On December 13, the two nonlinear regressions
were confirmed as the first follow-up.

Items 1 to 5 below are done (sections 1 to 5 keep what was measured). Next,
in this order:

6. **Recheck two test-bed regressions at the current pins** (`regress1/nl`, both QF_UFNRA): `issue10000`
   answers `unknown` ("THEORY_ARITH declared the model incomplete (ARITH_NL),
   as cvc5 does", but cvc5 answers `sat`), and `issue9999 --sat-solver=minisat`
   takes more than 20 s (3.8 s before). Both are solved at `1b0ebbe8`, the
   record's commit. Rerun both cases with Telos main and cvc5 at the pin in
   [`cvc5.toml`](cvc5.toml). Record both verdicts and times before the next
   performance sweep. Bisect any surviving regression. The first bisect on
   `issue10000` found `326d448`, `e7c226b` and `98763f9` good and `d8de6bb`
   bad, and `issue9999` was solved in about 4 s at each good commit. So the
   first bad commit is one of the 12 from `0feb0c2` to `d8de6bb` (December 10
   and 11): start with `git bisect start d8de6bb 98763f9`, about 4 builds.
   `8743e36` ("Number nodes when they are created, so that a sum or product is
   one term") and `cfcdb47` ("Faster simplex, rational arithmetic, ...") are
   the likeliest.

   Build the old commits in a separate worktree (`git worktree add --detach
   DIR 98763f9`), on a disk with a few GB free, not by checking out in the main
   tree; copying the main tree's `.lake/packages` and `.lake/build` into it
   saves most of the first build. Run `lake build telos` there once by hand,
   then `git bisect run` with a step like:

   ```bash
   #!/bin/bash
   # git bisect run step, from the worktree's root: 0 good, 1 bad, 125 skip.
   # In a linked worktree `git bisect run` exports GIT_DIR, and Lake's git
   # commands for the Logos package then act on the telos repository: unset it,
   # and stop if the package is not its own repository.
   unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE GIT_PREFIX GIT_COMMON_DIR
   [ "$(git -C .lake/packages/Cpc rev-parse --show-toplevel)" = "$PWD/.lake/packages/Cpc" ] || exit 128
   lake build telos > /dev/null 2>&1 || exit 125
   R=CVC5/test/regress/cli/regress1/nl   # cvc5's regressions
   timeout 20 .lake/build/bin/telos $R/issue10000.smt2 2>/dev/null | grep -qx sat
   ```

   Without the `unset`, the first attempt changed the telos repository's
   `origin` to Logos, fetched Logos's `build-*` tags into it and made it a
   partial clone (all undone). Afterwards, check `git remote -v` and `git tag`.
7. **The QF_UF `qg5` and QF_AX `storecomm`/`swap` families**: the largest
   slowdowns on core reasoning (`gensys_*` about 1 s in cvc5, 4.7 to 11.5 s in
   telos; `storecomm_t1_np_nf_ai_00060_006` 0.05 s and 10.8 s). First compare
   `--theory-events` traces with cvc5's to tell more work (a different search)
   from slower steps, then count repeated work before making steps cheaper.
8. **Then `QF_UFIDL/pete`, `QF_LRA` (`uart-36.induction`, `blending/13`) and
   the QF_ANIA timeouts** (5 UltimateAutomizer files that cvc5 solves within
   0.8 s), the same way.
9. **Certified `sat` with quantified integer assertions** (16 files of the
   sample answer `unknown`, `cert-sat/not-evaluated`; `LIA/psyco`,
   `NIA/UltimateAutomizerSvcomp2019`): the largest class of unsolved files,
   but a question of how to certify such a model (for example by proving the
   negated assertion `unsat` in a subsolve), not of speed. To decide before
   starting.
10. **Re-record the test bed and the theory-event traces with cvc5 at the pin**
    (`7499df5118`): `list.tsv`, `results.tsv` and `test/theory-events/*.cvc5`
    in the December 11 record are from `7ad5bafeb4`.

Done:

1. ~~Node numbering in preprocessing~~ (done)
2. ~~The small arithmetic refutation step~~ (done)
3. ~~E-matching~~ (done)
4. ~~Simplex row updates~~ (done: not the broad cost)
5. ~~One rewrite cache for all preprocessing passes~~ (done: not worth it now)

## Where telos stands

Measured again on December 11, 2026, at commit `6b47016` (after items 1 to 5).
The first sample (492 non-BV files that cvc5 solves within 5 s) is not on this
machine, so this is a new one, drawn the same way and reproducible: up to 24
files from each of the 36 non-BV logics (no `BV`, no `FP`), at random with
seed 1 (Python's `random.sample` on the sorted paths). Each logic is taken
from `smt-lib-2024/non-incremental`, else `smt-lib-2025/non-incremental`, else
`smt-lib-old` (QF_LRA, QF_UFLIA, UF and NRA). That is 864 files, of which cvc5
(`/space/ajreynol/bin/cvc5`, main `eb203989c3`, run as
`cvc5 --safe-mode=safe --sat-solver=minisat --ee-mode=central`) solves 628
within 5 s. telos solves 596 of them within 20 s, with no contradicting
answers.

User times on the files both solve, with other jobs loading the machine (a
load of about 20 during the telos run, so telos's times are high):

| | Files | cvc5 | telos | Gap |
|---|---|---|---|---|
| Quantified | 291 | 59 s | 171 s | 112 s |
| Quantifier-free | 305 | 64 s | 398 s | 334 s |

The logics with the largest gaps (24 files drawn from each, fewer that cvc5
solves):

| Logic | Both solve | cvc5 | telos |
|---|---|---|---|
| QF_UF | 23 | 8.5 s | 55.7 s |
| QF_ANIA | 12 | 2.6 s | 45.9 s |
| QF_UFIDL | 11 | 5.7 s | 48.1 s |
| QF_AX | 24 | 2.1 s | 43.8 s |
| QF_LRA | 16 | 9.2 s | 43.2 s |
| QF_IDL | 10 | 4.4 s | 29.5 s |
| UFDTLIA | 17 | 20.0 s | 43.6 s |
| AUFDTLIRA | 23 | 1.0 s | 22.3 s |

The gap is concentrated: the 50 files with the largest gaps make 342 of its
446 s. The 24 largest, timed again one at a time (cvc5 35.5 s, telos 238.4 s
in all), fall in a few families: `QF_UF/qg5` (`gensys_*`, 4 files, about 1 s
in cvc5 and 4.7 to 11.5 s in telos), `QF_AX` and `QF_AUFLIA` `storecomm` and
`swap` (4; `storecomm_t1_np_nf_ai_00060_006` 0.05 s and 10.8 s), `QF_UFIDL`
`pete` and `pete2` (3; `fxs-bp-ex-safety` 2.1 s and 14.7 s), `QF_ANIA` (3;
`same/4` 2.5 s and 16.2 s), `QF_LRA` (`uart-36.induction` 3.1 s and 16.6 s,
`blending/13` 1.8 s and 12.5 s), and
`AUFDTLIRA/spark2014bench/S531-010__loop_frame_condition__do_loops.adb_69_31_index_check___00`
(0.2 s and 11.9 s).

**Not solved (32):**
- 16 answer `unknown` (`cert-sat/not-evaluated`), all `sat` in cvc5 within
  1 s: 9 in `LIA/psyco`, 7 in `NIA/20190429-UltimateAutomizerSvcomp2019`. The
  model check cannot evaluate a quantified assertion over the integers, so the
  `sat` is not certified. This is a gap in certifying models, not in speed;
  it is the single largest class.
- 16 time out: 5 `QF_ANIA/*UltimateAutomizerSvcomp*` (cvc5 0.03 to 0.8 s),
  3 in QF_NIA, 2 `QF_AUFLIA/storecomm_invalid_*` (cvc5 0.4 s), and
  `AUFLIRA/peter/symmetric_unsat_42`, `QF_ALIA/qlock2/qlock.induction.6`,
  `QF_ANIA/diff/6`, `QF_IDL/parity/04.600.graph`,
  `QF_NRA/weak/sin-problem-8-weak-chunk-0049`, `QF_UFIDL/pete2/g7idw`.

**The test bed** (`scripts/testbed.py run --jobs 10`, cvc5's regressions at
the list's `7ad5bafeb4`): telos solves 1534 of 1667 (92.0%); the record, from
December 6 (`1b0ebbe8`), has 1495. Two that the record solves are not solved,
and were not before item 1 either (the build of `d8de6bb` gives the same):
`regress1/nl/issue10000` answers `unknown` ("THEORY_ARITH declared the model
incomplete (ARITH_NL), as cvc5 does") where cvc5 in safe mode answers `sat`,
and `regress1/nl/issue9999 --sat-solver=minisat` takes more than 20 s (4.0 s in
the record). The record was not updated.

The first sample's figures, before the five items: quantified 167 files,
cvc5 36 s, telos 73 s; quantifier-free 309 files, cvc5 79 s, telos 335 s; the
largest gaps in QF_IDL, QF_NRA, QF_LIA, QF_NIA, QF_UF and QF_LRA. The two
samples are not the same files, so the totals are not comparable.

## 1. Node numbering in preprocessing (done)

Non-clausal simplification substitutes each learned literal from the start, so
it built the same large terms again for each one. The copies were then compared
in full, by the numbering (28 of 60 samples) and by the lookups of the rewrite
cache (20 of 60). Now substitution keeps one copy of each node it builds
(`TriM.share`), the rewriter goes on with the copy that was numbered first
(`Cache.number`), and a hit in the rewrite cache compares once, not twice.

User times, with other jobs running on the machine:

| `QF_IDL/Averest` file | Before | After | cvc5 |
|---|---|---|---|
| `InsertionSort_live_blmc006` | 25.5 s | 3.0 s | 0.8 s |
| `InsertionSort_live_blmc004` | 10.8 s | 1.3 s | 0.3 s |
| `InsertionSort_live_blmc009` | 59.6 s | 8.4 s | 2.0 s |
| `BubbleSort_live_blmc008` | 36.2 s | 1.8 s | 0.5 s |
| `SelectionSort_live_blmc005` | 13.1 s | 0.8 s | 0.3 s |

Only files with large substitutions gain: preprocessing a random sample of 574
files takes the same time as before, with the same preprocessed assertions.

**Left:** `--post-asserts` does not finish in 140 s on `live` files of this family, even
the smallest (`InsertionSort_live_blmc000`), before or after this change.

## 2. The small arithmetic refutation step (done, `tdf.locals` not measured)

**File:** `QF_LIRA/LCTES/tdf.locals.smt2`, cvc5 2.0 s, telos 18.9 s. It was not
on the machine where this was done, so `QF_LIA/CIRC/multiplier` was used, which
spent 45 of 60 samples in `checkFarkas`. **Next:** time `tdf.locals` again.

`checkFarkas` rewrote each combination with the whole rewriter, which normalizes
every subterm in turn, once to find the certificate and once to check it. Now it
first computes the normal form of the sum at once (`sumRefuted`, a certified
rewrite), and uses the rewriter only if that is not a contradiction. Also,
`Arith.normalizeTerm` computed each normal form twice, in all rewriting.

| File | Before | After |
|---|---|---|
| `QF_LIA/CIRC/multiplier/MULTIPLIER_6.msat` | 23.3 s | 6.0 s |
| `QF_LIA/CIRC/multiplier/MULTIPLIER_5.msat` | 5.1 s | 1.3 s |
| `QF_NIA/LCTES/digital-stopwatch.locals` | 3.8 s | 2.0 s |
| `QF_IDL/queens_bench/super_queen/super_queen22-1` | 5.1 s | 3.6 s |

Of 80 sampled arithmetic files, the 52 that both solve in 20 s take 39.7 s, from
51.1 s, and one more is solved.

**Tried and dropped:** rejecting pairs by their polynomials before
`checkFarkas`. On the 80 files, 265,333 of the pairs tried were contradictions
and only 2,796 failed in the check, so there is almost nothing to reject.

## 3. E-matching (done)

There was no single cause. On `rsa-exponentiation`, telos does as much
matching as cvc5 with `--ieval=off` (the same instances, and the same 788,813
rejected as entailed), so the steps cost more. There were four reasons:

- **Copies of equal terms.** Lemmas are built anew, so the equality engine, the
  term database and the node order held other copies of a term than the ones
  looked up, and every such lookup compared the two in full. Now the formulas
  sent to the SAT solver (the inputs, each lemma before its nodes are numbered,
  and its preprocessed form) keep one copy of each node (`internC`,
  `Telos/Core/Node/Intern.lean`, moved out of the proof printer). A node whose
  children are already the kept ones is kept itself, so the node order of the
  inputs still finds it at once.
- **The node order in the term index.** The trie's binary search looked up the
  number of both nodes at each comparison. Levels of up to 256 children (almost
  all) are now searched by equality, and conflict-based matching no longer looks
  for the position of a child that is not there (`Trie.index?`).
- **State operations.** The small operations of matching (`gen`, `modGen`,
  `mgD`, `modD`, `runM`, …) were calls through three state monads, each
  allocating. They are inlined; candidates are skipped by plain reads of the
  term database (`nextLegal`); a candidate that cannot match an argument already
  bound is rejected before `emGetMatch` (`mismatch`); the excluded matches are a
  hash set, not a list.
- **Shared state, copied.** `assertQuantifier` read the state again after
  logging, so the whole trail and the asserted formulas were copied at each
  asserted quantifier; `runM`, `tdb` and `sendInst` kept the old state while the
  operation ran, so each write in it copied. `computeUfTerms` now builds its
  index and relevant domains (now sets) locally.

User times (cvc5 with the options above):

| File | Before | After | cvc5 |
|---|---|---|---|
| `AUFLIRA/why/smtlib547570` | 11.5 s | 4.2 s | 1.4 s |
| `UFNIA/spec_sharp/specsharp-WindowsCard.36…` | 11.6 s | 7.6 s | 5.2 s |
| `UFDTLIA/…/splinterdb-smt-betree__LinkedBetree_v.39` | 6.9 s | 4.9 s | 1.1 s |
| `UFDTNIA/…/10-ni-rsa-exponentiation.spec` | 5.3 s | 2.6 s | 0.3 s |
| `UFDTNIA/…/verismo/tspec__security__sectype.20` | 40.1 s | 29.8 s | 8.8 s |
| `UFDTNIA/…/verismo/addr_e__addr_interface.16` | 21.8 s | 15.2 s | 3.9 s |

On 130 sampled quantified files (12 from each quantified non-BV logic), the
119 that both builds solve in 20 s take 29.3 s, from 34.6 s, and two more are
solved. On 93 quantifier-free files the time is the same (58.0 and 57.8 s);
the most slowed down is `QF_UFNIA/…/int_check_bvsge_bvlshr0_ltr_inv_r`, 2.2 to
2.5 s. The theory-event traces are the same on the 244 of 289 files that finish
in 30 s with both builds. Peak memory is 1 to 11% higher (the copies kept).

**Not ported: the instantiation evaluator** (`--ieval=use`, cvc5's default,
`theory/quantifiers/ieval/`). It drops a match as soon as its partial
assignment makes the instance entailed. On `rsa-exponentiation` that is all of
cvc5's lead: with `--ieval=off`, cvc5 also rejects 788,813 entailed instances
and takes 0.8 s instead of 0.3 s. On the quantified sample, though, cvc5 is not
faster with it (134 files in 84.6 s, against 78.6 s without), and it solves two
more files, both near 18 s. Port it for fidelity, not for speed.

**Remaining:** telos takes 3.6, 1.3 and 4.1 times as long as cvc5 with
`--ieval=off` (1.2, 5.9 and 1.2 s) on the first three files. On the Verus
files most of the time is outside matching: preprocessing, CNF conversion, the
equality engine and the datatypes' `classes`, spread thin.
`agree252` (fmf) does not finish in 60 s; cvc5 takes 0.0 s.

The proof of `Mbqi.checkQuery` unfolded the solver to see the sub-solver as
`runSat`, which with these changes exhausted memory; it now uses a lemma
(`mbqiSubsolve_eq`).

## 4. Simplex row updates (done: not the broad cost)

**The simplex is a faithful port.** On four arithmetic files whose theory
events are the same as cvc5's, telos makes exactly cvc5's pivots (20, 29, 52
and 0). cvc5's counts are from breakpoints on `Tableau::pivot` and
`rowPlusBufferTimesConstant` (`gdb`, `ignore`, `info breakpoints`), with the
options of `scripts/fuzz/solve.py`.

**On the two files, the searches differ:**

| File | Pivots, cvc5 / telos | Row additions, cvc5 / telos | First difference |
|---|---|---|---|
| `QF_NRA/20200911-Pine/1599122161528074000` | 677 / 2,337 | 41,396 / 264,301 | round 16 of 14,729 |
| `QF_LRA/sc/sc-17.base.cvc` | 13,457 / 18,021 | 624,955 / 891,292 | round 1 |

- Pine: cvc5 sends the first nonlinear lemmas, and so creates their SAT
  variables, in node-id order of the monomials (`u·v` before `v·v`), telos in
  another; the SAT solver then decides another literal. The preprocessed
  assertions are the same up to that order (`scripts/fuzz/pp.py`).
- `sc-17`: cvc5 sends 34 splits `(or (<= x p) (>= x p))` of equalities
  (`outputUnateEqualityLemmas`) that telos drops as sent. The split rewrites to
  the disjunction of the equality's two bounds. cvc5 had sent that disjunction
  with the other bound first (in node-id order, `proveOr`), so it is new to
  cvc5's cache of lemmas; telos had sent it in the split's order. The clauses
  are the same, but the SAT solver's watches differ from then on.

Both are differences in imitating cvc5's node ids (`cvc5Order`). Telos's
search is about as good on `sc-17` (2,380 conflicts, cvc5 2,203), and worse on
Pine (282 and 173; 2.3 times cvc5's pivots per check).

**Each row addition** costs 1.8 times cvc5's on `sc-17` and 4.4 times on Pine,
where most of the time is GMP's gcd in `Rat.mul` and `Rat.add`: the fractions
in telos's tableau come from another pivot history. Done: the merge buffer is
flat arrays by column, rows and columns are walked by their links instead of
copied into arrays, an entry's fields are read before it is changed (so it is
changed in place), and `DenseMap`'s small operations are inlined:

| File | Before | After | cvc5 |
|---|---|---|---|
| `QF_LRA/sc/sc-17.base.cvc` | 13.8 s | 11.8 s | 2.5 s |
| `QF_NRA/20200911-Pine/1599122161528074000` | 11.4 s | 11.2 s | 0.5 s |

These were timed with a load of about 10 on the machine. On the 80 arithmetic
files of item 2, the 53 that both builds solve take 51.4 s, from 52.3 s; the
traces are the same on the 54 that finish in 30 s.

**Not the broad cost.** On the six slowest of those files, pivoting is 0 to 20%
of the samples. On `sc-17`, telos spends about 7 s outside pivots and cvc5
0.8 s. That time is spread: the bounds queue (10%), other theory-engine work
(10%), propagation candidates (7%), SAT propagation (7%) and signals (5%).

**Next, if pursued:** the two node-order differences above, which belong to
fidelity (fuzzing), not speed, though Pine would likely gain; and the spread
costs of the arithmetic solver outside pivots.

## 5. One rewrite cache for all preprocessing passes (done: not worth it now)

The patch named here was not on the machine, so this was measured with a new
prototype: the cache of the first `rewrite` pass kept for `rewrite (2)` and
`theory-preprocess`, without the numbers of the nodes it created (each pass
numbers those in its own order). It was not kept.

**The gain is small.** On 303 sampled files (the quantifier-free, arithmetic
and quantified samples of items 2 and 3), the 266 that both builds solve in
20 s take 167.9 s, from 169.4 s (0.9%, within the noise of a loaded machine).
The profiling build (`scripts/build-profile.sh`, `--profile`) shows why: on
the 268 files that finish, the passes take 18.2 s in all, and the rewriting
that a shared cache could save is a part of `rewrite (2)` (0.9 s) and of
theory preprocessing's rewrites (3.5 s). The largest passes are
`theory-preprocess` (5.9 s) and `non-clausal-simp` (5.1 s).

**It changes the preprocessed assertions** of 8 of the 290 files that finish
in 30 s, and moves one away from cvc5: on
`QF_ANIA/20230321-UltimateAutomizerSvcomp2023/lcm2.c_AllErrorsAtOnce_Iteration3_0`
(identical to cvc5 before, `scripts/fuzz/pp.py`), theory preprocessing makes
two more purification skolems, and the file is no longer solved in 20 s (from
1.5 s). A rewrite cached in one pass depends on the order of the nodes that pass
created, and the next pass numbers those nodes again, by its certificate
(`PassOrder.update`), not in their order of creation. So the same term can
reach a pass in two normal forms. cvc5's node ids never change, so its cache
has no such problem. A faithful shared cache needs the passes to keep the
creation order of the nodes the rewriter made.

**Seen on the way:** the side conditions of certified rewrite steps
(`static: side conditions`, 7.6 s of the profile, 5.8 s of it
`arith_poly_norm_rel`) are checked mostly while solving, not in the passes:
about 4.5% of the sample's time, spread over many files.

## No single cause found (first sample)

`QF_NRA/LassoRanker/CooperatingT2/heidy8.t2.c_Iteration1_Loop_4-pieceTemplate.smt2`
(cvc5 4.0 s, telos 19.1 s): the samples are spread over the SAT solver, equality
reasoning and arithmetic.

## Not solved by telos (first sample)

There are 16 such files in the first sample: 14 ran into the 20 s limit and 2
answered `unknown`. Rerun at `6b47016`: `piVC_5cee0c` is solved (10.1 s);
`sll_to_dll_rev-1.i_69` answers `unknown` at once, as cvc5 (`eb203989c3`) now
does too (its status is `unknown`); the others are as below.

Five of the 14 are very fast in cvc5. They are probably search divergence, which
has lower priority, but this has not been confirmed:

| File | cvc5 |
|---|---|
| `AUFDTLIA/20172804-Barrett/fmf-cav2013/agreement/agree517.smt2` | 0.03 s |
| `AUFDTLIA/20172804-Barrett/fmf-cav2013/agreement/agree523.smt2` | 0.06 s |
| `ALIA/20230321-UltimateAutomizerSvcomp2023/sll_to_dll_rev-1.i_69.smt2` | 0.06 s |
| `ALIA/piVC/piVC_5cee0c.smt2` | 0.23 s |
| `UFNIA/lahiri-cav09-storm-queries/daytona_example_2_3_4_1.smt2` | 0.62 s |

These two answer `unknown` because the model check could not evaluate an
assertion. That is a gap in model evaluation, not a speed problem:

- `LIA/psyco/166.smt2`
- `NIA/20190429-UltimateAutomizerSvcomp2019/Problem17_label54_false-unreach-call.c_9.smt2`
