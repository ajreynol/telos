# What to do next for telos performance

December 11, 2026, at commit `d8de6bb`.

Recommended order:

1. ~~Node numbering in preprocessing~~ (done)
2. ~~The small arithmetic refutation step~~ (done)
3. ~~E-matching~~ (done)
4. Simplex row updates
5. One rewrite cache for all preprocessing passes

E-matching is third because quantified files are a small part of the gap to
cvc5, and the first two steps look like smaller changes with larger gains.

## Where telos stands

The sample has 492 non-BV benchmarks that cvc5 solves within 5 s. telos solves
476 of them within 20 s, with no contradicting answers. cvc5 is run as
`cvc5 --safe-mode=safe --sat-solver=minisat --ee-mode=central`.

On the files both solve:

| | Files | cvc5 | telos | Gap |
|---|---|---|---|---|
| Quantified | 167 | 36 s | 73 s | 37 s |
| Quantifier-free | 309 | 79 s | 335 s | 256 s |

The logics with the largest gaps:

| Logic | Files | cvc5 | telos |
|---|---|---|---|
| QF_IDL | 18 | 12.3 s | 78.7 s |
| QF_NRA | 19 | 11.2 s | 48.5 s |
| QF_LIA | 44 | 14.0 s | 40.8 s |
| QF_NIA | 22 | 3.5 s | 29.7 s |
| QF_UF | 21 | 7.3 s | 28.2 s |
| QF_LRA | 17 | 7.1 s | 26.5 s |
| QF_LIRA | 1 | 2.0 s | 18.9 s |

These are wall times from before the preprocessing speedup (`d8de6bb`), and
builds were running during part of the telos run. They are good enough to
choose what to work on, not to quote as results.

The causes below come from 40 stack samples per file, on one file each. How
many other files share a cause has not been measured.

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

## 4. Simplex row updates

**Files:**
- `QF_NRA/20200911-Pine/1599122161528074000.smt2`, cvc5 0.7 s, telos 9.3 s:
  29 of 40 samples are in row updates, 15 of them adding large fractions.
- `QF_LRA/sc/sc-17.base.cvc.smt2`, cvc5 2.1 s, telos 11.0 s: 20 of 40.

**Cause:** adding a multiple of one row to another
(`rowPlusBufferTimesConstant`, `Telos/Solver/Theory/Arith/Linear/Matrix.lean:218`).
This probably affects the most files, but it is real work and the hardest to
make faster.

**First:** compare the number of pivots with cvc5, which does 13,457 on
`sc-17`. If telos does many more, the cause is the search, not the row updates.

## 5. One rewrite cache for all preprocessing passes

cvc5 keeps its rewrites for the whole run. telos starts with an empty cache in
each pass. A patch that shares it is at
`~/ai-dev/tmp/telos-notes/shared-rewrite-cache.patch`. It builds, but it changes
the preprocessed assertions of 24 of 473 files.

**Before using it:** compare those 24 files with cvc5 (`scripts/fuzz/pp.py`),
and measure the speedup, which has not been done.

## No single cause found

`QF_NRA/LassoRanker/CooperatingT2/heidy8.t2.c_Iteration1_Loop_4-pieceTemplate.smt2`
(cvc5 4.0 s, telos 19.1 s): the samples are spread over the SAT solver, equality
reasoning and arithmetic.

## Not solved by telos

There are 16 such files in the sample: 14 ran into the 20 s limit and 2 answered
`unknown`.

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
