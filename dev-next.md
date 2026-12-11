# What to do next for telos performance

December 11, 2026, at commit `d8de6bb`.

Recommended order:

1. ~~Node numbering in preprocessing~~ (done)
2. ~~The small arithmetic refutation step~~ (done)
3. E-matching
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

## 3. E-matching

**File:** `AUFLIRA/why/smtlib547570.smt2`, cvc5 1.1 s, telos 8.3 s. It is 7 of
the 37 s gap on quantified files.

**Cause:** 19 of 40 samples are in matching (`emGetMatch` and `emNextMatch`,
`Telos/Solver/Theory/Quantifiers/Ematching/InstantiationEngine.lean`). Hash table
lookups and comparisons of equal terms are among the most frequent innermost
frames, so step 1 may help here too.

**First:** find out what the other quantifier samples are doing, and sample a
few more files:
- `UFNIA/spec_sharp/specsharp-WindowsCard.36…` (4.0 and 9.0 s)
- `UFDTLIA/20241211-verus/anvil/splinterdb-smt-betree__LinkedBetree_v.39` (1.6 and 5.5 s)
- `UFDTNIA/2019-Gleiss/non-interference/10-ni-rsa-exponentiation.spec` (0.3 and 3.9 s)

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
