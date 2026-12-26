# What telos proves

telos is an SMT solver written in Lean. Lean's kernel checks theorems that
state what its answers mean. This page gives those theorems, explains why the
answers can be trusted, and says what the theorems rely on and what is not
part of them. For an overview of telos, see the [front page](../README.md).
[`TRUSTED.md`](../TRUSTED.md) sorts all of telos's code into what is trusted,
what does not need to be trusted, and what is not part of the theorems. Paths
are relative to the repository root.

## The theorems

The theorems are in [`verification/TelosFull/Main.lean`](TelosFull/Main.lean):

| Theorem | Guarantee |
|---|---|
| `Telos.runScript_unsat_correct` | If `telos FILE` answers `unsat`, the input assertions have no model. |
| `Telos.runScript_sat_correct` | If `telos FILE` answers `sat`, the input assertions have a model. |
| `Telos.runScript_model_correct` | The model and the values printed after that `sat` are those of one such model. |
| `Telos.solve_unsat_correct`, `Telos.solve_sat_correct` | The same for `telos --solve`, and for calling the solver from Lean. |
| `Telos.rewrite_correct` | Rewriting a well-typed term gives an equivalent term. |
| `Telos.preprocess_correct` | The preprocessed assertions are equivalent to the input assertions. |

```lean
theorem Telos.runScript_unsat_correct (h : .answer .unsat ∈ (Frontend.runScript sc o).out) : sc.satisfiability false
theorem Telos.runScript_sat_correct   (h : .answer .sat   ∈ (Frontend.runScript sc o).out) : sc.satisfiability true
theorem Telos.runScript_model_correct (h : .answer .sat   ∈ (Frontend.runScript sc o).out) :
    ∃ M : Solver.Model, sc.HasModel M.interp ∧ ∀ c ∈ (Frontend.runScript sc o).out, c.Shows sc M
theorem Telos.solve_unsat_correct (h : Frontend.solve sc u vs = .ok .unsat) : sc.satisfiability false
theorem Telos.solve_sat_correct   (h : Frontend.solve sc u vs = .ok .sat)   : sc.satisfiability true
theorem Telos.rewrite_correct (t : Node) (h : t.WellTyped) : t.Equiv (rewrite t)
theorem Telos.preprocess_correct (as : List Node) (h : (Preprocess.inputNode as).WellTyped)
    (opts : Preprocess.PPOptions := {}) :
    (Preprocess.inputNode as).Equiv (Preprocess.preprocessCert as opts).1
```

`Frontend.runScript sc o` is what `telos FILE` runs on the script `sc`, with the
user's options `o`. Its output `out` is the list of telos's responses. A response
`.answer a` is the answer of a `check-sat`, as opposed to a model or an `echo`, so
the theorems are about the answers that telos prints. `Frontend.solve sc u vs`
is what `telos --solve` runs. The same file proves the general forms
`solveScript_unsat_correct` and `solveScript_sat_correct`, which hold for every
option of the solver's pipeline, including `telos --theory-events`.

## What they mean

"Model" and "equivalent" are not telos's own notions. They come from
[Logos](https://github.com/cvc5/logos), the verified checker for CPC, cvc5's
proof format. Logos defines the semantics of SMT terms in Lean and proves its
proof checker sound in that semantics. telos's theorems use the same
semantics. So an `unsat` from telos establishes the same fact as a CPC
refutation that Logos's checker accepts.

**`sat` and `unsat`.** The solver's theorems conclude `sc.satisfiability b`
(`verification/TelosProofs/Solver/Correct.lean`):

```lean
-- telos
def Frontend.Script.satisfiability (sc : Script) (b : Bool) : Prop :=
  ∃ as, inputAssertions sc = .ok as ∧ eo_satisfiability (Preprocess.inputNode as).toEo b

-- Logos (Cpc/Spec.lean, Cpc/SmtModel.lean)
def eo_satisfiability (t : Term) (b : Bool) : Prop := smt_satisfiability (__eo_to_smt t) b
inductive smt_satisfiability : SmtTerm → Bool → Prop
  | intro_true  (t) : (∃ M, model_wf M ∧ __smtx_model_eval M t = .Boolean true) → smt_satisfiability t true
  | intro_false (t) : (∀ M, model_wf M → __smtx_model_eval M t = .Boolean false) → smt_satisfiability t false
```

In words, telos reads the script's assertions, conjoins them, and translates
the conjunction to a Logos term. `unsat` means that this term is false in every
well-formed model. `sat` means that it is true in at least one.

An answer's meaning therefore passes through three steps. The theorems are
stated with the last two, which are trusted. The first is not part of them:

| Step | From → to | Code | Status |
|---|---|---|---|
| Reading | SMT-LIB text → telos terms (`Node`) | `Frontend.readScript` and `Frontend.inputAssertions` (`Telos/Frontend/`) | **not part of the theorems**, partly tested against Logos's parser |
| Translation | telos term → Logos term | `Node.toEo` (`Telos/Core/Node/ToEo.lean`) | trusted specification |
| Semantics | Logos term → value in a model | Logos (`Cpc/Spec.lean`, `Cpc/SmtModel.lean`) | trusted specification |

**Models.** `runScript_model_correct` names the model `M` of a `sat`, telos's own
data structure (`Solver.Model`), and says two things about it:

- `sc.HasModel M.interp`: the conjunction of the assertions is true in `M.interp`,
  the well-formed Logos model that `M` stands for.
- `c.Shows sc M`, for each response `c` of the run: if `c` is a model, it is `M`,
  and its text is `printModel` of `M`. If `c` holds the values of a `get-value`,
  each is equal to its term in `M.interp`, and the text is `printValues` of them.

telos completes the model before it checks it: a declared symbol that the input
does not mention gets a default value. So the model that is checked is the one
that is printed. What the theorem does not say is that the printed text means
`M` ([Printed models](../TRUSTED.md#printed-models)).

**Equivalence.** The rewriter's and the preprocessor's theorems use
`Node.Equiv` (`verification/TelosProofs/Core/Spec.lean`). `t.Equiv s` says
that the formula `(= t s)` is well typed and valid. So `t` and `s` have the
same type, and they have the same value in every well-formed model. A CPC
proof of `(= t s)` establishes exactly this.

## Why the answers can be trusted

telos's search is not verified, and it does not need to be trusted. This
includes the SAT solver (a port of cvc5's MiniSat), the theory solvers and the
model builder. Before telos gives an answer, a checker that is proven sound
has to accept it. A bug in the search can make telos answer `unknown` or
differ from cvc5. It cannot make telos give a wrong `sat` or `unsat`.

**`unsat`** needs a certificate of the refutation, which a proven checker
accepts (`SatProof.Cert.check_sound`,
`verification/TelosProofs/Solver/Prop/SatProof.lean`). The checker recomputes
every step from the clauses instead of taking it from the solver:

- the input clauses come from the CNF of the assertions;
- each clause the SAT solver learned must follow from the clauses before it by
  unit propagation, ending with the empty clause;
- each theory conflict or lemma has its own justification. This is an equality
  proof (`Telos/Solver/Theory/Uf/EqProof.lean`), a Farkas combination for
  linear arithmetic (`Telos/Solver/Theory/Arith/Linear/LinCert.lean`), or a
  CPC proof of the lemma, such as those for nonlinear arithmetic
  (`Telos/Solver/Theory/Arith/Nl/LemmaProof.lean`). If a lemma has no proof
  yet, as with some string lemmas, it is left out of the certificate. A
  refutation that needs it then ends in `unknown`.

When the input is a conjunction of literals, telos skips the SAT solver. A
proven procedure recomputes the explanation of the conflict
(`EE.explainLitV_sound`), or an equality proof certifies it.

**`sat`** needs a model that satisfies the input. telos builds a model
(`Telos/Solver/Theory/Model.lean`) and evaluates the input assertions in it.
The model builder does not need to be trusted, because the evaluator is proven
to compute Logos's evaluation (`Solver.satisfies_sound`).

When a certificate does not check, telos says so. It answers `unknown` with a
reason such as `cert-unsat/missing-proof` or `cert-sat/model-false`.

**Steps.** The rewriter, the preprocessor and the theory certificates justify
each step by a rule of CPC, and Logos proves every rule sound. telos uses
three kinds of step (`Telos/Core/Step/`):

- **Replayed:** telos builds the step's CPC proof and checks it with a
  compiled checker that is proven equivalent to Logos's. This is simple, but
  the checker traverses terms as trees, which is slow on large shared terms.
- **Static:** telos checks a cheap side condition. A theorem proves once that
  the condition implies that Logos's checker would accept the step. Arithmetic
  normalization works this way.
- **Semantic:** telos checks a side condition. A theorem proves once that the
  condition implies equivalence in Logos's semantics, with no CPC proof
  involved. Substitution and Boolean propagation work this way.

The ways of combining steps, such as congruence, transitivity and rules with
premises, are also proven once. So the rewriting and preprocessing strategies
do not need to be trusted. A bug in them can make telos miss a rewrite. It cannot make
telos produce a term that is not equivalent.

**Printed proofs.** With `--proof`, telos prints a CPC proof that Ethos or
Logos can check independently of telos. Ethos does not rely on Lean. The theorems do not depend on
these proofs. telos computes its result the same way whether or not a proof is
requested, and this is proven (`simplify_output`, `postAssertsFull_output`).

## What the theorems rely on

- **Logos's specification** at the commit pinned in `lakefile.toml`: its terms,
  their translation to SMT terms, the SMT type checker and the model semantics.
  Logos's checker and rules are not in this list, since Logos proves them
  sound.
- **telos's specification:** the translation of telos's terms and types to
  Logos terms (`Telos/Core/Node/ToEo.lean`), which must match how cvc5 prints
  each term in CPC, and the two definitions above, `Node.Equiv` and
  `Script.satisfiability`.
- **Lean:** the kernel and its three standard axioms, `propext`,
  `Classical.choice` and `Quot.sound`. The proofs use no `sorry`, no declared
  axiom and no `native_decide`, and `verification/TelosProofs/Axioms.lean`
  fails the build otherwise. Running telos also relies on Lean's compiler and
  runtime.

[`TRUSTED.md`](../TRUSTED.md) lists the files and what to check when reviewing
them.

## What is not part of the theorems

The theorems start from the script as telos read it and end with the answers
that telos prints. A bug outside that range can make what you see
wrong while every theorem still holds. These gaps need more work:

- **Reading the script.** A bug in telos's SMT-LIB reader (`Telos/Frontend/`)
  could make telos solve a different problem from the one written.
  Only its first step, from characters to S-expressions, has a theorem
  (`Lex.readSexps_eq`, in [`Core/Sexp.lean`](TelosProofs/Core/Sexp.lean)).
- **The text of printed models.** `runScript_model_correct` is about the model that
  telos prints, not about how it is written. CI checks the text with cvc5.
- **Printed terms.** The rewriter's and preprocessor's theorems are about
  terms, not about the text printed for them.
- **Printed proofs.** An external checker can check them, but nothing compares
  their assumptions with the script.
- **The command line.** `Main.lean` reads the options and prints the responses.
  It is short enough to review.
- **The SAT solver alone.** `telos --dimacs` answers `unsat` without checking
  a refutation.

For each one, [`TRUSTED.md`](../TRUSTED.md#not-part-of-the-theorems) says what
tests cover it today and what would close it.

Two other things are not proven, but they cannot make an answer wrong. telos
may answer `unknown`, and its search may differ from cvc5's, which differential
fuzzing on cvc5's traces tests.

## What Noesis proves about the input text

Suppose a script asserts `p` and `(not q)` for two Boolean constants. If a
reader mistook `q` for `p`, the solver could correctly refute the assertions
it received even though the script is satisfiable.
[Noesis tests this case](https://github.com/ajreynol/noesis/blob/5fe15dfbc78c29341a90b0de2c8a5727c0ab7cd2/probes/telos/SolverTests.lean#L204)
by passing in a different parsed script.

Noesis reads the SMT-LIB text independently. Before preprocessing, it
compares the entire list of assertions, in order, with the Logos translations
of the nodes returned by `Frontend.inputAssertions`. A mismatch stops the
call before solving. An assertion that telos could not read does too
(`Frontend.readScript_assertions_read`, in
[`Correct.lean`](TelosProofs/Solver/Correct.lean)).

For scripts with one query, Lean proves
[two results about `Noesis.TelosTheories.solve`](https://github.com/ajreynol/noesis/blob/5fe15dfbc78c29341a90b0de2c8a5727c0ab7cd2/probes/telos/TelosTheories.lean#L146-L151).

- `sat` means some well-formed Logos model satisfies every assertion in the
  text.
- `unsat` means every assertion in the text has a value in every such model,
  and none satisfies them all.

They [cover](https://github.com/ajreynol/noesis/blob/5fe15dfbc78c29341a90b0de2c8a5727c0ab7cd2/docs/spec.md#theories-through-logos)
Booleans, integers, reals, functions, arrays, bit-vectors, strings, sequences,
sets, tuples, datatypes and quantifiers, with the meaning that Logos gives the
operators. For Booleans and integers alone,
[a second pair of theorems](https://github.com/ajreynol/noesis/blob/5fe15dfbc78c29341a90b0de2c8a5727c0ab7cd2/docs/spec.md#telos-solving) uses a
meaning that Noesis defines itself, without Logos.

An error or `unknown` gives no verdict. The theorems do not cover printed
models or proofs. The `telos --check-proof` option checks exported proofs with
Kairos and does not run Noesis.

**How often the two agree.** On 2026-12-26, of the 2,263 problems in cvc5's
`regress0` and `regress1` that its safe mode accepts, Noesis and telos `70accb0`
read 2,208 the same. Noesis gives no answer for the others: it refuses 34 of
them, both refuse 18, and three are too large to compare.

**A theorem in place of the comparison.** Noesis also proves
[telos's reader correct](https://github.com/ajreynol/noesis/blob/5fe15dfbc78c29341a90b0de2c8a5727c0ab7cd2/docs/spec.md#teloss-parser)
for texts without definitions and datatypes, and without some rarer features
that are listed there. `solve` does not use this theorem yet.

**Reproducing the result.** Build `TelosFull` as below. Then, in a checkout of
Noesis:

```sh
lake build Noesis noesis
probes/telos/run.sh /path/to/telos/verification theories solve problem.smt2
```

Noesis `5fe15df` was tested with telos `70accb0`. Its proof about the reader
follows the reader's code, so it needs changes for a checkout in which that has
changed since.

## Checking the proofs

The proofs are a separate Lake project in this directory. It builds on Mathlib
and on Logos's proofs, and both publish prebuilt binaries:

```sh
lake -d verification exe cache get      # Mathlib (once)
scripts/fetch-logos-build.sh            # Logos's proofs (2 GB, once per Logos pin)
lake -d verification build TelosFull    # the theorems, and the audit of their axioms
```

Logos's CI publishes the build of its proofs for each commit on its main
branch, and the script downloads the one for the pinned commit. Lean does not
recheck the proofs of imported modules, so this trusts the Logos CI run that
built them. To remove this trust, skip the script. Lake then builds Logos's
proofs locally, which takes hours.

telos's proofs use a few of Logos's theorems: the checker's soundness
(`proven_from_empty_valid`), congruence, and facts about evaluation. They are
restated in one place, the class `LogosFacts`
(`verification/TelosProofs/Core/LogosFacts.lean`), and `TelosFull` proves
each one from the Logos theorem it restates.
