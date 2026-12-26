# Trusted base

This page sorts the parts of telos by what a bug in them could do. For what the
theorems state, see [What telos proves](verification/README.md).

| | What it means | What a bug could do | What it needs |
|---|---|---|---|
| **[Trusted](#trusted)** | The theorems rest on it. | Make the theorems mean something else, or make the program differ from what they are about. | Review. Keep it small. |
| **[Does not need to be trusted](#does-not-need-to-be-trusted)** | The theorems hold whatever it does. | Make telos slow, answer `unknown` or differ from cvc5. It cannot make an answer wrong. | Nothing. This is not a concern. |
| **[Not part of the theorems](#not-part-of-the-theorems)** | The theorems say nothing about it. | Make what telos reads or prints wrong, while every theorem still holds. | More work. Only tests cover it today. |

The last two are easy to confuse, because neither kind of code is proven
correct. What separates them is whether something proven stands behind the
code. A bug in the SAT solver cannot produce a wrong `unsat`, because a proven
checker rejects the bad refutation. A bug in the reader can make telos solve a
different problem from the one in the file, and no proven check notices.

In telos's documentation and comments, *untrusted* always means the second
kind, "does not need to be trusted". Code of the third kind is called "not part
of the theorems".

## Trusted

### The specification

These definitions say what the theorems *mean*. A mistake in them would make
the theorems true of the wrong thing. Review them as specifications, not as
code.

- **Logos's specification**: the term datatype (`Cpc/LogosTerm.lean`), the
  translation of terms to SMT terms, `__eo_to_smt` (`Cpc/SmtTranslate.lean`),
  the SMT type checker `__smtx_typeof` (`Cpc/SmtTyping.lean`) and the model
  semantics (`Cpc/SmtModel.lean`, `Cpc/Spec.lean`). The Logos commit is pinned
  in `lakefile.toml`. Logos's proof checker and rules (`Cpc/Logos.lean`,
  compiled from the CPC signature `Cpc.eo`) are not part of the specification,
  because Logos proves them sound against it.
- **The meaning of telos's terms**: the translation of telos's terms and types
  to Logos terms (`Telos/Core/Node/ToEo.lean`, `TypeToEo.lean`), together with
  the datatypes it translates (`Kind.lean`, `TypeNode.lean`, `SkolemId.lean`,
  `Node.lean`). The translation must match how cvc5 prints each term in CPC.
  Most of it is a table that gives each operator's CPC symbol and arity. The
  parts written by hand need the closest review:
  - the numbering of free constants (`constId` in `Node.lean`), shared with
    the printer and native comparisons of constant names.
  - the nil terminators of n-ary operators such as `+` and `str.++`
    (`typedNilOfType`);
  - skolems, each of which is the CPC term that cvc5 prints, such as
    `(@purify t)`;
  - datatypes, which mirror Logos's constructor by constructor.
- **The statements of the theorems**:
  - `Node.Equiv`, equivalence in Logos's semantics
    (`verification/TelosProofs/Core/Spec.lean`);
  - `Frontend.Script.satisfiability`, the satisfiability of a script's
    assertions, and, for `runScript_model_correct` only,
    `Frontend.Script.HasModel` and `Frontend.Response.Shows`
    (`verification/TelosProofs/Solver/Correct.lean`).

The translation and `Node.Equiv` use only Logos's specification. In
particular, they do not use Logos's checker or rules, and a check in CI
(`scripts/check/hygiene.sh`) enforces this.

### Tools

- The Lean 4 kernel, compiler, runtime and core library
  (`leanprover/lean4:v4.36.0`). The kernel checks the proofs. The compiler and
  the runtime matter for running telos, as the next section explains.
- The Logos CI run that built Logos's published proofs, which the build of
  the theorems downloads (`scripts/fetch-logos-build.sh`). Lean does not
  recheck the proofs of imported modules. Building Logos's proofs locally
  removes this.

### From the theorems to the executable

The theorems are about Lean definitions, but what runs is their compiled code.
Lean lets a definition carry a separate implementation that the compiler uses
instead (`unsafe`, `implemented_by`, `@[extern]`). That code can differ from
what the theorems are about, even if the compiler is correct. telos declares
no such implementation, and a check in CI (`scripts/check/hygiene.sh`)
rejects any. The executable still relies on a few that Lean itself provides:

- **Addresses of objects.** telos's terms share subterms in memory. Caches
  keyed by address avoid visiting a shared subterm once for each path to it.
  telos uses addresses only through two functions of Lean's core library,
  each of which requires a proof that the result does not depend on the
  address:
  - `withPtrEq` (through `withPtrEqDecEq`), an equality test that succeeds
    immediately for objects that are the same in memory;
  - `withPtrAddr`, which passes an object's address to a function proven to
    give the same result for any address. It is used only in
    `Telos/Core/PtrMemo.lean`. Those caches store each result together with a
    proof that it is the function's result, and they hide their contents
    (`Squash`). `ifSamePtr`, there too, only asks whether two objects are the
    same in memory, for a result proven unique. A wrong address could cost
    time, but it could not change a result.

  Where a cached result carries no such proof (`Node.ofEo`, `Node.rebuild`,
  the order of created nodes), telos keys the cache by hash and then compares
  for equality.
- **Computed fields** (`Telos/Core/Node/Node.lean`, `TypeNode.lean`): the hash
  and the type that each node stores. Lean generates their implementation,
  which stores the value in the object, as an `implemented_by`.
- **Lean's data structures and numbers**, such as arrays, hash maps, and `Nat`
  and `Int` (by GMP), which Lean's runtime implements.

Anyone who uses `native_decide` to check in Lean that telos answers `unsat`,
as [Hermeneia](https://github.com/ajreynol/hermeneia) does, trusts all of the
above inside the resulting proof.

telos's profiling code needs `unsafe` to time pure code. It is in
`profiling/`, which is not part of telos, and it is built only into a separate
executable for measurements (`scripts/build-profile.sh`).

### Axioms

The proofs contain no `sorry` and declare no `axiom`. The only axioms they use
are Lean's standard `propext`, `Classical.choice` and `Quot.sound`. The
build checks this and fails otherwise
([axiom audit](verification/TelosProofs/Axioms.lean)). In particular, no
theorem relies on `native_decide`, whose auxiliary axioms would trust the Lean
compiler in addition to the kernel. Logos's proofs at the pinned commit do not
rely on it either.

The theorems use a few of Logos's theorems, restated in one place
([`LogosFacts`](verification/TelosProofs/Core/LogosFacts.lean)) and proven from
Logos's proofs in [`TelosFull`](verification/TelosFull/Main.lean).

[CI](.github/workflows/ci.yml) builds the theorems and this audit only when it
is run manually. On every push it runs the solver's regressions and checks
the printed proofs with Ethos.

## Does not need to be trusted

None of the code in this section is a concern for correctness. A bug in it can
make telos miss a rewrite, answer `unknown` or differ from cvc5. It cannot make
telos return a term that is not equivalent, or give a wrong `sat` or `unsat`.
There are two reasons for this. Either the code itself is proven, or it only
makes proposals, and proven code checks each of them at run time.

### Code that is proven

- **The checkers** of refutations, models and rewrite steps, described below.
- **Native code next to the specification**, each part proven to agree with
  Logos:
  - the sort checks in `TypeNode.lean`. The theorem `TypeNode.valid_sound` in
    `verification/TelosProofs/Core/Node/CheckedSort.lean` proves that a
    successful check gives a valid translation, including for mutually
    recursive datatypes.
  - the type stored in each node (`Node.checkType` in `Node.lean`, using the
    rules in `CheckedRules.lean`). `Node.checkedType_sound` proves that a type
    it returns is the Logos type of the node's translation.
  - the on-demand typing query (`Node.fastTy` in `SmtTypeFast.lean`, using the
    rules in `KindTy.lean` and `TypeRules.lean`). Whenever it returns a type,
    `Node.fastTy_sound` proves it is the Logos type of the node's translation.
  - faster versions of Logos's functions that these files run
    (`Native/SmtGen.lean`, `LogosNative.lean`), each proven equal to Logos's
    definition.

### Rewriting and preprocessing

Every rewrite is a chain of certified steps (`Telos/Core/Step/`). telos takes a
step only if a run-time check passes, and that check is proven to imply
equivalence (`Certified.equiv`). The two kinds of basic step are

- **Static** (`Certified.static`): telos checks a side condition on its own
  terms. A theorem proves once that the condition implies that Logos's
  checker accepts the step (`StaticProc.provesEq`). No checker runs. The CPC
  proof is built only when a proof is printed.
- **Semantic** (`Certified.semantic`): telos checks a side condition. A
  theorem proves once that the condition implies that the step preserves
  equivalence in Logos's semantics (`SemProc.equiv`). No CPC proof is
  involved unless a proof is printed.

The ways of combining steps, such as congruence, substitution and rules with
premises, are proven once in the same way. So none of the following needs to be
trusted:

- the theories' rewriting strategies (`Telos/Rewriter/Theory/`) and the
  rewriter's control flow;
- the preprocessing passes (`Telos/Preprocess/`);
- the table of CPC rewrite rules (`Telos/Rewriter/Rules/Generated.lean`), the
  script that generates it (`scripts/gen/rules.py`) and the matcher
  (`Telos/Rewriter/Rules/Match.lean`);
- the term orders (`Order.lean`, `NodeOrder.lean`).

### Solving

This covers the SAT solver and the CNF conversion (`Telos/Solver/Prop/`), the
equality engine, the theory solvers, the model builder, and the code that
builds certificates (`Telos/Solver/Theory/EqBuild.lean`).

- **`unsat`** stands only if a certificate of the refutation passes a proven
  checker (`Telos/Solver/Prop/SatProof.lean`, `Cert.check_sound`). Each clause
  that the SAT solver learned must follow from the clauses before it by unit
  propagation. Each theory conflict or lemma must be certified in one of
  three ways:
  - by an explanation from input literals that a proven procedure recomputes
    (`Telos/Solver/Theory/Uf/Explain.lean`, `EE.explainLitV_sound`). The
    procedure checks each fact it uses, so it is sound whatever state the
    equality engine is in;
  - by a linear arithmetic certificate
    (`Telos/Solver/Theory/Arith/Linear/LinCert.lean`): Farkas combinations,
    case splits and cuts, checked on telos's terms;
  - by an equality proof from input literals
    (`Telos/Solver/Theory/Uf/EqProof.lean`), whose theory steps are of the
    three kinds above.
- **`sat`** stands only if telos's model (`Telos/Solver/Theory/Model.lean`)
  satisfies the input assertions. telos evaluates them in the model with an
  evaluator proven to agree with Logos's evaluation in a well-formed Logos
  model (`Solver.satisfies_sound`).

The user's options (`Preprocess.UserOptions`) do not need to be trusted either.
The theorems hold for every value of them, so misreading one cannot make an
answer wrong.

### Tests

The tests, the fuzzers and the independent checker in `TelosTests/Check/` run
outside the solver, and the theorems do not use them. They matter for the next
section, where they are all there is.

### What the theorems do not promise

telos may answer `unknown`, run out of time, or differ from cvc5. No theorem
rules this out, and fuzzing and the testbed track it. It is a limitation, not a
risk: it cannot make an answer wrong.

## Not part of the theorems

The solver's theorems start from a script that telos has already read
(`Frontend.Script`) and end with the answers in the output of
`Frontend.runScript`. They say nothing about the step from the file to that
script, or about the models, terms and proofs that telos prints. The gaps are
listed with the most serious first.

### Reading the script

- **Code:** `Telos/Frontend/Script.lean` and `Elab.lean`, with a table of CPC's
  symbols generated from Logos's parser (`SmtOpsGen.lean`), and
  `Frontend.inputAssertions` in `PostAsserts.lean`.
- **What can go wrong:** telos solves a different problem from the one in the
  file. Its answer is right for the assertions it read and can be wrong for
  the file. The theorems cannot notice, because their statement takes the
  assertions from this same code.
- **Covered today by:** two comparisons with other readers, on the files in
  `test/`, and one that can be made for any file.
  - `scripts/check/reader-cvc5.py` has telos print the assertions it read
    (`--pre-asserts`: those of the theorems, with the casts from `Int` to
    `Real`), and asks cvc5 whether each is equivalent to the one in the file.
    It uses no part of telos's reader. CI runs it on every push. It relies on
    telos's printing of terms, on cvc5, and on a small reader of
    s-expressions of its own.
  - `telos-reader-check` (`ReaderCheck/`) compares the terms with those that
    Logos's parser reads, whose meaning the specification gives. CI runs it only
    when started manually. Both sides start from telos's `prepareScript`, which
    splits the text and reads the commands, and telos's `castApp` makes the casts
    on both.

    These two test the files they run on. They prove nothing about others.
  - [Noesis](verification/README.md#what-noesis-proves-about-the-input-text)
    reads the file itself and compares, when telos is run through it. Lean
    proves that an answer then holds for the text of the file, so there neither
    the reader nor `Node.toEo` has to be trusted to interpret the text. What has
    to be is [Noesis's specification](https://github.com/ajreynol/noesis/blob/5fe15dfbc78c29341a90b0de2c8a5727c0ab7cd2/docs/frontend.md#10-what-has-to-be-trusted),
    Logos's semantics, and the UTF-8 decoding of the file. `telos FILE` does not
    run Noesis.
- **To close it:** prove the reader correct against Noesis's specification of
  SMT-LIB, so that no comparison is needed.
  - Done, in Noesis: [the reader is correct](https://github.com/ajreynol/noesis/blob/5fe15dfbc78c29341a90b0de2c8a5727c0ab7cd2/docs/spec.md#teloss-parser)
    for texts without definitions and datatypes, and without some rarer features
    that are listed there. The proof is about telos `70accb0`; a change of the
    reader needs a change of the proof. telos does not depend on Noesis, so its
    own theorems still start from the script as telos read it.
  - The proof starts from `Lex.readSexps_eq`
    ([`Core/Sexp.lean`](verification/TelosProofs/Core/Sexp.lean)), which says, for
    every text, what `readSexps` reads, as a recursive function on the characters.
  - Left: definitions, datatypes and those features. Nothing in the reader's code
    stands in the way: it uses no `partial` function, about which Lean could prove
    nothing (`TelosTests/ReaderTotal.lean` checks this).

### Printed models

- **Code:** `Telos/Frontend/ModelPrint.lean` (`get-model`, `get-value`,
  `--dump-models`).
- **What the theorems say:** `runScript_model_correct` covers the model up to its
  text. The assertions are true in the model `M` that the solver returns, every
  model that telos prints is `printModel` of that `M`, and every value that
  `get-value` prints is `valueStr` of the value of the term in `M`.
- **What can go wrong:** `printModel` or `valueStr` writes something else than
  what `M` means (`Model.interp`), for instance the wrong number for an element of
  an uninterpreted sort. Two things are known to be written differently:
  - the comment `; cardinality of U is n` counts the elements that the model
    mentions, as cvc5's does, also when the theorem reads `U` as infinite. It
    reads `U` as finite only for a model that needs it, which only
    `--finite-model-find` gives;
  - a declared symbol that the input does not use can lack a value in `M`: a
    regular expression, an array indexed by arrays, or an array to a datatype
    from a finite sort. telos prints `?` for it, or a default if the index sort is
    an uninterpreted one.
- **Covered today by:** `scripts/check/models.py`, which CI runs on every push. It
  puts each printed model back into its script and asks cvc5 whether the
  assertions hold. It uses neither telos's reader nor its evaluator. The output
  of `get-value` is only compared with expected outputs.
- **To close it:** define what the printed text means, and prove that it means
  `M`. [Noesis](https://github.com/ajreynol/noesis) already defines the meaning of
  `define-fun`.

### Printed terms

- **Code:** `Telos/Core/Node/Print.lean` and `PrintLet.lean`, and the printing
  in `Simplify.lean` and `PostAsserts.lean`.
- **What can go wrong:** `simplify` or `--post-asserts` prints a term other
  than the one that `rewrite_correct` and `preprocess_correct` are about. Also,
  `--post-asserts` prints skolems as declared constants, as cvc5 does, so the
  text does not say what they stand for. The two theorems are also stated for
  the default term order and rewriter options, which these modes can change,
  although each result carries its own certificate.
- **Covered today by:** fuzzing, which compares the output with cvc5's and asks
  cvc5 whether rewritten terms are equivalent to their inputs, and by
  expected outputs.
- **To close it:** prove that reading a printed term gives the term back.

### Printed proofs

- **Code:** `Telos/Core/Proof/`, `Telos/Core/RuleNames.lean`,
  `Telos/Preprocess/ProofExt.lean`, `Telos/Solver/Theory/Uf/EqProofCpc.lean`
  and `Telos/Frontend/FullProof.lean`.
- **What can go wrong:** telos prints a proof that does not check, or a proof
  of something other than the input. An external checker such as Ethos or
  Kairos catches the first. It does not catch the second, since it checks the
  proof from the assumptions printed in the proof itself. telos's answers never
  depend on printed proofs.
- **Covered today by:** CI, which checks printed proofs with Ethos. With
  `--check-proof`, telos runs Kairos on each proof and prints only those it
  finds `correct`. By default a proof is printed without a check. Nothing
  compares a proof's assumptions with the script.
- **To close it:** compare the assumptions of a proof with the assertions of
  the script, independently of telos.

### The command line

- **Code:** `Main.lean`, which reads the options and the file, chooses what to run
  and prints the responses.
- **What can go wrong:** little code is left here. The theorems cover each `sat`
  and `unsat` among the responses of `runScript` (`telos FILE`), and the answers
  of `solve` (`--solve`) and `solveScript` (`--theory-events`). `Main.lean` prints
  these with `Response.toString` and `Answer.name`.
- **Covered today by:** the regressions, which compare the printed answers with
  the expected ones.
- **To close it:** nothing planned. It is short enough to review.

### The SAT solver alone

- **Code:** `telos --dimacs` (`Telos/Solver/Prop/Minisat/Dimacs.lean`), a
  development tool that runs the SAT solver on a DIMACS file.
- **What can go wrong:** a wrong `unsat`. This mode checks no refutation, so
  nothing proven stands behind the answer. For `sat`, it does check the
  model against the clauses.
- **Covered today by:** fuzzing against cvc5 (`scripts/fuzz/sat.py`).
- **To close it:** check the refutation with the proven checker that SMT-LIB
  input already uses.
