# Design

telos is an experimental port of cvc5's rewriter, preprocessor and theory
engine to Lean 4, for the single-query scripts of cvc5's safe mode (README,
"Scope"). It is not the successor of cvc5. Four theorems state what is proven
of it, with respect to Logos's semantics: `solve_unsat_correct`,
`solve_sat_correct`, `rewrite_correct` and `preprocess_correct`. They hold
of the code as it runs: the parts that are not proven (the search, the
strategies, the model builder) produce certificates or models, and proven code
checks them at run time. A rewrite or preprocessing step is checked in one of
three ways (*Certified rule steps*): a CPC step is replayed through the CPC
checker; a static step has a side condition on nodes, proven once to imply
that the checker accepts it; a semantic step has a side condition on nodes,
proven once to imply equivalence. Only the first runs a proof checker. The aim
is to make every step static or semantic (*Roadmap*). This document began as
the design of the rewriter, and its sections on the rewriter are the most
detailed. The theory engine is in `theory-engine-plan.md`, the
preprocessor in `preprocessor-plan.md`, and `cvc5-map.md` says where each of
cvc5's files is ported. `solver-plan.md` holds the earlier, broader plan for a
full solver; its notes on Logos still apply.

## Goals

1. **Proven correct with respect to a specification.** `Telos.rewrite_correct`
   proves that the rewriter preserves equivalence in Logos's semantics. No
   `sorry`, no new axioms (`TRUSTED.md`).
2. **In sync with CPC by construction.** The rewrites are the CPC rules (RARE
   rewrites and theory rewrites) that Logos compiles from the Eunoia signature and
   proves sound. telos adds no rewrite of its own, so every rewrite telos
   performs is one a CPC proof can justify. With `--proof`, every rewrite also
   produces such a proof. For a static or semantic step, the proof is built
   only when it is printed.
3. **Faithful to cvc5, by testing.** `Node`, `Kind`, `TypeNode`, `TheoryRewriter`
   and `RewriteResponse` mirror cvc5's, with cvc5's names. Which rule to apply,
   and when, mirrors cvc5's C++ theory rewriters. That telos reaches the same
   normal forms as cvc5 is checked by differential fuzzing, not proved. cvc5's
   rewriter has no formal specification to prove it against.

Non-goals for now: matching cvc5's speed, and termination proofs (fuel is used).

## Scope: cvc5's safe mode

telos ports only what cvc5 supports in safe mode, and only single-query
scripts (README, "Scope"). Safe mode is cvc5's `--safe-mode=safe`
(`SetDefaults::setDefaultsPre` and `IllegalChecker` in cvc5). Out of scope, so
not to be ported:

- the theories safe mode disables: floating-point, bags, separation logic,
  finite fields;
- higher-order logic (`--uf-ho-exp`): lambdas, and the set operators taking
  functions (`set.map`, `set.filter`, `set.all`, `set.some`, `set.fold`);
- cardinality constraints (`--uf-card-exp`);
- the datatypes extension (`--datatypes-exp`): `match`, nullables,
  codatatypes;
- the arithmetic extension (`--arith-exp`): transcendentals, `^`, `iand`,
  `int.pow2`, `int.log2`, `sqrt`;
- the sets extensions: `set.card` (`--sets-card-exp`), relations
  (`--rels-exp`), `set.complement` and `set.universe` (`--sets-exp`);
- constant arrays (`store_all`, `--arrays-exp`);
- rewrites safe mode turns off: variable elimination by entailed equalities
  (`--var-ent-eq-elim-quant`: string equations, and bit-vector `concat` on the
  path to the variable).

In scope: Booleans, UF, linear and non-linear arithmetic (with `div`, `mod`,
`abs`, `to_int`, `is_int`), bit-vectors (with `int_to_bv`, `bv_to_nat`),
arrays, strings and sequences, regular expressions, sets without the
extensions above, datatypes (including parametric ones and tuples), and
quantifiers. On these, the one safe-mode setting that changes cvc5's rewriter
is `--no-var-ent-eq-elim-quant`, which the fuzzer passes (`--safe-mode=safe`
itself rejects the expert options the fuzzer needs, such as
`--print-arith-lit-token`).

The arithmetic normal form and the string rewrites are those of the pinned
cvc5 (`cvc5.toml`), which includes PRs #13170 (division has real arguments,
`to_real` removed from the monomials of sums) and #13167 (string rewrites, and
`IDOF_NORM_PREFIX` moved to the extended rewriter).

## Architecture

```
Node ──toEo──▶ Eo.Term ──__eo_to_smt──▶ SmtTerm ──__smtx_model_eval──▶ SmtValue
 (telos)        (Logos)                  (Logos)                         (Logos)
```

Five layers, from the bottom:

| Layer | Where | Trusted? | Proof cost per rule |
|---|---|---|---|
| `Node` and its semantics (`toEo`) | `Telos/Core/Node/` | specification | — |
| Certified rule step | `Telos/Core/Step/Certified.lean` | verified once | none |
| Rule database | `Telos/Rewriter/Rules/` (generated) | untrusted | none |
| Theory strategies | `Telos/Rewriter/Theory/` (hand-written) | untrusted | none |
| Driver (`rewriteWith`) | `Telos/Rewriter/` | verified once | none |

A wrong rule database or strategy can lose rewrites, or differ from cvc5. It
cannot make telos unsound.

The code is in Lake libraries by layer (`lakefile.toml`): `TelosCore`
(`Telos/Core/`: nodes, their semantics, certified steps, proof output),
`TelosRewriter` (`Telos/Rewriter/`: rule database, strategies, driver),
`TelosPreprocess` (`Telos/Preprocess/`), `TelosSolver` (`Telos/Solver/`) and
`TelosFrontend` (`Telos/Frontend/`). Each imports only the ones before it, and
the proofs (`verification/TelosProofs/`) follow the same split;
`scripts/check/hygiene.sh` checks both.

### `Node` (`Telos/Core/Node/`)

- `Kind`: cvc5's kind names (`EQUAL`, `NOT`, `AND`, …, `CONST_BOOLEAN`, …), and
  `Kind.theoryId` (cvc5's `kindToTheoryId`).
- `TypeNode`: Bool, Int, Real, String, RegLan, `BitVec w`, arrays, sequences,
  sets, function types (curried, as in Logos; `mkFunctionType`/`getArgTypes` give
  cvc5's flat view), uninterpreted sorts (numbered, as in Logos), datatypes
  (`datatype`, `typeRef`) and tuples (`unitTuple`, `tuple head rest`, as
  Eunoia's `:right-assoc-nil` `Tuple`).
- `Const`: constant payloads (cvc5's `getConst<T>()`).
- `Node` and `Op` (mutual), following cvc5's metakinds:

  | cvc5 metakind                  | `Node`                                |
  |--------------------------------|---------------------------------------|
  | `CONSTANT` (`CONST_*`)         | `const c`                             |
  | `VARIABLE`                     | `var name type`                       |
  | `VARIABLE` (`BOUND_VARIABLE`)  | `boundVar name type`                  |
  | `OPERATOR`                     | `app (.kind k) children`              |
  | `PARAMETERIZED`, indexed       | `app (.indexed k indices) children`   |
  | `PARAMETERIZED`, term operator | `app (.node k f) children` (`APPLY_UF`) |

  Binders follow cvc5: `FORALL` has children `[BOUND_VAR_LIST(x₁ … xₙ), body]`,
  plus an optional `INST_PATTERN_LIST`. New theories add `Kind`s and `toEo`
  cases, not `Node` constructors.

Numeric payloads (bit-vector widths and values, operator indices) are `Int`, the
type Logos uses, so `toEo` copies them unchanged. Out-of-range values are not
excluded by the datatype but rejected by `Node.WellTyped`. (cvc5 itself uses an
unsigned width and an arbitrary-precision value.)

Variables are identified by name and type, as in Logos. cvc5 identifies them by
node id, so ported code that creates fresh variables must choose fresh names.

`Node` is a plain tree with structural equality, not hash-consed through a
`NodeManager`. Hash-consing would tie every theorem to invariants of a global
table. Speed comes instead from a hash each node keeps (computed when it is
built), the reader sharing equal nodes, and a rewrite cache. A table-backed `NodeManager` can be added
underneath later without changing the specification.

Equality is structural (`Telos/Core/Node/DecEq.lean`, written by hand because Lean
cannot derive it for nested mutual inductives).

`Node.ofEo` (`Telos/Core/Node/OfEo.lean`) is the partial inverse of `toEo`. It turns the right-hand
side of a rule's conclusion, an `Eo.Term`, back into a node. Its correctness is
checked at run time, `(ofEo r).toEo == r`, so it needs no proof and can be
incomplete.

### Semantics (`Telos/Core/Node/ToEo.lean`, `verification/TelosProofs/Core/Spec.lean`)

- `Node.toEo` translates a node to a Logos term, the way cvc5 prints it in CPC and
  Ethos elaborates it. Each operator has an `AppShape`, given by a table
  (`Kind.eoShape`, `indexedEoShape`, `nodeEoShape`):
  - `spine head arity`: `(head x₁ … xₙ)`, curried (most operators, UF
    application, indexed operators);
  - `rightAssocNil op nil`: `and`/`or`/`+`/`*`, right-nested and ending in a
    nil. The nil is constant for `and`/`or` (`true`/`false`) and typed for `+`
    and `*`: `(eo::nil op (eo::typeof x₁))`, which is `0`/`1` or `0/1`/`1/1`,
    computed from the first element as Logos's parser and Eunoia do. The
    congruence proof shows that equivalent first elements give the same nil
    (`typedNil_congr`);
  - `typedList op`: `distinct`, applied to one typed argument list
    `(@@TypedList_cons x₁ … (@@TypedList_nil T))`, its nil typed like that of
    `+`. Its congruence is not proved yet (`isChildCongruent` is false), so the
    children of a `distinct` are not rewritten; the UF rewriter expands one with
    at most 10 children first, as cvc5 does;
  - `binderList` and `binder op` for quantifiers; `none` for no CPC counterpart.

  Wrong arities become `Term.Stuck`. This file is part of the specification
  (`TRUSTED.md`).
- `Node.WellTyped t`: the translation has a Logos SMT type. It is decidable, and
  `Node.getType` reads cvc5's `getType()` off Logos's type checker.
- `Node.Equiv t s`: the formula `(= t s)` is well typed, and `(not (= t s))` is
  unsatisfiable (`eo_satisfiability … false`). The typing conjunct matters:
  Logos evaluates `=` to a Boolean even on ill-typed arguments, so without it
  two ill-typed nodes would be "equivalent".

### Certified rule steps (`Telos/Core/Step/Certified.lean`)

A step of a `Certified` chain is replayed, static or semantic. This section
describes the replayed step first, then the other two.

A replayed step (`Certified.step`) rewrites a node `n` to `m` by one CPC rule.
Logos compiles every CPC rule into Lean (`Cpc/Logos.lean`). `__eo_prog_ite_true_cond x y` computes
the conclusion `(= (ite true x y) x)`, for example, and `__eo_cmd_step_proven`
dispatches on the rule. Logos proves every rule sound, and its checker soundness
proof (`invoke_cmd_list_preserves_stateInvariant`, `Cpc/Proofs/Checker.lean`)
covers any command list run from the empty state. So for a replayed step
telos does not compute right-hand sides, and does not prove anything per rule.
A replayed step:

1. takes a rule and its arguments from a matcher (`Telos/Rewriter/Rules/`);
2. builds a short CPC command list. That is a step for each of the rule's
   premises, if any (`evaluate` by default, or a step the strategy chooses, such
   as `bool-double-not-elim` for `(= (not (not b)) b)`), then the rule itself;
3. runs the checker on it from the empty state. It returns the last proven
   fact. What runs is telos's compiled copy of Logos's checker
   (`Telos/Core/Native/Rules.lean`), proven equal to it;
4. reads `r` off the fact `(= l r)`, sets `m := Node.ofEo r`, and checks that
   the fact is exactly `(= n m)` (`eqFormula n m`), which also checks `l`.

Only steps are run, never assumptions, so the proven facts may contain free
variables. This is what lets rewrites under binders, whose bodies contain the
bound variables, be certified.

If any check fails, the step does not apply. Soundness is stated once. In the
root package (no Mathlib, no proofs):

```lean
/-- `cs` meets Logos's translation side conditions and, run from the empty
state, is closed and its last proven fact is `(= n m)`. -/
def ProvesEq (cs : CCmdList) (n m : Node) : Prop :=
  CmdListTranslationOk cs ∧ __eo_state_is_closed (runFromEmpty cs) = true ∧
    __eo_state_proven_nth (runFromEmpty cs) 0 = eqFormula n m

inductive Certified : Node → Node → Type
  | refl (n : Node) : Certified n n
  | step (cs : CCmdList) : ProvesEq cs n k → Certified k m → Certified n m
  | congrArg (i : Nat) (c' : Node) … :    -- rewrite child i, below a congruent
      …  Certified cs[i] c' → Certified (.app op (cs.set i c')) m →
      Certified (.app op cs) m
  | congr …       -- rewrite every child of a congruent operator
  | congrBody …   -- rewrite the body of a quantifier
  | static …      -- a step whose commands Logos accepts by a theorem (`StaticProc`)
  | semantic …    -- a step proven an equivalence (`SemProc`), with no CPC proof
  | tri …         -- a triangular substitution step
  | prem …        -- a rule's step from premises proven by certified rewrites

abbrev Rw (n : Node) := (m : Node) × Certified n m
```

`Certified` is data, not a proposition: it keeps the command lists, which is
what lets telos print proofs (below). Its proof fields are erased at run time.

`congrArg` lets a strategy rewrite below the top, for example to flip an
equality inside another before applying a rule. The driver uses `congr` and
`congrBody` to rewrite children. The congruence constructors require the
operator to be child-congruent and the children (or the body) to be well typed,
checked at run time, and are justified by `Node.Equiv.congr` and
`Node.Equiv.congr_binder`.

`ProvesEq` is decidable, and a replayed step decides it by running the
checker. A static step does not run it (below). In
`verification/` (`TelosProofs/Core/Step/Certified.lean`):

```lean
theorem Certified.equiv : Certified n m → n.WellTyped → n.Equiv m
```

proved from Logos's `proven_from_empty_valid` (`Cpc/Proofs/ProvenFromEmpty.lean`:
the checker's soundness, from the empty state) and `Node.equiv_iff_termEquiv`. A
`RewriteResponse n` carries a `Certified n node`, so every theory rewriter is
correct by construction (`TheoryRewriter.correct`), and strategies need no
proofs. The driver chains the certificates, so it is correct by construction
too.

The certificate depends on all of Logos's rule proofs, since the checker's
soundness does, and the other Logos lemmas telos uses (spine congruence, typing
and value facts) rest on its type preservation development. So the default build
of `verification/` imports none of Logos's proofs (`Cpc/Proofs/`), only its
definitions. The Logos theorems telos uses (checker soundness, spine congruence,
`eq_valid_iff`, the laws of `smt_value_rel` and three typing facts) are restated
over those definitions as the fields of the class `LogosFacts`
(`TelosProofs/Core/LogosFacts.lean`), and the theorems that need them take
`[LogosFacts]`, up to `Telos.rewrite_correct_of_logos`. That build runs in CI.
`lake -d verification build TelosFull` imports Logos's proofs, proves the
instance field by field from the Logos theorem each restates (so the
restatements cannot drift from the pinned Logos), and derives the unconditional
`Telos.rewrite_correct`. Run `scripts/fetch-logos-build.sh` first, or the build
rebuilds Logos's proofs (hours); CI does both.

The cost of a replayed step is speed: it translates to `Eo.Term`, runs the
checker and reads the result back. The other two kinds do none of this; each
decides a side condition `p.Ok n m` on nodes, proven once to justify the step:

- a static step (`Certified.static`, `StaticProc`,
  `Telos/Core/Step/Static.lean`): `StaticProc.provesEq` proves that `p.Ok n m`
  implies `ProvesEq (p.cmds n m) n m`. The commands are the CPC step the
  checker would accept; they are built only to print a proof. Template rules
  (`Telos/Core/Template/`, generated by `scripts/gen/templates.py`: "for
  non-stuck arguments, the program returns the instantiated template", proved
  as Logos's own `prog_eq_of_nonstuck` lemmas are) are static steps
  (`StaticProc.template`), as are `arith_poly_norm`, `aci_norm` and many
  theory rules;
- a semantic step (`Certified.semantic`, `SemProc`,
  `Telos/Core/Step/Semantic.lean`): `SemProc.equiv` proves that `p.Ok n m`
  implies `n.Equiv m`, from Logos's semantics, with no CPC step. Proof output
  builds a CPC proof for it (`Proof.Ext`).

Which steps are static or semantic so far, and which are still replayed, is
in *Roadmap* (see item 9, *Performance*).

### Rule database (`Telos/Rewriter/Rules/`, generated)

For each rewrite rule, the database holds what is needed to *find* an
application. That is the rule's `CRule` constructor, its `:args` variables, the
pattern of its left-hand side, its premise templates, and, where the rule has
one, its right-hand side (`RuleSpec.rhs`), which is compared with the fact
Logos proves. For the other rules the right-hand side is read back from
Logos's program (list operations such as `eo::list_singleton_elim`).

It is generated from `install/defs/Cpc.cached.eo` in the pinned Logos checkout,
the same file Logos compiled. So bumping the Logos revision and regenerating
keeps the two in sync. See "The rule extractor" below.

One generic matcher (`Telos/Rewriter/Rules/Match.lean`) interprets the patterns. It
handles:

- variables, constants, and the operator encodings of `AppShape`;
- `:list` variables over right-assoc-nil operators, which match a segment of an
  n-ary node (possibly empty, and possibly ambiguous, so the matcher can
  enumerate);
- implicit parameters (`@n0`, `@T0`). These are not `:args`, and Logos infers
  them from the arguments' types.

The matcher instantiates premises from their templates. For a premise
`(= c v)`, it can evaluate `c` on nodes and match the result against `v`.
One example is `bv-extract-whole`'s `(= (>= n1 (- (@bvsize x1) 1)) true)`.
If evaluation leaves a premise unresolved, a premise prover can supply
a certificate. The rule applies only after all premises are discharged.

Rewrites that cvc5 performs in C++ and that no RARE rule captures are the
theory rewrites of CPC (`ProofRewriteRule`). Examples are `aci_norm`,
`arith_poly_norm`, `bv_poly_norm`, `distinct_elim`, the `ite` lookahead rules,
quantifier miniscoping and the string rules. Many of them take the whole
equation as an argument and check it. For these, telos computes the right-hand
side with ordinary, unverified code ported from cvc5, and the rule validates
it (`checkBy`, `Telos/Rewriter/Theory/Common.lean`). The interface is the same. For
example, cvc5's `flattenNode` is computed as in C++ and certified by `aci_norm`
(flattening, removing `true`/`false` and duplicates: both sides have the same
sorted normal form) or, when the result is the zero element, by `absorb`.

### Theory strategies (`Telos/Rewriter/Theory/`, hand-written)

A rule says what a rewrite *may* do, not what it *should* do. `eq-symm` proves
`(= (= t s) (= s t))`, so the rule database could flip any equality. cvc5 flips
one only when its children are out of order. The strategies hold that
knowledge. Each is a port of the control flow of a cvc5 theory rewriter
(`TheoryBoolRewriter::preRewrite`/`postRewrite`, …). It decides:

- which rule to try on which kind, in what order;
- pre- or post-rewrite, and the `RewriteStatus` to return (`REWRITE_DONE`,
  `REWRITE_AGAIN`, `REWRITE_AGAIN_FULL`);
- orientation and ordering, through a term order.

**Term order.** cvc5 orders by node id, which depends on creation order and is
not reproducible outside one cvc5 run. telos approximates cvc5's node ids by
`NodeOrder` (`Telos/Core/Node/NodeOrder.lean`: declaration order, then first
occurrence in the input), falling back to the structural order `Node.lt`
(`Telos/Core/Node/Order.lean`) for terms created later. It is used wherever cvc5
compares ids: orienting equalities, sorting the children of commutative
operators (`aci_norm`), and choosing between symmetric rewrites. Where the
approximation differs from cvc5's ids, so do the normal forms; fuzzing
compares them modulo the order (below).

Strategies are untrusted, so they can follow the C++ line by line with no proof
work. Porting a theory rewriter is pure programming.

### Driver (`Telos/Rewriter/`)

- `RewriteStatus`, `RewriteResponse` and `TheoryRewriter` (`preRewrite`,
  `postRewrite`), as in cvc5.
- `theoryOf`: cvc5's type-based `Theory::theoryOf`. Variables go to the theory of
  their type, `EQUAL` to the theory of its arguments' type, anything else to the
  theory of its kind. `theoryRewriter` (`Telos/Rewriter/Rewrite.lean`) maps each theory
  to the port of its cvc5 rewriter (`Telos/Rewriter/Theory/`).
- `rewriteWith`: cvc5's `Rewriter::rewriteTo`, returning a certified rewrite
  (`Rw n`). Pre-rewrite until done and in the
  same theory, rewrite the children, post-rewrite. `REWRITE_AGAIN` post-rewrites
  again, while `REWRITE_AGAIN_FULL` or a change of theory rewrites the result from
  the start. It takes fuel and returns its input when the fuel runs out, which
  is sound because the identity is an equivalence. Fuel bounds recursion depth,
  not work. Results are cached (`Cache`), and the solver keeps the cache for
  the whole run (`RwCache`), as cvc5 does.
- Children are rewritten only when each is well typed, a runtime check
  (`decide c.WellTyped`) that stands in for a proof that the children of a
  well-typed node are well typed. Under a quantifier only the body is rewritten.

### Front end (`Telos/Frontend/Simplify.lean`, `Main.lean`)

`telos FILE` runs an SMT-LIB script's commands in order and prints what cvc5
prints (`Telos/Frontend/Run.lean`); `(simplify t)`, which prints the rewrite of
`t`, is one of them (`Simplify.lean`). Terms are read into nodes directly
(`Telos/Frontend/Elab.lean`), as Logos's own parser reads them: its table of
CPC's symbols, with their arities and overloads, is generated from Logos's
(`scripts/gen/smt-ops.py`), each symbol paired with the kind whose CPC shape
(`Kind.eoShape`) it builds. Parametric datatypes are instantiated as Logos
instantiates them (`Elab.instanceOf`: the instances a use needs, the cyclic
ones as one block in `productiveOrder`, named `.par_N_D` in the order Logos
numbers them), and sort constructors give a fresh sort per application. A term
with an operator that has no `Kind` yet is reported as unsupported.

The script and trace readers share `readSexps` (`Telos/Core/Sexp.lean`).
It preserves quoted atoms and reports UTF-8 byte offsets. `Telos/Frontend/Atom.lean`
checks lexical errors, canonicalizes names and builds literal nodes directly.
String escapes decode to code points, including surrogates. The reader checks
indexed character and bit-vector literals before constructing their nodes.
When a binder reuses an enclosing variable name, the reader gives it a fresh
name such as `x!1` so it cannot capture a variable from a `let` or macro
argument. A term error leaves later terms available to the reader.

`telos-reader-check FILE…` (`ReaderCheck/`, a separate executable) compares
the nodes read by telos with those from Logos's parser. It passes declarations
and terms to `Logos.Parser.readInputs` with CPC's builder. Logos handles
`let` and returns a result for each declared constant and each term. The
comparison maps numbered `UConst`s back to names and reads the terms with
`Node.ofEo`. It reads quantifier patterns separately because CPC terms omit
them. The solver continues to use `Elab.run` directly.
`scripts/check/reader.sh` runs it over the test files, and over any other
files given.

### Proof output (`Telos/Core/Proof/`)

With `--proof` (or `--proof-dir DIR`), each result comes with a CPC proof of
`(= t result)`. `Proof.emitProof` flattens the certificate into one list of
steps: each step's command list as is, `trans` between consecutive steps, and
`cong` (`nary_cong` for the `:right-assoc-nil` operators) below an operator, with `refl` for the
children that do not change. The list is run through Logos's checker from the
empty state and must prove `(= t result)`, so telos only prints proofs Logos
accepts. `Eunoia.print` prints terms by inverting the operator table of Logos's
parser, and `ruleName` (generated) names the rules.

The proof is a refutation: the declarations, `(assume @goal (not (= t
result)))`, the steps, and `false` by `contra`, printed in parentheses as
cvc5's `get-proof` prints a proof. Without the parentheses it checks with
`ethos --include=Cpc.cached.eo` and with Logos (telos reads it back with
Logos's parser before printing it). A bound variable outside its
binder (in a step about a quantifier's body) is printed `(@var "x" T)`, the
signature's macro for `eo::var`. `scripts/check/proofs.py` checks proofs with
Ethos, on example scripts or on fuzzed terms.

None of this is trusted. Proof output is for exchanging proofs with other tools;
results are correct with or without it.

### Correctness (`verification/TelosProofs/`)

```lean
theorem Telos.rewrite_correct (t : Node) (h : t.WellTyped) : t.Equiv (rewrite t)
```

- `Equiv.lean`: `Node.equiv_iff` reduces `Equiv` to semantic equivalence of SMT
  terms (same type, related values in every well-formed model). `Equiv` is
  reflexive, symmetric and transitive.
- `Congruence.lean`: `Node.Equiv.congr` (equivalent children give an equivalent
  node, for every operator whose shape is child-congruent) and
  `Node.Equiv.congr_binder` (quantifiers, in their body). Both reuse Logos's
  soundness proof of the CPC `cong` rule, which is generic over application
  spines, so there is one case per `AppShape` and new kinds need no new proof.
- `LogosFacts.lean`: the class `LogosFacts`, the Logos theorems telos uses,
  restated over Logos's definitions.
- `Step/Semantic.lean`, `Step/Learn.lean`: `SemProc.equiv`, the semantic steps
  (`reorg`, conjuncts reorganized; `learn`, literals learned by Boolean
  propagation added, from the replayed trace of the propagator).
- `ChildTyping.lean`: `children_wellTyped`, the children of a well-typed
  application are well typed, for the operators of `Op.childrenTypedOfParent`.
- `Step/Tri.lean`: `tri_equiv`, triangular substitution steps on a conjunction, with
  congruence under a condition for quantifiers, in their body (`QuantCong.lean`),
  and for `distinct` (`DistinctCong.lean`).
- `Step/Certified.lean`: `Certified.equiv`, from Logos's checker soundness and the
  above.
- `Driver.lean`: `rewriteWith_sound`, for any theory rewriters: the driver's
  result is certified, so this is an instance of `Certified.equiv`.
- `Rewriter.lean`: `Telos.rewrite_correct_of_logos`, the theorem given
  `LogosFacts`.
- `Preprocess/Preprocess.lean`: `preprocess_correct_of_logos`.
- `Solver/Correct.lean`: `solve_unsat`, `solve_sat` (with `Solver/Prop/`,
  `Solver/Theory/`, `Frontend.lean`).
- `Axioms.lean`: the axiom audit (`TRUSTED.md`).
- `TelosFull/Main.lean` (`lake -d verification build TelosFull`, after
  `scripts/fetch-logos-build.sh`; not a default target): proves
  the `LogosFacts` instance from Logos's theorems, and so `Telos.rewrite_correct`,
  and audits its axioms. `TelosFull/ChildArgs.lean` proves the fields about the
  arguments of well-typed applications, from Logos's type preservation and
  closedness developments only.

Upstream requests are collected in `upstream-requests.md`. Bugs in the CPC
signature are fixed in cvc5 first (Logos compiles its checker from cvc5's
signature, and telos then re-pins Logos), one write-up each, addressed to cvc5
(`cvc5-*.md`); the Lean lemmas wanted from Logos follow.

## The rule extractor

telos does **not** maintain a second Eunoia-to-Lean compiler. Logos already
compiles the signature with `ethos-eoc`, and telos reuses that output for
everything that matters to soundness: the rule programs, the checker and their
proofs. What telos needs is narrower, a *rule extractor*:

```
Cpc.cached.eo (pinned Logos) ──scripts/gen/rules.py──▶ Telos/Rewriter/Rules/Generated.lean
                                                        (data: RuleSpec table)
```

- **Input:** the `declare-rule` forms of `Cpc.cached.eo`. It is one flattened
  file, so the extractor needs an S-expression reader, not Eunoia's include and
  elaboration machinery.
- **Output:** Lean *data*, a `List RuleSpec`, interpreted by the generic matcher.
  Not code, and no proofs. Data keeps the generated file simple and its builds
  fast, and lets the strategies name rules.
- **Untrusted.** A mistake loses rewrites or makes a matcher propose arguments
  that the certified step then rejects. To find such mistakes, a generated test
  instantiates each rule's left-hand side with fresh variables and checks that
  the matcher finds it and the step succeeds.
- **Patterns.** Left-hand sides are patterns over kinds (`Pat`): variables,
  `:list` variables of n-ary operators, constants, applications, indexed
  applications whose indices are patterns (`(extract i j x)`, as the signature
  writes it), and bit-vector literals `(@bv v w)`. The signature defines `@bv`
  as `((_ int_to_bv w) v)`, a term, so the matcher first rewrites a matched
  literal to that form (`evaluate` and `symm`, under congruence,
  `toSymbolic`). `eo::define` is inlined.
- **Premises** are evaluated: `(= A v)` by `evaluate`, and `(= x E)` with `x` a
  variable by `evaluate` and `symm`. The matcher evaluates each premise when it
  matches, and the value must match the other side, binding its variables. This
  is how rules define arguments, as in `(= wm (- (@bvsize x) 1))`, and it rejects
  a rule whose premise fails without running the checker.
- **In sync.** The generated file is checked in. CI regenerates it from the
  pinned Logos checkout (`.lake/packages/Cpc/install/defs/Cpc.cached.eo`) and
  fails on a difference, as Logos's own `install-cpc.sh --check` does.

What needs care:

1. **Symbol mapping.** The extractor maps Eunoia symbols to telos `Kind`s (or to
   the `Eo.Term` constructors eoc emits). This is the same table as
   `Kind.eoShape`, read in the other direction. The extractor keeps its own copy
   (`KINDS` in `scripts/gen/rules.py`), kept in line with `Kind.eoShape` by hand;
   the rule self-test catches mismatches.
2. **Patterns on `Node` or on `Eo.Term`.** Matching on `Eo.Term` is closest to
   the source: patterns are the conclusion's left-hand side as written, and
   right-assoc-nil lists are already in Eunoia's encoding. Matching on `Node`
   avoids translating every candidate. Plan: match on `Node`, with patterns
   stated in telos kinds. Rules whose left-hand side uses a symbol with no `Kind`
   yet are skipped, and listed in a report, which also tracks coverage.
3. **Which rules are rewrites.** A rewrite rule's conclusion is `(= lhs rhs)` and
   its `:args` determine every variable of `lhs`. That covers the RARE rules and
   most theory rewrites. Rules whose arguments include the whole equation (for
   example `arith_poly_norm`, `aci_norm`) are listed separately. Strategies
   reach them by computing the right-hand side themselves.
4. **Language.** Python, like Logos's install and check scripts: S-expressions are
   trivial to read, and the extractor never runs at proof time. If the symbol
   mapping grows hairy, the long-term home is a rule-table backend in
   `ethos-eoc`, which already resolves overloading and the encodings. That would
   be a change in ethos, not here.

## Testing: differential fuzzing against cvc5

Correctness with respect to the CPC semantics is proved. Agreement with cvc5 is
tested:

- **Normal forms.** Random well-typed terms (and terms from SMT-LIB benchmarks)
  are rewritten by telos and by cvc5 (`--rewrite` style via the API). The outputs
  are compared syntactically after normalizing both by telos's term order. The
  report gives the match rate per theory and the most frequent divergences, and
  is how strategy ports are judged.
- **Semantics.** For every pair, cvc5 checks `(distinct telos_out cvc5_out)` is
  unsatisfiable. telos's output is proved equivalent to its input under Logos's
  semantics. So a satisfiable answer means Logos's semantics and cvc5's disagree,
  a bug in the trusted base or in cvc5, which is worth reporting either way.
- **Coverage.** Which rules fire, and which cvc5 rewrites have no rule that
  could justify them.

## Roadmap

Each item records the state when it was written: its counts and rates are of
that time. For the current state, run the tools: `scripts/gen/rules.py`
(456 rules, 442 with a right-hand side, as of 2026-12-09) and
`scripts/testbed.py report` (1495 of 1667 solved in the test bed's record
of 2026-12-06).

**End goal: no Logos at run time** (set 2026-11-22). telos is an
independent implementation: while it rewrites, preprocesses and solves, it
never translates nodes to Logos terms, nor runs Logos's checker or its Eunoia
programs. Logos stays what the theorems are about (the specification, and the
target of the CPC proofs telos prints), but each step is justified by a
procedure of telos's own, proven once (statically) to produce what Logos would
accept, as `Certified.static` steps already are (`StaticProc`: a cheap side
condition, and a theorem that it implies `ProvesEq`). Printing a CPC proof,
when asked for, may translate; it is not on the solving path. This does not
hold up other work: each use of Logos at run time is replaced in turn, guided
by profiles. Why: Logos terms are trees and its functions do not share work, so
any check of a term that is a large DAG (the nested skolems of strings, for
example) is exponential; and run-time checking is a constant cost on every step.

**Progress and priorities for removing runtime uses of Logos terms (2026-12-18)**

1. **Solver certificates now use nodes.** The remaining 12 declarations
   that use Logos terms under `Telos/Solver` are in the CPC output code
   for bit-blasting and equality proofs. A certificate can still call the
   rewriter, whose own steps are tracked separately.
2. **Datatype updates now have typing rules on nodes.** `TUPLE_UPDATE` and
   `APPLY_UPDATER` use the child types and the datatype declaration to type
   the rebuilt constructor and the conditional expression. Selectors,
   testers and constructors above them can reuse the result. See
   [DatatypeTy.lean](../Telos/Core/Node/DatatypeTy.lean) for the proofs.
   On `telos-fuzz 1 3000 4 datatypes --profile` the node typing fallback
   count fell from 72,917 to zero. The remaining four term typing fallbacks
   in this sample disappeared when `ite-neg-branch` started proving its
   premise on nodes with reflexivity or double negation (`Certified.prem`).
3. **Rewriting and preprocessing reuse node certificates.** Array reads
   and store swaps use the certificate of an index disequality directly.
   Integer-bound tightening and fractional equality conflicts use certified
   constant evaluation and generated templates. Non-clausal simplification
   uses templates for Boolean definitions and equality orientation.
   Bit-vector literals convert to and from `int_to_bv` by the same evaluation
   theorem, with `symm` added on output for the reverse step.
   On `telos-fuzz 1 3000 4 MODE --profile`, the number of CPC checker runs
   fell from 1,504 to zero for `arrays`, from 2,484 to zero for `arith`,
   and from 185,757 to 126,993 for `bv`. These counts measure the sampled
   rewrites. Other inputs can still reach the checker.
4. **Bit-vector reductions use the operand type.** Both `bvredand` and
   `bvredor` return a one-bit vector for any bit-vector operand. The shared
   unary typing rule covers nodes and CPC terms. In the same `bv` sample,
   node typing fallbacks fell from 18,041 to zero and term typing fallbacks
   from 18,688 to zero. The remaining CPC replays above are independent of
   these typing checks.
5. **Evaluate bit-vector constants on nodes.** The evaluator covers
   slices, concatenation, complement, negation, unsigned less-than and
   Boolean selection between bit-vector constants. The rewriter groups
   adjacent literals with `aci_norm` and evaluates each run under congruence.
   This avoids expanding every pair into `int_to_bv` expressions. On the
   same `bv` sample the checker count fell from 126,993 to 59,605.
   Callers of the node checks for `aci_norm`, `absorb`, quantifiers and
   datatypes can use those checks directly without passing a CPC rule
   identifier.
6. **Templates support fixed bit-vector literals.** The matcher expands
   literals on the left by reversing constant evaluation and folds them on
   the right. Using templates for seven rules involving `bvcomp`, `bvite`
   and one-bit conditionals, and skipping ineffective evaluations of
   `bvite` and `bvcomp`, reduced the sample from 59,605 to 49,238 checker runs.
7. **Templates support indexed operators and variable widths.** The matcher
   binds indices to integers, including the width and value in a literal
   written as `((_ int_to_bv w) v)`. It can prove the premises of rotations
   on nodes by reading the operand's width from its type, taking the rotation
   amount modulo that width and computing the slice bounds. The same
   machinery handles shifts, extractions, extensions and other rules.
   There are now 306 generated templates, up from 242. The sample fell from
   49,238 to 29,989 checker runs, including a drop from 6,834 to zero for
   the four rotation rules.
8. **Evaluate bit-vector conditionals on nodes.** The evaluator now handles
   Boolean and bitwise operations, addition, multiplication, signed comparison,
   extensions, unsigned division and remainder. For an `ite` with nonconstant
   branches, the rewriter proves the condition and uses `ite-true-cond` or
   `ite-false-cond` to evaluate only the selected branch. When folding
   `int_to_bv` literals, it skips replay if CPC would leave a required operand
   unevaluated. On the same sample, checker runs fell from 29,989 to 15,168.
   Runs for `ite` evaluation fell from 3,653 to 525, and rejected checks
   across all operations fell from 5,066 to 675.
9. **Check modular polynomial identities on nodes.** `BvPoly.check` subtracts
   the two polynomials, groups monomials whose factors are permutations
   and checks that each coefficient vanishes modulo `2^w`. It bounds the size
   of products before distributing them. A subterm can stay opaque. If this
   leaves an identity unproved, the rewriter can still try CPC. All 4,065
   `bv_poly_norm` checks in the sample moved to nodes, leaving 11,103 runs.
10. **Certify repetition and negated bitwise operators on nodes.** The
    `WordRule` proofs relate repetition to concatenation and NAND, NOR and
    XNOR to the complements of AND, OR and XOR. Proof output uses the
    original CPC rules. The same sample fell from 11,103 to 4,532 checker
    runs, with none for these four rules.
11. **Check printed proofs with Telos.** When a `simplify` query requests a
    proof, the front end still parses the printed text with `Eo.parseProof`.
    Telos checks the input assumptions, runs the commands from that state
    and checks both translation conditions. `ProofCheck.check_eq` proves
    that the result agrees with `logos_check_proof` for every input string.
    The compiled front end now has zero references to the Logos proof
    checking API. The direct call to its parser replaces the call through
    that API.
12. **Share polynomial work across a rewrite.** `BvPoly.normalize` visits
    distinct arithmetic nodes in dependency order. It merges like terms
    while accumulating a flattened sum and bounds the degree and coefficient
    size of products. `SemProc.bvPolyEq` checks equality rewrites by comparing
    differences up to sign. On `test/solve/bv-shared-sum.smt2` the 261
    `bv_poly_norm` runs and one `bv_poly_norm_eq` run fell to zero.
13. **Keep reversed proofs and Boolean lists on nodes.** `Rw.reverse`
    checks the endpoint and type and stores the forward certificate.
    The exporter supplies `symm`. Four complementary-literal rules and
    `bool-or-and-distrib` retain the lists selected by the matcher.
    Prenex renaming uses the solver's alpha-equivalence certificate.
    The free-variable scan tracks nested binders, so an unrelated variable
    can be free in a subformula. The `quantifiers` sample fell from 28,223
    checker runs to 183, all for inequality elimination. During triangular
    substitution the same scan checks that quantified terms are closed.
    The proof printer takes the original equality nodes for `absorb` and
    `aci_norm`. This preserves sharing when a conflict leaves a large
    conjunct untouched, as in `test/solve/bv-early-conflict.smt2`.
14. **Check empty-set identities on nodes.** `EmptySetRule` checks the
    element sort and the endpoints of ten rules. Proof output supplies
    the explicit set sort and any reflexivity premise. The `sets` sample
    fell from 23,012 to 1,591 runs, 852 for distinct constant sets and
    739 for evaluation of set operations. Across all ten modes (30,000
    terms), steps 12–14 reduced checker runs from 78,075 to 27,756 and
    readbacks from 37,519 to 16,091.
15. **Prove constant sets unequal on nodes.** At the first difference
    between the two ordered lists of elements, the largest remaining element
    belongs to just one set. `Certified.setNe` checks the witness with certified
    membership rewrites, including for nested sets. Proof export still uses
    `distinct_values` and `false_intro`. The `sets` sample fell from 1,591
    to 739 runs, all for evaluation of set operations.
16. **Reuse node proofs of negative results and premises.** A proof that
    the negation rewrites to true now certifies an unsigned comparison with
    an all-ones lower bound, and the length bound used to disprove string
    containment. String updates can use a certified equality premise directly.
    Pipeline reorganization, purification, conditional lemmas and arithmetic
    reductions no longer fall back to constructing CPC commands.
17. **Combine arithmetic bounds on nodes.** Quantifier inequality elimination
    uses `Certified.arithSum` to add bounds and polynomial normalization to
    compare a minimum or maximum against each limit. The last replay site in
    the quantifier rewriter is gone. The `quantifiers` sample fell from 183
    checker runs to zero. Across all ten modes (30,000 terms), steps 15–17
    reduced checker runs from 27,756 to 26,189 and readbacks from 16,091 to
    14,524.
18. **Remove both dedicated replay sites from the string rewriter.**
    `Certified.indexofStrip` carries the offset equality, both bounds and
    the containment proof for `str-indexof-strip-sym-len`. Regex inclusion
    combines certified memberships with the existing `re_concat` and
    `re_inter` lemmas. This brings the count from 13 sites in six files to
    11 sites in five. The fixed sample still has 26,189 checker runs and
    14,524 readbacks. Individual premises could still use shared replay
    helpers, and inclusion still required translated terms at this point.
19. **Evaluate string literals and certify sequence lengths on nodes.**
    `StringEval` handles reversal, prefix and suffix tests, lexicographic
    comparison, replacement of all matches, and both conversions between
    integers and strings. The reverse containment step in endpoint stripping
    uses static evaluation. The fixed `strings` sample went from 13,159
    `evaluate` runs to zero, leaving 5,838 checker runs for other rules.
    Across all ten modes, checker runs fell from 26,189 to 13,030 and
    readbacks from 14,524 to 1,562.
    The matcher now stores only certified premises. It uses `seq-eval-op`
    for the empty sequence, `seq-len-unit` for a unit and certified addition
    for concatenations of units. This removes the replay site in `premCert`,
    bringing the total from 11 to 10.
20. **Fold bit-vector literals and prove rule premises on nodes.**
    `foldIntToBv` and `RuleSpec.evalTo` no longer call the checker. This
    takes the replay count from 10 to 8 sites in five files. The matcher
    uses certified subtraction, shifts, repetition, integer products and
    division, logarithms and power-of-two tests. Division by zero can use
    `bv-udiv-zero` even when the dividend has no literal value.
    The fixed sample saves 1,738 folding attempts, 149 premise checks
    and 60 comparisons, reducing checker runs from 13,030 to 11,083 and
    readbacks from 1,562 to 536.
21. **Build the result of `bv-ult-ones` on nodes.** The rule generator
    recognizes binary `distinct`. The shared checker still checks the
    rule, but it can compare against the predicted node directly. This
    removes all 536 remaining checker readbacks in the fixed sample.
    The profiling script now checks that they stay at zero.
22. **Remove the shared `byRuleWithPremises` call.** `Arith.polyNormRel`
    now requires the node check `ArithRelOk`. For sequences of values,
    `Certified.seqNe` checks that the lengths differ or certifies that
    the first differing elements are unequal. Only the proof printer builds
    the `distinct_values` and `false_intro` steps. This takes the replay
    count from eight to seven sites and removes five declarations that
    use Logos terms. The fixed sample stays at 11,083 checker runs and
    zero readbacks. The sequence regression exercises the removed call.
23. **Remove the shared evaluation fallback.** `StringEval` now handles
    ASCII case conversion, `str.from_code` and `str.update` on literals.
    `byEvaluate` uses only `RuleSpec.evalStatic`, which removes the call in
    `byEvaluateChecked` and takes the total from seven sites to six.
    The fixed sample drops from 11,083 checker runs to 11,047, with zero
    readbacks. All 36 saved calls were unsuccessful `int_to_bv` attempts
    in `mixed`. The string regressions exercise successful evaluations.
24. **Certify static learning on nodes.** `StaticLearn.check` checks both
    equality paths in a diamond or both branches of a conditional bound.
    Unconditional bounds use templates and certified rewriting. This removes
    `runE` and brings the count from six sites in five files to five in four.
    The `test/preprocess/static-learning.smt2` fixture went from 12 checker
    runs and 12 readbacks to zero for both. The profiling script now checks
    this fixture alongside the fixed fuzz sample, which stays at 11,047 runs.
25. **Certify length-based removal of empty string components.**
    `strEqLenUnifyPrefixAt` uses certified length inequalities to prove
    each discarded component empty. For example, `(= x (str.++ y x z))`
    forces both `y` and `z` to be empty. The proof exporter builds the two
    implications. This takes the count from five sites in four files to
    four sites in three files. On `strings-len-unify.smt2`, checker runs
    dropped from seven to four and readbacks from three to zero. The four
    remaining runs use `arith-string-pred-safe-approx`. The fixed fuzz
    sample stays at 11,047 runs and zero readbacks.
26. **Remove the last preprocessing replay site.** `nonClausalSimpB` uses
    the certified literal equations directly. Substitution checks closure
    with `QuantFreeVars.closed` where local checks do not suffice, and
    `JustKind.trans` handles terms that match another substitution once
    rebuilt. This retires `ncsProof` and takes the count from four sites
    in three files to three in two files. On `bv-extract-solve.smt2`
    checker runs fell from nine to zero, on `ncs-rebuilt.smt2` from one to
    zero, and on `fuzz-gaps.smt2` from six to five. Each lost one readback
    and now has none.
27. **Remove the bit-vector literal replay site.** All 44 rules that
    match bit-vector literals now use node certificates. Seven new
    templates cover the typed list in `bv-ult-ones`, sign-extension
    comparisons and two product rules. Four rules take lists of
    operands. They use word certificates for XOR and multiplication
    by a power of two, or associativity and evaluation for adjacent
    constants in a concatenation. The number of replay sites dropped
    from three to two. The fixed sample exercised seven of the eleven
    newly covered rules, including 536 uses of `bv-ult-ones`. Checker
    runs fell from 11,047 to 10,380, with zero readbacks.
28. **Certify regex rules with no arguments or premises.** Their CPC
    commands already give the closed equations, so the template generator
    can prove them directly. This removes 968 runs for `re-all-elim`,
    32 for `re-star-none` and 28 for `re-star-emp`. The strings sample
    went from 5,838 to 4,810 runs, and the total from 10,380 to 9,352
    with zero readbacks. Both shared replay sites remain.
29. **Remove replay from the fixed UF sample.** `DistinctCheck` certifies
    cardinality conflicts on Boolean and bit-vector operands (1,253 runs)
    and distinct primitive literals (261 runs). It checks for repeated
    literals with a hash set. Checker runs fell from 1,514 to zero on
    the 3,000 UF terms and from 9,352 to 7,838 across all ten modes,
    with zero readbacks. Both replay sites remain. At this point
    the singleton set example in `test/rewriter/uf.smt2` still used
    `distinct-true` through `byChecker`.
30. **Reuse node proofs for regexes and sets.** Converting
    `(re.* re.allchar)` back to `re.all` under congruence lets `absorb`
    prove the union case and `aci_norm` prove the intersection case.
    This saves 554 runs of `re-union-all` and 337 of `re-inter-all`.
    For constant set unions, commutativity alone gives the normal form
    in 359 cases. The total fell from 7,838 to 6,588 runs with zero
    readbacks. The UF fixture also went from one run to zero. Up to ten
    empty sets or singleton sets of primitive literals can use
    `distinctElim` and membership witnesses for the pairwise disequalities.
31. **Certify bit-vector rules with width-dependent terminators.**
    The template generator collects the first operand of each bit-vector
    list on either side. For example, the two additions in signed modulus
    start with different operands. Four conditional merges use a one-bit
    conjunction even when their branches are wider. These 18 rules take
    the template count from 318 to 336 and save 1,548 runs for signed
    modulus, 196 for addition overflow and 18 for conditional merges.
    The fixed sample fell from 6,588 to 4,826 runs, including zero in
    `mixed`.
32. **Check regex membership and sequence reversal on lists of nodes.**
    `ReSplit` splits off the first regex in a union or intersection.
    `RevConcat` moves the last component to the front and reverses the
    prefix. The printer builds the CPC lists only for proof output.
    This removes 469 runs of `str-in-re-union-elim`, 146 of
    `str-in-re-inter-elim` and 172 of `seq-rev-concat`. The total fell to
    4,039 with zero readbacks. Only `strings` (3,132), `bv` (527) and
    `sets` (380) still use replay in the fixed sample.
33. **Check arithmetic bounds for strings on nodes.** `ArithBounds`
    checks each summand of `arith-string-pred-safe-approx`, reversing
    the direction of the bound for negative coefficients. It checks
    the resulting polynomial and handles `arith-string-pred-entail`
    when the simple semantic check does not apply. Substring counts
    can be bound variables or applications of bound functions.
    This removes 902 runs from `strings`, leaving 2,230 there and
    3,137 overall, with zero readbacks. The `strings-len-unify` example
    went from four runs to zero and `fuzz-gaps` from five to two.
34. **Certify 20 more conditional string and regex rules.** The template
    generator now simplifies the premise equations before matching them
    against the CPC program. `TRule.strHeads` records the first operands
    that determine the empty sequence for concatenation or the integer
    zero for a sum starting with a length or index. The matcher now stays
    on nodes for all 348 templates without explicit type arguments.
    The other eight templates specialize polymorphic rules to strings.
    Of the 1,266 runs saved, `str-replace-find-base` accounts for 460,
    `str-replace-empty` for 349 and `str-replace-all-find` for 233.
    The fixed sample fell from 3,137 to 1,871 runs, with 964 in `strings`
    and zero readbacks overall. The `fuzz-gaps` example went from two
    runs to one.
35. **Certify finite set operations on nodes.** `SetEval` checks the
    elements of a union, intersection or difference independently of the
    order used to construct the result. It rejects duplicate output
    elements. A hash lookup decides membership for primitive literals.
    For nested sets a failed lookup also needs a witness that the sets
    differ, since different enumerations can have the same members.
    This removes all 380 runs of `sets-eval-op` in the fixed sample,
    leaving 1,491 runs (`strings` 964 and `bv` 527) and zero readbacks.
36. **Pull concatenations out of bitwise operations.** `WordRule.pullUp`
    handles all three splits for each of AND, OR and XOR. It groups the
    concatenated operands and computes extract positions from their widths,
    starting at the low end. The proof exporter reconstructs the CPC lists
    and arithmetic premises. The fixed sample fell from 1,491 to 1,151
    checker runs, with zero readbacks. The 340 runs saved were 105 for AND,
    112 for OR and 123 for XOR.
37. **Compute multiplication overflow on bit-vector nodes.** `MulOverflow`
    checks the high bits of a product widened by one bit and shares the
    successive ORs used to test partial products. The signed rule needs
    separate cases for one and two bits. The unsigned rule returns false
    at width one. These were the last two rewrites that generated a result
    with `Rules/Programs.lean` and read it back. The fixed sample fell from
    1,151 to 964 checker runs, with zero readbacks. This saves all 187
    remaining bit-vector runs (107 signed and 80 unsigned).
38. **Remove redundant regex operands using a membership proof.** If
    a string belongs to a regex, the union can drop the singleton
    language for that string and the intersection can drop the regex.
    `Certified.reConstElim` keeps the membership certificate and the
    remaining operands on nodes. The matcher asks the premise prover
    directly because CPC evaluation cannot decide `str.in_re`. The fixed
    sample fell from 964 to 743 runs, with zero readbacks. This saves
    146 runs of `re-union-const-elim` and 75 of `re-inter-const-elim`.
39. **Decide an intersection containing a singleton language.** For
    `re-inter-cstring` and `re-inter-cstring-neg`, `ReConstElim` checks
    membership in the whole intersection. If the string belongs, the
    intersection is the singleton. Otherwise it is empty. This saves
    66 runs of the negative rule in the fixed sample, from 743 to 677
    runs with zero readbacks.
40. **Use length bounds to simplify a substring of a concatenation.**
    `Certified.substrInclude` uses a proof that the substring ends
    within the first component (`str-substr-len-include`) or starts at
    zero and covers it (`str-substr-len-include-pre`). The matcher
    evaluates concrete bounds on nodes and asks the premise prover for
    symbolic bounds. This saves 50 and 136 runs respectively, reducing
    the fixed sample from 677 to 491 runs with zero readbacks.
41. **Rewrite adjacent operands in a regex concatenation.**
    `StaticProc.reConcatPair` swaps a star with its operand, collapses
    duplicate stars and merges adjacent `str.to_re` operands. Together
    these three rules save 175 runs.
    `Certified.reConcatNullable` uses a proof of empty-word membership
    to drop a neighbor of the universal language on either side. This
    saves another 50 runs, reducing the fixed sample from 491 to 266
    runs with zero readbacks.
42. **Convert and compare concatenated strings using facts about their
    components.** `Certified.strConcat` keeps a certificate for each
    premise. A nonempty piece that fails integer conversion makes the
    whole conversion fail. Two distinct pieces of equal length decide
    lexicographic order after a common prefix. This saves 48 runs of
    `str-to-int-concat-neg-one` and 41 across the four `str-leq-concat`
    rules, reducing the fixed sample from 266 to 177 runs with zero
    readbacks.
43. **Simplify a starred union or a conflicting intersection.**
    `StaticProc.reStarUnion` recognizes the universal language when
    the union includes all single characters. It can also drop the
    empty word under a star. These rules save 27 and 26 runs.
    `Certified.reInterConflict` uses a proof of string disequality to
    show that two singleton languages cannot intersect, saving seven
    more. The fixed sample fell from 177 to 117 runs with zero readbacks.
44. **Search and replace in a concatenation.** `Certified.strConcat`
    splits containment at a single character (22 runs), skips a
    character in a search (10), or restricts the search to the first
    component (one). It can replace a matching prefix directly (seven)
    or compute the two pieces around the first occurrence (24).
    The fixed sample fell from 117 to 53 runs with zero readbacks.
    Splitting containment also removed the last checker run from
    the `fuzz-gaps` preprocessing example.
45. **Bound a search using a known occurrence.** `Certified.strConcat`
    trims the suffix for `str-replace-find-pre` (six runs) and
    `str-indexof-contains-concat-pre` (three). With a single-character
    needle, the last copy of a repeated component can be left out of
    the replacement (two). The two `str-contains-strip-from-int` rules
    use a nondigit at the relevant end of the needle (four). The fixed
    sample fell from 53 to 38 runs with zero readbacks.
46. **Skip membership checks that cannot take a first derivative.**
    `ReComposite.blocked_stuck` proves that a nonempty word and a
    variable operand in a regex intersection or union make
    `str-in-re-eval` get stuck. The fixed sample fell from 38 to 34
    runs with zero readbacks and no rejected attempts.
47. **Consume symbolic regex operands on nodes.** `StaticProc.reConsume`
    matches characters and equal string variables at either end of a
    concatenation. It can leave a symbolic `str.to_re` in the remainder
    and handle unions and intersections inside repetitions. This removed
    the last 34 checker runs from the fixed 30,000-term sample. The
    profile now requires zero runs and zero result readbacks in all ten
    modes. On the 23 test-bed cases that used `str-in-re-consume`, that
    rule fell from 116 runs to six.
48. **Certify string concatenation unification and clashes.**
    `Certified.strConcat` cancels a shared prefix or suffix and
    uses the empty sequence of the correct type when one side is
    exhausted. Equal-length components that provably differ refute
    the equality. This removed 486 runs of `str-concat-unify` and
    its reverse, 28 runs of the base cases and 20 clashes. Across
    the test bed, runs fell from 1,083 to 549 and checker result
    readbacks from 183 to 155.
49. **Build typed empty sequences on nodes.** `Certified.seqEmpty`
    handles the eight templates whose type arguments specialize to
    strings. The remaining test-bed readbacks came from
    `str-substr-empty-range` (141), `str-substr-char-start-eq-len` (nine),
    `str-substr-empty-start` (three) and `str-indexof-self` (two).
    Checker runs fell to 394 and result readbacks to zero. The local
    fixtures also had zero readbacks, with 27 checker runs.
50. **Evaluate sequence operations on nodes.** `StaticProc.seqEval`
    computes results directly on units. It preserves the typed empty
    sequence and can extract a known prefix before a symbolic tail.
    For nested values, comparison may still translate two elements.
    The rewriter no longer translates the entire operation or reads
    its result back. Empty lengths in arithmetic entailment use
    `seqLengthStatic`. Together these changes removed all 263
    `seq-eval-op` runs across 24 test-bed cases. The 1,605 completed
    profiles had 131 checker runs, down from 394. The local fixtures
    fell from 27 to 13 runs. Both samples had zero result readbacks.
51. **Certify operations on concatenations.** `Certified.strConcat`
    distributes lowercase and uppercase conversion over the head and
    tail (63 and seven runs), replaces a prefix of multiple components
    (10), updates the first component at zero (19) and selects a unit
    at a known index (four). `StaticProc.lenConcat` checks the actual
    empty sequence for datatype elements, saving 18 runs. All 18
    affected test-bed cases now have zero checker runs. Across 1,605
    completed profiles, checker runs fell from 131 to 10. Local fixtures
    fell from 13 to four. Both samples had zero checker result readbacks.
52. **Certify symbolic regex consumption and equality.** `StaticProc.reConsume`
    now handles string expressions such as regex unfolding components
    and `str.replace_all` inside `str.to_re`. This removed six checker
    runs in three test-bed cases. `StaticProc.reEqElim` checks closedness
    before introducing the membership binder, removing two more runs.
    Across 1,606 completed profiles, checker runs fell from 10 to two.
    Local fixtures fell from four to three. Both samples had zero
    checker result readbacks.
53. **Certify rewrites within numeric sums and products.** `Certified.numericList`
    preserves the operands around a nested modulus or a bit-vector one.
    This removed the last two observed checker runs in the test bed,
    one each for `arith-mod-over-mod-mult` and `bv-ult-add-one`. The
    local fixtures also use `arith-mod-over-mod`. Small lists of nullary
    constructors now use `distinct-elim` followed by constructor clashes,
    removing the last local `distinct-true` run. The 1,606 completed
    test-bed profiles and 197 completed local profiles had zero checker
    runs and zero result readbacks. Of the 1,667 test-bed inputs, 57
    produced no profile and four timed out. Both shared replay sites
    remain for other inputs.
54. **Keep types for datatypes, tuples and sequence skolems.** `simpleTy`
    checks the fields and names of recursive datatype blocks, including
    the special encoding of tuples. [TypeRoundTrip.lean](../Telos/Core/Node/TypeRoundTrip.lean)
    proves the CPC type of the list terminator translates back to the
    original type. This covers `distinct` and sequence concatenation.
    `aci_norm` also recognizes the empty sequence by its canonical
    element type. The occurrence count, index and result skolems of
    `seq.replace_all` now keep their types for any matching sequences.
    In the 1,606 completed test-bed profiles, node typing fallbacks fell
    from 3,441 to zero and Logos typing fallbacks from 24 to zero. The
    198 completed local profiles also had zero of both. The fixed sample
    now requires zero typing fallbacks, checker runs and result readbacks.
55. **Match premise values and compare sequence elements on nodes.**
    `Pat.eval` uses `evalStatic` alone. The matcher tries each side once
    before asking the premise prover. In the 1,606 completed test-bed
    profiles, premise evaluations fell from 75,264 to 60,391. This removed
    31,497 translations to Logos and 2,052 result readbacks. The 198 local
    profiles and 60,000 fuzz inputs accounted for another 2,747 and 9,286
    translations respectively. `SeqEval.mismatch` compares finite sets and
    nested sequence units on nodes and leaves variable sequences undecided.
    This removed four calls to native comparison in the test bed and one
    locally. Other composite shapes can still use native comparison.
    The fixed samples now require zero calls there too. Run
    `scripts/build-profile.sh` and then `python3 scripts/check/logos-profile.py`
    to repeat them.
56. **Skip impossible and repeated regex inclusion searches.** When the
    proposed superset contains just the empty word, the other operand
    must flatten to it for CPC inclusion to succeed. Checking this on
    nodes avoided 1,398 failed searches. Reusing the proof after grouping
    the pair avoided 178 repeated searches. Across the same 1,606 profiles,
    calls to `ReIncl.includes` fell from 2,457 to 881. The 60,000 fuzz
    inputs went from 882 calls to 723. The fixed `regex-inclusion` fixture
    now requires one search for intersection and one for union.
57. **Check regex inclusion on nodes.** `ReIncl.nodeSearch` uses the
    flattened pieces from `ReConsume` and the derivative evaluator from
    `ReComposite`. Both representations use the same search and cache
    decided pairs. In 1,606 completed test-bed profiles, 754 of 881
    searches stayed on nodes, including 532 of 544 comparisons between
    concatenations. Fallbacks fell from 150 to two in the local profiles
    and from 723 to 332 on 60,000 fuzz inputs. The fixed profile check
    requires zero inclusion fallbacks on the two regex inclusion rewrite
    fixtures and the solver benchmark `strings-re-inclusion`.
58. **Next, handle symbolic operands in regex inclusion.** The remaining
    127 test-bed fallbacks occur in 16 cases. In 50 of those calls both
    operands are `str.to_re` expressions, including comparisons with the
    empty word. In another 30 the proposed superset is a concatenation
    and the other operand is a `str.to_re` expression. The last 12
    concatenation pairs occur in `issue6203-2-re-ccache` (six),
    `issue9269-rei-nconst` (four) and `issue6057-replace-re` (two).
    Preserve the distinction between an undecided comparison and a
    failed inclusion.

These run telos's compiled code: the typing, translation, equalities,
primitives, `__eo_typeof` and evaluator use telos's copies, each proven equal
(`@[csimp]`: `Telos/Core/LogosNative.lean`, `Native/SmtGen.lean`,
`Native/EvalGen.lean`, generated by `scripts/gen/native-arithmetic.py` and
proven by unfolding both, `Telos/Core/CopyEq.lean`). The operators' typing
rules below `Node` (`TypeRules.lean`, `KindTy.lean`, `TypeToEo.lean`) also
import these replacements, as does the cached sort metadata in `TypeNode.lean`,
so `Node.fastTy` uses them. Their import closure
stays below Logos's checker (see TRUSTED.md and `scripts/check/hygiene.sh`).

As of 2026-12-15, telos replays all 633 ordinary CPC rules in
`NativeRules.step` and discharges `scope` in `NativeRules.stepPop`.
At elaboration time, `Native/Rules.lean` takes the step match from
`__eo_cmd_step_proven`, abstracts the premise lookups and unfolds the rule
bodies that have no specialized compiler replacement. `Native/ReplayGen.lean`
supplies the remaining helpers and their equality proofs. The proof of
`replay_eq` covers the whole match, including malformed commands. The
compiled checker reads premises from its array of facts and uses the cached
type checker even for the bit-vector rules with premises.

Running these copies does not meet the goal (2026-12-14): translating nodes to
Logos terms is to go too, and so is everything that works on the terms (the
native checker, the copies, typing on terms, `Node.ofEo`). The exception is
the parser, which reads Logos's S-expressions straight into nodes and builds no
terms. A step is to be justified on nodes, by a procedure proven once, with its
CPC proof built only when a proof is printed. `scripts/logos-runtime.py`
counts the declarations of the compiled code that use Logos's term types
(`Eo.*`). On 2026-12-17, 358 declarations in 63 files translate, read back
or work on terms outside the term machinery itself.

| Area | Declarations | Files |
| --- | ---: | ---: |
| Rewriter and preprocessing steps | 173 | 45 |
| Typing and term helpers | 93 | 11 |
| Solver certificates (proof output only) | 12 | 2 |
| Reading terms back into nodes | 41 | 1 |
| Proof printing that the certificates use | 39 | 4 |

The counts group declarations by file. The rewriter row includes
`BvExtractProof.emitLiteral`, which builds CPC commands only for proof output.

The machinery (the native checker and the copies of Logos's functions, 1,524
declarations in 25 files) has no run-time caller once those are gone. The front
end uses terms only to check and print proofs, when asked.

**Solver certificates already checked on nodes**

- `EqProof.implies` replaces the CPC proofs closed by `scope` around a proof
  on nodes.
- For every conflict, `EqProof.closedAssumptions` uses the free-variable
  scan of the quantifier rewrites (`QuantFreeVars.closed`), proven to give
  Logos's `__eo_is_closed`, in place of translating each literal and checking
  its term.
- Array lemmas and internal facts are static steps on nodes
  (`StaticProc.arraysRow`, `arraysExt`, `arraysRow1`,
  `Telos/Core/Theory/Arrays/Lemmas.lean`). A lemma proved under its premise
  stands for `assume-push`, the rule and `scope` (`StaticProc.scopedCmds`,
  proven once by `provesEq_scoped`). String extensionality and the regular
  expression unfolding lemmas use the same scheme. The solver and its
  certificates share the unfolding on nodes in
  [ReUnfold.lean](../Telos/Core/Theory/Strings/ReUnfold.lean), including
  fixed prefixes and suffixes.
- The string solver's [inference proofs](../Telos/Solver/Theory/Strings/InferProofCons.lean)
  use static steps for constant and length propagation, decomposition,
  containment, sequence unit injectivity, and regular expression intersection
  and concatenation. Prefix conflicts use the same node certificates.
  `ProofStepBuffer.known` stores each fact with its proof. It no longer
  translates variables or reads conclusions back from CPC commands.
  The equality checker and printer both reject an unresolved `EqProof.hole`.
- The eager reductions (the range of a code, the bounds of an index
  and of the integer of a string, and the code of `str.from_code`'s character,
  which preprocessing introduces) are static steps
  (`StaticProc.stringEagerReduction`) on the formulas that the solver and
  preprocessing build in
  [Strings/Lemmas.lean](../Telos/Core/Theory/Strings/Lemmas.lean). So are
  the reductions of the extended functions (`StaticProc.stringReduction`,
  CPC's `string_reduction`). The solver builds them in
  [Strings/Reduce.lean](../Telos/Core/Theory/Strings/Reduce.lean), with its
  own skolems, and the step checks the form with CPC's skolems. CPC picks the
  replacement word of `str.update` by its value length, so the step is limited
  to words whose shape decides that choice (`StringsReduce.updWordOk`).
  The length bounds of the core inferences come from the rewriter's certified
  procedure (`ArithEntail.proveGeq`) alone, with no fallback to Logos's
  checker for `arith_string_pred_entail`: the procedure decides CPC's simple
  case itself (`findApprox`).
- Set membership in singletons, unions, intersections and differences uses
  the rewrite templates. The theory engine and certificates share the choice
  and extensionality formulas in
  [Sets/Lemmas.lean](../Telos/Core/Theory/Sets/Lemmas.lean).
  `StaticProc.setsChooseMember` checks the sort of the empty set.
  `StaticProc.setsExt` proves that one witness distinguishes the two sets
  under the assumption that they differ.
- Quantifier congruence (`QUANTIFIERS_TDB_DEQ_CONG`) uses `EqProof.implies`
  over `congAt`. Instantiation and skolemization check simultaneous substitution
  on nodes (`Telos/Core/Theory/Quantifiers/Lemmas.lean`). The solver also
  substitutes in nested triggers, which CPC omits. If the nodes differ,
  `QuantRewrite.sameModuloPatterns` compares them with those annotations
  removed. The rewriter and the alpha-equivalence check use the same test
  for a `refl` step.
- Alpha-equivalence uses `StaticProc.quantAlpha` to rename declarations and
  their occurrences together. The substitution checks for capture at every
  binder. The solver aligns the bodies by congruence and reorders the outer
  variables with `QuantRewrite.varReorderingOk`. For commutative operators it
  uses templates, ACI normalization, polynomial equality or a permutation of
  bit-vector operands. Only proof output builds the CPC commands.
- Boolean case splits in theory combination, strings and nonlinear arithmetic
  use `StaticProc.split`. The string length split and character-code injectivity
  are also static. Nonlinear factoring uses `EqProof.purify`, which checks the
  type on nodes.
- The nonlinear solver and its certificates share sign tests, scaled
  comparisons and tangent planes in [Arith/Mult.lean](../Telos/Core/Theory/Arith/Mult.lean).
  `StaticProc.arithMultBound` and `StaticProc.arithMultTangent` justify the CPC
  rules. `SemProc.arithMultSign` matches the premises to the factors in order.
  A nonzero factor contributes a positive square for each pair of occurrences.
  An odd power takes the sign of the remaining factor. Lean proves the sign
  implication directly for integers and reals. Only proof output builds the
  `arith_mult_sign` command.
- For magnitude comparisons, `EqProof.multAbs` checks the factors and their
  multiplicities in [Arith/MultAbs.lean](../Telos/Core/Theory/Arith/MultAbs.lean).
  A strict product comparison starts with a strict premise. Each equality
  then needs a proof that the common magnitude is positive. The solver uses
  the absolute-value templates and `EqProof.implies` to prove the lemma on
  nodes, preserving quantifier patterns in skolems. The printer reuses each
  premise for its number of occurrences in `arith_mult_abs_comparison`.
- Datatype constructor splits use `StaticProc.dtSplit` for both theory lemmas
  and tester exhaustion. The solver and certificate build the disjunction from
  the same declaration. The `dt_split` command is emitted when printing a proof.
- Instantiation from a datatype tester uses `StaticProc.dtTester`. The solver
  and certificate construct the application of the datatype's selectors from
  the same declaration. For tuples, the solver and the static certificate
  share `DtRewrite.tupleInst`, which reconstructs the tuple from its selectors
  in field order. The printer emits `dt_inst` with `true` in place of a tester.
- For datatype cycle conflicts, `EqBuild` records the constructor path as
  it rebuilds the equality. `DtRewrite.cycleOk` checks that the path is
  nonempty and leads from the right side to the left side. It uses the
  cached node scan to check the shapes of the other fields that CPC's
  `dt-cycle` search can visit. The command is built only for proof output.

Model building and evaluation use cached SMT sorts and datatype layouts. The
model evaluator checks the argument types of `distinct` directly, without
constructing its CPC list.

**Call sites after proof erasure (2026-12-17)**

`python3 scripts/logos-runtime.py --files --symbols` reports compiled
applications and references to functions or values. A site counts once
regardless of how often it runs.

| Target and caller | Before | Now |
| --- | ---: | ---: |
| Logos from solving | 0 | 0 |
| Logos from the front end and proof printing | 65 | 2 |
| Telos's CPC replay API from solving | 22 | 2 |

The front end shares `sexpText` for 48 serialization sites. Scripts,
traces and datatype declarations now use `readSexps`. This removed three
parser references, and reading atoms directly removed seven more. Both
remaining Logos sites concern proof output. `Eunoia.opTable` uses
`Eo.parserOps` for operator names and `ProofCheck.check` calls
`Eo.parseProof` to check the printed text.

Both replay sites call Telos code and are shared by many rules.

| Caller under `Telos/` | Sites | Uses |
| --- | ---: | --- |
| `Rewriter/Rules/Match.lean` | 1 | Matched rules without a node certificate |
| `Rewriter/Theory/Common.lean` | 1 | Rewrites with a known result checked by `byChecker` |

One converted rule can eliminate many executions while leaving its shared site in place.
Use `--sites` to see individual callers and `scripts/check/logos-profile.py`
to measure the number of executions on fixed samples.

The inventory loads telos's own `Main.olean` even when the standalone Logos
checker is built in the same workspace. The 272 references
in the three typing files have been removed, as have 17 in `TypeNode.lean`
(counted separately with `--scope all`, as specification code). CI checks
Logos references by purpose, replay sites by caller file and declarations
using Logos terms by area against `scripts/logos-runtime-baseline.json`.
Record lower counts with `--update-baseline`.

1. ~~Equivalence algebra, congruence, driver.~~ Done, with trivial theory
   rewriters.
2. ~~Certified steps.~~ Done: `Node.ofEo`, `ProvesEq`, `Certified`,
   `Certified.equiv`; the driver returns certified rewrites, so it is correct
   by construction.
3. ~~Rule extractor and matcher.~~ Done: `scripts/gen/rules.py` (55 rules: the
   `bool-*`, `ite-*` and `eq-*` rules), `RuleSpec`, the matcher, the self-test
   (`TelosTests/Rules.lean`) and the CI sync check.
4. ~~Booleans.~~ `TheoryBoolRewriter` is ported (`Telos/Rewriter/Theory/Bool.lean`, tests
   in `TelosTests/Bool.lean`).
   - ~~UF.~~ `TheoryUfRewriter` is ported for the kinds telos has
     (`Telos/Rewriter/Theory/UF.lean`, `test/rewriter/uf.smt2`): equalities over
     uninterpreted sorts and functions (`eq-refl`, orientation by `eq-symm`),
     and `distinct` (the new kind `DISTINCT`: `distinct-card-conflict`,
     `distinct-false`, `distinct-true`, and `distinct-elim` to pairwise
     disequalities). cvc5's builtin rewriter only rewrites `witness` and
     symbolic indexed applications, which telos does not have.
   - Fuzzing (`scripts/fuzz/fuzz.py --uf`, 3000 terms of depth 4, with equalities of
     `U` terms over `u`, `v`, `w`, `f` and `distinct` over `U`, Booleans and
     integers): 78.9% identical to cvc5, all others identical up to the
     orientation of equalities (cvc5 orients by node id), no semantic
     disagreements. Ethos accepts all proofs (`scripts/check/proofs.py --fuzz N --uf`).
   - Deviations: equalities are oriented by telos's term order; the children of
     a `distinct` with more than 10 children are not rewritten (see `typedList`).
5. **Front end and fuzzing.** The `telos` executable reads SMT-LIB scripts of
   `(simplify t)` queries, read directly (`Telos/Frontend/Elab.lean`).
   `telos-fuzz` (random Boolean terms over three Booleans and two integer
   equalities) and `scripts/fuzz/fuzz.py` compare with cvc5's `(simplify t)`. On 6000
   terms of depth 4: about 94% identical to cvc5, every other result identical up
   to (or caused by) the orientation of equalities, and no semantic
   disagreements. To do: fuzzing in CI.
   - The reference is a recent build of cvc5 (the rates in this document are
     against `bab27e4f17`, 2026-10-06, and, where they say so, against the
     branch of cvc5 PR #13167, `f155e68cee`, which fills the proof holes of
     `test/rewriter/cvc5-holes/`), passed as `--cvc5 PATH`
     or `CVC5=PATH`; `fuzz.py` prints the version it used. A release is not
     enough: cvc5's rewriter changes, and telos ports the current one. The
     cvc5 to compare with is now pinned (`cvc5.toml`, README "cvc5").
6. **Arithmetic, then bit-vectors.** Arithmetic is started.
   - Kinds `ADD`, `SUB`, `NEG`, `MULT`, `DIVISION`, `INTS_DIVISION`,
     `INTS_MODULUS`, their total versions, `ABS`, `LT`, `LEQ`, `GT`, `GEQ`,
     `TO_REAL`, `TO_INTEGER` and `IS_INTEGER`, with their congruence proof, and
     36 more generated rules.
   - `Telos/Rewriter/Theory/Arith.lean` ports the core of cvc5's `ArithRewriter`:
     polynomial normal forms of terms (certified by `arith_poly_norm`), the
     normalization of `>=`, `<=`, `>` and `<` to `(>= sum c)` or
     `(not (>= sum c))` with integer tightening (`arith_poly_norm_rel`,
     `arith-elim-*`, `arith-leq-norm`, `arith-int-geq-tighten`), and equalities
     (integer conflicts by `arith-int-eq-conflict`, orientation by `eq-symm`),
     `div`/`mod` by constants to their total versions and the total versions'
     cases (by zero, one, a negative constant, constants, `mod` over `mod`,
     `div` over `mod`), constant `abs`, `to_int` and `is_int`, `to_int` and
     `is_int` of `to_real` (`arith-to-int-elim-to-real`,
     `arith-is-int-elim-to-real`), and `/` and `/_total` in cvc5 PR #13170's
     normal form, where every division that remains has real arguments:
     integer arguments are made real (`(/ x y)` is
     `(/ (to_real x) (to_real y))` and `(/ x 0)` is `(/ (to_real x) 0.0)`, by
     `arith-div-int-to-real` and `arith-div-total-int-to-real`, then
     `evaluate` for constants), and a division by a non-zero constant becomes
     a product (`(/ x 2)` and `(/ (to_real x) (to_real 2))` are
     `(* 1/2 (to_real x))`; for the latter, as cvc5's `removeToReal`, the
     `to_real`s are first removed by the same rules read right to left,
     before the children are rewritten, `preRewrite`).
   - Fuzzing (`scripts/fuzz/fuzz.py --arith`, 3000 terms of depth 4, including
     `div`, `mod`, `abs`, `to_int` and `is_int`): 86.9% identical to cvc5,
     96.9% up to the orientation of equalities, 98.4% also up to the order of
     commutative arguments, no semantic disagreements. Against PR #13167:
     87.5%, 97.2% and 98.4%. Against PR #13170 merged into cvc5 main
     `a307c0f79e` (`~/cvc5-arith-13170`), on 1500 terms of depth 2 and 3:
     96.5% and 93.5% identical, 11 and 18 different, all in which monomial
     leads. The other 47 differ in
     which monomial leads a normalized inequality, which cvc5 decides by node
     id (`LeafNodeComparator`), and so in its sign and scaling.
     Equalities are only oriented, not solved, as in cvc5 since PR #12833
     (against an older build that solves them, `97b00835f`, only 73.0% are
     identical).
     Ethos accepts all proofs (`scripts/check/proofs.py --arith`).
   - Arithmetic literals are printed as single tokens (`-3`, `1/2`, `3/1`), as
     Eunoia writes them and as cvc5 prints them with `--print-arith-lit-token`,
     which `scripts/fuzz/fuzz.py` passes.
   - Deviations: an integer leaf of a real sum keeps its `to_real`, since Logos
     has no mixed arithmetic (cvc5 prints its mixed sums the same way);
     non-variable leaves (products, `abs`, `div`, …) are ordered by telos's term
     order, where cvc5 uses node ids, which also decides the leading term of a
     normalized inequality. cvc5 also removes `to_real` from one side of `/`,
     as in `(/ (to_real x) r)` to `(/ x r)`, a mixed division Logos rejects.
   - Out of scope (safe mode): `iand`, `int.pow2`, `int.log2`, transcendentals.
     `int.pow2`, `int.log2` and `int.ispow2` have kinds only for the premises of
     bit-vector rules.
   - **Bit-vectors.** Kinds for all of cvc5's bit-vector operators,
     `int_to_bv`, `ubv_to_int` and `sbv_to_int`. The n-ary ones (`concat`,
     `bvand`, `bvor`, `bvxor`, `bvadd`, `bvmul`) have a typed nil, and their
     congruence is proved (`bv_nary_args`, `typedNil_congr`: equivalent
     bit-vector terms have the same Eunoia type, by Logos's
     `eo_typeof_eq_of_smt_type_eq`). The rule table has 141 of the 145
     bit-vector and conversion rules (233 rules in all). `Telos/Rewriter/Theory/BV.lean`
     ports cvc5's `TheoryBVRewriter` kind by kind, with RARE rules for cvc5's
     rewrite rules and `evaluate` for constants. `Telos/Rewriter/Theory/BVNorm.lean`
     ports the rules over whole n-ary terms, computed natively and certified:
     the polynomial ones (`FlattenAssocCommut`, `AddCombineLikeTerms`,
     `MultSimplify`, `MultDistrib*`, `NegIdemp`, `NegSub`, `NegAdd`) by
     `bv_poly_norm`, the bitwise ones (`AndSimplify`, `OrSimplify`,
     `XorSimplify`, `XorZero`) by a short search over `aci_norm`, `absorb`,
     `evaluate` and the RARE `bv-*-simplify-*` rules (as cvc5's
     `MacroRewriteElaborator` proves them), and `ConcatFlatten` by `aci_norm`.
     `WordRule` computes the results of `RepeatEliminate` and
     `BitwiseSlicing` on nodes and exports `bv-repeat-elim` and
     `bv-bitwise-slicing` steps. `UltOnes` with the constant on the left has no CPC rule and
     is derived (`bv-ule-max`, `bv-ule-eliminate`, `true_elim`, `false_intro`).
     The `(@bv v w)` of a rule's right-hand side, which Logos writes
     `((_ int_to_bv w) v)`, is evaluated back to a literal after each rule step
     (`foldIntToBv`).
   - Also: constant `bvcomp` (by `bv-comp-eliminate`, as Logos's `evaluate`
     does not reduce it), `bvumulo` and `bvsmulo` of constants (by
     `StaticProc.bvMulOverflow`), and the comparisons of `sign_extend`/`zero_extend`
     with constants, in cvc5's order. Premises may
     equate two terms (both evaluated), and the `@bv` literals of premises are
     written as the rule writes them, `((_ int_to_bv w) v)`.
   - Fuzzing (`scripts/fuzz/fuzz.py --bv`, over three `(_ BitVec 4)` variables and
     constants, with all operators including `zero_extend`, `sign_extend`,
     `repeat`, `bvite`, `bvcomp`, `bvredor`, `bvredand` and the overflow
     predicates): at depth 3 (3000 terms), 80.7% identical to cvc5 and 97.0% up
     to the orientation of equalities, 99.7% also up to the order of
     commutative arguments, no semantic disagreements; the other 8 come from
     the order of children too: `AndOrXorConcatPullUp` pulls up the first
     `concat` among the (id-ordered) children. (Before Logos had `bv-ite-const-cond`, a
     constant-condition `bvite` was left as it was, and only 50.1% were
     identical.) Ethos accepts all
     proofs (`scripts/check/proofs.py --fuzz N --bv`, depths 3 and 4).
   - Deviations: cvc5 orders the children of `bvand`, `bvor`, `bvxor` and
     `bvmul`, and the terms of a combined sum, by node id; telos uses its term
     order, which accounts for most of the remaining differences. A bitwise
     result for which the search finds no certificate is not used. cvc5's
     `NegMult` never applies (its `applies` tests the wrong child) and is not
     ported.
   - `BvIteConstCond` uses `bv-ite-const-cond-1/2` (added to Logos at our
     request, Logos PR #503; cvc5 itself proves this step with a
     trust step). `BvComp` on one-bit operands is derived by `bv-comp-eliminate`
     and the `bv-ite-width-one` rules, with `eq-symm` for a constant left operand.
     `IneqElimConversion` (comparisons of `int_to_bv` terms and
     constants as integer comparisons, `uf-int2bv-bvult-equiv`) is ported,
     with the UF rewriter's `rewriteBVToInt` (`uf-int2bv-bv2nat`) and the
     `int_to_bv` of `ubv_to_int` cases of `rewriteIntToBV`, and the evaluation
     of `int.pow2`, `int.log2` and `int.ispow2` of constants.
   - Performance (3000 terms of depth 3, `telos-fuzz ... bv`): 4.65s at first,
     3.73s after indexing rules by name (`ruleTable`), evaluating premises at
     match time with Logos's evaluator directly rather than a checker run, and
     structural bit-vector types in `typeHint`; 2.55s with the rewrite cache;
     2.36s after `childrenTypedOfParent` for the non-indexed bit-vector kinds.
     Outputs are unchanged throughout. The rest is spread out: checker runs,
     comparisons and read-backs about 35%, RARE matching 18%.
   - cvc5 bug found while porting: `RewriteRule<NegMult>::applies` never holds.
7. **Arrays.** `TheoryArraysRewriter` is ported (`Telos/Rewriter/Theory/Arrays.lean`,
   `test/rewriter/arrays.smt2`) for `select`, `store` and array equalities,
   with the six RARE rules for arrays (`array-read-over-write`,
   `array-read-over-write2`, `array-store-overwrite`, `array-store-self`,
   `array-store-swap`, and `array-read-over-write-split`, generated but not
   used by cvc5's rewriter).
   - cvc5 decides whether two indices are distinct by rewriting their equality
     (`mkEqNode`). telos does the same: the arrays rewriter is given the
     rewriter of the other theories (`theoryRewriter`, `indexFuel`), and the
     premise `(= (= i j) false)` of `array-read-over-write2` and
     `array-store-swap` is proven by the CPC proof of that rewrite
     (`Proof.emitProof`), followed by the rule step; `applyCmds` checks all of
     it. Distinct constant indices are decided by `evaluate`.
   - cvc5 moves a `store` down a chain of `store`s at once; telos swaps once
     and rewrites again (`REWRITE_AGAIN_FULL`), to the same normal form.
   - Fuzzing (`scripts/fuzz/fuzz.py --arrays`, 3000 terms of depth 3 over two
     `(Array Int Int)` constants, with indices `x`, `y`, `0`, `1`, `2` and
     `(+ x 1)`): 69.0% identical to cvc5, all others identical up to the
     orientation of equalities, no semantic disagreements. Ethos accepts all
     proofs (`scripts/check/proofs.py --fuzz N --arrays`).
   - Not ported: constant arrays (`store_all`, which has no counterpart in
     Logos), `eqrange`, an index equality that rewrites to `true` for distinct
     indices.
   - **Mixed theories** (`scripts/fuzz/fuzz.py --mixed`, 3000 terms of depth 3):
     atoms that mix theories (arrays from bit-vectors to integers and over an
     uninterpreted sort, `ite` with branches of each theory, UF applied to
     array reads, `distinct` of arrays, `int_to_bv` comparisons). 47.0%
     identical to cvc5, 97.0% up to the orientation of equalities, no semantic
     disagreements; the 89 differences are the order of `store`s and of
     children. Ethos accepts all proofs.
8. **Strings (stage 1).** Kinds for the string and regular expression
   operators, with their CPC shapes: `str.++` with a typed
   nil (its congruence is proved like that of the bit-vector operators, with
   Logos's well-formedness of `Seq` types), `re.++`, `re.inter` and `re.union`
   with constant nils (`translation_rest_re`). The rule generator reads the
   signature's `seq.*` aliases, nullary regular expressions and string
   literals: 168 of the 203 string rules. The rule self-test gives variables
   their declared types and accepts rules whose left-hand side matches but
   whose premises do not hold on fresh variables. `Telos/Rewriter/Theory/Strings.lean`
   ports cvc5's `rewriteConcat` (by `aci_norm` and `evaluate`), parts of
   `rewriteLength`, `rewriteEquality`, `rewriteCharAt`, `rewritePrefixSuffix`
   (without arithmetic entailment), the eliminations of `re.opt`, `re.+`,
   `re.diff` and `re.^`, `rewriteRangeRegExp`, and the evaluation of
   operators on constants.
   - Fuzzing (`scripts/fuzz/fuzz.py --strings`, 3000 terms of depth 3 over two
     string constants `su`, `sv` and small literals): 27.6% identical to cvc5
     (24.1% after the first step), no semantic disagreements; Ethos accepts all
     proofs. The largest gaps are `rewriteSubstr`, `rewriteMembership` and the
     regular expression rewrites, `rewriteReplace` and `rewriteContains`.
   - **Arithmetic entailment** (`Telos/Rewriter/Strings/ArithEntail.lean`): cvc5's
     `ArithEntail` as the strings rewriter uses it by default (no rewriter, no
     recursive approximations, so `rewriteArith` is `rewriteLengthIntro` and
     the polynomial normal form): `checkSimple`, `getArithApproximations`,
     `findApprox`, `check`, `checkEq`, and `StringsEntail::checkLengthOne`. A
     rule's arithmetic premises that evaluation does not discharge are proven
     as cvc5 elaborates `MACRO_ARITH_STRING_PRED_ENTAIL`
     (`ArithEntail.premiseProof`): `arith-elim-leq`, `arith-elim-int-gt` or
     `arith-elim-int-lt` to `>=`, length introduction (`str-len-concat-rec`,
     `evaluate`), `arith_poly_norm_rel` to `(>= n 0)`,
     `arith-string-pred-safe-approx`, `arith_poly_norm_rel`, and
     `arith-string-pred-entail` or `evaluate`; equalities of lengths
     (`checkEq`) by length introduction, `arith_poly_norm` and `true_intro`.
     `Telos/Core/Theory/Strings/ArithBounds.lean` checks the bounds for
     substring and replacement lengths, integer conversions and index
     searches. The polynomial check accepts integer expressions whose
     normalized monomials have nonnegative coefficients and only length
     factors. `ArithPolynomial` proves this test sufficient by relating
     the coefficients of `Arith.polyOf` to the CPC normal form.
     The matcher takes such a premise prover (`RuleSpec.apply`,
     `rewriteByWith`), and rules may have type arguments (`(Seq @T0)`, the
     type of a variable; `typeArgs`).
   - With it: `rewriteSubstr`, including `rewriteViaMacroSubstrStripSymLength`
     (`StringsEntail::stripSymbolicLength`, for whole components: a constant
     that would be split is left, which cvc5 proves by an encoding transform),
     certified as cvc5 elaborates `MACRO_SUBSTR_STRIP_SYM_LENGTH` (`aci_norm`
     to regroup, then `str-substr-len-include-pre`, `str-substr-full`,
     `str-substr-concat2` or `str-substr-len-include`); the `SUF_PREFIX_EMPTY`
     and `SUF_PREFIX_TO_EQS` cases of `rewritePrefixSuffix`; `LEN_REPL_INV`.
   - Regular expressions: `rewriteAndOrRegExp` without its two macros
     (`aci_norm`, `absorb`, `re-all-elim`, `re-inter-const-const-conflict`,
     `re-inter-cstring-neg`), `rewriteStarRegExp`, `rewriteAllRegExp`, and
     `rewriteMembership` (constants by `str-in-re-eval`, since Logos's
     `evaluate` does not reduce `str.in_re`; `re.none`, `re.allchar`,
     `(re.* re.allchar)`, unions, intersections, constant strings, ranges,
     complements, and `RE_CONCAT_TO_CONTAINS`), without simple consumption,
     inclusion, and some star and concatenation cases. Premises are proven by
     `str-in-re-eval` or `ArithEntail` when evaluation does not discharge
     them (`StringsRewriter.premiseProver`).
   - Fuzzing: 43.9% identical to cvc5 (from 27.6%), no semantic
     disagreements; Ethos accepts all proofs. (`fuzz.py` now gives each of
     cvc5's equivalence checks 2 seconds; 2 string checks time out.)
   - **String entailment** (`Telos/Rewriter/Strings/StringsEntail.lean`): cvc5's
     `componentContains` (with remainders), `stripConstantEndpoints`,
     `getMultisetApproximation` and `checkMultisetSubset`, over words as lists
     of code points (`find`, `rfind`, `overlap`, `hasOverlap`).
     `checkContains` rewrites `(str.contains a b)` with the full rewriter, as
     cvc5 does, so the strings rewriter is given one
     (`TheoryRewriter.strings rw`). The recursion is cut by depth
     (`theoryRewriterAt`, `stringsDepth = 3`: at depth 0 the strings rewriter
     has none). A premise that evaluation, `str-in-re-eval` and `ArithEntail`
     do not discharge, such as `(not (str.contains t s))`, is proven by the
     CPC proof of its rewrite to its value (`premiseProver`).
   - With it: `rewriteContains` (all cases but `CTN_NCONST_CTN_CONCAT`),
     `rewriteReplace`, `rewriteReplaceAll`, `rewriteIndexof` (without
     `IDOF_STRIP_SYM_LEN` and `IDOF_NORM_PREFIX`), `rewriteStrReverse`,
     `rewriteStrConvert`, `rewriteStrToInt`, `rewriteStringLeq`, and the
     eliminations of `str.<` and `str.is_digit`. The macros are certified as
     cvc5 elaborates them: `MACRO_STR_COMPONENT_CTN` by regrouping and
     `str-contains-concat-find`, `MACRO_STR_STRIP_ENDPOINTS` by regrouping into
     three components and `str-overlap-endpoints-ctn` (`-replace`,
     `-indexof`), `MACRO_STR_SPLIT_CTN` by `str-overlap-split-ctn`.
     Regrouping that splits a constant (`regroup`) is proven by rewriting the
     regrouped term back (`rewriteConcat`) and reversing that proof
     (`Rw.reverse`, `symm`). Cases that cvc5 itself leaves as proof holes
     (a trusted step) are left unchanged: `CTN_SPLIT` for a constant first
     argument, `REPL_SUBST_IDX`, `IDOF_STRIP_CNST_ENDPTS`, `STR_LEQ_ID`; so is
     `CTN_LEN_INEQ` unless `str-ctn-multiset-subset` proves it (cvc5 goes
     through `str-eq-len-false`, whose premise needs a proof by contradiction).
   - Two fixes found on the way: the matcher compared the bindings of a list
     variable that occurs twice with the seed of each occurrence, so rules
     such as `str-leq-concat-true` never matched with an empty list
     (`Binding.same`); and `Proof.emitChain` emitted unused `refl` steps for a
     congruence whose child did not change, so that the proof's last fact was
     not the rewrite.
   - Fuzzing: 65.4% identical to cvc5 (from 43.9%), 83.0% up to the
     orientation of equalities, no semantic disagreements; Ethos accepts all
     proofs. The other modes are unchanged.
   - Then: `stripSymbolicLength` strips part of a constant, as cvc5 does
     (the regrouping splits the constant: `regroup`), and stripping a whole
     string from the start gives `str-substr-empty-start`;
     `rewriteConcatRegExp` (`absorb` for `RE_CONCAT_EMPTY`, `aci_norm` for
     `RE_CONCAT_FLATTEN`, and `re-concat-merge`, `re-concat-star-repeat`,
     `re-concat-star-nullable1/2` and `re-concat-star-swap` one at a time);
     in `rewriteMembership`, `RE_EMPTY_IN_STR_STAR` (`str-in-re-eval`),
     `RE_CONCAT_PURE_ALLCHAR` (`str-in-re-sigma`), `RE_IN_CHAR_MODULUS_STAR`
     (`str-in-re-sigma-star`) and simple consumption (`str-in-re-consume`, whose
     result telos computes with CPC's own `$str_re_consume`);
     `RE_ANDOR_CONST_REMOVE` for the intersections cvc5 can prove
     (`re-inter-cstring`, `re-inter-cstring-neg`); and `str.<=` of two equal
     constants by evaluation. `RE_CHAR_IN_STR_STAR` and the other constant
     removals are proof holes in cvc5 and are left unchanged.
   - Fuzzing: 71.3% identical to cvc5 (3000 terms of depth 3), 92.3% up to the
     orientation of equalities, no semantic disagreements; Ethos accepts all
     proofs. The other modes are unchanged.
   - cvc5's proof holes found by fuzzing (`scripts/fuzz/find-holes.py`) have
     reproducers in `test/rewriter/cvc5-holes/`.
   - Then, with Logos `512983a8`, whose new rules cover most of those holes:
     `RE_ANDOR_CONST_REMOVE` in full, for intersections and unions, one removal
     at a time (`re-inter-const-elim`, `re-union-const-elim`), and
     `RE_INTER_CONST_CONST_CONFLICT` (`re-inter-const-const-conflict`);
     `RE_CHAR_IN_STR_STAR` (`re-char-in-str-star`); `STR_LEQ_ID`
     (`str-leq-id`); `CTN_SPLIT` for a constant first argument, one character
     at a time as in PR #13167 (`str-contains-cnst-split-leq-one`, and
     `str-contains-char` for the last); `CTN_REPL_LEN_ONE_TO_CTN` for
     `|z| <= 1` (`str-contains-repl-self-tgt-leq-one`); `CTN_STRIP_ENDPT` past a
     `str.from_int` (`str-contains-strip-from-int-pre/post`, the premise by
     `str-is-digit-elim`); `IDOF_LEN` (`str-indexof-len`);
     `IDOF_STRIP_CNST_ENDPTS` (one character at a time, as in PR #13167, by
     `str-indexof-strip-char-pre`); and `IDOF_STRIP_SYM_LEN`
     (`MACRO_STR_INDEXOF_STRIP_SYM_LENGTH` in PR #13167:
     `str-indexof-strip-prefix-len`, or `str-indexof-strip-sym-len` with cvc5's
     remaining index as its `m`). PR #13167 moves `IDOF_NORM_PREFIX`, which has
     no rule, to the extended rewriter.
   - Fuzzing: 73.3% identical to cvc5 (3000 terms of depth 3), 96.1% up to the
     orientation of equalities, 97.3% also up to the order of commutative
     arguments, no semantic disagreements (against `bab27e4f17`, where 48 of
     the other 82 are `IDOF_NORM_PREFIX`); Ethos accepts all proofs. The other modes are unchanged. Of the 15 reproducers in
     `test/rewriter/cvc5-holes/`, telos now matches cvc5 on all but `idof-norm-prefix`
     (up to the orientation of equalities).
   - Then: `CTN_LEN_INEQ` certified as cvc5 proves it, by `str-eq-len-false`
     and `str-contains-leq-len-eq`, except for the premise
     `(= (= (str.len a) (str.len b)) false)`. cvc5 proves that by
     contradiction, in a scope; Logos's checker pushes only closed assumptions,
     and telos's terms have free variables (`Term.Var`), so telos uses
     `arith-eq-elim-int` and shows one conjunct false (`ctnLenIneq`). The
     rewrites that use it through `checkContains` follow (`RPL_NCTN`,
     `IDOF_NCTN`, …).
   - Then: `RE_IN_DIST_CHAR_STAR` (`str-in-re-concat-star-char`, the fixed
     length by CPC's own `$str_fixed_len_re`); `RE_IN_EVAL` for the empty
     string in a regular expression with variables (nullability); everything
     stripped from a substring in `CTN_STRIP_ENDPT` (`str-substr-ctn-contra`);
     `Word.rfind` as cvc5's `String::rfind` (the number of characters after
     the last match, which `stripConstantEndpoints` uses); the approximation
     `(+ n 1)` of `(str.len (str.from_int n))` in the order CPC's
     `$str_arith_entail_is_approx_len` expects; and the `RPL_CCTN` target with
     its constants merged.
   - Fuzzing against PR #13167: 74.0% identical to cvc5 (3000 terms of depth
     3), 98.6% up to the orientation of equalities, 99.9% also up to the order
     of commutative arguments, no semantic disagreements; Ethos accepts all
     proofs. The other 4 are `MACRO_STR_IN_RE_INCLUSION`, which cvc5 proves by
     contradiction in a scope (`re-inter-inclusion`); telos cannot push an
     assumption with its free constants (`Term.Var`, where Logos's parser makes
     declared constants `UConst`). At depth 4 (another seed, 3000 terms): 64.1%,
     95.2% and 100%.
   - Then, with declared constants as `UConst`s (see Quantifiers), inclusion.
     `RE_ANDOR_INC_CONFLICT` (`rewriteViaMacroReInterUnionInclusion`): an
     intersection with `R₂` and `(re.comp R₁)`, `R₁` including `R₂`, is
     `re.none`, and a union with `R₁` and `(re.comp R₂)` is
     `(re.* re.allchar)`, by `aci_norm` and `re-inter-inclusion`
     (`re-union-inclusion`) on the pair, the other members kept and rewritten
     again, as cvc5 does. `RE_IN_INCLUSION` (`rewriteViaMacroStrInReInclusion`):
     `(str.in_re x R)` is `true` when `R` includes the generalized regular
     expression of `x` (`getGeneralizedConstRegExp`). Telos proves each
     component's membership using literal equality, `re-in-sigma-star`,
     `str-in-re-from-int-dig-range` or its nonempty version with an
     `ArithEntail` premise. A balanced tree of `re_concat` lemmas combines
     these proofs. By `re_inter`, membership in the complement of `R`
     would then imply membership in the empty language
     (`re-inter-inclusion`, `re-in-empty`). Simplifying this implication
     proves the original membership. The scoped lemmas require closed
     premises, so the rewriter excludes bound variables. Inclusion is CPC's
     `$str_re_includes`, with a cache (`Telos/Core/Theory/Strings/ReIncl.lean`).
     That test is weaker than cvc5's `regExpIncludes` for ranges: cvc5 rewrites
     `(re.union (re.++ (re.range "a" "c") (re.* re.allchar)) (re.comp (re.range "a" "c")))`
     to `(re.* re.allchar)`; its `re-union-inclusion` step failed Ethos until
     cvc5 #13182 (`cvc5-re-includes.md`), and telos now does the same.
   - Then `rewriteLoopRegExp`: `re-loop-neg` (`u < l`), the empty string for
     `u = 0` and the union of `l` to `u` copies otherwise (`re-loop-elim`, the
     result computed as cvc5's `rewriteViaReLoopElim`), and `re-loop-star`.
   - The fuzzer now generates `re.comp` and `re.loop`, which the strings mode
     did not. Fuzzing against cvc5 main `9d7d9ee04b`: 72.7% identical (3000
     terms of depth 3), 97.1% up to the orientation of equalities, 98.4% also
     up to the order of commutative arguments, no semantic disagreements; at
     depth 4 (seed 2): 63.6%, 92.1% and 96.6%. Of the 47 other terms at depth
     3, 45 are `IDOF_NORM_PREFIX`, still in cvc5's rewriter at this commit, one
     is a duplicate disjunct that cvc5 keeps, and one is the inclusion gap
     above. Ethos accepts all proofs (`scripts/check/proofs.py --fuzz 1000 --strings`,
     and 400 at depth 4).
   - Next: `CTN_LEN_INEQ` by contradiction as cvc5 proves it (now possible;
     the results are already the same). `CTN_NCONST_CTN_CONCAT`
     (`MACRO_STR_CONST_NCTN_CONCAT`) is not ported: on the cases tried
     (`(str.contains "abc" (str.++ x "d" y))` and similar), telos reaches cvc5's
     result by other rewrites, and fuzzing shows no difference from it. cvc5's
     proof of it uses `string_eager_reduction`, whose skolems telos's `Node`
     does not represent yet (`SkolemId` has only the preprocessor's so far).
9. **Performance.** ~~Rewrite cache~~ (done: `Cache` in
   `Telos/Rewriter/Rewriter.lean`, for one call of `rewriteWith`, as cvc5 caches
   `rewriteTo`; children are rewritten in order and assembled by
   `Rw.congrList`; the solver keeps it for the whole run, `RwCache`). Also
   done, below: sharing and cached hashes, the proof that children of
   well-typed nodes are well typed, generated template rules, and normalizers
   (first `arith_poly_norm`) proven to produce steps the checker accepts.
   - Static steps share one interface, `StaticProc` (`Telos/Core/Step/Static.lean`,
     `Certified.static`, `TelosProofs/Core/Step/Static.lean`); `docs/theory-rewriters.md`
     says how to add one.
   - Static `arith_poly_norm`: done. `normalizeTerm` rewrites `n` to
     `arithNorm n` (`Telos/Core/Theory/Arith/PolyNorm.lean`) by `StaticProc.arithNorm`,
     whose step Logos's checker never runs. It is justified in `verification/`:
     Logos's term order is a strict total order (`TelosProofs/Core/TermOrder.lean`,
     per-constructor part generated by `scripts/gen/term-order.py`); Logos's
     normal form is canonical, normal forms of `Int`/`Real` terms are not stuck,
     and telos's `polyOf`/`Poly.toNode` preserve the value of a term
     (`TelosProofs/Core/Theory/Arith/PolyNorm.lean`); so `[arith_poly_norm (= n (arithNorm n))]`
     meets `ProvesEq` (`TelosProofs/Core/ArithNorm.lean`), and `Certified.equiv`
     covers the step. Printed proofs contain that step, so `--proof` is
     unchanged. The run-time side conditions (`ArithNormOk`) are a type query:
     the equation's SMT type is `Bool`, `n` is `Int` or `Real`, and an integer
     normal form has integer coefficients. On the arithmetic benchmark this
     replaces 12,738 checker runs (about 5.6µs each) by 1.7µs of side
     conditions: 1.14s to 1.06s.
   - Static `arith_poly_norm_rel`: done. The premise `(= (* cx x) (* cy y))` of
     the inequality and equality normalizations is justified statically when
     both sides have the same telos polynomial up to order (`ArithRelOk`,
     decided natively); only Logos's cheap `arith_poly_norm_rel` program (shapes
     and signs) runs, as a side condition (`StaticProc.arithRel`,
     `arithRel_provesEq`). Arithmetic benchmark: 1.06s to 0.89s, 15,290 more
     checker runs removed. Versus cvc5 on the same 3000-query script: telos
     1.15s, cvc5 0.30s (Booleans: 0.42s, 0.14s). Now the largest costs are
     translations and type queries (`types` 15%, checker read back and compare
     15%) rather than checking. To do (at the time; types are now
     computed natively, `smtTypeF`, and template rules are generated): prove
     the typing side conditions statically, cache translations.
   - Congruence without type checks: under the built-in Boolean, equality and
     arithmetic operators (`Op.childrenTypedOfParent`), the driver no longer
     checks at run time that the children are well typed. `Certified.congr` and
     `congrArg` accept that condition instead, and `Certified.equiv` derives
     the children's typing from the parent's
     (`TelosProofs/Core/ChildTyping.lean`, `children_wellTyped`). (Since extended: `Op.childrenTypedOfParent`,
     `Telos/Core/Step/Tri.lean`, now covers every kind but binders.) Strategies' type queries (`isInt`,
     `theoryOf`) use `Node.typeHint`, a structural type that falls back to
     Logos's type checker; nothing proved depends on it. Arithmetic benchmark:
     0.89s to 0.76s; Booleans 0.27s to 0.22s. Remaining: checking the
     remaining RARE, `evaluate` and `aci_norm` steps (run, read back, compare:
     about 28%).
   - Child typing for every operator: `Op.childrenTypedOfParent` covers every
     operator kind and indexed operator except binders, and applications of
     declared functions, of datatype constructors and selectors, testers and
     updaters. `children_wellTyped` proves it with one tactic for the operators
     whose typing rule is `None` on an ill-typed argument, and from Logos theorems
     restated in `LogosFacts` for the others: `select`, `store` and `set.member`,
     which compare an argument's type with a component of another's
     (`type_no_none`), and tuples, updaters, selectors and constructors
     (`TelosFull/ChildArgs.lean` proves these fields). So the driver checks no
     child's type at run time where it rewrites, and non-clausal simplification
     substitutes below every operator.
   - Types without translating to Logos: `Node.smtTypeF`
     (`Telos/Core/Node/SmtTypeFast.lean`) computes `smtType` on the node, by
     Logos's typing rule of each operator applied to the children's types
     (`Telos/Core/Node/OpTermTy.lean`), for constants, `Bool`/`Int`/`Real`
     variables and the kinds of `kindTy` (Boolean, equality, `ite`, arithmetic,
     bit-vector, string, regular expression, array and set operators); any
     other node falls back to `smtType`. A node missing from `kindTy` costs its
     parents too: they keep no type either (`concat` was one, and all of QF_BV
     above it).
     `smtTypeF_eq` proves the two equal, in `Telos` itself, since decisions
     that carry their proof at run time need it. Run time uses it for
     `WellTyped` (a higher-priority `Decidable` instance), the static steps'
     side conditions (`ArithNormOk`, `ArithRelOk`, whose propositions are
     unchanged), the solver's `isBool`, `isRealTerm` and `isIntTerm`, the
     model's typed nils, and `typeHint`'s fallback (`getTypeF`). `big_lia`
     (2,500 assertions): static side conditions 12.5ms to 3.6ms, the rewrite
     pass 316ms to 280ms, about 7% end to end. `kindTy` has since been extended to
     bit-vectors, strings, sets, arrays, tuples and skolems (`@purify`).
   - `aci_norm` (`StaticProc.aci`, `Telos/Core/Theory/Booleans/AciNorm.lean`):
     the side condition compares the
     flattened operands of the ten operators Logos normalizes (as sets for the
     idempotent ones, as multisets for `bvxor`, as lists for the
     concatenations) and types. No step of `aci_norm` runs Logos's checker:
     where the side condition fails, the rewrite is not made. Checker time
     over the 69 slow regressions: `aci_norm` 66s to none (`javafe…682` 14.5s to
     about 1s). `checkBy` knows its result, so it no longer reads it back, which also
     keeps annotations (`:qid`) that the read-back dropped.
   - `str-len-concat-rec` (`lenConcat`) checks that the components have the
     same sequence type and builds the corresponding empty sequence when
     emitting the proof.
   - `absorb` (`StaticProc.absorb`, `Telos/Core/Theory/Booleans/Absorb.lean`): the
     zero of one of the seven operators Logos absorbs (`false` for `and`, ones
     for `bvor`, `re.none` for `re.inter` and `re.++`, …) is among its flattened
     operands, the leaves of `aci_norm`, and the equation is well typed. No step
     of `absorb` runs Logos's checker (it was a semantic step for `and` and
     `or`, and ran the checker for the other five operators).
   - `exists_elim`, `quant_var_reordering`, `quant_miniscope_and` and
     `quant_merge_prenex` use `StaticProc.quantRewrite`. Telos checks the
     shape of each equation on nodes and compares binder multiplicities
     for reordering. Splitting a prenex binder uses the same merge check
     and emits the merge step followed by `symm`.
   - `quant_unused_vars`, `quant_miniscope_or`, and `quant_miniscope_ite` use
     the same static step. The occurrence check
     visits each shared node once per binding context and identifies binders by
     name and sort. It also checks that a quantifier skolem's source is closed.
   - `quant_var_elim_eq` and `quant_dt_split` check substitution on nodes,
     including capture under nested binders and the sorts of implicit list
     terminators. Datatype splitting also checks constructor order, field
     sorts, and freshness of field binders. The solver uses this static
     step for dynamic datatype-split lemmas as well as rewrites.
   - Datatype constructor equality, clashes, selector and tester collapse,
     and updater reduction use `StaticProc.dtRewrite`. The node checks
     validate constructor indices and field order for datatypes and tuples.
     The equality engine uses the same checks for its datatype certificates.
   - The result of a RARE step is not read back from Logos: `gen/rules.py` writes
     each rule's right-hand side (440 of 454 rules; the others have typed empty
     values or computed terms), and `applyCmds` compares its instance with the
     fact Logos proves, which costs no proof; another term is read back as
     before. Over the slow regressions, checker time 21.2s to 11.3s (read back
     10.6s to 0.6s). As above, annotations are kept (`:pattern`), as in cvc5.
   - The inclusion of regular expressions (`re-inter-inclusion`,
     `re-union-inclusion`) uses `StaticProc.reIncl` (`Telos/Core/Theory/Strings/ReIncl.lean`).
     It implements `$str_re_includes` with a cache of decided pairs.
     The search uses nodes for the supported constant expressions and
     falls back to CPC terms for operands it cannot decide. The
     intersection conflicts of strings end with this rewrite, which their CPC
     proof leaves to the rewriter (`Strings.InferProofCons.proveFrom`), so it is not run by
     Logos (`regexp_inclusion`, whose proof Logos does not check in 600s, 0.0s;
     `re-inter-stack-ovf` 1.0s, `bug615` 8s).
   - Template rules: a RARE rule whose program builds `(= lhs rhs)` from its
     arguments with no condition is taken statically (`StaticProc.template`,
     `Telos/Core/Template.lean`): telos builds both sides, the side condition
     (`TRule.Ok`: the sides, and the types by `smtTypeF`) is decided without
     Logos, and `TRule.provesEq` (`TelosProofs/Core/Template.lean`) proves the
     step, also read right to left with `symm`. Rules: `bool-double-not-elim`,
     `arith-elim-leq`, `arith-elim-lt`, `arith-elim-gt`, `arith-leq-norm`,
     `eq-symm`, `eq-refl`, through the RARE matcher (`RuleSpec.staticStep`) and the
     integer inequality normalization (`negTail`). `big_lia`: checker runs
     8,819 to 2,072 (checking about 57ms to 13ms), rewrite pass 280ms to
     237ms; 0.36s to 0.32s end to end (0.39s before `smtTypeF`). Remaining
     checker runs there: `evaluate` of `(+ c 1)` (1,680) and
     `arith-int-geq-tighten` (298). The largest Logos cost left is the parser
     (`frontend`, about 90ms).
   - Generated template rules and premise steps: the template rules are
     generated from the rule specs (`scripts/gen/templates.py`), each with the
     proof that its program builds its patterns' equation. The generator
     now covers 356 rules, 157 of them with premises. A step by a rule
     with premises takes certified rewrites that prove them
     (`Certified.prem`). It is an equivalence by
     Logos's soundness of a step from valid premises (`LogosFacts.step_sound`,
     from `cmd_step_proven_facts_of_invariants`, `TelosFull/StepSound.lean`),
     so neither the rule's program nor, for a premise proven by a certified
     rewrite, the premise's proof is run. The two containment rules
     `str-contains-concat-find` and `str-contains-concat-find-contra` use the
     same argument with list bindings and a certified rewrite of the
     component's containment predicate. The `str-contains-split-char` step
     uses a certified length-one premise to split containment into a
     disjunction. The `str-substr-concat2` step uses a certified comparison
     of the start offset with the first component's length. The premise
     provers return certified rewrites, kept with the match (`PMatch`) so each is computed
     once. Testbed checker runs, over the 1246 benchmarks profiled in each run:
     232k (after `evalConst`) to 180k (generated templates without premises)
     to 116k.
   - More of `evaluate` statically: `evalConst` also takes `=>`, `str.to_code`,
     `str.substr`, `str.replace` and `str.indexof` of constants, each written
     with Logos's own native functions; nested terms are evaluated below the
     operator first (`RuleSpec.evalStatic`, by `Rw.congrArg`), for `byEvaluate`
     and premises; and `str.to_re`, which Logos's `evaluate` leaves as it is, is
     not evaluated (16k wasted runs). `evaluate` runs 25.5k to 2.8k; checker
     runs 116k to 93k.
   - `arith-string-pred-entail` semantically: `(>= t 0)` is `true` for a sum
     or product of non-negative integer constants and string lengths
     (`SemProc.entail`, `Telos/Core/Theory/Strings/Entail.lean`), proven from Logos's
     semantics (`verification/TelosProofs/Core/Theory/Strings/Entail.lean`: such a term has a
     non-negative value in every well-formed model). The step is printed as
     CPC's `arith_string_pred_entail` step, so its proofs are still checked.
     At that stage real terms still went to the checker. Checker runs
     fell from 93k to 78k.
   - `arith_poly_norm_rel` without its program: `ArithRelOk` decided Logos's
     `__eo_prog_arith_poly_norm_rel` on the translated equations, which
     translated their (DAG) terms to trees and compared them; it now checks
     the shape on the nodes (`relShapeOk`: the relation, the products by
     constants, the differences, compared as nodes in constant time), running
     Logos's functions only on the two constants (their terminators of `*`,
     `__is_poly_norm_rel_consts`). `relShapeOk_prog`
     (`TelosProofs/Core/Theory/Arith/PolyNorm.lean`) proves that it implies the program's
     equation. On 32k steps (rewriter tests, four solver benchmarks), the two
     agreed on all. `regress1/strings/bug615.smt2`: 4.96s to 0.20s; the 153
     slowest solved benchmarks of the test bed, 11% faster; in the strings
     timeouts it was 69% to 87% of the time, now none.
   - DAG-aware strings and node order (solver code, nothing proved changes):
     the strings solver built `originalForm` (purification skolems replaced by
     their terms) as a tree, exponential on nested skolems, for two shallow
     uses; `constantBoundLength` now looks through the skolems itself
     (memoized) and `str.to_code`'s check only at the top (`purifyRoot`).
     `Node.cmp`, the structural order where `NodeOrder` has no ids, compares
     equal nodes in constant time first (a shared subterm was compared along
     each path to it) and children arrays without making lists. In the
     strings timeouts `originalForm` was about 67% of the time and node
     comparison up to 95% (`cmu-dis-0707-3`); both now none. The 153 slowest
     solved benchmarks, 3% faster.
   - Copies and scans in the solver (solver code; profiled on the time-outs,
     with a sampling profiler, as `--profile` covers the rewriter only):
     - shared arrays and maps updated, so copied whole: the simplex tableau's
       entries (`Tableau.newEntryId`, `rowInsert`, …), the SAT solver's
       lemmas (`updateLemmas`) and heap (`Heap.insert`, `removeMin`), the
       quantifiers' term database (`(s.log u)` then `s.field`), arithmetic's
       sorted constraint maps (`scmEnsure`), the Diophantine solver (run on
       the state's copy, and keeping the order);
     - the ids of the terms created during solving (`NodeOrder.fresh`,
       `freshIds`) are a persistent map (`FreshIds`, a `Std.TreeMap`):
       lemmas, models and contexts keep orders, which shared the table, so
       that each new id copied it (`Lean.PersistentHashMap` was tried: its
       import adds 20ms to every run);
     - `Array.extract` (always a copy) on backtracking in the decision
       strategy, the nonlinear extension, CEGQI and the Diophantine solver,
       as before in the engine;
     - quadratic scans: `cmp_holds` searched all inferences at each step (now
       a map of edges), `getAssertions` searched its arrays per fact (now
       hashed);
     - the hash of a large integer or rational kept its low 64 bits only
       (`Hashable Int`), so that the model values of nonlinear arithmetic
       collided (`issue5471-aext`: 75% of the time comparing them); nodes now
       hash such constants by their low bits, length and top bits
       (`Const.hashFull`; small ones as before).
     In the time-outs these were up to 50% (`dist-big`), 75%
     (`issue5471-aext`) and 25% (`mix-simp`) of the time; they remain
     time-outs. Not done: `LearnPlan.itemOk` searches a connective's children
     (verified). (The front end now reads each `let` binding once,
     `Elab.lean`, and `ss-combine-large-substr` is solved.)
   - Memory of lazy certificates: a proof thunk keeps what it captures for the
     rest of the run, and a captured structure that then changes becomes a
     copy of it. A strings lemma's proof captured the whole equality engine
     (`EE.lemmaOfStrings ee …`): a copy of the engine per lemma, 440MB/s on
     `fmf001`, which ran out of memory in 5s. Its premises are now proved
     when the lemma is sent, from the engine, with holes for the internal
     facts (`EE.lemmaPremiseProofs`). The builder fills the holes with node
     certificates when a refutation uses the lemma (`lemmaOfStringsFrom`). Proving the facts then too was tried: 30s on
     `bug615` (0.14s). A nonlinear lemma's proof keeps the comparison
     literals of its terms only, not the whole map. On the strings time-outs:
     `fmf001` 5.4GB at 15s to 0.5GB at 30s, others halved (`replaceall-replace` and
     `ss-combine-large-substr` are now solved).
   - `rewriteClause` (a literal of a lemma as the theory stated it, and its
     rewrite) checked its certificate when made, running Logos on both
     rewrites for each such clause, which most refutations do not use: it is
     checked with the refutation (`SatProof.Cert.check`) only.
     `replaceall-replace`: out of memory in 8s (5.7GB) to 90MB at 30s. Test
     bed: 1148 solved (1141 of cvc5's 1251), no certified answer lost.
   - What the time-outs are: cvc5 solves 25 of the 31 in under 110ms with a
     few to a few hundred lemmas (`--stats-all`), so they are differences of
     search, not of speed. telos in 10s (`--trace-events`): `is-int-abs` 14950
     `ARITH_BB_LEMMA` (cvc5: 2); but cvc5's SAT solver is CaDiCaL by default,
     and with MiniSat (`--sat-solver=minisat`, which telos ports) cvc5 makes
     the same decisions as telos (`(decide k sat lit)`, traced by both) and
     takes 8.9s; it times out on `very-easy-sat`, `issue6547-ran-model`,
     `arith-rewrite-with-ran` too. Of the 121 benchmarks cvc5 solves and telos
     did not, cvc5 with MiniSat solves 116: the rest of the gap is not the SAT
     solver. `mix-simp` diverged at its first CEGQI instance, from the bound
     of an integer variable in a literal with real terms
     (`ArithInstantiator::solve_arith`, mixed Int/Real): cvc5 rounds the real
     part down, `to_int((val + realPart) - to_int(realPart))`, and telos
     rounded the sum, `to_int(val - realPart)`, which for a positive
     coefficient gave ⌊x⌋ where cvc5 has ⌈x⌉ (found with temporary prints in
     cvc5's instantiator). Ported as cvc5's: `mix-simp` is now `sat` at once
     (not certified: a true `forall` over the reals), and
     `issue5288-vts-real-int` is solved. Before that, `mix-simp` 1157 `ARITH_BB_LEMMA` and 465
     `QUANTIFIERS_INST_CEGQI` (cvc5: one instance); `very-easy-sat`,
     `issue6547-ran-model`, `arith-rewrite-with-ran` hundreds of
     `ARITH_NL_TANGENT_PLANE` (cvc5: none). Others use what telos does not port
     (SyGuS instantiation: `issue5471-aext`, `lia-witness-div-pp`; bounded
     integers of strings: the `replace-re-all` ones).
   - Bounded integers for strings: the decision strategy of the ranges of the
     bounded formulas of strings reductions (`IntRangeDecisionHeuristic`):
     the SAT solver is asked to make each range small first, as cvc5's. Its
     literals are preprocessed as cvc5's `PropEngine::ensureLiteral` does
     (`Engine.ensureLiteralPP`): a range of `str.indexof_re`'s reduction has an
     `ite`, which without term formula removal was a term of arithmetic with
     no definition, valued 0 in the model, so that the model engine took a
     range for empty and accepted a model that is wrong (caught by the
     model check: `cert-sat/model-false`). Solved: `issue5610-2-infer-proxy`,
     `replaceall-len`, `issue6337-replace-re-all`,
     `issue6057-replace-re-all-simplified`.
   - Conflicts without a CPC proof: when the circuit propagator finds a
     conflict, it records the assignment that found it (`conflictItem`), and
     non-clausal simplification is one `SemProc.learn` step from the
     conjunction to `false`, whose trace ends with that assignment
     (`LearnPlan.conflictOk`: checked like the others, it gives its node the
     value opposite to the one the earlier items give it, so the conjunction has
     no model, `conflict_equiv`).
   - Preprocessing options (`Telos/Preprocess/Options.lean`): cvc5's options
     that change preprocessing, with the defaults cvc5's `SetDefaults` gives
     them from the logic (`LogicInfo`, widened as `widenLogic` does), with proofs
     on, as telos matches: `--simplification`, `--arith-rewrite-equalities` (on
     for pure linear quantifier-free arithmetic: `static-rewrite` splits
     arithmetic equalities, by `arith-eq-elim-*`), `--static-learning` and
     `--arith-static-learning`, `--repeat-simp` (on for quantifier-free logics
     with arrays, UF and bit-vectors). Proofs turn on unsat cores, so cvc5
     keeps simplification on for `QF_SAT` and unconstrained simplification
     off. The theorem holds for every setting (`preprocess_correct_of_logos`
     takes the options).
   - `static-learning` (`Telos/Preprocess/Passes/StaticLearning.lean`): UF's
     diamonds and arithmetic's `ite` lemmas (`iteMinMax`, `iteConstant`, with
     the lower bounds that arithmetic's `ppAssert` saw in non-clausal
     simplification). Telos certifies the implications using
     `SemProc.staticLearn`. On export, `StaticLearningProof.lean` proves
     diamonds by transitivity under `scope` and resolution. It lifts each
     comparison into the `ite`, using `arith_sum_ub` and `arith_poly_norm_rel`
     to weaken a bound when necessary. Unconditional bounds use the rewriter
     or the `arith-max-geq*` and `arith-min-lt*` templates.
     A lemma it cannot prove is left out. Not ported: bit-vectors' lemma on
     sums of powers of two, which cvc5 adds without a proof.
   - `repeat-simp`: non-clausal simplification runs again with the definitions
     of the earlier run in the slot, which it keeps before the new ones.
     Without the fast path, a later run does nothing.
   - `--theoryof-mode`: the logic makes cvc5's mode term-based when theories
     share terms and none is bit-vectors, strings or sets (`QF_UFLIA`,
     `QF_AUFLIA`, `QF_DT`, …), so that `(= x 0)` belongs to UF: its `ppAssert`
     (variable elimination) and `ppStaticRewrite` (none) are UF's
     (`ppTheoryOf`). The rewriter's dispatch is always type-based.
   - Definitions with proofs: cvc5 adds each run's proven equations to its
     top-level substitutions as they are, so with `--produce-proofs` (which
     telos matches) a definition's right-hand side is as solved, not
     substituted by the later ones (`(define-fun y () Int (f x))`, where
     without proofs cvc5 prints `(f (+ 1 z))`).
   - Bit-vector numerals `(_ bvN w)` are read (as `#b…`), so the SMT-LIB
     bit-vector benchmarks parse.
   - Profiling: `--profile` on `telos` and `telos-fuzz`, in a profiling build
     (`scripts/build-profile.sh`), prints where the time went (probes on the checker's phases, per rule, on
     type queries, the RARE matcher and the arithmetic normal form);
     `scripts/profile.sh` is the standard benchmark. Baseline (3000 arithmetic
     terms of depth 4, 1.1s): running the checker 31%, of which
     `arith_poly_norm_rel` is 61%; comparing its result with the expected
     equation 9% and reading it back 7%; type queries 12% (260k, uncached);
     telos's polynomial normal form 4%; matching 1%; unprobed strategy and
     driver code most of the rest. No check is rejected.
10. ~~Proof output.~~ Done: `telos --proof` prints a CPC proof of
   `(= t (rewrite t))`, checked by Logos's checker before printing, and accepted
   by Ethos (`scripts/check/proofs.py`: 2000 of 2000 fuzzed terms). Open:
   proofs are not compacted (one `cong` per rewrite below an operator).
11. **Sets.** telos supports only what cvc5's `--safe-mode=safe` allows. For
    sets, that is the operators below: safe mode excludes `set.card`, the
    relations, `set.universe`, `set.complement` and comprehensions, and
    `set.map`, `set.filter`, `set.fold`, `set.all` and `set.some` have no CPC
    counterpart. `TheorySetsRewriter` is ported (`Telos/Rewriter/Theory/Sets.lean`,
    `test/rewriter/sets.smt2`).
    - Kinds `SET_SINGLETON`, `SET_UNION`, `SET_INTER`, `SET_MINUS`, `SET_MEMBER`,
      `SET_SUBSET`, `SET_CHOOSE`, `SET_IS_EMPTY`, `SET_IS_SINGLETON` and
      `SET_INSERT` (binary, as cvc5's type rule has it; `:right-assoc` in
      `Cpc.eo`), all spines. The empty set is a constant, `Const.emptySet T`
      (cvc5's `SET_EMPTY` is a constant kind), translated to
      `(as set.empty (Set T))` (`UOp1 set_empty`), which the proof printer
      writes with `as`.
    - 12 RARE rules are generated. The 8 whose premise is
      `(= x (as set.empty (Set T)))` (`sets-member-emp`, `sets-union-emp1`, …,
      `sets-eq-singleton-emp`) are applied when `x` is the empty set, with the
      premise by `refl`. Operations on two constant sets are computed and
      certified by `sets-eval-op`. Distinct constant sets are unequal by
      `distinct_values` and `false_intro`.
    - Set constants are cvc5's normal form,
      `(set.union (set.singleton c₁) (… (set.singleton cₙ)))` with
      `c₁ > … > cₙ`, in telos's term order (`SetsRewriter.isConstNode`).
      `Node.isConst` is unchanged; only the sets rewriter uses this.
    - `(set.union s s)` and `(set.inter s s)` are `s` (`sets-union-self`,
      `sets-inter-self`, added to cvc5 in `a307c0f79e` and to Logos in #511;
      before, cvc5 used a `TRUST_THEORY_REWRITE` step and telos left them
      unchanged).
    - Deviations: the membership of a constant in a constant set, and `set.is_empty` of a
      constant, go through the general rewrites, with the same results.
      Elements, arguments and equalities are ordered by telos's term order.
    - `set.is_singleton` of any other set is
      `(= A (set.singleton (set.choose A)))` (`sets-is-singleton-elim`), as in
      cvc5's current main.
    - Fuzzing (`scripts/fuzz/fuzz.py --sets`, 3000 terms of depth 3), against cvc5
      main `9d7d9ee04b` (built 2026-11-17): 44.8% identical, 58.4% up to the
      orientation of equalities, 60.9% also up to the order of commutative
      arguments, no semantic disagreements. Most of the other differences are
      the order of set arguments, which cvc5 decides by node id, and the holes
      above. Ethos accepts all proofs (`scripts/check/proofs.py --fuzz 500 --sets`).
      The other modes are unchanged.

12. **Datatypes.** Inductive datatypes, parametric datatypes and tuples, as in
    cvc5's safe mode (no codatatypes, `match` or nullables).
    `DatatypesRewriter` is ported (`Telos/Rewriter/Theory/Datatypes.lean`,
    `test/rewriter/datatypes.smt2`, `test/rewriter/datatypes-par.smt2`).
    - Representation, mirroring Logos: `TypeNode.datatype name decl`, with the
      block `decl` (`DtDecl`, `Dt`, `DtCons`: datatypes, constructors, field
      types, `typeRef` for the block's own datatypes), as Logos's
      `Term.DatatypeType`. Constructors and selectors are `Const.dtCons T i` and
      `Const.dtSel T i j`, the operators (`Op.node`) of `APPLY_CONSTRUCTOR`,
      `APPLY_SELECTOR`, `APPLY_TESTER` and `APPLY_UPDATER`, all spines, so their
      congruence needs no new proof. A nullary constructor is an
      `APPLY_CONSTRUCTOR` with no children, as in cvc5. Logos's datatypes have no
      constructor or selector names, so neither does `TypeNode`: the front end
      reads them from `declare-datatypes` (`DtNames`), for printing results and
      proofs.
    - Each rewrite is certified by the `dt-*` rule that takes the equation as
      its argument, with the result computed in telos: `dt-collapse-selector`,
      `dt-collapse-tester`, `dt-inst` (a tester for a nullary constructor is an
      equality), `dt-collapse-tester-singleton`, and `dt-cons-eq-clash` for
      clashing equalities (cvc5's `checkClash`), and `dt-collapse-updater`
      (`collapseUpdater`; until cvc5 #13176 its side condition did not evaluate,
      `cvc5-dt-collapse-updater.md`).
    - `Node.isConst` is cvc5's: constructors applied to constants are constants.
      The Boolean rewriter's `eq-cond-deq` (cvc5's `rewriteViaEqConstEq`) proves
      its premise `(= (= k z) false)` for datatype values by
      `dt-cons-eq-clash`, since `evaluate` does not decide it.
    - Term order: nullary constructors come after constants and before
      variables, as their node ids usually do in cvc5 (`(= nil x)`).
    - Parametric datatypes need no representation of their own: Logos's parser
      instantiates them, each instance `(D T₁ … Tₙ)` a monomorphic datatype
      named `.par_k_D`, so the rewriter handles them as any datatype. The front
      end reads `par` declarations and records each one's parameters and
      declared field types (`DtNames.template`), from which the printer recovers
      an instance's parameters by matching its field types
      (`DtNames.instArgs`). Results are printed as cvc5 prints them, with
      `(as C (D T₁ … Tₙ))` for constructors; proofs as cvc5 writes them, with
      `as` only on nullary constructors (applied ones, and the constructor of a
      tester, are bare). Ethos's `$dt_eq_cons` then finds the tester's bare
      `C` and the tested `(as C T)` different, so `(is C (as C T))` for a
      nullary `C` is certified by `dt-inst` and `eq-refl` instead of
      `dt-collapse-tester` (Logos accepts both).
    - Tuples follow Eunoia rather than cvc5 (where they are datatypes):
      `TUPLE` is binary, `(TUPLE a r)` the tuple with first field `a` and the
      fields of `r` after it, ending in `TUPLE_UNIT`; `TUPLE_SELECT` and
      `TUPLE_UPDATE` are indexed. All are spines, so their congruence needs no
      new proof; Logos's SMT type of a tuple is the datatype `@Tuple`, read
      back as a tuple type (`TypeNode.ofSmt`). Selectors and updaters of a
      tuple are `dt-collapse-selector` and `dt-collapse-updater` (whose tuple
      case evaluates), clashes `dt-cons-eq-clash` (`checkClash` compares the
      fields). Tuples print as `(tuple a₁ … aₙ)`, `tuple.unit`,
      `(_ tuple.select i)` and `(_ tuple.update i)`. A tuple tester
      `(_ is tuple)` is not supported (cvc5 does not parse it either).
    - Fuzzing (`scripts/fuzz/fuzz.py --datatypes`, 3000 terms of depth 3, over a list
      datatype and an enumeration), against cvc5 main `9d7d9ee04b`: 79.4%
      identical, all others identical up to the orientation of equalities (node
      ids of compound terms), no semantic disagreements. Ethos accepts all
      proofs (`scripts/check/proofs.py --fuzz 500 --datatypes`). The other modes are
      unchanged. With a parametric pair `(Pair Int Color)`, a parametric list
      `(PL Int)` and tuples `(Tuple Int Color)`, `(Tuple Int Int)` added, against
      `~/bin/cvc5` (main `a307c0f79e`), on 1500 terms of depth 2 and 3: 80.7%
      and 72.9% identical, all others up to the orientation of equalities, no
      semantic disagreements; Ethos accepts all of 800 proofs.

13. **Quantifiers.** `QuantifiersRewriter` is ported in part
    (`Telos/Rewriter/Theory/Quantifiers.lean`, `Telos/Rewriter/Theory/Nnf.lean`,
    `test/rewriter/quantifiers.smt2`). cvc5 tries its steps in order, the first
    that changes the quantifier winning (`computeOperation`); telos follows that
    order. Ported, each certified by the CPC rules cvc5's elaboration uses:
    - `exists` elimination (`exists-elim`), prenex merging in pre- and
      post-rewriting (`quant-merge-prenex`, when no variable is shadowed), and
      constant bodies (`quant-unused-vars`);
    - the NNF of the body (`COMPUTE_ELIM_SYMBOLS`, `computeNnfNorm`): the
      `bool-*` elimination and De Morgan rules, then `aci_norm` for flattening and
      duplicates and `bool-or-taut*`/`bool-and-conf*` for complementary literals;
    - miniscoping: over `and` and over an `ite` with a ground condition
      (`quant-miniscope-and`, `quant-miniscope-ite`), splitting a disjunction by
      classes of disjuncts connected by shared variables (`computeSplit`:
      `quant-unused-vars`, `quant_var_reordering`, `aci_norm`,
      `quant-miniscope-or`), and otherwise removing unused variables;
    - variable elimination (`computeVarElimination`) by equalities, Boolean
      variables and linear equations solved for a variable with coefficient
      ±1: the variable moved last (`quant_var_reordering`) and split off
      (`quant-merge-prenex`, reversed), the literal moved first (`aci_norm`) and
      written `(not (= x t))` (by rewriting that literal and reversing the proof,
      or by `arith_poly_norm_rel` for a solved equation), then
      `quant-var-elim-eq`;
    - conditional splitting (`computeCondSplit`, default mode): `ite-expand`,
      and `bool-or-and-distrib` after `aci_norm`.
    - inequality elimination (`getVarElimIneq`): the first variable (in the
      term order) whose disjuncts are all bounds of one direction or
      equations (cvc5's disequalities), with coefficient `±1` for an integer
      variable, is eliminated with those disjuncts (`ineqVar`, cvc5's
      eligibility rules). telos proves it as cvc5 does
      (`ensureProofMacroQuantVarElimIneq`, since cvc5's `altRcons` branch,
      `c005a58a3d`), without assumptions: the variable is split off and its
      disjuncts `E` grouped and miniscoped out (`aci_norm`,
      `quant-miniscope-or`); then, with `t` a value that falsifies `E` and
      `g` the guard `(= v t)`, `E` is written `(and (or (not g) E) (or g E))`
      (`bool-or-and-distrib`, `bool-and-conf2`, `aci_norm`, reversed),
      `(forall (v) …)` distributed over it (`quant-miniscope-and`), the first
      conjunct is `E[v := t]` (`quant-var-elim-eq`), shown `false`, and the
      conjunction is `false` (`absorb`). For one bound, `t` makes it constant
      and the rewriter gives `false`. For several, `t` is cvc5's `ite` chain,
      the least (or greatest) of their limits; each bound at `t` follows from
      `arith-min-lt1`/`arith-min-lt2` (`arith-max-geq*`) and transitivity
      (`arith_sum_ub`, `arith_poly_norm_rel`), with `(< 0 1)` added for a
      strict bound, and the bound is then `false` by `arith_poly_norm_rel`,
      `arith-elim-lt`/`arith-elim-leq` (and `arith-eq-elim-*`, `absorb` for an
      equation) (`ineqChain`). `E` and `t` may use the other bound variables
      (cvc5's earlier proofs assumed `(forall (v) E)` and refuted it, which
      Logos's checker allows only for closed formulas).
    - Declared constants are `Term.UConst`s (`Node.toEo`, numbered by name with
      `constId`), as in cvc5's proofs: Logos's checker pushes only closed
      assumptions (`__eo_is_closed`), and they were `Term.Var`s. Proof output
      supports `assume-push` and `step-pop` (`Proof.toCmds` tracks the stack of
      facts), and prints variables as `(@var "x" T)` outside their binder.
    - Prenexing (`computePrenex`, cvc5's default `SIMPLE` mode, `prenex`):
      the quantifiers in positive positions of the body (below `and`, `or` and
      the branches of `ite`) are pulled into the enclosing one, their variables
      kept, or renamed (`x_1`, …) when they clash, as cvc5 gives each a fresh
      variable. Certified as cvc5 elaborates `MACRO_QUANT_PRENEX`: congruence
      below the quantifier with `F = (forall ys F')`, then `quant-merge-prenex`;
      `(forall ys F') = F` by `quant-miniscope-or` (`-and`, `-ite`),
      `quant-unused-vars`, and `alpha_equiv` for a renamed quantifier
      (`prenexRev`). A quantifier pulled from below a negation is not
      certified, and nothing is pulled then.
    - Datatype variable expansion (`computeDtVarExpand`): a negated constructor
      tester among the body's disjuncts selects a bound variable for splitting.
      Each constructor branch binds fresh fields and the remaining variables,
      with its patterns substituted too; certified by `quant-dt-split` and,
      when necessary, `quant-var-reordering`. Strict user patterns block this
      expansion, as in cvc5. Split proofs that use parametric datatypes print
      the checker's concrete datatype instances, so Ethos can type nullary
      constructors too (`Core/Proof/DatatypePrelude.lean`).
    - Not ported: eliminating shadowed variables.
    - `Node.ofEo` reads a binder's body with its variables in scope, so that
      they are the same `boundVar`s (they were read as free variables of the
      same name, with the same translation).
    - Deviations: cvc5 gives the quantifiers created by miniscoping fresh
      bound variables; telos, like Logos, identifies bound variables by name and
      type, so it keeps them. Instantiation patterns are kept or dropped as cvc5's
      steps do (`rewriteForallPats`).
    - Fuzzing (`scripts/fuzz/fuzz.py --quantifiers`), against cvc5 main
      `9d7d9ee04b`: on 1000 terms of depth 2, 86.7% identical, 95.7% up to the
      names of bound variables, 96.8% also up to the orientation of equalities
      (15.9% before the port); on 3000 terms of depth 3, 78.4%, 91.7% and
      94.8%. With prenexing, against cvc5 main `eb203989c3`, on 2000 terms of
      depth 3: 79.2%, 95.0% and 99.5%, 10 differ (cvc5's fresh variables keep
      copies of quantifiers apart that telos identifies). No semantic
      disagreements. `fuzz.py` compares up to the names of
      bound variables. Ethos accepts all proofs (`scripts/check/proofs.py --fuzz 400
      --quantifiers`). The examples match cvc5 up to bound variable names and
      orientation. The other modes are unchanged.

14. **Preprocessing.** A port of cvc5's `ProcessAssertions`, in stages
    (`docs/preprocessor-plan.md`, `Telos/Preprocess/`, `test/preprocess/`). The
    assertion pipeline is the conjunction of the assertions, certified equivalent
    to the input conjunction (`Telos.preprocess_correct`). Ported: the passes of
    `Telos/Preprocess/Passes/` (`rewrite`, `static-rewrite`, `non-clausal-simp`
    with the circuit propagator, `static-learning`, `theory-preprocess`) and the
    theories' `ppRewrite`s; `define-fun`s are macros. See
    `preprocessor-plan.md`.
15. **The theory engine and SAT solver**, models, and full proofs of `unsat`
    (`get-proof`): `theory-engine-plan.md`, and `cvc5-map.md` for where each of
    cvc5's files is ported. Benchmarks in, `-o post-asserts` out
    (`telos --post-asserts`), compared with cvc5 by `scripts/fuzz/pp.py`.

## Working conventions

- Small commits; each commit builds both projects and passes
  `scripts/check/hygiene.sh`.
- Never weaken a theorem statement to make a proof go through. If an obligation
  fails, stop and report.
- When a Logos statement is awkward to use, write an adapter lemma here and note
  it as an upstream candidate; do not edit Logos from this repository.
