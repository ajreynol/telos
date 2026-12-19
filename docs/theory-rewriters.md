# Writing a theory rewriter

This is the guide for porting another of cvc5's theory rewriters to telos, or
extending a ported one. It covers what a rewriter must provide, which parts are
trusted, how to test it, and how to speed up frequently used steps by
avoiding CPC replay. See the [design notes](design.md#certified-steps) for
the guarantees behind each kind of step.

## The contract

Every rewrite telos returns for a well-typed input is equivalent to that input
(`Telos.rewrite_correct`). A theory rewriter can reuse existing certified steps
without writing new proofs. Static and semantic steps check conditions on nodes
(`Certified.static`, `Certified.semantic`). For a replayed step
(`Certified.step`), telos checks the CPC proof with its own verified checker.

So the strategy code, which decides *what* a node rewrites to, is untrusted. A
bug in it can make telos miss a rewrite or differ from cvc5, but never return a
non-equivalent node. Match cvc5 as closely as possible. Agreement is tested by
differential fuzzing, not proved.

## The parts of a theory

| Part | File | Trusted? |
|---|---|---|
| Operator kinds | `Telos/Core/Node/Kind.lean` (`Kind`, `Kind.theoryId`) | no |
| CPC form of each kind | `Telos/Core/Node/ToEo.lean` (`Kind.eoShape`) | **yes, specification** |
| Reading CPC terms back | `Telos/Core/Node/OfEo.lean` | no |
| Printing | `Telos/Core/Node/Print.lean` | no (not covered by the theorem) |
| Rule table | `scripts/gen/rules.py` → `Telos/Rewriter/Rules/Generated.lean` | no |
| The rewriter | `Telos/Rewriter/Theory/<Theory>.lean` | no |
| Registration | `Telos/Rewriter/Rewrite.lean` (`theoryRewriter`) | no |
| Static steps (optional) | `Telos/Core/…` below `Telos.Core.Step.Certified` | no; proved in `verification/` |

### New kinds

1. Add the kind to `Kind` and its theory to `Kind.theoryId`.
2. Add its CPC shape to `Kind.eoShape` (`spine` with an arity, `rightAssocNil`,
   …). This is the **specification**: it gives the node its meaning. Copy how cvc5
   prints the kind in CPC exactly, and review it like a definition, not like
   code. Each shape's congruence is proved once (`TelosProofs/Core/Congruence.lean`),
   so a new kind with an existing shape needs no proof. One exception: a
   `rightAssocNil` operator with a typed nil (like `bvand` or `bvadd`) must also
   be listed in `AppShape.isChildCongruent` (now `+`, `*`, the n-ary bit-vector
   operators and `str.++`: `UserOp.isTypedNary`), with its
   case in `Congruence.lean`. A new shape also needs its case in
   `Congruence.lean` (trivial if it is not child-congruent), and the proof
   printer (`Telos/Core/Proof/Eunoia.lean`) must print it so that Logos's parser
   reads it back as the same term: check with `scripts/check/proofs.py`, which
   fails when proofs are missing. `distinct`, an operator applied to a list
   built from its arguments, is the example.
3. Read it back in `Node.ofEo`, print it in `Print.lean`, and map its Eunoia
   operator in `scripts/gen/rules.py` (`KINDS`). Then regenerate the rule table
   (`python3 scripts/gen/rules.py`), which picks up every RARE rule whose
   left-hand side now uses only known kinds. An indexed operator goes in
   `INDEXED`, with its number of indices, and an n-ary one in `NARY`.
   `python3 scripts/gen/rules.py --report` lists the rules skipped, and why.
   Rules whose left-hand sides have integer parameters (indices, widths, `@bv`
   literals) are not covered by the fresh-variable self-test
   (`TelosTests/Rules.lean`), so test them on concrete terms.
4. `Op.childrenTypedOfParent` (`Telos/Core/Step/Tri.lean`) covers every kind
   but binders, so the driver does not check at run time that a new kind's
   children are well typed. The new kind needs its case in
   `verification/TelosProofs/Core/ChildTyping.lean`: an application with an SMT
   type has arguments with SMT types. That is short for most operators, using
   the kind's typing rule.

## Writing the rewriter

A rewriter is a `TheoryRewriter` (`Telos/Rewriter/Rewriter.lean`): `preRewrite`
and `postRewrite`, each `(n : Node) → RewriteResponse n`, as in cvc5. A response
is a status (`REWRITE_DONE`, `REWRITE_AGAIN`, `REWRITE_AGAIN_FULL`, with cvc5's
meanings), the result, and its certificate. The driver (`rewriteWith`) handles
children, fuel and theory changes. Follow the cvc5 source function by function,
and say in comments which function each part ports and where it differs.

Build rewrites with the combinators of `Telos/Rewriter/Theory/Common.lean`. Each returns
`Option (Rw n)`, which is `none` when the step does not apply or the checker
rejects it:

- `byRule "rule-name" n` uses `rewriteByNodes` to match a RARE rule.
  A template or a rule-specific certificate supplies the right-hand side.
- `byTemplatePrem r args p n` applies a template with a certified equality
  premise `p`. For a rule with its own side conditions, see how
  `StringsRewriter.seqValuesDistinct` builds a `Certified.seqNe` step.
- `byEvaluate n` folds constants using `RuleSpec.evalStatic`. Extend
  `EvalConst` or `StringEval` and the corresponding Lean proof for a new
  operation.
- `checkBy r n m`: telos computes `m`, and a rule taking `(= n m)` as its argument
  (`aci_norm`, `arith_poly_norm`, …) validates it. This is how results of
  unverified algorithms are certified.
- Bit-vector proof export and rule database tests can also use `rewriteBy`
  in `Rules/Replay.lean`. For rules without a node handler, it reconstructs
  the CPC arguments and checks the result against `RuleSpec.rhs` or reads
  the result back from the proved equality.
- `Rw.next`, `Rw.next?`, `Rw.congrArg`, `firstOf`: chain steps, rewrite below
  the top, try alternatives.
- When a rule's `:requires` computes the right-hand side, build it on nodes
  and prove that the Logos program produces the same result. For example,
  `byMulOverflow` builds the bit-vector overflow test and records its inputs
  in a `StaticProc.bvMulOverflow` certificate.
- A premise that cvc5 decides by rewriting (like equality of array
  indices) can be proven the same way. Give the theory rewriter a rewriter
  (`TheoryRewriter.arrays` takes one), rewrite the premise's term and use
  the resulting certificate in the enclosing step.
- A macro rewrite of cvc5 (a normalization proven by several CPC steps) can be
  certified by a short search over the steps its elaborator uses, from the input
  towards cvc5's result (`BvNorm.reach`). If none is found, keep the input.

Rules of thumb:

- **Never assume a step applies.** Handle `none`: keep the result so far, or
  fall back. A rejected step costs only a missed rewrite.
- **Strategy helpers need no proofs.** Use `Node.typeHint` (a structural type,
  cheap) rather than `Node.getType` (a Logos type check, which translates the
  node) for decisions. Use `Node.lt` for orders. Anything a strategy computes
  only affects *which* step is tried.
- **Rewrites to other kinds** should usually return `REWRITE_AGAIN_FULL`, as cvc5's
  `returnRewrite` does.
- Register the rewriter in `theoryRewriter`.

## Testing and measuring

- `test/rewriter/<theory>.smt2` with `.expected`: examples, run in CI. Use
  `(simplify t)` queries.
- Compare with the pinned cvc5 (`cvc5.toml`'s reference build), not a
  release: cvc5's rewriter changes, and telos ports the pinned one. `fuzz.py`
  prints the version it compared with, and warns when it is not the pin.
- `FuzzMain.lean` generates random terms. Add the theory's operators to it, and
  to the declarations in `scripts/fuzz/fuzz.py`. Then
  `python3 scripts/fuzz/fuzz.py --cvc5 PATH` (or `CVC5=PATH`) reports the agreement
  with cvc5 and any
  semantic disagreement (which would be a bug in Logos or cvc5). Run it with a
  few thousand terms before and after each change. Include the rates in
  the commit message or pull request.
- `python3 scripts/check/proofs.py --fuzz 500` checks printed proofs with Ethos.
- `bash scripts/profile.sh` shows where the time goes, per checker phase and per
  rule; so does `--profile`, in a profiling build (`scripts/build-profile.sh`).
  The probes (`Profile.time`) do nothing in telos itself.
- `bash scripts/check/hygiene.sh`, `lake build`, and `lake -d verification build`
  (`lake -d verification build TelosFull` after changing the Logos pin).

## Making a hot step static

When the profile shows one rule dominating, usually a normalization rule like
`arith_poly_norm`, its steps can be justified by a theorem instead of a checker
run. The procedure is then computed natively, and the CPC step is only printed.
Do this only for hot steps: it costs a proof.

The interface is `StaticProc` (`Telos/Core/Step/Static.lean`). To add a procedure:

1. Its code, in a module below `Telos.Core.Step.Certified` (like
   `Telos/Core/Theory/Arith/PolyNorm.lean`), and a decidable side condition. Keep the side
   condition cheap and decide it at run time. Typical parts: the terms have the
   expected types, and a fast native check such as two polynomials being equal.
2. A `StaticProc` constructor, its `Ok` case (the side condition) and its `cmds`
   case (the CPC commands the step stands for, printed in proofs).
3. In the theory rewriter: `if h : decide (…) then some ⟨m, .static p h (.refl m)⟩`
   `else` the checked step, as a fallback.
4. In `verification/`, the case of `StaticProc.provesEq`
   (`TelosProofs/Core/Step/Static.lean`): the side condition implies
   `ProvesEq (p.cmds n m) n m`, that is, Logos's checker accepts the commands.

For a **template rule**, a RARE rule whose sides, and those of its premises,
are patterns of fixed-arity applications over its arguments
(`bool-double-not-elim`, `str-contains-emp`), nothing is written by hand:
`scripts/gen/templates.py` generates the rule (`Telos/Core/Template/Rules.lean`)
from its spec, and the proof that its program builds the equation of its
patterns (`TelosProofs/Core/Template/Rules.lean`). A rule whose generated proof
does not go through is listed in the script's `EXCLUDE`, with the reason. The
RARE matcher then takes every step by a rule without premises statically
(`StaticProc.template`, `RuleSpec.staticStep`; `byTemplateRev` right to left),
and by a rule with premises from the premises' certificates
(`Certified.prem`, `RuleSpec.premStep`). The matcher tries each side once
with `RuleSpec.evalStatic`. A computed value can bind variables in the
premise's value pattern. If evaluation fails to establish a premise,
the matcher can use a proof of a sequence length or a certified rewrite
from `PremiseProver`. Neither proof adds bindings.

`Certified.numericList` keeps the operands before and after a match in
an integer sum, integer product or bit-vector sum. For `arith-mod-over-mod`
and `arith-mod-over-mod-mult`, the inner and outer divisors must match
and the matcher proves the divisor is nonzero. For `bv-ult-add-one`,
the matcher proves the addend is one at the width of the comparison.
It reverses the two evaluations to give CPC the premises in the required
direction. If only one summand remains, it becomes the operand directly.
The proof exporter supplies zero for an empty sum and one for an empty
product, using the bit-vector width for a bit-vector zero.

For a regex rule with a list argument and a premise, see `Certified.reConstElim`.
The matcher obtains a proof of string membership from the strings rewriter.
Membership in the next operand allows one redundant operand to be removed.
Membership in the whole intersection determines whether to return the
singleton language or the empty language. Both checks keep the remaining
regex operands as nodes until proof output. The proof exporter
reconstructs the CPC list with `re.none` for union or `re.all` for intersection.

`StaticProc.reStarUnion` handles a special operand anywhere in a starred
union. Removing the empty word can leave a single operand, in which case
the star applies to it directly. `Certified.reInterConflict` keeps three
lists around a pair of singleton languages and a proof that their strings
differ. If the strings are equal, the matcher continues looking for a
different pair.

`Certified.substrInclude` combines a length bound with a string or sequence
concatenation. If the substring ends within the first component, the
rewriter drops the tail. If it starts at zero and covers the first component,
the rewriter keeps that component and takes the remaining length from the
tail. `LenConcat.concatOf` unwraps a one-element tail, and the exporter
uses the sequence type to reconstruct the empty list argument.

`Certified.strConcat` can cancel one shared component at either end
of a string or sequence equality. A single remaining component loses
its concatenation wrapper. If cancellation exhausts the left side,
`ConcatEq.nilOf` supplies the empty value of its type. A clash instead
needs proofs that the two end components differ and have equal length.

`Certified.seqEmpty` handles the sequence instances of string templates
that take an explicit type argument. For example, extracting zero
elements from a sequence of integers yields `(as seq.empty (Seq Int))`.
The matcher keeps the proof of the bound. The exporter adds the sort
argument, and `ConcatEq.NilFacts.sort` proves that CPC constructs the
same empty value for that sort.

`StaticProc.seqEval` evaluates element lookup, extraction, reversal,
prefix and suffix tests, containment, search and replacement on sequence
units. The rewriter tries the general string rules only when sequence
evaluation fails. Equal symbolic elements match. Search stops if it
cannot decide whether a candidate matches. Extraction can stop before
a symbolic suffix.
`ConcatEq.mkList` rebuilds the answer using the typed empty sequence,
a single unit or a concatenation. The exporter emits `seq-eval-op`.

For sequence-valued elements, `SeqEval.compareResult?` checks aligned units
in order. If CPC finds no mismatch at one position, a later element can
still distinguish the sequences. An unmatched unit proves a length
difference, even with a symbolic suffix. A free or bound sequence variable
stops the scan at that position. Other unsupported components leave the
pair to the CPC comparison.

Nested comparisons use `DtRewrite.clash?` for constructor clashes and
`SetEval.apart` for finite set constants. For unions of singletons,
`SeqEval.compareSetElems?` looks for a member that differs from every
member of the other set. It uses `SeqEval.compareResult?` recursively
on the element sort, so sets and sequences can contain each other.
For example, `{x, 0}` differs from `{1}` for any `x`. Both directions
of non-inclusion must return a Boolean, even when the first finds a
witness. When comparing two singletons whose members are themselves
sets, the inner comparison already checks both directions. The outer
comparison reuses that result.

For integers, reals, booleans, strings and bit-vectors, CPC can only
establish a mismatch between two literals. `DtRewrite.opaqueHead`
recognizes applications such as `x + 1` that retain a built-in operator
in CPC and cannot be literals or constructors. Comparing `x + 1` with
`5` yields no evidence of a mismatch, so the solver can continue with
the next sequence unit or constructor field.

The tuple operators are constructors. `DtRewrite.clash?` compares their
fields in order. For example, it can simplify
`(= (tuple (+ x 1) 1) (tuple 5 0))` to `false` because the second
fields differ. The datatype equality rewriter uses the same check.

Consider `a = [{x + 1}, {0}]` and `b = [{5}, {1}]` for integer `x`.
The first pair could match when `x = 4`. The second pair establishes a
mismatch, so searching for `b` in `[a, b]` returns index `1`.

For set variables `s` and `t`, comparing `[s, {0}]` with `[t, {1}]` works
differently. CPC cannot check non-inclusion for a free or bound set
variable. The result `some .blocked` stops the scan before the second pair
and leaves the search undecided. Comparing `[s, {0}]` with `[s, {1}]`
passes the equality test at the first pair, so the second pair decides
the mismatch.

CPC tests term equality before inspecting the members of a set or sequence.
When an inner comparison blocks, `Node.eoNe` checks that the enclosing
terms differ. If it cannot establish this, or the node rule lacks support
for a component, `compareResult?` returns `none` and the general comparison
handles the pair.

An empty sequence cannot contain a concatenation with a `seq.unit`
anywhere in it. The rewriter proves this for one unit with
`StaticProc.seqMultiset`, then applies `str-contains-concat-find-contra`
to the whole needle. The other components can be symbolic.

`StaticProc.lenConcat` and the concatenation rules use
`LenConcat.checkTyped` to check the type of the empty sequence that
terminates a list. This also works for sequences of datatype values.
`Certified.strConcat` splits case conversion into the first string
and the remaining strings. It unwraps a single remaining string.
An update at index zero can replace the first component given a proof
of equal lengths. A prefix replacement can consume several components
and leaves the replacement alone if the suffix is empty.

For `seq.nth`, index zero selects a leading unit directly. For a later
unit, the matcher proves that the index equals the length of the prefix.
CPC adds the first component's length to both sides of this equality
so that a prefix of one component works with an empty list argument.

`Certified.strConcat` also handles integer conversion, lexicographic
order, search and replacement.
The matcher proves equal lengths by evaluating both lengths to the same
integer or by using the caller's equality proof. The `str-leq-concat-true`
rule also needs a proof that the pieces differ, since equality would
leave the tails to decide the comparison. For `str-to-int-concat-neg-one`,
the failed conversion must come from a nonempty piece. An empty string
also converts to −1 but contributes no characters to a concatenation.

The search rules check that the components and the needle share a
sequence type. For `str-indexof-len-oob` and `str-indexof-len-oob2`,
one of the first two components of the needle has the length of the
haystack and the other has positive length. These two proofs suffice
to return −1 for any start index and any remaining suffix.
Skipping a character requires both a failed prefix test
and proof that the needle occurs. A search starting within the first
component can drop the remaining components if the nonempty needle
occurs after the start position or at it. For a replacement in the first
component, the matcher evaluates the substrings on either side of the
match and reverses those two proofs for the CPC premises.

If a component equals the needle, the first match must end by the end
of that component. The matcher keeps the preceding components in the
search because an earlier match can cross a component boundary.
`StrConcat.around` unwraps a singleton when both surrounding lists are
empty. For a one-character needle, a repeated final component can be
left untouched because any match there also occurs in the earlier copy.
For containment, a nondigit at the start or end of the needle rules out
overlap with a decimal conversion at that end of the haystack.

For regex concatenations, `StaticProc.reConcatPair` and
`Certified.reConcatNullable` preserve the operands before and after the
matched pair. The latter tries each candidate next to the universal
language until the premise prover confirms that it accepts the empty word.
Both use `ReConcat.single` when replacing two operands with one.

`reInterUnionInclusion` looks for a regex and a complemented operand.
For an intersection it checks whether the complemented operand's body
includes the regex. For a union it checks the reverse. If the proposed
superset is `(str.to_re "")`, CPC can only succeed when the other operand
also flattens to the empty word. A star or a nonempty string in a
concatenation rules that out before translation. After regrouping the
operands, `Inclusion.known` reuses the certificate for the selected pair.

`ReIncl.nodeSearch` uses `ReConsume.pieces?` to split a string into
characters and symbolic components. It keeps the empty-word terminator
of each concatenation, including those under stars, unions and
intersections. Regex variables keep their free identifier or bound
name, including inside those operators. The cache uses structural
equality for pairs of suffixes. Comparisons in the search also recognize
symbols with the same CPC identifier. A negative comparison needs
evidence that the terms differ.

A regex-valued `ite` stays one component during flattening. The
inclusion search compares the condition and both branches in order.
For example, let `r` be `(ite p (str.to_re "a") (str.to_re "b"))`.
The search can prove that `(re.* r)` includes `r` without deciding
`p`. Testing `r` itself against a character or the empty word blocks
the search, just as it does in CPC.

An application of an uninterpreted function returning a regex also
stays one component. For example, the search can prove that
`(re.* (f x))` includes `(f x)`. It compares the entire application,
including every argument. The function can be free or bound. Testing
the application itself for nullability or a derivative blocks CPC.

For `(re.range x y)`, the search compares endpoints for equality before
it needs their character codes. This lets it prove that a star includes
its own range even with symbolic endpoints. Comparing two different
ranges by bounds needs all four codes. A symbolic endpoint blocks that
comparison and the first derivative, but every range rejects the empty
word.

An empty word needs only a nullability test. For a complement,
`ReNullable.nullable?` can decide the body's nullability even when it
contains symbolic expressions. For example, a star always accepts the
empty word, so its complement always rejects it. A single character can
match a star exactly when it matches the body. For a constant regex,
`ReComposite.accepts?` computes membership by derivatives. A constant
prefix can also reject the character or consume it and leave a symbolic
suffix to test for nullability.

`ReComposite.partialChar?` handles single-character membership in
concatenations with a symbolic suffix. The inclusion search uses the
same check inside complements. For example, the complement of
`(re.++ (str.to_re "a") (re.* (str.to_re x)))` accepts `"b"` because
the first component rejects it. It rejects `"a"` because the star
accepts the empty suffix. Replacing the star with `(str.to_re x)`
blocks the second test. The search preserves this distinction even
when flattening wraps the complement in another concatenation.

`ReComposite.concatStep?` handles a sequence of prefixes before a
symbolic suffix. When a prefix accepts the empty word, the
character can match the prefix or skip it. For example, in
`(re.++ (re.* (str.to_re "a")) re.allchar (re.* (str.to_re x)))`,
both `"a"` and `"b"` can skip the first star and match `re.allchar`.
Even for `"a"`, consuming the character in the first star would leave
`re.allchar` unmatched. The check combines both possibilities in CPC
order. A lazy empty-word test lets successive prefixes share the
result for the suffix.

Both membership and inclusion use `ReComposite.symbolicPrefix?` for
symbolic stars, complements, unions and intersections. For example,
let `r` be `(re.++ (str.to_re "a") (re.* (str.to_re x)))`.
In `(re.++ (re.* r) (str.to_re "b"))`, the character `"b"` can skip
the star and match the final literal. The character `"a"` can match
the star but leaves the literal unmatched. A star derivative can
end in a copy of the star. The node check accounts for appending
the suffix to that list without constructing it.

CPC puts an empty word after the final operand too. If the operand's
nullability is known, its derivative is unchanged by that terminator.
This lets the check use the final operand's derivative directly, even
when it is a union with duplicate alternatives.

For unions and intersections, `ReComposite.residual?` distinguishes
`re.none` from other derivatives that reject the empty word. In an
intersection, CPC discards the right derivative if the left derivative
is `re.none`. Reversing the operands can leave a blocked test in the
result. The node check follows that order.

`Residual.merge?` tracks which binary operator can head the result.
When skipping a nullable prefix gives a derivative other than `re.none`,
`Residual.choice` describes the two possible results of merging the
branches. CPC can keep a single operand if the derivatives coincide
or produce a nonempty union list. An intersection takes either result
as one operand.

An outer union can merge two lists. CPC removes shared alternatives
from the left list and appends the original right list. Each removed
alternative still contributes its empty-word test on the right, even
when that test is blocked. The node check can therefore combine the
two tests without building either list. Other symbolic derivatives
with the same head as the outer operation can still require a fallback.
For constant operands, `ReComposite.derive?` can merge both lists on
nodes.

Flattening adds an empty-word terminator to each star body and each
operand of a union or intersection. `Flat.operand?` checks the
terminator once before scanning a symbolic concatenation. This lets
CPC append the suffix to a star derivative at any position in the
list. `Flat.concatResult?` uses the same `ReComposite.concatStep?`
as membership. A blocked empty-word test on the final component
blocks its derivative even when it can match the character.

For example, let `s` be `(re.++ (re.* r) re.allchar)` with `r` as
above. To check whether `(re.inter s re.allchar)` includes `"b"`,
`Flat.component?` computes the derivative of each operand. Inside
`s`, the character skips the star and matches the final `re.allchar`.
The intersection can use that result directly, including when it
appears inside another star.

The cache distinguishes a negative answer from a blocked CPC test.
Only a negative answer lets the search try another alternative. A blocked
test propagates to the top and rejects the rewrite. Only an undecided
node search retries on CPC terms. `ReIncl.Correct` relates both
representations to CPC and lets them share the proof of the search and
its cache invariant.

`ReComposite.blockedTest` recognizes regex variables, applications of
uninterpreted functions, conditionals and `str.to_re` applied to
symbolic strings, including substrings and concatenations. CPC
cannot compute their nullability or first derivative. Both tests
propagate a blocked operand through complements, unions and intersections.
Only derivatives inspect the body of a star. Nullability needs every
operand of a concatenation. A derivative needs both tests on each
operand up to and including the first one that rejects the empty word.
A blocked nullability test prevents CPC from deciding whether to skip
the operand even if its derivative is available.

`StaticProc.reEqElim` replaces regex equality with equality of membership
for every string. CPC fixes the binder name to `@var.re_eq`.
`QuantFreeVars.closed` checks the original equality before the rewrite
so the binder cannot capture a free variable.

`StaticProc.reConsume` matches the suffix first, then the prefix. It
splits strings in `str.to_re` into characters and symbolic components,
including variables, regex unfolding components and replacements.
Equal components consume one atom even when their length is unknown.
The match stops at a regex variable, an uninterpreted function
application, a regex-valued conditional or a range with a symbolic
endpoint. The other end can still consume characters or decide
membership. For example, matching
`(str.++ "a" x "b")` against `(re.++ (str.to_re "a") r (str.to_re "b"))`
leaves `(str.in_re x r)` for any such `r`. Flattening preserves function
arguments, conditional branches and range endpoints, including any
concatenations inside them.

When `Node.eoNe` proves that two CPC terms differ, the match at that
end stays undecided. A mismatch at the other end can still decide
membership. If the comparison is inconclusive, the rewriter falls
back to replay. Adjacent string components in the remainder go back
under one `str.to_re`.

Under a top-level star, a partial suffix match is discarded before
trying the prefix. A complete match removes one repetition and keeps
the original star. Nested stars, unions and intersections share a
work budget with the rest of the pass. Unsupported operands and
exhausted budgets leave the rule to the replay path.

For a normalization rule (`= a b` accepted when Logos's normal forms of `a` and
`b` agree), the proof has the shape of `TelosProofs/Core/Theory/Arith/PolyNorm.lean`:

- **Logos side, once per rule:** read Logos's normal-form terms as values in a
  mathematical structure (polynomials, for arithmetic). Show that its operations
  compute the matching operations on values, that its outputs are well formed,
  and that well-formed outputs with equal values are equal terms (canonicity;
  this needs `TelosProofs/Core/TermOrder.lean`, the order laws of `native_tcmp`). Also
  show that its normal form of a well-typed term is not stuck.
- **telos side, once per algorithm:** telos's procedure preserves the value. Any
  data structure or algorithm can be used, as long as this can be shown.
- **Glue:** run the one or two commands symbolically from the empty state and
  check `ProvesEq` (`arithNorm_provesEq_of_typeof`), getting the Eunoia type from
  the SMT type with Logos's `eo_typeof_eq_of_smt_type_eq`.

For `arith_poly_norm_rel`, `Arith.relCoeffsOk` checks the two scaling
coefficients directly on nodes. Both must be nonzero integers or both
nonzero rationals so the products have matching terminators. Inequalities
also require matching signs. The verification project relates the node
test to CPC's coefficient test and supplies the Logos operator mapping.

Lessons from the arithmetic port:

- The proof printer writes indexed operators with their indices as leading
  arguments, `(extract 1 0 x)`, as the signature does; Ethos rejects
  `((_ extract 1 0) x)`. The empty bit-vector is `@bv_empty`.
- Instances that Lean derives for mutual or nested inductives (`Ord`, `BEq` on
  `Term` and `Node`) are **opaque**: nothing about them can be proved. In code
  you want to reason about, compare with `decide (a = b)` (from `DecidableEq`),
  not `==`. Logos's term order is transparent (`termCmp`).
- Avoid `partial def` in code you want to reason about. Use well-founded
  recursion over `sizeOf`, with list patterns (`⟨[a, b]⟩`) rather than array
  literals (`#[a, b]`), which break the generated equation lemmas.
- Keep `let`-bound helper functions at top level, so that each has its own lemmas.
- The proofs build with `-DwarningAsError=true`. Deprecated names and unused
  `simp` arguments are errors.
- Measure before and after on the same build (switch the static path off for the
  "before") and report the numbers alongside the change.

## Checklist for a new theory

- [ ] Kinds, `eoShape` (reviewed as specification), `ofEo`, printing,
      `gen/rules.py` mapping; rule table regenerated.
- [ ] `TheoryRewriter` porting cvc5's, registered in `theoryRewriter`.
- [ ] Examples with expected output; fuzzer generators; agreement with cvc5 and
      no semantic disagreements; Ethos accepts the printed proofs.
- [ ] `ChildTyping` cases for the new kinds.
- [ ] Optional: `StaticProc` cases for hot normalization steps, with their proofs.
- [ ] Document coverage and deviations from cvc5 in the
      [rewriter guide](../Telos/Rewriter/README.md). Summarize changes to the
      design or roadmap in [the design notes](design.md).
