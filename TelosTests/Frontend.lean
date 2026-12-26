import ReaderCheck.Eunoia
import ReaderCheck.Logos
import TelosTests.ProofCheck
import TelosTests.PrintedProof
import Telos

/-!
# Tests of the front end and of proof output

These tests check the printed refutation with `ProofCheck.check`.
`scripts/check/proofs.py` independently checks the proofs with Ethos.
-/

open Telos Telos.Frontend

namespace TelosTests.Frontend

-- Check the token boundaries and byte offsets used by scripts and traces.
private def readerAgrees (text : String) : Bool :=
  match readSexps text, Logos.Sexp.Parser.manySexps!.run text with
  | .ok xs, .ok ys => xs == ys.map ReaderCheck.ofLogosSexp
  | .error x, .error y => x == y
  | _, _ => false

#guard ["", "; comment", "  (a; )\r\n b)() (c (d ()))", "x||y\"\"z",
  "(|a ; ( )| \"x\"\"λ\" \"\"\"\" ||) ; end", "(\tλ) )", "((λ); )",
  "\"λ\"\"", "(|unclosed", ")", "((", "a|b|c;end"].all readerAgrees

-- A comment ends at the first line feed or carriage return, as SMT-LIB says
-- (Logos and cvc5 skip to the line feed, and `(b)` with it).
#guard (readSexps "(a) ; c\r(b) ; d\r\n(c) ; \"|\r").toOption ==
  some [.expr [.atom "a"], .expr [.atom "b"], .expr [.atom "c"]]

-- Explicit definitions precede inferred ones, including when a dropped
-- lemma is recovered from an instantiation earlier in the trace.
#guard Id.run do
  let .ok tr := readTrace "
(prereg 0 (= x 1))
(lemma 0 T DT_INST (= old (C (sel @purify_1))))
(lemma 0 T DT_INST (=> p (= other (C (sel @purify_2)))))
(lemma 0 T DT_PURIFY (let ((a (+ x 1))) (= @purify_1 a)))
(lemma 0 T DT_PURIFY (= @purify_1 ignored))
(lemma 0 T DT_PURIFY (
(explain 1 p q)" | return false
  return tr.terms == #["(= x 1)", "p"] && tr.inputs.size == 2 &&
    tr.definitions == #[("@purify_1", "(+ x 1)"), ("@purify_2", "other")]

#guard (readTrace "(prereg 0 (").toOption.isNone

-- Preserve quoted symbols, doubled quotes, Unicode and empty argument lists
-- identically in commands, diagnostic text and keys used for overloads.
#guard
  let examples : List Logos.Sexp := [
    .atom "|a b|", .expr [], .expr [.atom "a", .expr [.atom "\"x\"\"λ\"", .expr []]],
    .expr [.atom "declare-fun", .atom "f", .expr [], .expr [.atom "Set", .atom "Int"]]]
  examples.all fun s => sexpText (ReaderCheck.ofLogosSexp s) == s.serialize

-- Premises refer to the input assumptions in file order. Keep the parser
-- error, failed refutation and missing SMT translation separate.
private def contradiction := "(assume @a true) (assume @b (not true)) "
#guard (ProofCheck.check (contradiction ++
  "(step @s false :rule contra :premises (@a @b))")).toOption == some .correct
#guard (ProofCheck.check (contradiction ++
  "(step @s false :rule contra :premises (@a @a))")).toOption == some .incorrect
#guard (ProofCheck.check contradiction).toOption == some .incorrect
#guard (ProofCheck.check "(assume").toOption.isNone
#guard ProofCheck.verdict [.Numeral 1] .nil == .incorrect

-- A raw EO sort application can occur in a reflexivity proof but has no
-- SMT translation. This is the incomplete case from Cpc's NativeApi tests.
#guard
  let ctor := Eo.Term.UConst 1 (.Apply (.Apply .FunType .Type) .Type)
  let ty := Eo.Term.Apply ctor (.USort 1)
  let f := Eo.Term.UConst 2 (.Apply (.Apply .FunType ty) (.USort 1))
  let t := Eo.Term.Apply f (.UConst 3 ty)
  let goal := Eo.Term.Apply (.UOp .not) (.Apply (.Apply (.UOp .eq) t) t)
  ProofCheck.verdict [goal] (.cons (.step .refl (.cons t .nil) .nil)
    (.cons (.step .contra .nil (.cons 0 (.cons 1 .nil))) .nil)) == .incomplete

def script : String := "
(set-logic ALL)
(declare-const a Bool)
(declare-const b Bool)
(declare-const x Int)
(declare-fun f (Int) Bool)
(declare-sort U 0)
(declare-const u U)
(declare-const s String)
(simplify (not (not a)))
(simplify (and a true b))
(simplify (ite (not a) b false))
(simplify (= (= x 0) true))
(simplify (or (f x) (not (not (f x)))))
(simplify (forall ((y Int)) (and (= y x) true)))
(simplify (= u u))
(simplify a)
(simplify (str.len s))
"

/-- The output of each query, and whether Logos accepts its printed proof. -/
def results : Option (List (Except String String × Bool)) := do
  let sc ← (readScript script).toOption
  return sc.queries.map fun q =>
    let r := simplify sc q true
    (r.output, match r.proof with
      | some (.ok text) => (ProofCheck.validate ((text.drop 2).dropEnd 2).toString).isOk
      | _ => false)

#guard (results.map fun rs => rs.map (·.1.toOption)) == some [
  some "a",
  some "(and a b)",
  some "(and (not a) b)",
  some "(= x 0)",
  some "(f x)",
  some "false",  -- as cvc5 (inequality elimination)
  some "true",  -- by the UF rewriter (`eq-refl`)
  some "a",
  some "(str.len s)"]

-- Every supported query has a proof that Logos accepts.
#guard (results.map fun rs => rs.map (·.2)) == some [true, true, true, true, true, true, true, true, true]

-- Each value in a parallel let sees the outer scope, including inside a
-- define-fun. A nested let can refer to both of those bindings.
#guard
  (do
    let sc ← readScript "
      (set-logic QF_LIA)
      (define-fun f ((x Int)) Int (let ((x 9) (y x)) (let ((z 2)) (+ x y z))))
      (assert (not (= (f 3) 14)))
      (check-sat)"
    solve sc).toOption == some .unsat

-- A sort that the script declares hides cvc5's of the same name: `(Set Bool)` has
-- four elements only as cvc5's sort. (cvc5 reads its own, and answers `unsat`.)
#guard
  let distinct (decl sort : String) : Option Solver.Answer := (do
    let sc ← readScript s!"(set-logic ALL) {decl} (declare-const a {sort}) (declare-const b {sort})
      (declare-const c {sort}) (declare-const d {sort}) (declare-const e {sort})
      (assert (distinct a b c d e)) (check-sat)"
    solve sc).toOption
  distinct "" "(Set Bool)" == some .unsat &&
  [("(declare-sort Set 1)", "(Set Bool)"), ("(declare-sort Tuple 2)", "(Tuple Bool Bool)"),
    ("(define-sort Set (X) (Array X Int))", "(Set Bool)"),
    ("(declare-datatypes ((Set 1)) ((par (X) ((mk (fst X) (n Int))))))", "(Set Bool)"),
    ("(declare-datatype Tuple (par (X Y) ((mk (fst X) (snd (Seq Y))))))", "(Tuple Bool Bool)")].all
    fun (decl, sort) => distinct decl sort == some .sat

-- No name is given to two sorts, nor to a sort and a parameter.
#guard ["(declare-sort Int 0)", "(define-sort Bool () Int)", "(declare-sort U 0) (declare-sort |U| 0)",
  "(declare-sort U 0) (define-sort M (U) (Array U U))", "(declare-datatype String ((c)))",
  "(define-sort M () Int) (declare-datatypes ((L 1)) ((par (M) ((c (s M))))))"].all fun s =>
    (readScript s).toOption.isNone

-- A failed read can release the derived cache and still reuse the declared constants.
#guard
  let x := Node.var "x" .boolean
  let t := x.toEo
  let cache : Node.OfEoCache := { consts := ({} : Std.HashMap Nat Node).insert (constId "x") x }
  let (first, cache) := Node.ofEoWith cache [] t (keepCacheOnError := false)
  let (failed, cache) := Node.ofEoWith cache [] .Stuck (keepCacheOnError := false)
  first == some x && failed.isNone && cache.interned.isEmpty &&
    cache.consts[constId "x"]? == some x &&
    (Node.ofEoWith cache [] t (keepCacheOnError := false)).1 == some x

/-- A proof, as printed. -/
def proofText : Option String := do
  let sc ← (readScript script).toOption
  let q ← sc.queries[2]?
  (← (simplify sc q true).proof).toOption

#guard proofText == some "(
(declare-const a Bool)
(declare-const b Bool)
(declare-const x Int)
(declare-const f (-> Int Bool))
(declare-sort U 0)
(declare-const u U)
(declare-const s String)
(define @t1 () (not a))
(assume @goal (not (= (ite @t1 b false) (and @t1 b))))
(step @p0 :rule ite-not-cond :args (a b false))
(step @p1 :rule ite-then-false :args (a b))
(step @p2 :rule trans :premises (@p0 @p1))
(step @false false :rule contra :premises (@p2 @goal))
)
"

-- An implication opens a local assumption inside a conflict proof.
-- Only the negated implication is an input to the refutation.
#guard Id.run do
  let h := Node.mkTrue
  let as := #[Node.notNode (Node.mkNode .IMPLIES #[h, h])]
  let p : Solver.EqProof := .trans (.symm (.implies h h (.assume 0))) (.assume 0)
  let .ok text := Solver.renderRefutation {} [] as p | return false
  return Solver.EqProof.checkConflict as p && text.contains "(assume-push " &&
    text.contains "(step-pop " &&
    (ProofCheck.check (((text.drop 2).dropEnd 3).toString)).toOption == some .correct

-- The equality of the factors explains the UF propagation at the input level.
#guard
  let script := "
(set-logic QF_UFNIA)
(declare-const x Int)
(declare-const y Int)
(declare-fun f (Int) Int)
(assert (= x y))
(assert (distinct (f (* x y)) (f (* x x))))
(check-sat)
"
  match do
    let sc ← readScript script
    theoryEvents sc { simplification := some false } (viaSat := true)
  with
  | .ok (events, _, _) =>
    events.endsWith "unsat\n" &&
      (events.splitOn "\n").contains "(explain 1 (= (f (* x y)) (f (* x x))) (= x y))"
  | .error _ => false

-- A cached rewrite can be reused inside its scope and must be re-emitted after the pop.
#guard
  let t := Node.notNode Node.mkTrue
  let r := rewriteCert t
  let emit : Proof.EmitM Bool := do
    let _ ← Proof.push ⟨.refl, [.node Node.mkTrue], [], .assume⟩
    let first ← Proof.emitChain r.2
    let reused ← Proof.emitChain r.2
    let fact ← Proof.closeChain t first
    let _ ← Proof.push ⟨.scope, [], [fact], .pop⟩
    let rebuilt ← Proof.emitChain r.2
    return !first.isEmpty && first == reused && first != rebuilt
  match emit.run { rewriteFacts := some {} } with
  | .ok (reused, st) => reused && Proof.proves st.steps t r.1
  | .error _ => false

-- Each binder's first candidates fail independently. The model evaluator can
-- reject that partial assignment before trying candidates for later binders.
private def quantifiedWitness : Node :=
  let vs := (List.range 16).toArray.map fun i => Node.boundVar s!"x{i}" .integer
  let body := Node.mkNode .AND (vs.map fun x => Node.eqNode x (.const (.integer (-1))))
  Node.mkNode .EXISTS #[Node.mkNode .BOUND_VAR_LIST vs, body]

#guard match ({} : Solver.Model).eval quantifiedWitness with
  | some (.bool true) => true
  | _ => false

-- Neither parameter is determined by a nonrecursive field. The field's
-- instance also has no declaration of its own in the script.
#guard (show Option Bool from do
  let sc ← (readScript "
    (declare-datatype Chain (par (X Y) ((endC) (link (next (Chain Y X))))))
    (declare-const x (Chain String (_ BitVec 8)))").toOption
  let [(_, .var _ T)] := sc.declared | none
  let [U] ← T.constructorFields? 1 | none
  let stop ← Solver.dtValue U 0 []
  let v ← Solver.dtValue T 1 [stop]
  return valueStr (PrintCtx.of sc {}) T v == "(link (as endC (Chain (_ BitVec 8) String)))" &&
    Eunoia.printSort sc.names U == "(Chain (BitVec 8) (Seq Char))" &&
    Eunoia.print sc.names U.toEo == Eunoia.printSort sc.names U) == some true

-- The first spelling in the CPC parser table is the canonical one.
-- Several sequence operators have both string and sequence spellings.
#guard Id.run do
  let mut seen : Std.HashSet Kind := {}
  for decl in SmtOps.decls do
    match decl.head with
    | .kind k | .nested k | .indexed k =>
      if seen.contains k then continue
      if k.smtLibName != decl.name then return false
      seen := seen.insert k
    | .skolem id => if id.name != decl.name then return false
    | _ => pure ()
  return true

-- Open terms outside their binder use @var. The nearest variable of
-- the same name may have a different sort. Patterns are omitted.
#guard
  let x := Node.boundVar "x" .integer
  let y := Node.boundVar "x" .boolean
  let inner := Node.mkNode .EXISTS #[.mkNode .BOUND_VAR_LIST #[y],
    .mkNode .OR #[y, .eqNode x (.const (.integer 1))]]
  let outer := Node.mkNode .FORALL #[.mkNode .BOUND_VAR_LIST #[x], inner,
    .mkNode .INST_PATTERN_LIST #[.mkNode .INST_PATTERN #[x]]]
  let sk := Node.skolem .STRINGS_STOI_RESULT #[.var "s" .string]
  let args := [x, y, inner, outer, Node.app (.node .APPLY_UF sk) #[x],
    Node.mkIndexedNode .BITVECTOR_EXTRACT #[4, 2] #[.var "v" (.bitVector 8)],
    Node.mkNode .DISTINCT #[x, .const (.integer 0), .const (.integer 1)],
    Node.mkTupleNode [x, .const (.string [34, 955]), .const (.bitVector 0 0)]]
  args.all fun n => Eunoia.printNode {} n == Eunoia.print {} n.toEo

-- A bound variable and an uninterpreted sort can have the same name.
-- The inner declaration still uses the sort, and the body the variable.
#guard Id.run do
  let .ok sc := readScript "(declare-sort U 0)
    (simplify (forall ((U Int)) (exists ((x U)) (= U 0))))" | return false
  let [q] := sc.queries | return false
  let .ok n := q.node | return false
  let t := Eunoia.printNode sc.names n
  let text := s!"(declare-sort U 0) (assume @a {t}) (assume @b (not {t}))
    (step @s false :rule contra :premises (@a @b))"
  return t.contains "(_ (_ forall (@list (@var \"U\" Int)))" &&
    (ProofCheck.check text).toOption == some .correct

-- A defined tuple tail is expanded in a larger tuple. Its elements can
-- still refer to definitions, including the first element of the tail.
#guard
  let a := Node.mkNode .NOT #[.mkTrue]
  let tail := Node.mkTupleNode [a]
  let names := ({} : Std.HashMap Key String).insert ⟨a⟩ "@t1" |>.insert ⟨tail⟩ "@t2"
  Eunoia.printNode {} tail names == "@t2" &&
    Eunoia.printNode {} (.mkNode .TUPLE #[.mkFalse, tail]) names == "(tuple false @t1)"

-- A function skolem carries its cache arguments before the operands.
-- Already defined cache arguments can be shared too.
#guard
  let a := Node.mkNode .STRING_LENGTH #[.var "s" .string]
  let f := Node.skolem .STRINGS_ITOS_RESULT #[a]
  let n := Node.app (.node .APPLY_UF f) #[.const (.integer 0)]
  let names := ({} : Std.HashMap Key String).insert ⟨a⟩ "@t1"
  Eunoia.printNode {} n names == "(@strings_itos_result @t1 0)"

-- Check the syntax of proof-only arguments against the CPC translation,
-- including empty runs, a singleton run and operators on packed words.
#guard
  let v := Node.var "v" (.bitVector 2)
  let word := Proof.PArg.word [.bit 1 v, .bit 0 v]
  let args : List Proof.PArg := [
    .nodes [], .nodes [.mkTrue, .mkFalse],
    .list .OR .mkFalse [], .list .AND .mkTrue [.mkFalse],
    .list .ADD (.const (.integer 0)) [.const (.integer 1), .const (.integer 2)],
    .word [], word, .app (.indexed .BITVECTOR_EXTRACT #[1, 0]) [word],
    .app (.kind .BITVECTOR_AND) [word, word]]
  let expected := " ".intercalate (args.map fun a => Eunoia.print {} a.toEo)
  let proof := Proof.renderRefutation {} [] #[{rule := .refl, args, premises := []}] 0
  proof == "(\n(step @p0 false :rule refl :args (" ++ expected ++ "))\n)"

-- A resolution pivot can refer to the same definition as the inputs.
#guard Id.run do
  let p := Node.eqNode (.var "a" .integer) (.const (.integer 0))
  let q := Node.notNode p
  let input (n : Node) : Proof.Step := ⟨.refl, [.node n], [], .step⟩
  let db : Array DClause := #[⟨#[p], 0⟩, ⟨#[q], 1⟩]
  let .ok (some _, st) := (resolveRup db #[]).run {steps := #[input p, input q]} | return false
  let text := Proof.renderRefutation {} ["(declare-const a Int)"] st.steps 2
  return text.contains "(@list @t1)" &&
    (ProofCheck.check ((text.drop 2).dropEnd 2).toString).toOption == some .correct

-- The only occurrence of a fresh instantiation constant can be inside a
-- shared application. Existing declarations must not be duplicated.
#guard
  let x := Node.var "@ic.0.0" (.bitVector 4)
  let p := Node.mkIndexedNode .BITVECTOR_EXTRACT #[1, 1] #[x]
  let steps : Array Proof.Step := #[⟨.refl, [.node p, .node p], [], .step⟩]
  let decl := "(declare-const @ic.0.0 (BitVec 4))"
  let text := Proof.renderRefutation {} [] steps 0
  text.startsWith ("(\n" ++ decl ++ "\n(define @t1 ") &&
    text == Proof.renderRefutation {} [decl] steps 0

-- The proof printer writes native sorts in the CPC signature's syntax.
#guard
  let ts : List TypeNode := [.boolean, .integer, .real, .regExp, .string, .sort 1, .bitVector 8,
    .array .boolean (.set .string), .sequence .integer, .function .boolean (.function .real .integer),
    .unitTuple, .mkTuple [.string, .bitVector 8]]
  ts.all fun t => Eunoia.printSort {} t == Eunoia.print {} t.toEo

-- Representatives can occur solely as elements of a sequence.
#guard
  let s := Solver.MVal.mkSeq ⟨.sort 1, rfl⟩ [.uval 1 7, .uval 1 3, .uval 1 7]
  let M := (Solver.setConst "s" (.sequence (.sort 1)) s {}).model
  let indices := uvalIndices M
  let us := indices.getD 1 {}
  us.size == 2 && us.get? 3 == some 0 && us.get? 7 == some 1 && !indices.contains 2

-- The finite certificate's order takes precedence over the values seen
-- in tables, and includes zero even when no declaration refers to it.
#guard
  let M : Solver.Model := { usortElements := ({} : Std.HashMap Nat (List Nat)).insert 1 [8, 4] }
  let us := (uvalIndices M).getD 1 {}
  us.size == 3 && us.get? 0 == some 0 && us.get? 8 == some 1 && us.get? 4 == some 2

-- With finite model finding, a datatype can be checked by ordinary
-- evaluation. Its fields can include elements absent from the finite domain.
#guard
  let M : Solver.Model := { usortElements := ({} : Std.HashMap Nat (List Nat)).insert 1 [8] }
  let T := TypeNode.mkTuple [.sort 1, .sort 1, .sort 1]
  let v := Solver.dtValue T 0 [.uval 1 3, .uval 1 8, .uval 1 0]
  let us := (uvalIndices M v.toList).getD 1 {}
  us.size == 3 && us.get? 0 == some 0 && us.get? 8 == some 1 && us.get? 3 == some 2

-- The implicit default for another index must not alias the only recorded
-- element when both are printed. Repeated queries share the evaluation.
#guard
  let T := TypeNode.sort 1
  let m : Solver.Model := { oobSeqNth := [(.qempty ⟨T, rfl⟩, [(3, .uval 1 7)])] }
  let nth := Node.mkNode .SEQ_NTH #[.const (.emptySeq T), .const (.integer 4)]
  let q : Query := ⟨"q", .ok nth⟩
  let sc : Script := { decls := [], names := {}, queries := [], commands := [.getValue [q, q]] }
  let ctx := PrintCtx.of sc m
  ctx.values.size == 1 && ctx.uIdx 1 0 == 0 && ctx.uIdx 1 7 == 1 &&
    ((queryValues ctx [q, q]).map (printValues ctx)).toOption == some "((q (as @U1_0 U1)) (q (as @U1_0 U1)))"

private def unsupportedUniversal : Node :=
  Node.mkNode .FORALL #[Node.mkNode .BOUND_VAR_LIST #[Node.boundVar "x" .integer], Node.mkTrue]

#guard ({} : Solver.Model).satisfies [Node.mkNode .OR #[unsupportedUniversal, Node.mkTrue]]
#guard ({} : Solver.Model).satisfies [Node.mkNode .ITE #[Node.mkTrue, Node.mkTrue, unsupportedUniversal]]

#guard
  let one := Node.const (.integer 1)
  let unchosen := Node.mkNode .ITE #[unsupportedUniversal, one, Node.const (.integer 2)]
  let term := Node.mkNode .ITE #[Node.mkTrue, one, unchosen]
  match ({} : Solver.Model).eval term with
  | some (.int 1) => true
  | _ => false

-- a query with assumptions is not answered without them
#guard
  let script := "(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat-assuming ((not p)))"
  match readScript script with
  | .ok sc => (solve sc).toOption.isNone && (runScript sc {}).out.all fun r => !(r matches .answer _)
  | .error _ => false

end TelosTests.Frontend
