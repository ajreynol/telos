import Telos
import ReaderCheck.Logos

/-! Compare the reader of terms (`Telos/Frontend/Elab.lean`) to Logos's
parser and check telos's handling of shadowed variables. -/

open Telos Telos.Frontend

-- Compare the node, name and lexical error independently. A symbol such
-- as |let| or |-1| must retain the bars that distinguish it from syntax.
private def atomAgrees (a : String) : Bool :=
  let expected : Option Node := (Logos.Parser.Literal.ofString a).map fun
    | .numeral n => .const (.integer n)
    | .rational n d => .const (.rational ((n : Rat) / (d : Rat)))
    | .string codes => .const (.string codes)
    | .binary w v => .const (.bitVector w v)
  Elab.literal a == expected && Elab.canon a == Logos.Parser.canonicalAtom a &&
    match Elab.checkAtoms (.atom a), Logos.Parser.checkAtom a with
    | .ok _, .ok _ => true
    | .error x, .error y => x == y
    | _, _ => false

#guard ["", "!", "let", "|let|", "|par|", "|Bool|", "|x|", "|-1|", "|a b|", "|λ|", "|\\|",
  ":ok", ":", ":3", "eo::add", "a:b", "-0", "-0.012", "1.", "1.2.3", "-1_0.0", "3/0",
  "1/-2", "-5/3", "0/1", "#b", "#b0110", "#b2", "#x00aC", "#xG", "\"\"", "\"a\"\"b\"",
  "\"\t\"", "\"λ\"", "\"\\u0041\\u{0}\\u{d800}\\u{2ffff}\"",
  "\"\\u{30000}\\u{}\\u{000001}\\u12\\u{a}\""].all atomAgrees

/-- The direct reader reads every assertion of the script itself. -/
private def readsAll (script : String) : Bool :=
  match Logos.Sexp.Parser.manySexps!.run script with
  | .ok ss =>
    let inputs := (ss.map ReaderCheck.ofLogosSexp).toArray.map fun
      | .expr [.atom "assert", t] => Elab.Input.term t
      | s => .cmd s
    match Elab.run inputs with
    | .ok rs => rs.all (·.toOption.isSome)
    | .error _ => false
  | .error _ => false

private def agree (script : String) : Bool :=
  readsAll script &&
  match ReaderCheck.check script with
  | .ok r => r == "agree"
  | .error _ => false

private def nodes (script : String) : List Node :=
  match readScript script with
  | .ok sc => sc.assertions.filterMap (·.node.toOption)
  | .error _ => []

-- operators: arities, overloads of `-`, chains, indexed forms (also flat and
-- curried), literals, `let`, `define-fun`, `as`
#guard agree "
(declare-const x Int) (declare-const y Int) (declare-const r Real)
(declare-const b (_ BitVec 8)) (declare-const s String)
(define-fun f ((a Int) (c Int)) Int (+ a c 1))
(define-fun k () Int (* 2 x))
(assert (< x y (- x) (- x y 1) (f x k)))
(assert (=> (= x 1) (= y 2) (distinct x y 3)))
(assert (let ((z (+ x y)) (x 3)) (> z x)))
(assert (= ((_ extract 3 0) b) (extract 3 0 b) #b0000))
(assert ((_ divisible 2) x))
(assert (= (str.len (str.++ s \"a\" s)) (div x 2 3)))
(assert (= (seq.len (as seq.empty (Seq Int))) 0))
(assert (= r 1.5 (/ 3 2)))
"

/-- In the logic `logic`, `t` is read as `expected`, which has its casts written. -/
private def numerals (logic t expected : String) : Bool :=
  let decls := "
(declare-const x Real) (declare-const n Int) (declare-const c Bool)
(declare-fun f (Real) Real) (declare-fun h (Int) Int) (declare-fun h (Real) Int)
(declare-const a (Array Int Real)) (declare-datatype D ((mk (sel Real))))
(define-fun g ((y Real)) Real (+ y 1)) (define-fun k () Real 1)
"
  let read (logic t : String) := nodes s!"(set-logic {logic}){decls}(assert {t})"
  (read logic t).length == 1 && read logic t == read "ALL" expected

-- numerals are integers in a logic with integers, cast next to a real: a constant
-- becomes the rational, and a term is cast as a whole
#guard numerals "ALL" "(> x 1)" "(> x 1.0)"
#guard numerals "ALL" "(> n 1 x)" "(and (> n 1) (> 1.0 x))"
#guard numerals "ALL" "(= x (ite c 1 (- 3)))" "(= x (to_real (ite c 1 (- 3))))"
#guard numerals "ALL" "(= x (+ n 1))" "(= x (to_real (+ n 1)))"
#guard numerals "ALL" "(= x (/ n 2))" "(= x (/ (to_real n) 2.0))"
#guard numerals "ALL" "(let ((y 5)) (and (= n y) (= x y)))" "(and (= n 5) (= x 5.0))"
#guard numerals "ALL" "(= (to_real 1) (to_real x))" "(= (to_real 1) x)"
-- where a real is declared, an integer is cast too, unless an overload takes it
#guard numerals "ALL" "(= (f 2) (f n) k (g 3))" "(= (f 2.0) (f (to_real n)) 1.0 (+ 3.0 1.0))"
#guard numerals "ALL" "(= x (select (store a 1 2) 3))" "(= x (select (store a 1 2.0) 3))"
#guard numerals "ALL" "(= (h 1) (h x))" "(= (h 1) (h x))"
-- in a logic with reals and without integers, numerals are reals
#guard numerals "QF_AUFDTLRA" "(= x (ite c 1 (- 3)))" "(= x (ite c 1.0 (- 3.0)))"
#guard numerals "QF_AUFDTLRA" "(= x (sel (mk 1)))" "(= x (sel (mk 1.0)))"
#guard numerals "QF_AUFDTLRA" "(= 1 2)" "(= 1.0 2.0)"
-- cvc5's output has constants that SMT-LIB writes as terms
#guard
  let read (cvc5Output : Bool) (t : String) :=
    (readScript s!"(declare-const x Real)(assert {t})" cvc5Output).toOption.map
      (·.assertions.map (·.node.toOption))
  read true "(= x (* (- 1) (/ (- 3) 2) (- 1.0)))" == read false "(= x (* -1/1 -3/2 -1/1))" &&
  read false "(= x (- 1))" == read false "(= x (to_real (- 1)))"

-- `Type` is no sort unless the script declares it, as in cvc5; and the terms are
-- those of the script when it does
#guard (readScript "(declare-const x Type)(assert true)").toOption.isNone
#guard ["(declare-datatypes ((Type 0)) (((a) (b))))", "(declare-datatype Type ((a) (b)))",
    "(declare-sort Type 0)", "(define-sort Type () Int)"].all fun decl =>
  nodes s!"{decl}(declare-const x Type)(declare-const p Bool)(assert (not p))(assert false)" ==
    nodes "(declare-const p Bool)(assert (not p))(assert false)"

-- A variable has the sort that its name stands for where the variable is
-- written: before the declaration of `Int` (in a logic without integers), or after it
#guard
  let all (body : String) := s!"(forall ((x Int) (y Int)) {body})"
  let last := fun s => (nodes s!"(set-logic UF){s}").getLast?
  let expected := last s!"(declare-sort Int 0)(assert {all "(= x y)"})"
  expected.isSome &&
  last s!"(assert {all "(= x x)"})(declare-sort Int 0)(assert {all "(= x y)"})" == expected &&
  last s!"(define-fun g ((p Bool)) Bool {all "(or p (= x y))"})(declare-sort Int 0)(assert (g false))(assert {all "(= x y)"})" == expected

-- Shadowing alone keeps the source name, even when Logos chooses x!2.
private def shadowing := "
(assert (forall ((x Int) (x!1 Int)) (exists ((x Int)) (= x x!1))))
"

#guard agree shadowing
#guard
  match nodes shadowing with
  | [.app _ #[_, .app _ #[.app _ #[v], .app _ #[a, b]]]] =>
    v == .boundVar "x" .integer && a == v && b == .boundVar "x!1" .integer
  | _ => false

-- Comparing modulo Logos's fresh names must still detect capture. Here
-- the left equality refers to both binders, the right only to the inner one.
#guard
  let left := nodes "(assert (forall ((x Int)) (exists ((x!1 Int)) (= x x!1))))"
  let right := nodes "(assert (forall ((x Int)) (exists ((x Int)) (= x x))))"
  match left, right with
  | [a], [b] => (ReaderCheck.compareReads #[(.assert, "")] #[.ok a] #[.ok b]).toOption.isNone
  | _, _ => false

-- The last assertion reads as `expected`, with a warning about each of `warned`.
private def renames (script expected : String) (warned : List String) : Bool :=
  agree script &&
  match readScript script with
  | .ok sc => sc.assertions.getLast?.bind (·.node.toOption) == (nodes expected).head? &&
      sc.warnings.size == warned.length &&
      (sc.warnings.toList.zip warned).all fun (w, x) =>
        w.startsWith s!"constructing a fresh variable for {x} since "
  | .error _ => false

-- Check every active value, even if unused or hidden. A parallel binding
-- sees the outer x, including when spelled |x|.
#guard renames
  "(assert (forall ((x Int)) (let ((y x)) (exists ((x Int)) (= y x)))))"
  "(assert (forall ((x Int)) (exists ((x!1 Int)) (= x x!1))))" ["x"]
#guard renames
  "(assert (forall ((x Int) (x!1 Int)) (let ((y x)) (exists ((x Int)) (= y x x!1)))))"
  "(assert (forall ((x Int) (x!1 Int)) (exists ((x!2 Int)) (= x x!2 x!1))))" ["x"]
#guard renames
  "(assert (forall ((x Int)) (let ((y (+ x 1))) (forall ((x Int)) true))))"
  "(assert (forall ((x Int)) (forall ((x!1 Int)) true)))" ["x"]
#guard renames
  "(assert (forall ((x Int)) (let ((y x)) (let ((y false)) (exists ((x Int)) y)))))"
  "(assert (forall ((x Int)) (exists ((x!1 Int)) false)))" ["x"]
#guard renames
  "(assert (forall ((x Int)) (let ((y (exists ((z Int)) (= x z)))) (exists ((x Int)) (and y (= x 0))))))"
  "(assert (forall ((x Int)) (exists ((x!1 Int)) (and (exists ((z Int)) (= x z)) (= x!1 0)))))" ["x"]
#guard renames
  "(assert (forall ((x Int)) (let ((x false) (y |x|)) (exists ((x Int)) (= x y)))))"
  "(assert (forall ((x Int)) (exists ((x!1 Int)) (= x!1 x))))" ["x"]

-- A later binder, inner or in the same list, must not capture the renamed
-- variable. That is not about a `let` value, so there is no other warning.
#guard renames
  "(assert (forall ((x Int)) (let ((y x)) (exists ((x Int)) (forall ((x!1 Int)) (= y x x!1))))))"
  "(assert (forall ((x Int)) (exists ((x!1 Int)) (forall ((x!1!1 Int)) (= x x!1 x!1!1)))))" ["x"]
#guard renames
  "(assert (forall ((x Int)) (let ((y x)) (exists ((x Int) (x!1 Int)) (= y x x!1)))))"
  "(assert (forall ((x Int)) (exists ((x!1 Int) (x!1!1 Int)) (= x x!1 x!1!1))))" ["x"]

-- Each name is reported once, however often it is renamed.
#guard renames
  "(assert (forall ((x Int)) (let ((y x)) (exists ((x Int)) (exists ((x Int)) (= y x))))))"
  "(assert (forall ((x Int)) (exists ((x!1 Int)) (exists ((x!2 Int)) (= x x!2)))))" ["x"]

-- Expanding a macro renames without a warning, as in cvc5.
#guard renames "
(define-fun under ((z Int)) Bool (exists ((x Int)) (= z x)))
(assert (forall ((x Int)) (under (+ x 1))))
" "(assert (forall ((x Int)) (exists ((x!1 Int)) (= (+ x 1) x!1))))" []

#guard
  let s := "(define-fun k () Bool (forall ((x Int)) (let ((y x)) (exists ((x Int)) (= x y)))))"
  ReaderCheck.check s matches .ok "agree"

-- Patterns follow the renaming.
#guard
  let s := fun (b : String) => "(declare-fun f (Int Int) Bool) (assert (forall ((x Int)) " ++ b ++ "))"
  nodes (s "(let ((y x)) (forall ((x Int)) (! (f y x) :pattern ((f y x)))))") ==
    nodes (s "(forall ((x!1 Int)) (! (f x x!1) :pattern ((f x x!1))))")

-- A different sort, a variable bound inside a value, and a binder in
-- another parallel value cannot capture x.
#guard agree "
(assert (forall ((x Int)) (let ((y x)) (exists ((x Bool)) (and x (= y 0))))))
(assert (forall ((x Int)) (let ((q (exists ((x Int)) (= x 0)))) (forall ((x Int)) q))))
(assert (forall ((x Int)) (let ((y x) (q (exists ((x Int)) (= x 0)))) (and q (= y 0)))))
(assert (let ((n 2)) (= 7 (let ((n 7)) n))))
(declare-const x Int)
(assert (let ((y x)) (forall ((x Int)) (= y x))))
"

-- Indexed literals go to both readers as written, including the boundary
-- of the SMT-LIB string alphabet.
#guard agree "
(assert (= (_ bv15 4) #xf))
(assert (= (_ bv0 1) #b0))
(assert (= (_ char #x41) \"A\"))
(assert (= (_ char #x2ffff) \"\\u{2ffff}\"))
"

-- An unreadable term leaves the following input available to both readers.
#guard ["missing", "#xG", "(_ bv8 3)", "(_ bv0 0)", "(_ char #x30000)"].all fun bad =>
  let s := s!"(assert {bad}) (assert true)"
  (ReaderCheck.check s).toOption == some "agree" && nodes s == [Node.mkTrue]

-- datatypes, testers, updaters, ascription; overloaded functions
#guard agree "
(declare-datatypes ((L 0) (T 0)) (((nil) (cons (hd Int) (tl L))) ((leaf) (node (l T) (v L) (r T)))))
(declare-datatype E ((A) (B)))
(declare-datatype E2 ((A) (C)))
(declare-const t T) (declare-const e E2)
(declare-fun g (Int) Int)
(declare-fun g (Int Int) Int)
(assert ((_ is cons) (v t)))
(assert (= ((_ update hd) (v t) 3) (cons (g 1) (as nil L))))
(assert (= e (as A E2)))
(assert (= (g 1 2) (g 3)))
"

-- quantifiers with patterns: two with the same body keep their own
#guard
  let s := "
(declare-sort U 0)
(declare-fun p (U) Bool) (declare-fun q (U) Bool)
(assert (forall ((x U)) (! (p x) :pattern ((p x)) :qid a)))
(assert (forall ((x U)) (! (p x) :pattern ((q x)) :qid b)))
"
  match nodes s with
  | [a, b] => a != b && a.getChildren.size == 3 && b.getChildren.size == 3
  | _ => false

-- parametric datatypes: instances, nested and mutually recursive ones
-- (numbered as Logos numbers them), inferred and ascribed constructors,
-- generic selectors, testers and updaters; sort constructors
#guard agree "
(declare-datatype Option (par (X) ((none) (some (val X)))))
(declare-datatypes ((P 2) (Q 1)) (
  (par (X Y) ((p0) (p1 (p1a (P Y X)) (p1b (Q X)))))
  (par (Z) ((q0) (q1 (q1a (Q Z)) (q1b (Option Z)) (q1c (P Z Int)))))
))
(declare-datatype Box (par (X) ((box (unbox X)))))
(declare-sort F 2)
(declare-const x (P Bool Int))
(declare-const b (Box Int))
(declare-const f (F Int Bool))
(declare-const g (F Int Bool))
(assert ((_ is p1) x))
(assert ((_ is q1) (p1b x)))
(assert (= (unbox b) 1))
(assert (= b (box 1)))
(assert (= ((_ update unbox) b 2) (box (unbox b))))
(assert (= (val (some 1)) (val (as none (Option Int)))))
(assert ((_ is some) ((as some (Option Bool)) true)))
(assert (= f g))
"

-- a sort has one type, whatever the order in which a block declares and uses it:
-- `(P Int)` is a field's sort and an argument of another's, and so is `U`
#guard ["(f (P Int)) (g (P (P Int))) (h (P U)) (k U)", "(k U) (h (P U)) (g (P (P Int))) (f (P Int))"].all fun fs =>
  [s!"((P 1) (D 0) (U 0)) ((par (X) ((p (x X)))) ((d {fs})) ((a) (b)))",
   s!"((D 0) (U 0) (P 1)) (((d {fs})) ((a) (b)) (par (X) ((p (x X)))))"].all fun block =>
  let ns := nodes s!"(declare-datatypes {block}) (declare-const e D) (declare-const z (P Int))
(assert (= z (f e))) (assert (= z (x (g e)))) (assert (= (f e) (x (g e)))) (assert (= (x (h e)) (k e) a))"
  ns.length == 4 && ns.all (·.checkedType == some .boolean)
-- but it does not contain itself through an argument
#guard nodes "(declare-datatypes ((D 0) (P 1)) (((a) (d (f (P D)))) (par (X) ((p (x X))))))
(declare-const e D) (assert (= e a))" == []

/-! ## Names declared more than once

As in cvc5, a use has one meaning, or is refused; and a definition means what it
does where it is written. (Logos's parser takes the latest declaration that
fits.) -/

private def eq (a b : Node) : Node := .app (.kind .EQUAL) #[a, b]
private def c (T : TypeNode) : Node := .var "c" T
private def int (n : Int) : Node := .const (.integer n)
private def real (n : Int) : Node := .const (.rational n)

-- an ascription tells which constant is meant
#guard nodes "
(declare-const c Int) (declare-const c Real) (declare-const c Bool)
(assert (= (as c Int) 1)) (assert (= (as c Real) 1.0)) (assert (as c Bool))
(assert (forall ((c Bool)) c))
" == [eq (c .integer) (int 1), eq (c .real) (real 1), c .boolean,
  .app (.kind .FORALL) #[.app (.kind .BOUND_VAR_LIST) #[.boundVar "c" .boolean], .boundVar "c" .boolean]]
#guard nodes "(declare-const c Int) (declare-const c Real) (assert (= c 1))" == []
#guard nodes "(declare-datatype E ((A) (B))) (declare-datatype F ((A) (C))) (assert (= A A))" == []

-- a numeral is an integer where a function takes one, whichever is declared last
#guard ["(declare-fun f (Int) Int) (declare-fun f (Real) Int)",
    "(declare-fun f (Real) Int) (declare-fun f (Int) Int)"].all fun ds =>
  let f (T : TypeNode) (a : Node) : Node := .app (.node .APPLY_UF (.var "f" (.function T .integer))) #[a]
  nodes (ds ++ "(assert (= (f 5) (f 5.0)))") == [eq (f .integer (int 5)) (f .real (real 5))]

-- a later declaration does not change a definition before it
#guard nodes "
(declare-const c Int) (define-fun p ((x Int)) Bool (= x c)) (declare-const c Real) (assert (p 1))
" == [eq (int 1) (c .integer)]
#guard nodes "(define-fun p ((x Int)) Bool (= x y)) (declare-const y Int) (assert (p 1))" == []

-- refused: a declaration given twice, a second definition, a definition that
-- uses itself, a sort declared later, and instances without end
#guard ["(declare-const c Int) (declare-const c Int)",
    "(declare-fun f (Int) Int) (declare-fun f (Int) Real)",
    "(declare-const c Int) (define-fun c () Real 1.0)",
    "(define-fun f ((x Int)) Int 1) (define-fun f ((x Bool)) Int 1)",
    "(define-fun f ((x Int)) Int 1) (declare-fun f (Bool) Int)",
    "(declare-fun f (Int) Int) (define-fun f ((x Int)) Int (f x))",
    "(declare-datatype A (par (X) ((a (f (B X)))))) (declare-datatype B (par (X) ((b (g (A X))) (z))))
     (declare-const x (A Int))",
    "(declare-datatype A (par (X) ((a (f (A (A X)))) (n)))) (declare-const x (A Int))"].all fun s =>
  readScript s matches .error _

-- a definition is read once for the same arguments and enclosing quantifier: these
-- 40, each using the one before it twice, would not end otherwise
#guard
  let ds := (List.range 40).map fun i => s!"(define-fun f{i + 1} ((x Int)) Int (* (f{i} x) (f{i} x)))"
  (nodes ("(define-fun f0 ((x Int)) Int (+ x 1))" ++ String.join ds ++
    "(assert (forall ((y Int)) (exists ((z Int)) (= (f40 y) (f40 z)))))")).length == 1
-- (the quantifiers tell which variables the body must not capture)
#guard nodes "
(define-fun p ((z Int)) Bool (exists ((x Int)) (= z x)))
(declare-const c Int)
(assert (and (p c) (forall ((x Int)) (and (p c) (p x))) (forall ((y Int)) (p y))))
" == nodes "
(declare-const c Int)
(assert (and (exists ((x Int)) (= c x)) (forall ((x Int)) (and (exists ((x Int)) (= c x)) (exists ((x!1 Int)) (= x x!1))))
  (forall ((y Int)) (exists ((x Int)) (= y x)))))
"

-- a numeral bound by a `let` has the type of the place it is used in
#guard nodes "
(declare-const n Int) (declare-const r Real)
(assert (let ((x 5) (y (- 3))) (let ((x y) (z x)) (and (= n x z) (= r x) (exists ((x Bool)) x)))))
" == nodes "
(declare-const n Int) (declare-const r Real)
(assert (and (= n (- 3) 5) (= r (- 3)) (exists ((x Bool)) x)))
"
