import Telos
import ReaderCheck.Logos

/-! The reader of terms (`Telos/Frontend/Elab.lean`) reads them as Logos's
parser does (`ReaderCheck.check` fails on the first term read otherwise). -/

open Telos Telos.Frontend

/-- The direct reader reads every assertion of the script itself (without
the front end's rewriting of numerals). -/
private def readsAll (script : String) : Bool :=
  match Logos.Sexp.Parser.manySexps!.run script with
  | .ok ss =>
    let inputs := ss.toArray.map fun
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
(assert (= e (as A E2) A))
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
