import Telos

/-! The reader of terms (`Telos/Frontend/Elab.lean`): Logos's parser, with
telos's builder of CPC terms, read back as nodes. -/

open Telos Telos.Frontend

/-- The reader's results for the assertions of a script, as read (without the
front end's rewriting of numerals). -/
private def reads (script : String) : Option (Array (Except String Node)) :=
  match Logos.Sexp.Parser.manySexps!.run script with
  | .ok ss =>
    let inputs := ss.toArray.map fun
      | .expr [.atom "assert", t] => Elab.Input.term t
      | s => .cmd s
    -- (a declared constant is read too)
    let read : Elab.Input → Bool
      | .term _ | .cmd (.expr [.atom "declare-fun", _, _, _]) => true
      | .cmd (.expr [.atom "declare-const", _, ty]) => ty != .atom "Type"
      | _ => false
    let asserted := (inputs.filter read).map fun | .term _ => true | _ => false
    (Elab.run inputs).toOption.map fun rs => ((rs.zip asserted).filter (·.2)).map (·.1)
  | .error _ => none

/-- Every assertion of the script is read. -/
private def readsAll (script : String) : Bool :=
  (reads script).any (·.all (·.toOption.isSome))

/-- The assertions of the script, printed, or why each was not read. -/
private def printed (script : String) : List String :=
  match reads script with
  | some rs => rs.toList.map fun | .ok n => toString n | .error e => s!"error: {e}"
  | none => ["the script is not read"]

private def nodes (script : String) : List Node :=
  match readScript script with
  | .ok sc => sc.assertions.filterMap (·.node.toOption)
  | .error _ => []

-- operators: arities, overloads of `-`, chains, indexed forms (also flat and
-- curried), literals, `let`, `define-fun`, `as`
#guard readsAll "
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

-- `let` is SMT-LIB's: parallel, and its names shadow
#guard printed "
(declare-const x Int) (declare-const y Int)
(assert (let ((x y) (y x)) (> x y)))
" == ["(> y x)"]

-- datatypes, testers, updaters, ascription; overloaded functions
#guard readsAll "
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

-- An overloaded symbol is not read as a partial application, which SMT-LIB
-- does not have: `(I r)` is the unary `I`, `(cons 0)` the constructor.
#guard printed "
(declare-fun I (Int) Int) (declare-fun I (Int Int) Int) (declare-const r Int)
(assert (= r (I r) (I r r)))
" == ["(and (= r (I r)) (= (I r) (I r r)))"]
#guard
  let s := "
(declare-datatypes ((Enum 0)) (((cons (val Int)) (On_Ground) (None))))
(declare-fun cons (Int Int) Int)
(declare-fun cons (Enum) Bool)
(declare-fun cons (Bool) Int)
(assert (cons (cons 0)))
"
  match reads s with
  | some #[.ok (.app (.node .APPLY_UF _) #[.app (.node .APPLY_CONSTRUCTOR _) _])] => true
  | _ => false

-- Sorts have a namespace of their own: a bound variable does not hide a sort.
#guard readsAll "
(declare-sort b 0)
(declare-fun t (b) Bool)
(assert (forall ((b Int)) (forall ((x b)) (t x))))
"

-- Mixed arithmetic, which CPC does not type, in a connective.
#guard printed "
(declare-fun x () Int) (declare-fun x1 () Real)
(assert (and (> x x1) (> x1 x)))
" == ["(and (> x x1) (> x1 x))"]

-- quantifiers with patterns: two with the same body keep their own
#guard
  let s := "
(declare-sort U 0)
(declare-fun p (U) Bool) (declare-fun q (U) Bool)
(assert (forall ((x U)) (! (p x) :pattern ((p x)) :qid a)))
(assert (forall ((x U)) (! (p x) :pattern ((q x)) :qid b)))
(assert (forall ((x U)) (p x)))
"
  match nodes s with
  | [a, b, c] => a != b && a.getChildren.size == 3 && b.getChildren.size == 3 &&
      c.getChildren.size == 2
  | _ => false
#guard
  let s := "
(declare-sort U 0)
(declare-fun p (U) Bool)
(assert (forall ((x U)) (! (p x) :pattern ((p x)) :no-pattern (p x) :qid a)))
"
  match nodes s with
  | [.app _ #[_, _, .app (.kind .INST_PATTERN_LIST) #[.app (.kind .INST_PATTERN) #[_],
      .app (.kind .INST_NO_PATTERN) #[_], .app (.kind .INST_ATTRIBUTE) #[_, _]]]] => true
  | _ => false
-- An attribute telos does not read, or patterns elsewhere than on a
-- quantifier's body, are an error of the term; `:named` is read as its term.
#guard
  let r := printed "
(declare-sort U 0) (declare-fun p (U) Bool) (declare-const a U)
(assert (forall ((x U)) (! (p x) :unknown 1)))
(assert (! (p a) :pattern ((p a))))
(assert (! (p a) :named n))
"
  match r with
  | [e₁, e₂, n] => e₁.startsWith "error: unsupported attribute" &&
      e₂.startsWith "error: unsupported annotation" && n == "(p a)"
  | _ => false

-- parametric datatypes: instances, nested and mutually recursive ones,
-- inferred and ascribed constructors, generic selectors, testers and updaters;
-- sort constructors
#guard readsAll "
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

-- An error in a declaration fails the script; in a term, only the term.
#guard (reads "(declare-const x V) (assert true)").isNone
#guard match reads "(declare-const x Int) (assert (> x y)) (assert (> x 0))" with
  | some #[.error _, .ok _] => true
  | _ => false
