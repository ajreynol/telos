import Telos.Solver.Theory.TheoryEngine

open Telos Telos.Solver

/-! `rewriteClause` relates a literal of an arithmetic lemma as the theory
stated it to the literal of its rewrite, also when the rewrite turns a negated
atom into an atom: over the integers, `(not (>= (+ y (* -1 x)) 0))` is
`(>= (+ x (* -1 y)) 1)`, which the rewriter gives as the rewrite of the atom
`(>= (+ y (* -1 x)) 0)`, negated. The clause and its certificate check. -/

private def x : Node := .var "x" .integer
private def y : Node := .var "y" .integer

/-- `(>= (+ a (* -1 b)) c)`. -/
private def geq (a b : Node) (c : Int) : Node :=
  Node.mkNode .GEQ #[Node.mkNode .ADD #[a, Node.mkNode .MULT #[.const (.integer (-1)), b]], .const (.integer c)]

private def checks (lit lit₀ : Node) : Bool :=
  match rewriteClause lit lit₀ with
  | some (c, j) => c == #[lit, negate lit₀] && j.check #[] c
  | none => false

-- (the rewriter's orientation, which the cases below rely on)
#guard Telos.rewrite (geq y x 0) == Node.notNode (geq x y 1)

-- the same polarity
#guard checks (geq x y 0) (geq x y 0)
-- the atom, from the negation the theory stated
#guard checks (geq x y 1) (Node.notNode (geq y x 0))
-- the negated atom, from the atom the theory stated
#guard checks (Node.notNode (geq x y 1)) (geq y x 0)
-- not related
#guard !checks (geq x y 1) (geq y x 0)
