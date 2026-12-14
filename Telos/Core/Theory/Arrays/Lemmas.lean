import Telos.Core.Node.SmtTypeFast
import Telos.Core.Theory.Quantifiers.FreeVars

/-!
# The lemmas of the theory of arrays

The lemmas of CPC's arrays rules, built on nodes: the read over a write
(`arrays_read_over_write`, from `(not (= i j))`), its contrapositive
(`arrays_read_over_write_contra`), the read at the written index
(`arrays_read_over_write_1`), and extensionality (`arrays_ext`, from
`(not (= a b))`, at the skolem `(@array_deq_diff a b)`).

A static step proves each (`StaticProc.arraysRow`, `arraysRow1`, `arraysExt`):
the side conditions below are decided on the nodes, and Logos's checker does not
run; `verification/TelosProofs/Core/Theory/Arrays/Lemmas.lean` proves that the
CPC commands the step stands for are accepted.
-/

namespace Telos.ArraysLemma

open Node

def select (a i : Node) : Node := mkNode .SELECT #[a, i]
def store (a i e : Node) : Node := mkNode .STORE #[a, i, e]

/-- `(@array_deq_diff a b)`, the index at which two disequal arrays differ. -/
def diff (a b : Node) : Node := .skolem .ARRAY_DEQ_DIFF #[a, b]

/-- The premise of the read over a write of `(store a i e)` at `j`:
`(not (= i j))`, or for its contrapositive `(not (= (select (store a i e) j)
(select a j)))`. -/
def rowHyp (contra : Bool) (a i e j : Node) : Node :=
  if contra then notNode (eqNode (select (store a i e) j) (select a j)) else notNode (eqNode i j)

/-- Its conclusion: `(= (select (store a i e) j) (select a j))`, or `(= j i)`. -/
def rowConc (contra : Bool) (a i e j : Node) : Node :=
  if contra then eqNode j i else eqNode (select (store a i e) j) (select a j)

def row (contra : Bool) (a i e j : Node) : Node :=
  mkNode .IMPLIES #[rowHyp contra a i e j, rowConc contra a i e j]

/-- What the proof of `row` needs of its terms. -/
def rowOk (contra : Bool) (a i e j : Node) : Bool :=
  decide ((rowHyp contra a i e j).smtTypeF = .Bool) &&
    decide ((rowConc contra a i e j).smtTypeF = .Bool) &&
    decide (a.smtTypeF ≠ .None) && decide (i.smtTypeF ≠ .None) && decide (j.smtTypeF ≠ .None) &&
    decide ((select (store a i e) j).smtTypeF ≠ .None) &&
    QuantFreeVars.closed (rowHyp contra a i e j)

def extHyp (a b : Node) : Node := notNode (eqNode a b)

def extConc (a b : Node) : Node :=
  notNode (eqNode (select a (diff a b)) (select b (diff a b)))

def ext (a b : Node) : Node := mkNode .IMPLIES #[extHyp a b, extConc a b]

def extOk (a b : Node) : Bool :=
  decide ((extHyp a b).smtTypeF = .Bool) && decide ((extConc a b).smtTypeF = .Bool) &&
    QuantFreeVars.closed (extHyp a b)

/-- `(= (select (store a i e) i) e)`. -/
def row1 (a i e : Node) : Node := eqNode (select (store a i e) i) e

def row1Ok (a i e : Node) : Bool :=
  decide ((row1 a i e).smtTypeF = .Bool) && decide (i.smtTypeF ≠ .None) &&
    decide ((select (store a i e) i).smtTypeF ≠ .None)

end Telos.ArraysLemma
