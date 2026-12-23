import Telos.Solver.Theory.LemmaProof

/-!
# Building a proof from known facts

cvc5's `TheoryProofStepBuffer` (`src/theory/theory_proof_step_buffer.cpp`): a
proof built step by step from facts already known, each fact known with its
certificate (`EqProof`) from the assumptions of the proof. An `EqProof` from the
known facts gives one more (`eqFact`, `litFact`): its references to known facts
(`EqProof.assume`) are replaced by their certificates (`substFacts`). A static lemma applied to known facts
gives another fact by modus ponens (`lemmaFact`). The strings
solver builds proofs this way in
`Telos/Solver/Theory/Strings/InferProofCons.lean`.
-/

namespace Telos.Solver.ProofStepBuffer

open LemmaProof (rwEq)

/-- The facts known in a proof under construction: each formula with its
certificate (a proof of what it gives as an assumption, `EqProof.assumptionEq`,
from the assumptions of the proof). -/
structure Known where
  A : Array Node := #[]
  pf : Array EqProof := #[]
  /-- Substitutions replace the larger terms first (a premise about a term that
  another premise rewrites inside). -/
  largest : Bool := false
  /-- The main equality of an inference is not substituted by premises that
  define a variable, which also rewrite it inside the terms of skolems. -/
  keepVars : Bool := false
  /-- With `largest`, the size of an equality is that of the side it replaces
  (rather than of its larger side). -/
  byReplaced : Bool := false
  /-- An equality of a skolem and a term that is not a concatenation replaces the
  term, not the skolem: another premise may rewrite inside the term. -/
  toSkolem : Bool := false
  /-- The terms substituted and rewritten so far, by the equalities used
  (`InferProofCons.substRw`). -/
  substs : Std.HashMap (Array Nat × Key) (Node × Option EqProof) := {}
  deriving Inhabited

abbrev M := StateT Known (ExceptT String RwS)

/-- Run `act` from the known facts `k`. -/
def M.runC {α : Type} (act : M α) (k : Known) : RwS (Except String (α × Known)) :=
  (act.run k).run

/-- Record a fact `F` with its certificate `p`: its index among the known facts. -/
def known (F : Node) (p : EqProof) : M Nat :=
  modifyGet fun k =>
    (k.A.size, { k with A := k.A.push F, pf := k.pf.push p })

/-- The certificate of the known fact `i`. -/
def proofOf (i : Nat) : M EqProof := do
  let some p := (← get).pf[i]? | throw "a fact out of range"
  return p

/-- `q`, a proof from the known facts `A` (as assumptions), with each of them
replaced by its certificate `pf`: a proof from the assumptions of the proof. A
congruence below a known fact (`EqProof.cong`) is at its term instead. -/
partial def substFacts (A : Array Node) (pf : Array EqProof) : EqProof → EqProof
  | .assume i => pf[i]?.getD (.assume i)
  | .symm p => .symm (substFacts A pf p)
  | .trans p q => .trans (substFacts A pf p) (substFacts A pf q)
  | .cong src args =>
    let args := args.map (·.map (substFacts A pf))
    match A[src.root]?.bind (EqProof.follow · src.path) with
    | some t => .congAt t args
    | none => .cong src args
  | .eqTrue p => .eqTrue (substFacts A pf p)
  | .fromTrue p => .fromTrue (substFacts A pf p)
  | .andElim i p => .andElim i (substFacts A pf p)
  | .orElim k p qs => .orElim k (substFacts A pf p) (qs.map (substFacts A pf))
  | .congAt t args => .congAt t (args.map (·.map (substFacts A pf)))
  | .multAbs plan qs => .multAbs plan (qs.map (substFacts A pf))
  -- (closed: `implies` is checked under its own assumption)
  | p => p

/-- A proof of `(F, true)` from one of what `F` gives as an assumption
(`EqProof.assumptionEq`). -/
def toTrue (F : Node) (p : EqProof) : EqProof :=
  match F with
  | .app (.kind .EQUAL) #[_, _] => .eqTrue p
  | .app (.kind .NOT) #[_] => .trans (.congAt F #[some p]) (.rw (Node.notNode Node.mkFalse))
  | _ => p

/-- Modus ponens: a proof of `(X, true)` from one of `(L, true)` for
`L = (=> F X)`, and one of what `F` gives as an assumption. Congruence gives
`((=> true X), true)`, which has the rewrite of `X`. -/
def mp (L : Node) (pL pF : EqProof) : M (Node × EqProof) := do
  let .app (.kind .IMPLIES) #[F, X] := L | throw "modus ponens on a non-implication"
  let t := Node.mkNode .IMPLIES #[Node.mkTrue, X]
  if (← rewriteC t) != (← rewriteC X) then throw "modus ponens that the rewriter does not undo"
  let q : EqProof := .trans (.symm (.congAt L #[some (toTrue F pF), none])) pL
  return (X, .trans (.trans (← rwEq X) (.symm (← rwEq t))) q)

/-- The conclusion `C` of a lemma `L = (=> F₁ (=> F₂ … C))`, with a proof `pL` of
`(L, true)`, from the known facts `prems` (`F₁`, `F₂`, …): it becomes known. -/
def lemmaFact (L : Node) (pL : EqProof) (prems : List Nat) : M (Node × Nat) := do
  let mut cur := (L, pL)
  for i in prems do
    cur ← mp cur.1 cur.2 (← proofOf i)
  return (cur.1, ← known cur.1 (.fromTrue cur.2))

/-- A proof from the known facts: its conclusion `(a, b)` becomes the known
fact `(= a b)`. -/
def eqFact (q : EqProof) : M (Node × Node × Nat) := do
  let k ← get
  let some (a, b) := EqProof.check k.A q | throw "a step that does not check"
  return (a, b, ← known (Node.eqNode a b) (substFacts k.A k.pf q))

/-- The literal of a proof from the known facts: `F` for `(F, true)`, `(not x)`
for `(x, false)`, `(= a b)` otherwise. -/
def litFact (q : EqProof) : M (Node × Nat) := do
  let k ← get
  let some (a, b) := EqProof.check k.A q | throw "a step that does not check"
  let p := substFacts k.A k.pf q
  if b == Node.mkTrue then return (a, ← known a (.fromTrue p))
  if b == Node.mkFalse then
    let n := Node.notNode a
    return (n, ← known n p)
  let n := Node.eqNode a b
  return (n, ← known n p)

/-- What the known fact `i` gives as an assumption, as a proof of `(F, true)` or
`(x, false)` for its atom `x`. -/
def atomProof (F : Node) (i : Nat) : EqProof :=
  match F with
  | .app (.kind .EQUAL) #[_, _] => .eqTrue (.assume i)
  | _ => .assume i

/-! ## Boolean steps on nodes

The CPC rules `and_elim`, `not_or_elim`, `not_not_elim`, `true_elim` and
`refl`, as certificates on the nodes: no run of Logos. -/

/-- The conjunct `k` of the known conjunction `j` (`and_elim`). -/
def andElim (k j : Nat) : M (Node × Nat) := do
  let some (.app (.kind .AND) cs) := (← get).A[j]? | throw "and_elim of a non-conjunction"
  if cs.size < 2 then throw "and_elim of a conjunction of fewer than two"
  litFact (.andElim k (.assume j))

/-- A proof of `(d, false)` for the disjunct `k` of `(or ds)`, from a proof `p`
of `((or ds), false)`: De Morgan's law (`StaticProc.deMorgan`) splits off the
first disjunct, in turn. -/
def notOrElimProof : List Node → Nat → EqProof → Option EqProof
  | a :: b :: cs, k, p => do
    let n := DeMorgan.lhs false a b cs
    let m := DeMorgan.rhs false a b cs
    if h : DeMorgan.BoolArgs a b cs then
      -- `((not (or a b cs)), true)`, then `((and (not a) (not rest)), true)`
      let nt : EqProof := .trans (.congAt n #[some p]) (.rw (Node.notNode Node.mkFalse))
      let q : EqProof := .trans (.symm (.ofStatic (.deMorgan false a b cs) n m ⟨rfl, rfl, h⟩)) nt
      match k with
      | 0 => some (.fromTrue (.andElim 0 q))
      | k + 1 =>
        if cs.isEmpty then if k == 0 then some (.fromTrue (.andElim 1 q)) else none
        else notOrElimProof (b :: cs) k (.fromTrue (.andElim 1 q))
    else none
  | _, _, _ => none

/-- The negation of the disjunct `k` of the known `(not (or ds))`
(`not_or_elim`). -/
def notOrElim (k j : Nat) : M (Node × Nat) := do
  let some (.app (.kind .NOT) #[.app (.kind .OR) ds]) := (← get).A[j]? | throw "not_or_elim of another form"
  let some q := notOrElimProof ds.toList k (.assume j) | throw "not_or_elim without a proof"
  litFact q

/-- `x` from the known `(not (not x))` (`not_not_elim`): the rewriter removes
the double negation. -/
def notNotElim (j : Nat) : M (Node × Nat) := do
  let some nn@(.app (.kind .NOT) #[.app (.kind .NOT) #[x]]) := (← get).A[j]? | throw "not_not_elim of another form"
  if (← rewriteC nn) != (← rewriteC x) then throw "a double negation the rewriter does not remove"
  -- `(nn, true)` from `((not x), false)`, then `(x, true)`
  let t : EqProof := .trans (.congAt nn #[some (.assume j)]) (.rw (Node.notNode Node.mkFalse))
  litFact (.trans (.trans (← rwEq x) (.symm (← rwEq nn))) t)

/-- `F` from the known `(= F true)` (`true_elim`). -/
def trueElim (j : Nat) : M (Node × Nat) := do
  let some (.app (.kind .EQUAL) #[_, .const (.boolean true)]) := (← get).A[j]? | throw "true_elim of another form"
  litFact (.assume j)

/-- `(= t t)` (`refl`). -/
def refl (t : Node) : M (Node × Nat) := do
  let (a, b, i) ← eqFact (.trans (.rw t) (.symm (.rw t)))
  return (Node.eqNode a b, i)

end Telos.Solver.ProofStepBuffer
