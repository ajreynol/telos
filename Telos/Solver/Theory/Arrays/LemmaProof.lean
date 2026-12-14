import Telos.Solver.Theory.LemmaProof

/-!
# Certificates of the arrays lemmas

A lemma of the theory of arrays is valid. `prove id lem` gives an `EqProof` of
`(lem, true)` from no assumptions, for the lemmas the theory sends
(`Telos/Solver/Theory/Arrays/TheoryArrays.lean`), each an implication from its explanation:
- `ARRAYS_READ_OVER_WRITE`, `(=> (not (= i j)) (= (select (store a i e) j)
  (select a j)))`: under the assumption, `arrays_read_over_write` of the read,
  then `scope`;
- `ARRAYS_EXT`, `(=> (not (= a b)) (not (= (select a k) (select b k))))` for
  `k` the skolem `(@array_deq_diff a b)`: under the assumption, `arrays_ext`,
  then `scope`.

Each is a static step on the nodes (`StaticProc.arraysRow`, `arraysExt`,
`ArraysLemma`): its side conditions are decided here, and Logos's checker does
not run. A lemma without one is not certified, and a refutation that needs it
leaves the answer `unknown`.

cvc5 proves these lemmas as its inference manager sends them, with proofs on;
these certificates are telos's own, by the same CPC rules.
-/

namespace Telos.Solver.Arrays.LemmaProof

/-- The rules of the lemmas from a premise. -/
inductive Rule where
  /-- `arrays_read_over_write`. -/
  | row
  /-- `arrays_read_over_write_contra`. -/
  | rowContra
  /-- `arrays_ext`. -/
  | ext

/-- `((=> h conc), true)` by the static step of the rule `r` from the premise
`h`, when `(=> h conc)` is its lemma. -/
def underRule (h conc : Node) (r : Rule) : Option EqProof := do
  let L := Node.mkNode .IMPLIES #[h, conc]
  match r with
  | .row | .rowContra =>
    let contra := r matches .rowContra
    -- the read over the write: the conclusion's left side, or the premise's
    let read ← match contra, conc, h with
      | false, .app (.kind .EQUAL) #[S, _], _ => some S
      | true, _, .app (.kind .NOT) #[.app (.kind .EQUAL) #[S, _]] => some S
      | _, _, _ => none
    let .app (.kind .SELECT) #[.app (.kind .STORE) #[a, i, e], j] := read | none
    if hL : L = ArraysLemma.row contra a i e j then
      if hok : ArraysLemma.rowOk contra a i e j = true then
        return .symm (.ofStatic (.arraysRow contra a i e j) Node.mkTrue L ⟨rfl, hL, hok⟩)
    none
  | .ext =>
    let .app (.kind .NOT) #[.app (.kind .EQUAL) #[a, b]] := h | none
    if hL : L = ArraysLemma.ext a b then
      if hok : ArraysLemma.extOk a b = true then
        return .symm (.ofStatic (.arraysExt a b) Node.mkTrue L ⟨rfl, hL, hok⟩)
    none

/-- What `(= (select (store a i e) i) e)` gives as an assumption, by the static
step of `arrays_read_over_write_1`. -/
def row1 (conc : Node) : Option EqProof := do
  let .app (.kind .EQUAL) #[.app (.kind .SELECT) #[.app (.kind .STORE) #[a, i, e], _], _] := conc | none
  if hL : conc = ArraysLemma.row1 a i e then
    if hok : ArraysLemma.row1Ok a i e = true then
      return .fromTrue (.symm (.ofStatic (.arraysRow1 a i e) Node.mkTrue conc ⟨rfl, hL, hok⟩))
  none

/-- Check a proof of `(lem, true)`. -/
def checked (lem : Node) (p : EqProof) : Option EqProof :=
  if EqProof.check #[] p == some (lem, Node.mkTrue) then some p else none

/-- **A proof of `(lem, true)`** from no assumptions, for the lemma `lem` sent
with the identifier `id`. -/
def prove (id : String) (lem : Node) : Option EqProof := do
  let .app (.kind .IMPLIES) #[h, conc] := lem | none
  match id with
  | "ARRAYS_READ_OVER_WRITE" => checked lem (← underRule h conc .row)
  | "ARRAYS_EXT" => checked lem (← underRule h conc .ext)
  | _ => none

end Telos.Solver.Arrays.LemmaProof
