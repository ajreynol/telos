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

The proofs are checked when they are made (`EqProof.check`, and Logos's checker
for their CPC steps); a lemma without one is not certified, and a refutation
that needs it leaves the answer `unknown`.

cvc5 proves these lemmas as its inference manager sends them, with proofs on;
these certificates are telos's own, by the same CPC rules.
-/

open Eo

namespace Telos.Solver.Arrays.LemmaProof

open Proof

/-- `(=> h conc)` by one step of the rule `r` with the arguments `args` from the
assumption `h`, closed by `scope`. -/
def underRule (h conc : Node) (r : CRule) (args : List Node) : Option EqProof :=
  let act : EmitM Unit := do
    let p ← push ⟨.refl, [.node h], [], .assume⟩
    let c ← push ⟨r, args.map .node, [p], .step⟩
    let _ ← push ⟨.scope, [], [c], .pop⟩
  match act.run {} with
  | .ok ((), st) => some (.valid (.app (.kind .IMPLIES) #[h, conc]) (toCmds st.steps))
  | .error _ => none

/-- Check a proof of `(lem, true)`. -/
def checked (lem : Node) (p : EqProof) : Option EqProof :=
  if EqProof.check #[] p == some (lem, Node.mkTrue) then some p else none

/-- **A proof of `(lem, true)`** from no assumptions, for the lemma `lem` sent
with the identifier `id`. -/
def prove (id : String) (lem : Node) : Option EqProof := do
  let .app (.kind .IMPLIES) #[h, conc] := lem | none
  match id, conc with
  | "ARRAYS_READ_OVER_WRITE", .app (.kind .EQUAL) #[aj, _] =>
    checked lem (← underRule h conc .arrays_read_over_write [aj])
  | "ARRAYS_EXT", _ => checked lem (← underRule h conc .arrays_ext [])
  | _, _ => none

end Telos.Solver.Arrays.LemmaProof
