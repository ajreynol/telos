import Telos.Solver.Theory.LemmaProof
import Telos.Solver.Expr.DType

/-!
# Certificates of the datatypes lemmas

A lemma of the theory of datatypes is valid. `prove id lem` gives an
`EqProof` of `(lem, true)` from no assumptions, by its CPC rule, for the lemmas
the theory sends (`TheoryDatatypes`'s inferences that are lemmas):
- `DATATYPES_SPLIT`, `(or (is-C₁ x) … (is-Cₙ x))`: a static `dt_split`;
- `DATATYPES_PURIFY`, `(= k t)` for `k` the purification skolem of `t`:
  `skolem_intro`;
- `DATATYPES_INST` of a constructor term `t = (C a₁ … aₙ)`, `(= t (C (s₁ k)
  … (sₙ k)))` for `k` the purification skolem of `t`: `skolem_intro`, then for
  each argument congruence and `dt-collapse-selector` (`(sᵢ k) = (sᵢ t) = aᵢ`),
  then congruence;
- `DATATYPES_INST` from a tester, `(=> (is-C x) (= x (C (s₁ x) …)))`: a static
  `dt-inst` under the assumption of the tester, then `scope`;
- `DATATYPES_INST` of a tuple, `(= x (tuple (select₀ x) …))`: a static
  `dt_inst` with `true` in place of the tester;
- `DATATYPES_COLLAPSE_SEL` (a lemma when the selector's type is not a
  datatype), `(=> (= a c) (= (s a) r))` for a constructor term `c`: under the
  assumption, congruence and `dt-collapse-selector`, then `scope`.

The implications are proven under their assumption, then closed by `scope`
(`LemmaProof.implies`, `Telos/Solver/Theory/LemmaProof.lean`).

cvc5 proves these lemmas as its inference manager sends them, with proofs on;
these certificates are telos's own, by the same CPC rules.
-/

namespace Telos.Solver.Datatypes.LemmaProof

open _root_.Telos.Solver.LemmaProof

/-- A proof of `(= (sⱼ t) aⱼ)`, for `sⱼ` the selector of the argument `j` of the
constructor term `t = (C a₁ … aₙ)`. -/
def collapse (T : TypeNode) (i j : Nat) (t a : Node) : Option EqProof :=
  EqProof.ofRw <$> byDtRewrite .collapseSelector (DType.mkSel T i j t) a

/-- A constructor split, checked on the datatype declaration and the nodes. -/
def split (x lem : Node) : Option EqProof := do
  let some (.datatype s d) := DType.dtType? x | none
  if he : lem = DtTester.split s d x then
    if h : DtTester.splitOk s d x lem = true then
      some (.symm (.ofStatic (.dtSplit s d x) Node.mkTrue lem ⟨rfl, he, h⟩))
    else none
  else none

/-- The equivalence of a tester and its constructor instantiation. -/
def testerInst (h conc : Node) : Option EqProof := do
  let .app (.node .APPLY_TESTER (.const (.dtCons (.datatype s d) i))) #[t] := h | none
  if hr : conc = DtTester.rhs true s d i t then
    if hok : DtTester.Check true s d i t (DtTester.lhs s d i t) conc then
      some (.ofStatic (.dtTester true s d i t) (DtTester.lhs s d i t) conc ⟨rfl, hr, hok⟩)
    else none
  else none

/-- **A proof of `(lem, true)`** from no assumptions, for the lemma `lem` sent
with the identifier `id`. -/
def prove (id : String) (lem : Node) : Option EqProof := do
  match id, lem with
  | "DATATYPES_SPLIT", .app (.kind .OR) ls =>
    let (_, x) ← DType.isTester? (← ls[0]?)
    split x lem
  | "DATATYPES_PURIFY", .app (.kind .EQUAL) #[k, t] =>
    if k != Node.mkPurifySkolem t then none
    some (.eqTrue (EqProof.purify t))
  | "DATATYPES_INST", .app (.kind .EQUAL) #[t, r] =>
    -- a tuple and the tuple of its fields: `dt_inst`, with no tester
    if let some T := DType.dtType? t then
      if DType.isTupleType T && (DType.consApp? t).isNone then
        if h : DtRewrite.check (.tupleInst t) Node.mkTrue lem = true then
          return .symm (.ofStatic (.dtRewrite (.tupleInst t)) Node.mkTrue lem h)
        else none
    -- `t` is a constructor term, `r` its instantiation with its skolem
    let (T, i, as) ← DType.consApp? t
    let (T', i', ss) ← DType.consApp? r
    if T != T' || i != i' || as.size != ss.size || as.size == 0 then none
    let k := Node.mkPurifySkolem t
    let pk : EqProof := EqProof.purify t
    let mut args : Array (Option EqProof) := #[]
    for j in [0:as.size] do
      let s := ss[j]!
      -- (an internal fact may have the selectors of the term itself)
      if s == DType.mkSel T i j t then
        args := args.push (some (← collapse T i j t as[j]!))
        continue
      if s == as[j]! then
        args := args.push none
        continue
      if s != DType.mkSel T i j k then none
      -- `(sⱼ k) = (sⱼ t) = aⱼ`
      args := args.push (some (.trans (.congAt s #[some pk]) (← collapse T i j t as[j]!)))
    some (.eqTrue (.symm (.congAt r args)))
  | "DATATYPES_INST", .app (.kind .IMPLIES) #[h, conc] =>
    -- `(= h conc)` by `dt-inst`, and `h`
    let v ← testerInst h conc
    implies h conc (.fromTrue (.trans (.symm v) (.assume 0)))
  | "DATATYPES_COLLAPSE_SEL", .app (.kind .IMPLIES) #[h@(.app (.kind .EQUAL) #[_, c]), conc@(.app (.kind .EQUAL) #[s, r])] =>
    let (T, i, j, _) ← DType.selApp? s
    let (_, ci, cs) ← DType.consApp? c
    if ci != i || cs[j]? != some r then none
    implies h conc (.trans (.congAt s #[some (.assume 0)]) (← collapse T i j c r))
  | _, _ => none

end Telos.Solver.Datatypes.LemmaProof
