import Telos.Solver.Prop.PropEngine

/-!
# Congruence proofs of bit-vector divisions

For proof export, try an EUF abstraction of the input. Unsigned division,
remainder, and negation become uninterpreted functions of their operands.
Reuse comparison circuits from the original SAT certificate when congruence
alone is insufficient. Restore and check the certificate against the original
assertions before using it.
-/

namespace Telos.Frontend.BvCongruence

open Solver

private structure Projection where
  projected : Std.HashMap Key Node := {}
  opaqueTerms : Std.HashMap Key Node := {}
  operators : Std.HashMap Key Kind := {}
  hasDivision : Bool := false

private def opaqueTerm (n : Node) (t : TypeNode) : StateM Projection Node := do
  let v := Node.mkVar s!"v{(← get).opaqueTerms.size}" t
  modify fun s => { s with opaqueTerms := s.opaqueTerms.insert ⟨v⟩ n }
  return v

private def isDivision (k : Kind) : Bool := k == .BITVECTOR_UDIV || k == .BITVECTOR_UREM

private partial def word (n : Node) (width : Nat) : StateM Projection Node := do
  if let some a := (← get).projected.get? ⟨n⟩ then return a
  let sort := TypeNode.sort width
  let a ← match n with
    | .app (.kind k) cs =>
      if isDivision k || k == .BITVECTOR_NEG then do
        let name := match k with
          | .BITVECTOR_UDIV => "udiv"
          | .BITVECTOR_UREM => "urem"
          | _ => "neg"
        let type := cs.foldl (fun t _ => TypeNode.function sort t) sort
        let f := Node.mkVar name type
        modify fun s => {
          s with
          operators := s.operators.insert ⟨f⟩ k
          hasDivision := s.hasDivision || isDivision k }
        return .app (.node .APPLY_UF f) (← cs.mapM (word · width))
      else opaqueTerm n sort
    | _ => opaqueTerm n sort
  modify fun s => { s with projected := s.projected.insert ⟨n⟩ a }
  return a

private partial def formula (n : Node) : StateM Projection Node := do
  if let some a := (← get).projected.get? ⟨n⟩ then return a
  let a ←
    if Cnf.isConnective n then do
      let .app op cs := n | opaqueTerm n .boolean
      return .app op (← cs.mapM formula)
    else match n with
      | .const (.boolean _) => pure n
      | .app (.kind .EQUAL) #[x, y] => do
        if let some w := Bv.BitBlast.width? x then
          return Node.eqNode (← word x w) (← word y w)
        opaqueTerm n .boolean
      | _ => opaqueTerm n .boolean
  modify fun s => { s with projected := s.projected.insert ⟨n⟩ a }
  return a

private partial def restore (proj : Projection) (n : Node) : Option Node := do
  match n with
  | .var .. => proj.opaqueTerms.get? ⟨n⟩
  | .const (.boolean _) => some n
  | .app (.node .APPLY_UF f) cs => do
    let k ← proj.operators.get? ⟨f⟩
    return Node.mkNode k (← cs.mapM (restore proj))
  | .app (.kind k) cs => return Node.mkNode k (← cs.mapM (restore proj))
  | _ => none

/-- Keep only the equality rules that commute with restoring original terms.
In particular, a rewrite of an abstract term does not give a usable step. -/
private partial def restoreEq (proj : Projection) : EqProof → Option EqProof
  | .assume i => some (.assume i)
  | .symm p => return .symm (← restoreEq proj p)
  | .trans p q => return .trans (← restoreEq proj p) (← restoreEq proj q)
  | .cong src args => return .cong src (← args.mapM (·.mapM (restoreEq proj)))
  | .congAt t args => return .congAt (← restore proj t) (← args.mapM (·.mapM (restoreEq proj)))
  | .eqTrue p => return .eqTrue (← restoreEq proj p)
  | .fromTrue p => return .fromTrue (← restoreEq proj p)
  | .andElim i p => return .andElim i (← restoreEq proj p)
  | .orElim i p qs => return .orElim i (← restoreEq proj p) (← qs.mapM (restoreEq proj))
  | _ => none

private def restoreClause (proj : Projection) (inputCount : Nat) (links : Array Nat)
    (clause : SatProof.Clause × SatProof.Just) :
    Option (SatProof.Clause × SatProof.Just) := do
  let lits ← clause.1.mapM (restore proj)
  match clause.2 with
  | .input i =>
    if i < inputCount then return (lits, .input i)
    return (lits, .bv (← links[i - inputCount]?))
  | .defn n => return (lits, .defn (← restore proj n))
  | .theory a p => return (lits, .theory (← a.mapM (restore proj)) (← restoreEq proj p))
  | _ => none

private def solve (inputs : List Node) : Option SatProof.Cert := do
  let config : Config :=
    { theories := [.THEORY_BUILTIN, .THEORY_BOOL, .THEORY_UF], satMode := true, events := false }
  let (result, state) := ((propSolve inputs).run config).run {}
  let .unsat := result | none
  let state := (explainLevelZero.run config |>.run state).2
  buildCert state

private def liftCert (inputs : Array Node) (proj : Projection) (cert original : SatProof.Cert)
    (links : Array Nat) : Option SatProof.Cert := do
  let cert : SatProof.Cert := {
    clauses := ← cert.clauses.mapM (restoreClause proj inputs.size links)
    learned := ← cert.learned.mapM (·.mapM (restore proj))
    bvTerms := if links.isEmpty then #[] else original.bvTerms
    bvAtoms := if links.isEmpty then #[] else original.bvAtoms }
  if cert.check inputs then some cert else none

private partial def containsDivision (n : Node) : StateM (Std.HashMap Key Bool) Bool := do
  if let some found := (← get).get? ⟨n⟩ then return found
  let found ← match n with
    | .app (.kind k) cs => if isDivision k then pure true else cs.anyM containsDivision
    | .app (.indexed ..) cs => cs.anyM containsDivision
    | _ => pure false
  modify (·.insert ⟨n⟩ found)
  return found

private def usesDivision (cert : SatProof.Cert) : Bool :=
  let find : StateM (Std.HashMap Key Bool) Bool :=
    cert.clauses.anyM fun (_, j) => match j with
      | .bv i => cert.bvAtoms[i]?.elim (pure false) containsDivision
      | _ => pure false
  find.run' {}

/-- Comparison circuits and one-bit equalities give the abstraction the
sign tests used by the original refutation. Each is already a certified
SAT source, and they can be replayed without expanding a divider in CPC. -/
private def signLinks (cert : SatProof.Cert) : Array Nat :=
  let collect : StateM (Std.HashMap Key Bool) (Array Nat) := do
    let mut seen : Std.HashSet Nat := {}
    let mut out := #[]
    for (_, j) in cert.clauses do
      let .bv i := j | continue
      if seen.contains i then continue
      seen := seen.insert i
      let some a := cert.bvAtoms[i]? | continue
      let .app (.kind k) #[x, _] := a | continue
      let signTest := k == .BITVECTOR_SLT || k == .BITVECTOR_ULT ||
        (k == .EQUAL && Bv.BitBlast.width? x == some 1)
      if signTest && !(← containsDivision a) then
        out := out.push i
    return out
  collect.run' {}

/-- Refute the original formulas by congruence, optionally reusing certified
comparison links from the original proof. Any new SAT input is restored to
its original BV justification. -/
def refutation (formulas : List Node) (original : SatProof.Cert) : Option SatProof.Cert := do
  guard (usesDivision original)
  let (abstract, proj) := (formulas.mapM formula).run {}
  guard proj.hasDivision
  let inputs := certInputs formulas
  if let some cert := (solve abstract).bind (fun c => liftCert inputs proj c original #[]) then
    return cert
  let links := signLinks original
  guard !links.isEmpty
  let replay := Bv.BitBlast.replay original.bvTerms original.bvAtoms
  let terms ← links.toList.mapM (fun i => replay[i]?.join)
  let (aux, proj) := (terms.mapM formula).run proj
  let cert ← solve (abstract ++ aux)
  liftCert inputs proj cert original links

end Telos.Frontend.BvCongruence
