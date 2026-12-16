import Telos.Core.Theory.Strings.ConcatEq
import Telos.Core.Theory.Strings.Overlap
import Telos.Core.Theory.Strings.Reduce

/-! Conclusions and side conditions for string inferences under assumptions.
The solver builds its proofs from the premises on nodes. Only the proof
printer needs the corresponding CPC commands. -/

namespace Telos.StringsInference

open Node StringsReduce

def unitEq (x y : Node) : Node :=
  eqNode (mkNode .SEQ_UNIT #[x]) (mkNode .SEQ_UNIT #[y])

def mem (x r : Node) : Node := mkNode .STRING_IN_REGEXP #[x, r]

def inter (x r s : Node) : Node := mem x (mkNode .REGEXP_INTER #[r, s])

def concat (x r y s : Node) : Node :=
  mem (mkNode .STRING_CONCAT #[x, y]) (mkNode .REGEXP_CONCAT #[r, s])

def nonneg (n : Node) : Node := mkNode .GEQ #[n, intConst 0]

def bound (x n : Node) : Node := mkNode .GEQ #[mkLen x, n]

/-- Split off a prefix of length `n` using CPC's two purification skolems. -/
def decompose (x n : Node) : Node :=
  let a := mkPurifySkolem (Reduce.substr x (intConst 0) n)
  let b := mkPurifySkolem (Reduce.substr x n (Reduce.sub (mkLen x) n))
  andNode (eqNode x (mkNode .STRING_CONCAT #[a, b])) (eqNode (mkLen a) n)

def longer (a b : Node) : Node := mkNode .GT #[mkLen a, mkLen b]

/-- The strict length premise selects one branch of `concat_split`. -/
def lprop (rev : Bool) (N a b : Node) : Node :=
  let k := ConcatEq.splitRest rev a b
  mkNode .AND #[eqNode a (ConcatEq.withRest rev N k b), notNode (eqNode k N),
    mkNode .GT #[mkLen k, intConst 0]]

/-- The next component of the concatenation, after the nonempty one. -/
def second? (rev : Bool) (t : Node) : Option Node := do
  let xs ← ConcatEq.elems (.Seq .Char) emptyWord t
  (ConcatEq.revIf rev xs)[1]?

/-- Discard one character before checking overlaps, since `u` is nonempty. -/
def overlapLen (rev : Bool) (w v : List Nat) : Nat :=
  1 + if rev then StrOverlap.offset (w.take (w.length - 1)).reverse v.reverse
      else StrOverlap.offset (w.drop 1) v

/-- Propagate the forced part of the constant `w` into `u`. CPC leaves the
substring unevaluated, even when it is a constant. -/
def cprop (rev : Bool) (u : Node) (w v : List Nat) : Node :=
  let s := Node.const (.string w)
  let n := intConst (overlapLen rev w v)
  let c := Reduce.substr s (if rev then Reduce.sub (mkLen s) n else intConst 0) n
  let k := mkPurifySkolem (Reduce.substr u (if rev then intConst 0 else mkLen c)
    (Reduce.sub (mkLen u) (mkLen c)))
  eqNode u (mkNode .STRING_CONCAT (if rev then #[k, c] else #[c, k]))

def lemma (p q c : Node) : Node := mkNode .IMPLIES #[p, mkNode .IMPLIES #[q, c]]

def ok (p q c : Node) : Prop :=
  p.smtTypeF = .Bool ∧ q.smtTypeF = .Bool ∧ c.smtTypeF = .Bool ∧
    QuantFreeVars.closed p = true ∧ QuantFreeVars.closed q = true

instance (p q c : Node) : Decidable (ok p q c) := by unfold ok; infer_instance

end Telos.StringsInference
