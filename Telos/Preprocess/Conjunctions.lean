import Telos.Preprocess.SkolemSteps

/-!
# Reorganizing the pipeline's conjunction

Splitting conjuncts and inserting placeholders for lemmas preserve the set of
conjuncts after flattening and dropping `true`. `SemProc.reorg` checks this on
nodes using hash sets. Only proof export constructs the two implications and
resolves them to an equality (`reorgE` in `ProofExt.lean`).
-/

namespace Telos.Preprocess

/-- Certify the same conjuncts up to nesting, repetition and `true`.
The ACI check also covers a conjunction collapsing to a single literal. -/
def andReorg (a b : Node) : Option (Rw a) :=
  if h : SemProc.reorg.check a b = true then
    some ⟨b, .semantic .reorg (SemProc.check_ok h) (.refl b)⟩
  else byAci a b

end Telos.Preprocess
