import Telos.Rewriter.Theory.Datatypes
import Telos.Preprocess.SkolemSteps

/-!
# Datatypes theory preprocessing

cvc5's `TheoryDatatypes::ppRewrite`, which is `DatatypesRewriter::expandDefinition`
(`src/theory/datatypes/datatypes_rewriter.cpp`):

* an updater `((_ update s_j) t u)`, for a selector `s_j` of constructor `C`, is
  `(ite ((_ is C) t) (C (s₁ t) … u … (sₙ t)) t)` (`dt-updater-elim`);
* a selector is unchanged: cvc5 expands it to a shared selector, which CPC has no
  term for and which cvc5 prints as the selector.

For a tuple updater `((_ tuple.update j) t u)` (tuples have one constructor),
cvc5 gives the tuple `(tuple (sel₀ t) … u … (selₙ t))` directly, with no tester
(cvc5 #13176), certified by `dt-updater-elim` in the same way.

Not ported: `DT_SIZE` (only for SyGuS).
-/

namespace Telos.Preprocess

open Node

/-- `TheoryDatatypes::ppRewrite`. -/
def dtPpRewrite (n : Node) : Option (Rw n) :=
  match n.getKind with
  | .APPLY_UPDATER | .TUPLE_UPDATE => do
    let m ← DtRewrite.updaterElimRhs? n
    byDtRewrite .updaterElim n m
  | _ => none

end Telos.Preprocess
