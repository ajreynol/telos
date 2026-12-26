import Telos.Rewriter.Rewriter
import Telos.Rewriter.Theory.Common

/-!
# Certified steps that introduce skolems

Preprocessing replaces terms by skolems and adds lemmas about them. Both are
certified rewrites (`Rw`), so the pipeline stays a certified rewrite of the
input conjunction (`Telos/Preprocess/Pipeline.lean`) and needs no new theorem:

* replacing `t` by its purification skolem is the rewrite `t → (@purify t)`,
  by `skolem_intro` (`(= (@purify t) t)`) and `symm`, a static step
  (`StaticProc.purify`);
* a lemma `L` proven by CPC steps is the rewrite `true → L`, by `true_intro`
  (`(= L true)`) and `symm`. It takes the place of a `true` conjunct of the
  pipeline (`Pipeline.pushLemmas`).
-/

namespace Telos.Preprocess

open Node

/-- `t` rewritten to its purification skolem `(@purify t)`: `skolem_intro`, then
`symm`, statically (`StaticProc.purify`), for a well-typed `t`. -/
def purifyStep (t : Node) : Option (Rw t) :=
  if h : t.checkedType.isSome then
    some ⟨mkPurifySkolem t, .static .purify (show StaticProc.Ok .purify t (mkPurifySkolem t) from
        ⟨rfl, h⟩)
      (.refl _)⟩
  else none

/-- The lemma `l = (ite c (= t a) (= t b))` of the term `t = (ite c a b)` with `t`
rewritten by `r`, by congruence. Nothing else in it is visited: `t` does not occur
in its own subterms `c`, `a` and `b`. -/
def replaceInIteLemma (t : Node) (r : Rw t) (l : Node) : Rw l :=
  Id.run (rewriteChildren side l)
where
  side (n : Node) : Id (Rw n) :=
    match n.getChildren[0]? with
    | some x => if x == t then rewriteChildren left n else Rw.id n
    | none => Rw.id n
  left (n : Node) : Id (Rw n) := if h : n = t then h ▸ r else Rw.id n

/-- The conjuncts of the lemma `l`, flattened, each a certified rewrite of
`true` (`Certified.andElim`, CPC's `true_elim` and `and_elim`), so
`push_back`'s splitting of a lemma runs no checker. -/
partial def splitLemma (l : Rw mkTrue) : List (Rw mkTrue) :=
  match l with
  | ⟨.app (.kind .AND) cs, c⟩ =>
    if 2 ≤ cs.size then
      (List.finRange cs.size).flatMap fun j => splitLemma ⟨cs[j], .andElim j.1 j.2 c (.refl _)⟩
    else [l]
  | _ => [l]

end Telos.Preprocess
