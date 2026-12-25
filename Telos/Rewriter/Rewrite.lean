import Telos.Rewriter.Theory.Bool
import Telos.Rewriter.Theory.Arith
import Telos.Rewriter.Theory.UF
import Telos.Rewriter.Theory.BV
import Telos.Rewriter.Theory.Arrays
import Telos.Rewriter.Theory.Strings
import Telos.Rewriter.Theory.Sets
import Telos.Rewriter.Theory.Datatypes
import Telos.Rewriter.Theory.Quantifiers

/-!
# The rewriter

`rewrite` is cvc5's `Rewriter::rewrite`: the driver (`rewriteWith`) with the
rewriter of each theory. Correctness is `Telos.rewrite_correct`
(`verification/TelosProofs/Rewriter/Rewriter.lean`).
-/

namespace Telos

/-- The rewriters of the theories other than arrays, with `strings` the strings
rewriter and `o` the order of node ids (`NodeOrder`). -/
def baseTheoryRewriterWith (strings : TheoryRewriter) (o : NodeOrder := {})
    (strictUserPatterns : Bool := false) : TheoryId → TheoryRewriter
  | .THEORY_BOOL => .bool o
  | .THEORY_ARITH => .arith o
  | .THEORY_UF => .uf o
  | .THEORY_BV => .bv o
  | .THEORY_STRINGS => strings
  | .THEORY_SETS => .sets o
  | .THEORY_DATATYPES => .datatypes o
  | .THEORY_QUANTIFIERS => .quantifiers Rw.id o strictUserPatterns
  | _ => .trivial

/-- The fuel for the rewrites the theory rewriters do as sub-steps: the
equality of two array indices, and the containments of strings. -/
def indexFuel : Nat := 1000

/-- The depth of the strings rewriter's use of the full rewriter (cvc5's
`StringsEntail::checkContains`, which rewrites `str.contains` terms, and so
may use `checkContains` again). At depth 0 it has none. -/
def stringsDepth : Nat := 3

/-- The rewriter of each theory, with the strings rewriter at depth `k`. The
arrays rewriter rewrites equalities of indices (cvc5's `mkEqNode`) with the
rewriters of the other theories: indices are not arrays here. `known` has the
rewrites done so far. -/
def theoryRewriterAt (o : NodeOrder := {}) (depth : Nat) (strictUserPatterns : Bool := false)
    (known : List CacheMap := []) : TheoryId → TheoryRewriter :=
  match depth with
  | 0 => fun t => match t with
    | .THEORY_ARRAYS =>
      .arrays (rewriteWith (fun _ => baseTheoryRewriterWith (.strings Rw.id o) o strictUserPatterns) indexFuel known) o
    | .THEORY_QUANTIFIERS =>
      .quantifiers (rewriteWith (fun _ => baseTheoryRewriterWith (.strings Rw.id o) o strictUserPatterns)
        indexFuel known) o strictUserPatterns
    | t => baseTheoryRewriterWith (.strings Rw.id o) o strictUserPatterns t
  | k + 1 =>
    let strings := TheoryRewriter.strings
      (rewriteWith (fun known => theoryRewriterAt o k strictUserPatterns known) indexFuel known) o
    fun t => match t with
    | .THEORY_ARRAYS => .arrays (rewriteWith (fun _ => baseTheoryRewriterWith strings o strictUserPatterns) indexFuel known) o
    | .THEORY_QUANTIFIERS =>
      .quantifiers (rewriteWith (fun _ => baseTheoryRewriterWith strings o strictUserPatterns) indexFuel known)
        o strictUserPatterns
    | t => baseTheoryRewriterWith strings o strictUserPatterns t

/-- The rewriter of each theory, with the order of node ids `o`. Theories not
ported yet leave nodes unchanged. -/
def theoryRewriterOf (o : NodeOrder) (strictUserPatterns : Bool := false) (known : List CacheMap := []) :
    TheoryId → TheoryRewriter :=
  theoryRewriterAt o stringsDepth strictUserPatterns known

/-- The rewriter of each theory, with the structural order. -/
def theoryRewriter : TheoryId → TheoryRewriter := theoryRewriterOf {}

/-- The fuel `rewrite` uses. It bounds the recursion depth of the driver. -/
def defaultFuel : Nat := 10000

/-- Rewrite a node to its normal form, with the certificate of the rewrite and a
rewrite cache kept between calls, as cvc5's rewriter keeps its cache: the
rewrite, and the cache after it. The nodes of `t` exist before its rewrite, so
they are numbered first. -/
def rewriteCertCached (c : Cache) (t : Node) (o : NodeOrder := {})
    (strictUserPatterns : Bool := false) : Rw t × Cache :=
  (rewriteWithM (fun o known => theoryRewriterOf o strictUserPatterns known) o defaultFuel t).run (c.number o t).2

/-- Rewrite a node to its normal form, with the certificate of the rewrite. -/
def rewriteCert (t : Node) (o : NodeOrder := {}) (strictUserPatterns : Bool := false) : Rw t :=
  (rewriteCertCached {} t o strictUserPatterns).1

/-- cvc5's `Rewriter::rewrite`: rewrite a node to its normal form. -/
def rewrite (t : Node) (o : NodeOrder := {}) (strictUserPatterns : Bool := false) : Node :=
  (rewriteCert t o strictUserPatterns).1

/-- The solver's rewrites, each with its certificate (so that a lookup needs no
trust), kept for the whole run as cvc5's rewriter keeps its cache: `map` in the
structural order, for proofs, and `memo` in cvc5's order of nodes.

A rewrite of `memo` stays as it was first computed, although the order has more
nodes later: as in cvc5, whose cache also keeps the first. -/
structure RwCache where
  map : CacheMap := {}
  memo : CacheMap := {}

instance : Inhabited RwCache := ⟨{}⟩

/-- The most rewrites that each part of the solver's cache keeps. Each has its
certificate, so that a long run could otherwise fill the memory. -/
def maxRewrites : Nat := 20000

/-- The rewrites `m`, dropped if there are too many: they are computed again when
needed. -/
def CacheMap.bounded (m : CacheMap) : CacheMap := if m.size > maxRewrites then {} else m

/-- The certified rewrite of `t` in the structural order, from `map` or computed
with the rewrites of its subterms in `map`, and added to it. -/
def RwCache.rewrite (c : RwCache) (t : Node) : Rw t × RwCache :=
  match Cache.findIn c.map t with
  | some r => (r, c)
  | none =>
    let ⟨map, memo⟩ := c
    let (r, k) := rewriteCertCached { map := map.bounded } t
    (r, ⟨k.map, memo⟩)

/-- The certified rewrite of `t` in the order `o`, from `memo` or computed with
the rewrites of its subterms in `memo`, and added to it. -/
def RwCache.rewriteAt (c : RwCache) (t : Node) (o : NodeOrder) (strictUserPatterns : Bool := false) :
    Rw t × RwCache :=
  match Cache.findIn c.memo t with
  | some r => (r, c)
  | none =>
    let ⟨map, memo⟩ := c
    let (r, k) := rewriteCertCached { map := memo } t o strictUserPatterns
    (r, ⟨map, k.map⟩)

/-- A monad that keeps a rewrite cache (`RwCache`). -/
class MonadRwCache (m : Type → Type) where
  modifyGetRw {α : Type} : (RwCache → α × RwCache) → m α

instance (priority := high) {m : Type → Type} [Monad m] : MonadRwCache (StateT RwCache m) where
  modifyGetRw f := modifyGet f

instance {m : Type → Type} {σ : Type} [Monad m] [MonadRwCache m] : MonadRwCache (StateT σ m) where
  modifyGetRw f := liftM (MonadRwCache.modifyGetRw (m := m) f)

instance {m : Type → Type} {ρ : Type} [Monad m] [MonadRwCache m] : MonadRwCache (ReaderT ρ m) where
  modifyGetRw f := liftM (MonadRwCache.modifyGetRw (m := m) f)

instance {m : Type → Type} {ε : Type} [Monad m] [MonadRwCache m] : MonadRwCache (ExceptT ε m) where
  modifyGetRw f := liftM (MonadRwCache.modifyGetRw (m := m) f)

instance {m : Type → Type} [Monad m] [MonadRwCache m] : MonadRwCache (OptionT m) where
  modifyGetRw f := liftM (MonadRwCache.modifyGetRw (m := m) f)

/-- `rewrite t` (with the structural order), with the monad's rewrite cache. -/
def rewriteC {m : Type → Type} [MonadRwCache m] (t : Node) : m Node :=
  MonadRwCache.modifyGetRw fun c => let (r, c) := c.rewrite t; (r.1, c)

/-- The certified rewrite of `t` (with the structural order), with the monad's
rewrite cache. -/
def rewriteCertC {m : Type → Type} [MonadRwCache m] (t : Node) : m (Rw t) :=
  MonadRwCache.modifyGetRw (·.rewrite t)

/-- The certified rewrite of `t` in the order `o`, with the monad's rewrite cache. -/
def rewriteCertAt {m : Type → Type} [MonadRwCache m] (t : Node) (o : NodeOrder)
    (strictUserPatterns : Bool := false) : m (Rw t) :=
  MonadRwCache.modifyGetRw (·.rewriteAt t o strictUserPatterns)

/-- The rewrite of `t` in the order `o`, with the monad's rewrite cache. -/
def rewriteAt {m : Type → Type} [MonadRwCache m] (t : Node) (o : NodeOrder)
    (strictUserPatterns : Bool := false) : m Node :=
  MonadRwCache.modifyGetRw fun c => let (r, c) := c.rewriteAt t o strictUserPatterns; (r.1, c)

/-- A computation with a rewrite cache. -/
abbrev RwS := StateM RwCache

end Telos
