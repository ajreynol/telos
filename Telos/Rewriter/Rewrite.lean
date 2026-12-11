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
  | .THEORY_BV => .bv
  | .THEORY_STRINGS => strings
  | .THEORY_SETS => .sets o
  | .THEORY_DATATYPES => .datatypes
  | .THEORY_QUANTIFIERS => .quantifiers Rw.id strictUserPatterns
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
      .arrays (rewriteWith (fun _ => baseTheoryRewriterWith (.strings Rw.id o) o strictUserPatterns) indexFuel known)
    | .THEORY_QUANTIFIERS =>
      .quantifiers (rewriteWith (fun _ => baseTheoryRewriterWith (.strings Rw.id o) o strictUserPatterns)
        indexFuel known) strictUserPatterns
    | t => baseTheoryRewriterWith (.strings Rw.id o) o strictUserPatterns t
  | k + 1 =>
    let strings := TheoryRewriter.strings
      (rewriteWith (fun known => theoryRewriterAt o k strictUserPatterns known) indexFuel known) o
    fun t => match t with
    | .THEORY_ARRAYS => .arrays (rewriteWith (fun _ => baseTheoryRewriterWith strings o strictUserPatterns) indexFuel known)
    | .THEORY_QUANTIFIERS =>
      .quantifiers (rewriteWith (fun _ => baseTheoryRewriterWith strings o strictUserPatterns) indexFuel known)
        strictUserPatterns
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

/-- A cache of `rewrite` with the structural order, kept by the solver for the
whole run, as cvc5's rewriter keeps its cache. Each entry carries the proof
that it is the rewrite of its node, so that a lookup is `rewrite` (no trust).
It keeps only nodes, not the certificates of the rewrites. -/
structure RwCache where
  map : Std.HashMap Key ((t : Node) × {r : Node // r = rewrite t}) := {}

instance : Inhabited RwCache := ⟨{}⟩

/-- `rewrite t`, from the cache or computed and added to it. -/
def RwCache.rewrite (c : RwCache) (t : Node) : {r : Node // r = Telos.rewrite t} × RwCache :=
  match c.map.get? ⟨t⟩ with
  | some ⟨t', r⟩ => if h : t' = t then (⟨r.1, h ▸ r.2⟩, c) else miss
  | none => miss
where
  miss : {r : Node // r = Telos.rewrite t} × RwCache :=
    let r := Telos.rewrite t
    (⟨r, rfl⟩, ⟨c.map.insert ⟨t⟩ ⟨t, r, rfl⟩⟩)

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

/-- A computation with a rewrite cache. -/
abbrev RwS := StateM RwCache

end Telos
