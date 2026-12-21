import Std.Data.HashMap
import ReaderCheck.Node.TermEq

/-!
# Hashes of CPC terms

Logos's terms store no hash. `termHash` is computed here visiting each shared
subterm once (`hashM`), for the caches of a function whose result carries no
proof (`Node.ofEo`, which reads a term as a node), which `PtrMemo` cannot keep.
-/

open Eo

namespace Telos.Node

/-- A hash of a CPC term. A datatype block counts by its name only: the hash
only says which terms to compare. -/
def termHash : Term → UInt64
  | .UOp op => mixHash 11 (hash op.ctorIdx)
  | .UOp1 op i => mixHash 13 (mixHash (hash op.ctorIdx) (termHash i))
  | .UOp2 op i j => mixHash 17 (mixHash (hash op.ctorIdx) (mixHash (termHash i) (termHash j)))
  | .UOp3 op i j k =>
    mixHash 19 (mixHash (hash op.ctorIdx) (mixHash (termHash i) (mixHash (termHash j) (termHash k))))
  | .Apply f x => mixHash (termHash f) (termHash x)
  | .Boolean b => mixHash 23 (hash b)
  | .Numeral n => mixHash 29 (hash n)
  | .Rational q => mixHash 31 (mixHash (hash q.num) (hash q.den))
  | .String s => mixHash 37 (hash s)
  | .Binary w v => mixHash 41 (mixHash (hash w) (hash v))
  | .Var s T => mixHash 43 (mixHash (termHash s) (termHash T))
  | .DatatypeType s _ => mixHash 47 (hash s)
  | .DatatypeTypeRef s => mixHash 53 (hash s)
  | .DtcAppType a b => mixHash 59 (mixHash (termHash a) (termHash b))
  | .DtCons s _ i => mixHash 61 (mixHash (hash s) (hash i))
  | .DtSel s _ i j => mixHash 67 (mixHash (hash s) (mixHash (hash i) (hash j)))
  | .USort i => mixHash 71 (hash i)
  | .UConst i _ => mixHash 73 (hash i)
  | t => mixHash 79 (hash t.ctorIdx)
termination_by structural t => t

/-- The hashes computed so far, by address. -/
abbrev TermHashes := TermMemo termHash

private abbrev HashOf (t : Term) := { h : UInt64 // h = termHash t }
private instance (t : Term) : Inhabited (HashOf t) := ⟨⟨termHash t, rfl⟩⟩

/-- `termHash`, visiting each shared application once. -/
partial def hashM (t : Term) : StateM TermHashes (HashOf t) :=
  if t matches .Apply .. then
    TermMemo.memo t fun _ => do
      match h : t with
      | .Apply f x => do
        let ⟨a, ha⟩ ← hashM f
        let ⟨b, hb⟩ ← hashM x
        return ⟨mixHash a b, by rw [h, ha, hb, termHash]⟩
      | _ => return ⟨termHash t, rfl⟩
  else return ⟨termHash t, rfl⟩

/-- A CPC term as a hash-map key, with its hash. Equality is immediate for terms
that are the same in memory. -/
structure TermKey where
  term : Term
  hash : UInt64

instance : BEq TermKey := ⟨fun a b => a.hash == b.hash &&
  @decide _ (withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a.term b.term fun _ => decTermEq a.term b.term)⟩
instance : Hashable TermKey := ⟨TermKey.hash⟩

/-- The key of `t`. -/
@[inline] def termKey (t : Term) : StateM TermHashes TermKey := do
  return ⟨t, (← hashM t).1⟩

end Telos.Node
