import Telos.Core.Theory.Strings.ReComposite
import Telos.Core.Theory.Strings.ReConsume

/-! The flattened regexes for inclusion, with the same character boundaries
as consumption and the same derivative evaluator as membership. -/

namespace Telos.ReIncl

open ReComposite ReConsume

def token? : Token → Option Regex
  | .literal (.char c) => some (.word [c.val])
  | .literal (.opaque ..) => none
  | .anyChar => some .allchar
  | .range l h => some (.range l h)
  | .complement n => (decode? n).map .complement

def binary : SetOp → Binary
  | .union => .union
  | .inter => .inter

mutual

/-- Each star body and each operand of a union or intersection is itself
a concatenation, including its empty-word terminator. -/
def flatten? : Pieces → Option (List Regex)
  | .fixed p => p.mapM token?
  | .star p b q => do
    return (← p.mapM token?) ++ .star (chain .concat (← flatten? b)) :: (← flatten? q)
  | .setOp k p a b q => do
    let first := chain .concat (← flatten? a)
    let set := Regex.binary (binary k) first (← operands? k b)
    return (← p.mapM token?) ++ set :: (← flatten? q)

def operands? (k : SetOp) : Operands → Option Regex
  | .last p => do return .binary (binary k) (chain .concat (← flatten? p)) (binary k).nil
  | .next p ps => do return .binary (binary k) (chain .concat (← flatten? p)) (← operands? k ps)

end

def flat? (n : Node) : Option Regex := do
  return chain .concat (← flatten? (← pieces? n))

/-- A prefix of single-character wildcards followed by a universal star. -/
def unbound : Regex → Bool
  | .binary .concat (.star (.binary .concat .allchar (.word []))) _ => true
  | .binary .concat .allchar r => unbound r
  | _ => false

/-- Compare both endpoints. CPC requires each to be a valid character. -/
def ranges? (l h i j : Nat) : Option Bool :=
  if ReAtom.code l < 0 || ReAtom.code h < 0 || ReAtom.code i < 0 || ReAtom.code j < 0 then none
  else some (ReAtom.inside l i h && ReAtom.inside l j h)

/-- Bound the cost of hashing shared suffixes. A flattened word contains
at most one character. Inside a complement, only inspect the first. -/
def hashRegex : Nat → Regex → UInt64
  | 0, _ => 0
  | _ + 1, .word (c :: _) => mixHash 1 (hash c)
  | _ + 1, .range i j => mixHash (hash i) (hash j)
  | n + 1, .star r => mixHash 2 (hashRegex n r)
  | n + 1, .complement r => mixHash 3 (hashRegex n r)
  | n + 1, .binary k a b => mixHash (k.ctorIdx.toUInt64 + 4) (mixHash (hashRegex n a) (hashRegex n b))
  | _ + 1, r => r.ctorIdx.toUInt64

end Telos.ReIncl
