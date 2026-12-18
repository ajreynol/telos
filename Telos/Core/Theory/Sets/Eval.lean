import Telos.Core.Theory.Booleans.AciNorm
import Telos.Core.Theory.Datatypes.Rewrite

/-!
# Evaluation of finite set constants

Check the elements of a proposed result independently of the term order
used to build it. For intersection and difference, a missing element must
be provably distinct from every element on the right. For nested sets this
requires a membership witness at the next level.
-/

namespace Telos.SetEval

open Node

/-- A chain of singletons, optionally ending with the empty set. -/
def elems (T : TypeNode) : Node → Option (List Node)
  | .const (.emptySet U) => if U == T then some [] else none
  | .app (.kind .SET_SINGLETON) ⟨[x]⟩ => some [x]
  | .app (.kind .SET_UNION) ⟨[.app (.kind .SET_SINGLETON) ⟨[x]⟩, s]⟩ =>
    (elems T s).map (x :: ·)
  | _ => none

def literal : TypeNode → Node → Bool
  | .boolean, .const (.boolean _)
  | .integer, .const (.integer _)
  | .real, .const (.rational _)
  | .string, .const (.string _) => true
  | .bitVector w, .const (.bitVector v _) => w == v
  | .sequence E, .const (.emptySeq F) => E == F
  | _, _ => false

def value (T : TypeNode) (x : Node) : Bool :=
  DtRewrite.typedAs x T &&
    match T with
    | .set E => (elems E x).any fun xs => xs.all (value E)
    | _ => literal T x

def missing (ne : Node → Node → Bool) (xs ys : List Node) : Bool :=
  xs.any fun x => ys.all (ne x)

/-- Set-valued elements differ if one set has a member missing in the other. -/
def apart (T : TypeNode) (x y : Node) : Bool :=
  x != y &&
    match T with
    | .set E =>
      let xs := (elems E x).getD []
      let ys := (elems E y).getD []
      missing (apart E) xs ys || missing (apart E) ys xs
    | _ => true

def unique : List Node → Std.HashSet Key → Bool
  | [], _ => true
  | x :: xs, seen => !seen.contains ⟨x⟩ && unique xs (seen.insert ⟨x⟩)

def keys (ys : List Node) : Std.HashSet Key := Std.HashSet.ofList (ys.map Key.mk)

def contains (s : Std.HashSet Key) (x : Node) : Bool := s.contains ⟨x⟩

/-- A hash miss suffices for primitive literals. Only nested sets require
an additional check that different nodes denote different values. -/
def absences (T : TypeNode) (xs ys : List Node) (mem : Node → Bool) : Bool :=
  match T with
  | .set _ => xs.all fun x => mem x || ys.all (apart T x)
  | _ => true

def result (k : Kind) (T : TypeNode) (xs ys zs : List Node) : Bool :=
  match k with
  | .SET_UNION => Aci.same .set (xs ++ ys) zs
  | .SET_INTER | .SET_MINUS =>
    let mem := contains (keys ys)
    absences T xs ys mem &&
      Aci.same .set (xs.filter fun x => mem x == (k == .SET_INTER)) zs
  | _ => false

def check (n m : Node) : Bool :=
  (eqNode n m).smtTypeF == .Bool &&
  match n with
  | .app (.kind k) ⟨[a, b]⟩ =>
    match a.typeHint with
    | some (.set T) =>
      match elems T a, elems T b, elems T m with
      | some xs, some ys, some zs =>
        xs.all (value T) && ys.all (value T) && zs.all (value T) &&
          unique zs {} && result k T xs ys zs
      | _, _, _ => false
    | _ => false
  | _ => false

end Telos.SetEval
