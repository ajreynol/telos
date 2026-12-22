import Telos.Core.Node.NodeEq

/-!
# Checked types on nodes

Queries about the type a node keeps (`Node.checkType`). A strategy may assume
well-typed input when asking for a type hint. Here a successful check must
establish the type without that assumption. `CheckedTypeSound` proves
agreement with the specification.
-/

namespace Telos
namespace Node

/-- Return a checked Telos sort. Unsupported or malformed nodes fail closed. -/
def checkedType (t : Node) : Option TypeNode := t.checkType.type?

/-- The explicit sort must also be legal as a variable declaration. -/
def typedAs (n : Node) (t : TypeNode) : Bool := n.checkedType == some t && t.valid

/-- Two successful checks with the same sort. A pair of failures is
never a certificate that the two terms are interchangeable. -/
def sameCheckedType (n m : Node) : Bool :=
  n.checkedType.any fun t => m.checkedType == some t

def checkedBool (t : Node) : Bool := t.checkedType == some .boolean

def checkedWidth (n : Node) : Option Nat :=
  match n.checkedType with
  | some (.bitVector w) => some w.toNat
  | _ => none

def allCheckedAs (t : TypeNode) (ns : List Node) : Bool := ns.all (·.checkedType == some t)

theorem allCheckedAs_eq (t : TypeNode) (ns : List Node) :
    allCheckedAs t ns = ns.all (fun n => n.checkedType == some t) := rfl

def allCheckedBool (ns : List Node) : Bool := allCheckedAs .boolean ns

theorem allCheckedBool_eq (ns : List Node) : allCheckedBool ns = ns.all checkedBool := rfl

def allChecked (ns : List Node) : Bool := ns.all (·.checkedType.isSome)

theorem allChecked_eq (ns : List Node) : allChecked ns = ns.all (·.checkedType.isSome) := rfl

end Node
end Telos
