import Cpc.Logos
import Telos.Core.Node.ToEo
import Std.Data.HashMap.Basic
import Telos.Core.Node.CheckedType

/-! Reject containment when a required character occurs too few times in the haystack. -/

open Eo

namespace Telos.StrMultiset

open Node

inductive Atom where
  | char (c : Nat)
  | opaque (n : Node)
  deriving DecidableEq, Hashable

instance : BEq Atom := ⟨fun x y => match x, y with
  | .char a, .char b => a == b
  | .opaque a, .opaque b => a == b
  | _, _ => false⟩

instance : LawfulBEq Atom :=
  { eq_of_beq := by intro x y h; cases x <;> cases y <;> simp_all [BEq.beq]
    rfl := by intro x; cases x <;> simp [BEq.beq] }

def isString (n : Node) : Bool := n.checkedType == some .string

def opaqueKind (over : Bool) : Kind → Bool
  | .ITE | .STRING_UPDATE | .STRING_CHARAT | .STRING_REPLACE_ALL | .STRING_REPLACE_RE |
    .STRING_REPLACE_RE_ALL | .STRING_ITOS | .STRING_FROM_CODE | .STRING_TO_LOWER |
    .STRING_TO_UPPER | .STRING_REV | .SELECT | .SEQ_NTH | .SET_CHOOSE => true
  | .STRING_SUBSTR | .STRING_REPLACE => !over
  | _ => false

def opaqueNode (over : Bool) : Node → Bool
  | .var .. | .boundVar .. | .skolem .. => true
  | .app (.kind k) _ => opaqueKind over k
  | .app (.node .APPLY_UF (.var ..)) _
  | .app (.node .APPLY_UF (.boundVar ..)) _
  | .app (.node .APPLY_SELECTOR (.const (.dtSel (.datatype ..) _ _))) _ => true
  | _ => false

/-- Neither the literal-string test nor character extraction can succeed
on a symbolic string or an unflattened concatenation. -/
def symbolicWord (s : Node) : Bool :=
  match s with
  | .app (.kind .STRING_CONCAT) cs => 2 ≤ cs.size
  | _ => opaqueNode false s && isString s

/-- Prepend the atoms of `n` to `tail`. In the haystack a substring contributes
its source, and a replacement contributes its source and inserted string. -/
def atomsInto? (over : Bool) (n : Node) (tail : List Atom) : Option (List Atom) :=
  match n with
  | .const (.string w) =>
    if (w.length : Int) < 4294967296 && isString n then some (w.map .char ++ tail) else none
  | .app (.kind .STRING_CONCAT) cs =>
    if 2 ≤ cs.size && isString n then
      cs.attach.toList.foldrM (fun c rest => atomsInto? over c.1 rest) tail
    else none
  | .app (.kind .STRING_SUBSTR) ⟨[s, _, _]⟩ =>
    if over then atomsInto? over s tail
    else if isString n then some (.opaque n :: tail) else none
  | .app (.kind .STRING_REPLACE) ⟨[s, _, t]⟩ =>
    if over then do atomsInto? over s (← atomsInto? over t tail)
    else if isString n then some (.opaque n :: tail) else none
  | _ => if opaqueNode over n && isString n then some (.opaque n :: tail) else none
termination_by sizeOf n
decreasing_by
  all_goals first
    | (have hs := Array.sizeOf_lt_of_mem c.2; simp [Node.app.sizeOf_spec]; omega)
    | (simp [Node.app.sizeOf_spec]; omega)

def atoms? (over : Bool) (n : Node) : Option (List Atom) := atomsInto? over n []

def counts (as : List Atom) : Std.HashMap Atom Nat :=
  as.foldl (fun m a => m.insert a (m.getD a 0 + 1)) {}

def hasDeficit (hay needle : List Atom) : Bool :=
  let hs := counts hay
  let ns := counts needle
  hay.all (fun a => match a with
    | .opaque _ => hs.getD a 0 ≤ ns.getD a 0
    | .char _ => true) &&
  needle.any (fun a => match a with
    | .char _ => hs.getD a 0 < ns.getD a 0
    | .opaque _ => false)

def check (n m : Node) : Bool :=
  match n with
  | .app (.kind .STRING_CONTAINS) ⟨[hay, needle]⟩ =>
    m == mkFalse && isString hay && (eqNode n m).checkedBool &&
    match atoms? true hay, atoms? false needle with
    | some hs, some ns => hasDeficit hs ns
    | _, _ => false
  | _ => false

def Ok (n m : Node) : Prop := check n m = true

def cmds (n m : Node) : CCmdList :=
  .cons (.step .str_ctn_multiset_subset (.cons (eqFormula n m) .nil) .nil) .nil

end Telos.StrMultiset
