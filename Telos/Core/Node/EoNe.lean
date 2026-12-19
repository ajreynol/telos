import Telos.Core.Node.SmtTypeFast

/-!
# Nodes whose CPC terms differ

No cvc5 counterpart: cvc5 compares nodes, and prints different nodes as
different terms. Here a node's CPC term (`Node.toEo`) drops what CPC terms do
not have (the patterns of a quantifier), so different nodes may have the same
term. A CPC rule that compares terms, such as `concat_eq` (which strips the
common prefix of two concatenations), stops where they differ; a static step
that stands for it compares nodes, and must stop at the same place.

`Node.eoNe a b` is a sufficient condition, decided on the nodes, for the terms of
the well-typed nodes `a` and `b` to differ. A node's term has a head and
arguments (`Node.eoView`): the operator of an application and its children (of
a list operator such as `str.++`, its elements), the identifier of a skolem and
its cache values (with the arguments it is applied to, for a function skolem),
a constant, or a declared constant with the arguments it is applied to. The
terms differ when their heads do (`EoKey`), when they have different numbers of
arguments, or when some arguments at the same position do, in turn. It is
`false` when it cannot tell, for example for quantifiers, and below a depth of
`Node.eoNeDepth`. Its soundness is `verification/TelosProofs/Core/Node/EoNe.lean`.
-/

namespace Telos

/-- The head of a node's CPC term, as far as `Node.eoNe` tells them apart. -/
inductive EoKey where
  | kind (k : Kind)
  | skolem (id : SkolemId)
  | str (w : List Nat)
  | int (i : Int)
  | bool (b : Bool)
  | rat (q : Rat)
  /-- An empty sequence (of any element type). -/
  | emptySeq
  /-- An empty set (of any element type). -/
  | emptySet
  /-- A declared constant, by its number (`constId`). -/
  | var (id : Nat)
  /-- A bound variable, by the code points of its CPC name. -/
  | bound (name : List Nat)
  deriving DecidableEq

/-- The kinds whose CPC form is neither a spine nor a right-associative list
(`AppShape.spine`, `AppShape.rightAssocNil`): their applications have no view. -/
def Kind.isEoOther : Kind → Bool
  | .DISTINCT | .BOUND_VAR_LIST | .FORALL | .EXISTS => true
  | _ => false

/-- The skolems whose CPC form is not a spine (`SkolemId.toEo`). -/
def SkolemId.isEoOther : SkolemId → Bool
  | .QUANTIFIERS_SKOLEMIZE | .RE_UNFOLD_POS_COMPONENT => true
  | _ => false

/-- Whether the skolem `id` with `n` cache values has a term: its CPC form is a
spine that takes `n` arguments. -/
def SkolemId.spineAccepts (id : SkolemId) (n : Nat) : Bool :=
  match id.eoShape with
  | .spine _ ar => ar.accepts n
  | _ => false

namespace Node

/-- The head of the CPC term of `n` and its arguments, if `Node.eoNe` handles its
form. -/
def eoView : Node → Option (EoKey × List Node)
  | .const (.string w) => some (.str w, [])
  | .const (.integer i) => some (.int i, [])
  | .const (.boolean b) => some (.bool b, [])
  | .const (.rational q) => some (.rat q, [])
  | .const (.emptySeq _) => some (.emptySeq, [])
  | .const (.emptySet _) => some (.emptySet, [])
  | .var name _ => some (.var (constId name), [])
  | .boundVar name _ => some (.bound (name.toList.map Char.toNat), [])
  | .skolem id cs => some (.skolem id, cs.toList)
  | .app (.kind k) cs => if k.isEoOther then none else some (.kind k, cs.toList)
  | .app (.node .APPLY_UF (.var name _)) xs => some (.var (constId name), xs.toList)
  | .app (.node .APPLY_UF (.boundVar name _)) xs => some (.bound (name.toList.map Char.toNat), xs.toList)
  | .app (.node .APPLY_UF (.skolem id cs)) xs =>
    if id.isEoOther || !id.spineAccepts cs.size then none else some (.skolem id, cs.toList ++ xs.toList)
  | _ => none

/-- How deep `Node.eoNe` looks. -/
def eoNeDepth : Nat := 64

/-- `eoNe` with `fuel` levels left. -/
def eoNeF : Nat → Node → Node → Bool
  | 0, _, _ => false
  | fuel + 1, a, b =>
    decide (a.smtTypeF ≠ .None) && decide (b.smtTypeF ≠ .None) &&
    match a.eoView, b.eoView with
    | some (ka, xs), some (kb, ys) =>
      ka != kb || xs.length != ys.length || (xs.zip ys).any fun (x, y) => eoNeF fuel x y
    | _, _ => false

/-- **The CPC terms of the well-typed `a` and `b` differ**, as far as their
heads and arguments tell (a sufficient condition). -/
def eoNe (a b : Node) : Bool := eoNeF eoNeDepth a b

end Node

end Telos
