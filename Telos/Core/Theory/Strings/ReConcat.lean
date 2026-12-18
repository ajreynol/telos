import Telos.Core.Theory.Strings.ReSigma

/-! Adjacent operands in a regex concatenation. Keep both surrounding lists
as nodes until proof output. -/

namespace Telos.ReConcat

open Node
open ReSigma (star)

def literal (s : Node) := mkNode .STRING_TO_REGEXP #[s]

def pair (xs : List Node) (a b : Node) (ys : List Node) :=
  mkNode .REGEXP_CONCAT ⟨xs ++ a :: b :: ys⟩

/-- The result loses the concatenation wrapper when only one operand remains. -/
def single (xs : List Node) (a : Node) (ys : List Node) :=
  if xs.isEmpty && ys.isEmpty then a else mkNode .REGEXP_CONCAT ⟨xs ++ a :: ys⟩

inductive Step where
  | swap (r : Node)
  | repeatStar (r : Node)
  | merge (s t : Node)

def Step.lhs (c : Step) (xs ys : List Node) : Node := match c with
  | .swap r => pair xs (star r) r ys
  | .repeatStar r => pair xs (star r) (star r) ys
  | .merge s t => pair xs (literal s) (literal t) ys

def Step.rhs (c : Step) (xs ys : List Node) : Node := match c with
  | .swap r => pair xs r (star r) ys
  | .repeatStar r => single xs (star r) ys
  | .merge s t => single xs (literal (mkNode .STRING_CONCAT #[s, t])) ys

def Step.typed : Step → Bool
  | .swap r | .repeatStar r => r.smtTypeF == .RegLan
  | .merge s t => s.smtTypeF == .Seq .Char && t.smtTypeF == .Seq .Char

def Step.Ok (c : Step) (xs ys : List Node) (n m : Node) : Prop :=
  n = c.lhs xs ys ∧ m = c.rhs xs ys ∧ c.typed = true ∧
    (∀ x ∈ xs ++ ys, x.smtTypeF = .RegLan) ∧ (eqNode n m).smtTypeF = .Bool

instance (c : Step) (xs ys : List Node) (n m : Node) : Decidable (c.Ok xs ys n m) := by
  unfold Step.Ok
  infer_instance

/-- A regex containing the empty word can be dropped next to the universal language. -/
structure Nullable where
  allFirst : Bool
  before : List Node
  regex : Node
  after : List Node

namespace Nullable

def universal := star ReSigma.allchar

def premise (c : Nullable) := ReSigma.membership (.const (.string [])) c.regex

def lhs (c : Nullable) :=
  if c.allFirst then pair c.before universal c.regex c.after
  else pair c.before c.regex universal c.after

def rhs (c : Nullable) := single c.before universal c.after

def check (c : Nullable) : Bool :=
  decide ((∀ x ∈ c.regex :: (c.before ++ c.after), x.smtTypeF = .RegLan) ∧
    (eqNode c.lhs c.rhs).smtTypeF = .Bool)

end Nullable
end Telos.ReConcat
