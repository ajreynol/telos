import Telos.Core.Theory.Strings.ReNullable

/-! Regex search and replacement when there are no characters to scan. -/

open Eo Smtm

namespace Telos.ReEvalBoundary

open Node

inductive Rule where
  | indexOf
  | replace
  | replaceAll

def Rule.kind : Rule → Kind
  | .indexOf => .STRING_INDEXOF_RE
  | .replace => .STRING_REPLACE_RE
  | .replaceAll => .STRING_REPLACE_RE_ALL

def Rule.cpc : Rule → CRule
  | .indexOf => .str_indexof_re_eval
  | .replace => .str_replace_re_eval
  | .replaceAll => .str_replace_re_all_eval

def empty : Node := .const (.string [])

def replacement (t : Node) : Node := mkNode .STRING_CONCAT #[empty, t, empty]

def handles (rule : Rule) : Node → Bool
  | .app (.kind k) ⟨[.const (.string w), _, t]⟩ =>
    k == rule.kind && match rule with
    | .indexOf => match t with
      | .const (.integer i) => i < 0 || (w.length : Int) ≤ i
      | _ => false
    | .replace | .replaceAll => w.isEmpty
  | _ => false

def indexValue? (len i : Int) (r : Node) : Option Node :=
  if i < 0 || len < i then some (.const (.integer (-1)))
  else if i == len then (ReNullable.nullable? r).map (fun b => .const (.integer (if b then i else -1)))
  else none

def rhs? (rule : Rule) : Node → Option Node
  | .app (.kind k) ⟨[.const (.string w), r, t]⟩ =>
    if k == rule.kind then
      match rule with
      | .indexOf => match t with
        | .const (.integer i) => indexValue? w.length i r
        | _ => none
      | .replace => if w.isEmpty then
          (ReNullable.nullable? r).map (fun b => if b then replacement t else empty)
        else none
      | .replaceAll => if w.isEmpty then some empty else none
    else none
  | _ => none

def check (rule : Rule) (n m : Node) : Bool :=
  rhs? rule n == some m && (eqNode n m).smtTypeF == .Bool

def Ok (rule : Rule) (n m : Node) : Prop := check rule n m = true

def cmds (rule : Rule) (n m : Node) : CCmdList :=
  .cons (.step rule.cpc (.cons (eqFormula n m) .nil) .nil) .nil

end Telos.ReEvalBoundary
