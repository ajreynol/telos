import Telos.Rewriter.Theory.Common

/-!
# Merging long runs of `str.to_re` in a regular expression concatenation

cvc5's `rewriteConcatRegExp` merges each run of `(str.to_re x)` children into
one `(str.to_re s)`. Merging one pair at a time (`re-concat-merge`), with a
certificate per pair, is quadratic in the run's length; `mergeStrRuns` merges
the runs of eight or more as balanced trees instead (used by the strings
rewriter, `Telos/Rewriter/Theory/Strings.lean`).
-/

namespace Telos

namespace StringsRewriter

open Node

/-- A run of regular expressions as a balanced tree of binary concatenations. -/
partial def reTree (run : Array Node) : Node :=
  if run.size ≤ 1 then run[0]?.getD (mkNode .STRING_TO_REGEXP #[.const (.string [])]) else
  let h := run.size / 2
  mkNode .REGEXP_CONCAT #[reTree (run.extract 0 h), reTree (run.extract h run.size)]

/-- A tree of `reTree` of `(str.to_re x)`s to one `(str.to_re s)`: each binary
concatenation by `re-concat-merge`, its two arguments merged first, and its
concatenation `(str.++ x y)` evaluated when both are constants (else left to
the rewriting of the result). -/
partial def mergeReTree (t : Node) : Option (Rw t) :=
  match t with
  | .app (.kind .REGEXP_CONCAT) #[a, b] => do
    let r := Rw.id (.app (.kind .REGEXP_CONCAT) #[a, b])
    let r ← if a.getKind == .REGEXP_CONCAT then r.next? fun m => Rw.congrArg m 0 mergeReTree else pure r
    let r ← if b.getKind == .REGEXP_CONCAT then r.next? fun m => Rw.congrArg m 1 mergeReTree else pure r
    let r ← r.next? (byRule "re-concat-merge")
    return r.next fun m => Rw.congrArg m 0 fun c =>
      if c.getChildren.all (·.isConst) then byEvaluate c else none
  | _ => none

/-- The longest run of `str.to_re` children in a concatenation's children `cs`. -/
def longestStrRun (cs : Array Node) : Nat := Id.run do
  let mut best := 0
  let mut cur := 0
  for c in cs do
    cur := if c.getKind == .STRING_TO_REGEXP then cur + 1 else 0
    best := max best cur
  return best

/-- Each run of eight or more `str.to_re` children of the concatenation `n` merged
at once, as cvc5 merges them: the runs regrouped as balanced trees (`aci_norm`),
and each tree merged (`mergeReTree`). Merging one pair at a time, with a
certificate per pair, takes a quadratic time and memory in the run's length
(`(_ re.loop 10000 10000)` of a character gives a run of 10000). -/
def mergeStrRuns (n : Node) : Option (Rw n) := do
  let cs := n.getChildren
  if longestStrRun cs < 8 then none
  -- (the children, with each long run as a tree)
  let flush (grouped run : Array Node) : Array Node :=
    if run.size < 8 then grouped ++ run else grouped.push (reTree run)
  let mut grouped : Array Node := #[]
  let mut run : Array Node := #[]
  for c in cs do
    if c.getKind == .STRING_TO_REGEXP then run := run.push c
    else
      grouped := (flush grouped run).push c
      run := #[]
  grouped := flush grouped run
  let merge (c : Node) : Rw c :=
    if c.getKind == .REGEXP_CONCAT then (mergeReTree c).getD (Rw.id c) else Rw.id c
  if h : grouped.size = 1 then
    let r ← checkBy .aci_norm n grouped[0]
    r.next? mergeReTree
  else
    let r ← checkBy .aci_norm n (mkNode .REGEXP_CONCAT grouped)
    r.next? fun m => match m with
      | .app op ds =>
        if hop : op.eoShape.isChildCongruent = true then
          if hwt : op.childrenTypedOfParent = true then some (Rw.congr op ds merge hop (.inl hwt))
          else none
        else none
      | _ => none

end StringsRewriter

end Telos
