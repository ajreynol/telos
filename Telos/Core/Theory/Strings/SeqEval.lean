import Telos.Core.Native.Strings
import Telos.Core.Theory.Datatypes.Rewrite
import Telos.Core.Theory.Sets.Eval
import Telos.Core.Theory.Strings.ConcatEq

/-!
# Evaluation of sequence operations on nodes

Represent a sequence as the components of its concatenation, with a typed
empty sequence for the terminator. A unit can contain a symbolic element.
Search only skips a position when CPC can establish a mismatch there.
Extraction can stop before an unknown suffix.
-/

open Smtm

namespace Telos.SeqEval

open Node ConcatEq

def parts? (T : SmtType) (N s : Node) : Option (List Node) :=
  if s.smtTypeF = T then elems T N s else none

def element? : Node → Option Node
  | .app (.kind .SEQ_UNIT) ⟨[x]⟩ => some x
  | _ => none

def units? (T : SmtType) (N s : Node) : Option (List Node) := do
  let xs ← parts? T N s
  if xs.all (fun x => (element? x).isSome) then some xs else none

def finish? (T : SmtType) (N : Node) (xs : List Node) : Option Node :=
  if xs.all (fun x => decide (x.smtTypeF = T)) then some (mkList N xs) else none

def nth? : List Node → Int → Option Node
  | [], _ => none
  | x :: xs, i => if i = 0 then element? x else nth? xs (i - 1)

/-- A sequence variable stops the scan without witnessing a mismatch.
Other unrecognized components leave the comparison to the general test. -/
def component? : Node → Option (Option Node)
  | .var .. | .boundVar .. => some none
  | x => (element? x).map some

/-- Compare aligned units. An unmatched unit witnesses a length
difference, even when a symbolic suffix follows it. -/
def compareUnits? (cmp : Node → Node → Option Bool) : List Node → List Node → Option Bool
  | [], [] => some false
  | [], x :: _ | x :: _, [] => (component? x).map Option.isSome
  | x :: xs, y :: ys => do
    match ← component? x, ← component? y with
    | some a, some b => if ← cmp a b then some true else compareUnits? cmp xs ys
    | _, _ => some false

/-- Stop at the first element that CPC cannot distinguish from `x`. -/
def absent? (cmp : Node → Node → Option Bool) (x : Node) : List Node → Option Bool
  | [] => some true
  | y :: ys => do
    if ← cmp x y then absent? cmp x ys else some false

def missing? (cmp : Node → Node → Option Bool) (ys : List Node) : List Node → Option Bool
  | [] => some false
  | x :: xs => do
    if ← absent? cmp x ys then some true else missing? cmp ys xs

/-- Both non-inclusion tests must return a Boolean. For two singletons
whose members are sets, the inner comparison already checks both
directions. Reusing it avoids doubling the work at each nesting level. -/
def compareSetElems? (U : TypeNode) (cmp : Node → Node → Option Bool) (a b : Node) : Option Bool := do
  let xs ← SetEval.elems U a
  let ys ← SetEval.elems U b
  let xy ← missing? cmp ys xs
  match U, xs, ys with
  | .set _, [_], [_] => return xy
  | _, _, _ => return xy || (← missing? cmp xs ys)

/-- The exact comparison CPC uses for an element of sort `T` inside a set or sequence.
Keep the unknown case separate from a comparison that returned false. -/
def compareValue? (T : TypeNode) (a b : Node) : Option Bool := do
  if !DtRewrite.typedAs a T then none
  match DtRewrite.clash? a b with
  | some v => some v
  | none =>
    match T with
    | .set U =>
      if SetEval.value (.set U) a && SetEval.value (.set U) b then
        some (SetEval.apart (.set U) a b)
      else compareSetElems? U (compareValue? U) a b
    | .sequence U =>
      let .Seq E := a.smtTypeF | none
      if E = .Char then none
      let N ← nilOf (.Seq E)
      if N.smtTypeF = .Seq E then
        compareUnits? (compareValue? U) (← parts? (.Seq E) N a) (← parts? (.Seq E) N b)
      else none
    | _ => none

def compareSets? (U : TypeNode) (a b : Node) : Option Bool :=
  if DtRewrite.typedAs a (.set U) then compareSetElems? U (compareValue? U) a b else none

/-- General CPC comparison for composite shapes without a node rule. -/
def compositeMismatch (a b : Node) : Bool :=
  Profile.time "strategy: sequence comparison" (fun _ => a.shapeName ++ " / " ++ b.shapeName) fun _ =>
    let x := a.toEo
    let y := b.toEo
    let d := NativeStrings.__eo_ite (NativeStrings.__eo_eq x y) (.Boolean false)
      (NativeStrings.__are_distinct_terms_type x y (NativeStrings.__eo_typeof x))
    decide (d = .Boolean true)

/-- A positive answer certifies a mismatch. Unwrap matching sequence units
and compare finite sets by missing members. A variable sequence cannot
witness a mismatch, so leave that prefix undecided. -/
def mismatch (a b : Node) : Bool :=
  match DtRewrite.clash? a b with
  | some v => v
  | none =>
    match a.typeHint with
    | some T@(.set U) =>
      if SetEval.value T a && SetEval.value T b then SetEval.apart T a b
      else match compareSets? U a b with
        | some v => v
        | none => compositeMismatch a b
    | some (.sequence T) =>
      match a, b with
      | .var .., _ | .boundVar .., _ | _, .var .. | _, .boundVar .. => false
      | .app (.kind .SEQ_UNIT) ⟨[x]⟩, .app (.kind .SEQ_UNIT) ⟨[y]⟩ =>
        if DtRewrite.typedAs x T then mismatch x y else compositeMismatch a b
      | _, _ =>
        match compareValue? (.sequence T) a b with
        | some v => v
        | none => compositeMismatch a b
    | some (.datatype ..) | some (.tuple ..) => compositeMismatch a b
    | _ => false

def prefix? : List Node → List Node → Option Bool
  | [], _ => some true
  | _ :: _, [] => some false
  | x :: xs, y :: ys => do
    let a ← element? x
    let b ← element? y
    if a = b then prefix? xs ys
    else if mismatch a b then some false else none

def find? : List Node → List Node → Int → Option Int
  | [], [], i => some i
  | [], _ :: _, _ => some (-1)
  | x :: xs, ys, i => do
    if ← prefix? ys (x :: xs) then some i else find? xs ys (i + 1)

/-- Half-open interval, counting down from the two endpoints. -/
def slice? : List Node → Int → Int → Option (List Node)
  | [], _, _ => some []
  | x :: xs, l, u => do
    if u = 0 then return []
    let _ ← element? x
    if l = 0 then return x :: (← slice? xs 0 (u - 1))
    slice? xs (l - 1) (u - 1)

def extract? (xs : List Node) (l u : Int) : Option (List Node) :=
  if u < 0 then some [] else slice? xs l u

/-- After a match skip the remaining elements of the pattern. -/
def replaceAll? (ys zs : List Node) : List Node → Int → Option (List Node)
  | [], _ => some []
  | x :: xs, skip => do
    if skip = 0 then
      if ← prefix? ys (x :: xs) then
        return zs ++ (← replaceAll? ys zs xs (ys.length - (1 : Int)))
      return x :: (← replaceAll? ys zs xs 0)
    replaceAll? ys zs xs (skip - 1)

def evalAt? (T : SmtType) (N : Node) : Node → Option Node
  | .app (.kind .SEQ_NTH) ⟨[s, .const (.integer i)]⟩ => do
    nth? (← units? T N s) i
  | .app (.kind .STRING_REV) ⟨[s]⟩ => do
    finish? T N (← units? T N s).reverse
  | .app (.kind .STRING_SUBSTR) ⟨[s, .const (.integer i), .const (.integer j)]⟩ => do
    finish? T N (← extract? (← parts? T N s) i (i + j))
  | .app (.kind .STRING_CHARAT) ⟨[s, .const (.integer i)]⟩ => do
    finish? T N (← extract? (← parts? T N s) i (i + 1))
  | .app (.kind .STRING_PREFIX) ⟨[s, t]⟩ => do
    return .const (.boolean (← prefix? (← units? T N s) (← units? T N t)))
  | .app (.kind .STRING_SUFFIX) ⟨[s, t]⟩ => do
    return .const (.boolean (← prefix? (← units? T N s).reverse (← units? T N t).reverse))
  | .app (.kind .STRING_CONTAINS) ⟨[s, t]⟩ => do
    let i ← find? (← units? T N s) (← units? T N t) 0
    return .const (.boolean (!decide (i < 0)))
  | .app (.kind .STRING_INDEXOF) ⟨[s, t, .const (.integer i)]⟩ => do
    let xs ← units? T N s
    let ys ← units? T N t
    if i < 0 ∨ xs.length < i then return .const (.integer (-1))
    return .const (.integer (← find? (← slice? xs i xs.length) ys i))
  | .app (.kind .STRING_REPLACE) ⟨[s, t, r]⟩ => do
    let xs ← units? T N s
    let ys ← units? T N t
    let i ← find? xs ys 0
    if i < 0 then return s
    let zs ← parts? T N r
    let left ← slice? xs 0 i
    let right ← slice? xs (i + ys.length) xs.length
    finish? T N (left ++ (zs ++ right))
  | .app (.kind .STRING_REPLACE_ALL) ⟨[s, t, r]⟩ => do
    let xs ← units? T N s
    let ys ← units? T N t
    if ys.length = 0 then return s
    let zs ← parts? T N r
    finish? T N (← replaceAll? ys zs xs 0)
  | _ => none

def eval? (n : Node) : Option Node := do
  let s ← n.getChildren[0]?
  let .Seq E := s.smtTypeF | none
  if E = .Char then none
  let N ← nilOf (.Seq E)
  if N.smtTypeF = .Seq E then evalAt? (.Seq E) N n else none

def Ok (n m : Node) : Prop :=
  eval? n = some m ∧ (eqNode n m).smtTypeF = .Bool

end Telos.SeqEval
