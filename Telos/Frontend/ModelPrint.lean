import Telos.Solver.Theory.Quantifiers.FiniteModel
import Telos.Frontend.Script
import Telos.Core.Node.CheckedType

/-!
# Printing models, as cvc5 does

The model of a `sat` answer (`Telos/Solver/Theory/Model.lean`), printed as cvc5's
`get-model` and `--dump-models` print it:

```
(
; cardinality of U is 2
; rep: (as @U_0 U)
; rep: (as @U_1 U)
(define-fun u () U (as @U_0 U))
(define-fun x () Int (- 4))
(define-fun r () Real (/ 1 2))
(define-fun f ((_arg_1 Int) (_arg_2 Bool)) Int (ite (= _arg_1 0) (ite _arg_2 3 (- 4)) (- 4)))
)
```

The declared symbols are printed in declaration order: for an uninterpreted
sort, its cardinality in the model and its values; for a constant or a
function, its value, as a `define-fun`. A function's value is its table, as
nested `ite`s over its arguments, one argument at a time (Logos's functions are
curried). Values are printed against their types, so that a nullary
constructor of a parametric datatype is `(as nil (List Int))`. A symbol the
model has no value for (one that the input does not constrain) has the default
value of its type. `get-value` prints `((t v) …)`.

Printing is not verified: the model is certified by evaluating the input in it
(`Model.satisfies`), and printing only shows it.
-/

namespace Telos.Frontend

open Solver

/-- An integer, as SMT-LIB writes it: `(- n)` for a negative one. -/
def intStr (i : Int) : String := if i < 0 then s!"(- {-i})" else toString i

/-- A real, as cvc5 prints it: `2.0`, `(- 2.0)`, `(/ 1 2)`, `(/ (- 1) 2)`. -/
def ratStr (q : Rat) : String :=
  if q.den == 1 then (if q.num < 0 then s!"(- {-q.num}.0)" else s!"{q.num}.0")
  else s!"(/ {intStr q.num} {q.den})"

def hexDigits (n : Nat) : String :=
  let ds := Nat.toDigits 16 n
  String.ofList ds

/-- A string literal, as cvc5 prints it: `"` doubled, characters outside the
printable ASCII range (and `\`) as `\u{…}`. -/
def strLit (w : List Nat) : String :=
  "\"" ++ String.join (w.map fun c =>
    if c == 34 then "\"\""
    else if 32 ≤ c && c ≤ 126 && c != 92 then (Char.ofNat c).toString
    else s!"\\u\{{hexDigits c}}") ++ "\""

/-- A regular expression value. -/
def reStr : TRe → String
  | .empty => "re.none"
  | .epsilon => "(str.to_re \"\")"
  | .char c => s!"(str.to_re {strLit [c]})"
  | .range a b => s!"(re.range {strLit [a]} {strLit [b]})"
  | .allchar => "re.allchar"
  | .concat a b => s!"(re.++ {reStr a} {reStr b})"
  | .union a b => s!"(re.union {reStr a} {reStr b})"
  | .inter a b => s!"(re.inter {reStr a} {reStr b})"
  | .star a => s!"(re.* {reStr a})"
  | .comp a => s!"(re.comp {reStr a})"

/-- The name of the value `i` of the uninterpreted sort named `U`. -/
def uvalName (U : String) (i : Nat) : String := s!"(as @{U}_{i} {U})"

structure PrintCtx where
  N : DtNames
  M : Model
  /-- Each well-typed query is evaluated once, with its original spelling
  retained separately for printing. -/
  values : Std.HashMap Key (TypeNode × Option MVal) := {}
  /-- Dense printed indices, computed once if a sort is printed. -/
  indices : Thunk (Std.HashMap Nat (Std.HashMap Nat Nat)) := Thunk.mk fun _ => {}

/-- The number of a value of sort `s` in the displayed model. -/
def PrintCtx.uIdx (C : PrintCtx) (s i : Nat) : Nat :=
  (C.indices.get.getD s {}).getD i i

/-- The argument types and the range of a function type. -/
def funSig : TypeNode → List TypeNode × TypeNode
  | .function a r => let (as, R) := funSig r; (a :: as, R)
  | T => ([], T)

/-- Read the constructor and its arguments in declaration order. -/
private def constructorParts : MVal → List MVal → Option (ModelDatatype × Nat × List (TypeNode × MVal))
  | .app f a, args => constructorParts f (a :: args)
  | .dtc D i, args => do
    let fields ← D.val.constructorFields? i
    guard (fields.length == args.length)
    return (D, i, fields.zip args)
  | _, _ => none

mutual
/-- The value `v` of type `T`, in SMT-LIB syntax, as cvc5 prints values. -/
partial def valueStr (C : PrintCtx) (T : TypeNode) (v : MVal) : String :=
  match v, T with
  | .bool b, _ => if b then "true" else "false"
  | .int i, .real => ratStr i
  | .int i, _ => intStr i
  | .rat q, _ => ratStr q
  | .bv w v _, _ => (Node.const (.bitVector w v)).toSmtLib
  | .str w, _ => strLit w
  | .re r, _ => reStr r
  | .uval s i, T => uvalName (T.toSmtLibWith C.N) (C.uIdx s i)
  | .sempty _, T => s!"(as set.empty {T.toSmtLibWith C.N})"
  | s@(.sins ..), T =>
    let E := match T with
      | .set E => E
      | _ => .boolean
    let es := s.elems.map fun e => s!"(set.singleton {valueStr C E e})"
    match es with
    | [] => s!"(as set.empty {T.toSmtLibWith C.N})"
    | [e] => e
    | es => es.tail.foldl (fun acc e => s!"(set.union {acc} {e})") es.head!
  | .qempty _, T => s!"(as seq.empty {T.toSmtLibWith C.N})"
  | v@(.qcons ..), T =>
    let E := match T with
      | .sequence E => E
      | _ => .boolean
    match ((v.seqElems.map (·.2)).getD []).map fun e => s!"(seq.unit {valueStr C E e})" with
    | [e] => e
    | es => "(seq.++ " ++ " ".intercalate es ++ ")"
  | v@(.dtc ..), _ | v@(.app ..), _ =>
    match constructorParts v [] with
    | some (D, i, args) =>
      let name := if D.val.isTuple then "tuple" else C.N.consName D.val i
      if args.isEmpty then
        if D.val.isTuple then "tuple.unit"
        else if C.N.isParametric D.val then s!"(as {name} {D.val.toSmtLibWith C.N})" else name
      else
        "(" ++ " ".intercalate (name :: args.map fun (F, a) => valueStr C F a) ++ ")"
    | none => "?"
  | v@(.aconst ..), T | v@(.astore ..), T =>
    -- (as its canonical map: the last store at each index, and none of the
    -- default)
    let (I, E) := match T with
      | .array I E => (I, E)
      | _ => (.boolean, .boolean)
    let base := s!"((as const {T.toSmtLibWith C.N}) {valueStr C E v.adflt})"
    v.aentries.foldl (init := base) fun acc (i, e) =>
      s!"(store {acc} {valueStr C I i} {valueStr C E e})"
  | v@(.fn ..), T =>
    -- a function value, as a lambda of its table
    let (args, R) := funSig T
    let vars := (List.range args.length).map fun k => s!"_arg_{k + 1}"
    s!"(lambda ({" ".intercalate ((vars.zip args).map fun (x, A) => s!"({x} {A.toSmtLibWith C.N})")}) {funBody C (args.zip vars) R v})"


/-- The body of a function's `define-fun`: its table on the arguments `xs`
(each with its type and variable), as nested `ite`s, cvc5's form. -/
partial def funBody (C : PrintCtx) (xs : List (TypeNode × String)) (R : TypeNode) (v : MVal) : String :=
  match xs, v with
  | [], v => valueStr C R v
  | (A, x) :: rest, .fn fid _ _ =>
    match C.M.funs[fid]? with
    | none => "?"
    | some tbl =>
      let deflt := funBody C rest R tbl.default
      tbl.entries.reverse.foldl (init := deflt) fun acc (a, b) =>
        let cond := match A, a with
          | .boolean, .bool true => x
          | .boolean, .bool false => s!"(not {x})"
          | _, _ => s!"(= {x} {valueStr C A a})"
        s!"(ite {cond} {funBody C rest R b} {acc})"
  | _ :: _, v => valueStr C R v
end

/-- Assign dense indices to the elements of each uninterpreted sort. Keep
the finite certificate's explicit domain first. Ordinary evaluation can also
return elements nested in datatypes or chosen for out-of-bounds reads. -/
def uvalIndices (M : Model) (results : List MVal := []) : Std.HashMap Nat (Std.HashMap Nat Nat) := Id.run do
  let mut seen := {}
  for v in results do seen := collect v seen
  for (_, _, v) in M.consts do seen := collect v seen
  for (_, _, v) in M.others do seen := collect v seen
  for t in M.funs do
    seen := collect t.default seen
    for (a, v) in t.entries do seen := collect v (collect a seen)
  for (seq, entries) in M.oobSeqNth do
    seen := collect seq seen
    for (_, v) in entries do seen := collect v seen
  let mut result : Std.HashMap Nat (Std.HashMap Nat Nat) := {}
  for (s, _) in M.usortElements do result := result.insert s (number {} (M.sortElements s))
  for (s, elems) in seen do
    result := result.insert s (number (result.getD s {}) elems.toList.mergeSort)
  return result
where
  number (indices : Std.HashMap Nat Nat) (xs : List Nat) : Std.HashMap Nat Nat :=
    xs.foldl (fun m i => m.insertIfNew i m.size) indices
  collect (v : MVal) (acc : Std.HashMap Nat (Std.HashSet Nat)) : Std.HashMap Nat (Std.HashSet Nat) :=
    match v with
    | .uval s i => acc.alter s fun xs => some ((xs.getD {}).insert i)
    | .app a b | .sins a b | .qcons a b => collect b (collect a acc)
    | .aconst _ d => collect d acc
    | .astore a i e => collect e (collect i (collect a acc))
    | _ => acc

/-- The `define-fun` of a declared symbol `x` (with its node, for its type). -/
def defineFun (C : PrintCtx) (x : String) (n : Node) : Option String := do
  let T ← n.checkedType
  let (args, R) := funSig T
  let xs := (List.range args.length).map fun k => s!"_arg_{k + 1}"
  let header := " ".intercalate ((xs.zip args).map fun (y, A) => s!"({y} {A.toSmtLibWith C.N})")
  let body := match C.M.const x T with
    | some v => if args.isEmpty then valueStr C T v else funBody C (args.zip xs) R v
    | none => "?"
  return s!"(define-fun {Eunoia.symbol x} ({header}) {R.toSmtLibWith C.N} {body})"

/-- Include query results in the displayed domain. A default returned by a
query can be the only occurrence of an element of an uninterpreted sort. -/
def PrintCtx.of (sc : Script) (M : Model) (finiteModelFind : Bool := false) : PrintCtx := Id.run do
  let queries := sc.commands.flatMap fun
    | .getValue ts => ts.filterMap fun q => q.node.toOption
    | _ => []
  let M := M.withDefaults sc.declared (auxiliaryFunctions queries)
  let mut values : Std.HashMap Key (TypeNode × Option MVal) := {}
  for n in queries do
    if values.contains ⟨n⟩ then continue
    let t := castMixedArith n
    let some T := t.checkedType | continue
    let v := if finiteModelFind then M.evalFinite [] Model.fuel t else M.eval t
    values := values.insert ⟨n⟩ (T, v)
  let indices := Thunk.mk fun _ => uvalIndices M (values.toList.filterMap (·.2.2))
  return { N := sc.dtNames, M, values, indices }

/-- **The model, as cvc5's `get-model` prints it.** -/
def printModel (sc : Script) (C : PrintCtx) : String := Id.run do
  let declared : Std.HashMap String Node := sc.declared.foldl (fun m (x, n) => m.insert x n) {}
  let mut lines : Array String := #["("]
  let mut sortId := 0
  for sym in sc.symbols do
    let isSort := sym.decl.startsWith "(declare-sort"
    if isSort then
      sortId := sortId + 1
      let some U := sym.names.head? | continue
      let count := max 1 (C.indices.get.getD sortId {}).size
      lines := lines.push s!"; cardinality of {U} is {count}"
      for i in [:count] do lines := lines.push s!"; rep: {uvalName (Eunoia.symbol U) i}"
      continue
    if sym.decl.startsWith "(declare-datatype" then continue
    for x in sym.names do
      let some n := declared.get? x | continue
      if let some d := defineFun C x n then lines := lines.push d
  lines := lines.push ")"
  return "\n".intercalate lines.toList

/-- **The values of terms, as cvc5's `get-value` prints them**: `((t v) …)`. -/
def printValues (C : PrintCtx) (ts : List Query) : Except String String := do
  let mut out : Array String := #[]
  for q in ts do
    let some (T, v) := C.values.get? ⟨← q.node⟩ | throw s!"a term without a type: {q.source}"
    let some v := v | throw s!"a term the model does not evaluate: {q.source}"
    out := out.push s!"({q.source} {valueStr C T v})"
  return "(" ++ " ".intercalate out.toList ++ ")"

end Telos.Frontend
