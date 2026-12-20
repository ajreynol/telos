import Telos.Solver.Expr.DType
import Telos.Solver.Theory.ModelEval
import Telos.Solver.Theory.Uf.EqualityEngine

/-!
# Building a model

`buildModel` builds a model from the equality engine's classes of the relevant
terms, the subterms of the asserted literals, as cvc5's model builder does
(`TheoryEngineModelBuilder`, from its model equality engine, and
`TheoryDatatypes::collectModelInfo`):
- each class of an uninterpreted sort is an element of its own;
- each class of a datatype with a constructor term is that constructor applied
  to its arguments' values; one without (which the theory did not need to
  split) gets a value of its own, distinct from the others', with a
  constructor its testers do not exclude (`classValues`);
- each relevant application gives an entry of its function's table, and each
  relevant selector applied to the wrong constructor an entry of the function
  of its wrong applications (every selector of the input has one);
- the constants not otherwise given a value get a default, then the
  definitions of the variables solved by preprocessing are evaluated (in
  passes, as one may use another).

The builder is not trusted: `satisfies` (`Telos/Solver/Theory/ModelEval.lean`)
checks its result.

The model is a chain of modules, each importing the one before it:
`ModelValue` (the values), `ModelEval` (evaluation, cvc5's `check_models`), and
this module.
-/

namespace Telos.Solver

/-! ## Building a model -/

/-! ### Values of datatypes -/

/-- Resolve recursive fields against their declaration block. Tuples have
one constructor whose fields are the tuple components. -/
private def consesOf (T : TypeNode) : List (List TypeNode) :=
  match T with
  | .datatype _ dd =>
    (T.dtConstructors?.getD []).map fun c => c.toList.map (TypeNode.resolveIn dd)
  | _ => T.tupleFields?.toList

/-- Construct a value with the resolved Telos datatype or tuple sort. -/
private def dtValue (T : TypeNode) (i : Nat) (args : List MVal) : Option MVal := do
  return MVal.mkDt (← ModelDatatype.of? T) i args

mutual
  /-- A value of a type of depth `d + 1` at most, by the first constructor
  with such values of its fields (each of least depth). -/
  def groundAt : Nat → TypeNode → Option MVal
    | _, .boolean => some (.bool false)
    | _, .sort s => some (.uval s 0)
    | _, .integer => some (.int 0)
    | _, .real => some (.rat 0)
    | _, .bitVector w => if w < 0 then none else some (MVal.bvZero w.toNat)
    | 0, T =>
      (consesOf T).zipIdx.findSome? fun (fs, i) =>
        if fs.isEmpty then dtValue T i [] else none
    | d + 1, T =>
      (consesOf T).zipIdx.findSome? fun (fs, i) =>
        (fs.mapM (groundMin d)).bind (dtValue T i)
  termination_by d _ => (d, 0)

  /-- A value of a type of least depth, at most `d + 1`. -/
  def groundMin : Nat → TypeNode → Option MVal
    | 0, T => groundAt 0 T
    | d + 1, T => (groundMin d T).orElse fun _ => groundAt (d + 1) T
  termination_by d _ => (d, 1)
end

/-- A value of a type: `false`, the first element of a sort, a datatype value
of least depth (within `fuel`; the first constructor among those of that
depth), so that it does not depend on the fuel. -/
def groundValue : Nat → TypeNode → Option MVal
  | 0, _ => none
  | f + 1, T => groundMin f T

/-- The type has infinitely many values (within `fuel`): a sort, or a datatype
with a constructor that has a field of the datatype (or, for mutually recursive
datatypes, of one of `seen`, which it is in) or of an infinite type. -/
def infiniteType (f : Nat) (T : TypeNode) (seen : List TypeNode := []) : Bool :=
  match f, T with
  | 0, _ => false
  | _ + 1, .sort _ => true
  | _ + 1, .integer => true
  | _ + 1, .real => true
  | _ + 1, .string | _ + 1, .sequence _ => true
  | f + 1, T =>
    (consesOf T).any fun fs => fs.any fun F => F == T || seen.contains F || infiniteType f F (T :: seen)

/-- The `k`-th value of a type, distinct for distinct `k` (for an infinite
type; for Booleans, `k` below 2): nesting a recursive constructor `k` times,
or varying an infinite field. -/
def valueAt : Nat → TypeNode → Nat → Option MVal
  | 0, _, _ => none
  | _ + 1, .boolean, k => if k < 2 then some (.bool (k == 1)) else none
  | _ + 1, .sort s, k => some (.uval s k)
  | _ + 1, .integer, k => some (.int k)
  | _ + 1, .real, k => some (.rat k)
  | _ + 1, .bitVector w, k => MVal.ofBvLiteral w k
  | _ + 1, .string, k => some (.str (List.replicate k 97))
  | f + 1, .sequence E, k => do
    let T ← ModelElement.of? E
    return .mkSeq T (List.replicate k (← valueAt f E 0))
  | f + 1, T, k =>
    let cs := (consesOf T).zipIdx
    match cs.find? (fun (fs, _) => fs.contains T) with
    | some (fs, i) =>
      if k == 0 then groundValue (f + 1) T else
      -- the first field of the datatype is the value before
      (fieldValues f T fs (valueAt f T (k - 1))).bind (dtValue T i)
    | none =>
      match cs.findSome? (fun (fs, i) => (fs.find? (infiniteType f ·)).map (fs, i, ·)) with
      | some (fs, i, F) =>
        -- a field of another datatype, which may be mutually recursive with it:
        -- nested `k` deep, as above (the first value may occur twice)
        if F.isDatatype || F.isTuple then
          if k == 0 then groundValue (f + 1) T
          else (fieldValues f F fs (valueAt f F (k - 1))).bind (dtValue T i)
        else (fieldValues f F fs (valueAt f F k)).bind (dtValue T i)
      | none => if k == 0 then groundValue (f + 1) T else none
where
  /-- The values of the fields `fs`: the first of type `F` is `v`, the others
  ground. -/
  fieldValues (f : Nat) (F : TypeNode) (fs : List TypeNode) (v : Option MVal) : Option (List MVal) :=
    let i := fs.idxOf F
    (fs.zipIdx.mapM fun (G, j) => if j == i then v else groundValue f G)

/-- The `k`-th value of a datatype whose top constructor is `i`. -/
def consValueAt (f : Nat) (T : TypeNode) (i k : Nat) : Option MVal :=
  match (consesOf T)[i]? with
  | none => none
  | some fs =>
    let vary := if fs.contains T then some T else fs.find? (infiniteType f ·)
    match vary with
    | some F => (valueAt.fieldValues f F fs (valueAt f F k)).bind (dtValue T i)
    | none => if k == 0 then (fs.mapM (groundValue f)).bind (dtValue T i) else none

/-- The default value of a type, if it has one in the model. -/
def defaultValue (T : TypeNode) : Option MVal :=
  match T with
  | .boolean => some (.bool false)
  | .sort s => some (.uval s 0)
  | .integer => some (.int 0)
  | .real => some (.rat 0)
  | .bitVector w => if w < 0 then none else some (MVal.bvZero w.toNat)
  | .datatype .. | .unitTuple | .tuple .. => groundValue 16 T
  | .set E => Model.setEmptyValue E
  | .string => some (.str [])
  | .sequence E => Model.seqEmptyValue E
  | .array I E => (defaultValue E).bind fun d =>
    let v := MVal.aconst I d
    if v.sort?.isSome then some v else none
  | _ => none

/-- The function and arguments of an application of a declared function. -/
def ufApp? : Node → Option (String × TypeNode × Array Node)
  | .app (.node .APPLY_UF (.var f T)) cs => some (f, T, cs)
  | _ => none

/-- The range of a function type after `k` arguments. -/
def rangeAfter : TypeNode → Nat → TypeNode
  | .function _ r, k + 1 => rangeAfter r k
  | T, _ => T

structure Builder where
  model : Model := {}
  /-- The table of each function symbol and each prefix of argument values. -/
  tables : Std.HashMap (ModelSymbol × TypeNode × List Nat) Nat := {}
  /-- The values, by index, for the keys of `tables`. -/
  valIndex : Array MVal := #[]

/-- A default value for a checked sort. A function gets a fresh table
whose default is built recursively from its range. -/
private def tableDefault (T : ModelSort) : Nat → StateM Builder (Option MVal)
  | 0 => pure (defaultValue T.val)
  | fuel + 1 => do
    match T with
    | ⟨.function d r, h⟩ =>
      have hv : (d.componentKind = true ∧ d.valid = true) ∧ r.valid = true := by
        simpa only [TypeNode.valid, Bool.and_eq_true] using h
      let dom : ModelSort := ⟨d, hv.1.2⟩
      let rng : ModelSort := ⟨r, hv.2⟩
      let some dflt ← tableDefault rng fuel | return none
      modifyGet fun b =>
        let v := MVal.fn b.model.funs.size dom rng
        (some v, { b with model := { b.model with funs := b.model.funs.push ⟨dom, rng, [], dflt⟩ } })
    | _ => return defaultValue T.val

/-- The index of a value, for the keys of the tables. -/
def valueIndex (v : MVal) : StateM Builder Nat := do
  match (← get).valIndex.idxOf? v with
  | some i => return i
  | none => modifyGet fun b => (b.valIndex.size, { b with valIndex := b.valIndex.push v })

/-- The table of `f` (of type `T`) after the arguments `pre`, created if
needed. -/
def tableOf (f : ModelSymbol) (T : TypeNode) (pre : List MVal) : StateM Builder (Option Nat) := do
  let key := (f, T, ← pre.mapM valueIndex)
  if let some fid := (← get).tables.get? key then return some fid
  let T@(.function ..) := rangeAfter T pre.length | return none
  if h : T.valid then
    let some (.fn fid ..) ← tableDefault ⟨T, h⟩ 64 | return none
    modify fun b => { b with tables := b.tables.insert key fid }
    return some fid
  else return none

/-- Add an entry to a table, if it has none for the argument. -/
def addToTable (fid : Nat) (a v : MVal) : StateM Builder Unit := do
  let funs ← modifyGet fun b => (b.model.funs, { b with model := { b.model with funs := #[] } })
  let funs := funs.modify fid fun t =>
    if t.entries.any (·.1.veq a) then t else { t with entries := t.entries ++ [(a, v)] }
  modify fun b => { b with model := { b.model with funs } }

/-- Record that `f` maps the arguments `args` to `v`. -/
def addEntry (f : ModelSymbol) (T : TypeNode) (args : List MVal) (v : MVal) : StateM Builder Unit :=
  go [] args
where
  go (pre : List MVal) : List MVal → StateM Builder Unit
    | [] => pure ()
    | [a] => do
      let some fid ← tableOf f T pre | return
      addToTable fid a v
    | a :: rest => do
      let some fid ← tableOf f T pre | return
      let some sub ← tableOf f T (pre ++ [a]) | return
      let some t := (← get).model.funs[sub]? | return
      addToTable fid a (.fn sub t.dom t.rng)
      go (pre ++ [a]) rest

/-- The value of a class of the equality engine that is not a datatype's,
given by its representative. -/
def classValue (ee : Uf.EE.EqualityEngine) (rep : Nat) : Option MVal :=
  let t := ee.nodes[rep]!
  match t with
  | .const (.boolean b) => some (.bool b)
  | _ => match t.typeHint with
    | some .boolean => some (.bool false)
    | some (.sort s) => some (.uval s (rep + 1))
    | _ => none

/-- The constructor of a constructor term: of an application, or a nullary
constructor. -/
def consTerm? : Node → Option (TypeNode × Nat × Array Node)
  | .const (.dtCons T i) => some (T, i, #[])
  | t => DType.consApp? t

/-- Give unconstrained BV classes unused values while their domain has room. -/
private def fillBvClasses (classes : Array (Nat × Nat)) (values : Std.HashMap Nat MVal) :
    Std.HashMap Nat MVal := Id.run do
  let used : Std.HashMap Nat (Std.HashSet Nat) := values.fold (fun used _ v =>
    match v with | .bv w k _ => used.insert w ((used.getD w {}).insert k) | _ => used) {}
  let mut values := values
  let mut next : Std.HashMap Nat Nat := {}
  for (i, w) in classes do
    if values.contains i then continue
    let taken := used.getD w {}
    let mut k := next.getD w 0
    while taken.contains k do k := k + 1
    if h : k < 2 ^ w then
      values := values.insert i (.bv w k h)
      next := next.insert w (k + 1)
    else values := values.insert i (MVal.bvZero w)
  return values

/-- **The values of the classes** of the equality engine, by representative,
as cvc5's model builder gives them (`TheoryDatatypes::collectModelInfo`): a
class of a datatype with a constructor term has the constructor applied to the
values of its arguments' classes; one with none (the theory did not need to
split it) a value of its own, distinct from the others', whose constructor is
not one its testers exclude; the others as `classValue`. -/
def classValues (ee : Uf.EE.EqualityEngine) (arith : Array (Node × Rat) := #[])
    (finiteSorts : Bool := false) (bv : Array (Node × MVal) := #[]) : Std.HashMap Nat MVal := Id.run do
  let n := ee.nodes.size
  let find (i : Nat) := Uf.EE.find ee i
  let id? (t : Node) : Option Nat := (ee.nodeIds.get? ⟨t⟩).map find
  let mut bvValues : Std.HashMap Nat MVal := bv.foldl (fun values (t, v) =>
    match id? t with | some r => values.insert r v | none => values) {}
  let mut bvClasses : Array (Nat × Nat) := #[]
  let mut bvApps : Array (Nat × Op × Array Node) := #[]
  let arithVals : Std.HashMap Key Rat := arith.foldl (fun m (t, q) => m.insert ⟨t⟩ q) {}
  let mut arithOf : Std.HashMap Nat MVal := {}
  for h : i in [0:n] do
    if ee.isInternal[i]! then continue
    let t := ee.nodes[i]
    let r := find i
    if let some (.bitVector w) := t.typeHint then
      if r == i then bvClasses := bvClasses.push (i, w.toNat)
      if let .const (.bitVector width payload) := t then
        if let some value := MVal.ofBvLiteral width payload then bvValues := bvValues.insert r value
      if let .app op cs := t then
        if Model.isBvModelKind op.getKind ||
            [.BITVECTOR_EXTRACT, .BITVECTOR_ZERO_EXTEND, .BITVECTOR_SIGN_EXTEND].contains op.getKind then
          bvApps := bvApps.push (r, op, cs)
      continue
    -- Use a numeral in an arithmetic class or a model value from its solver.
    if arithOf.contains r then continue
    let q? := match t with
      | .const (.integer k) => some (k : Rat)
      | .const (.rational q) => some q
      | _ => arithVals.get? ⟨t⟩
    if let some q := q? then
      arithOf := arithOf.insert r (if t.typeHint == some .integer then .int q.floor else .rat q)
  -- An unassigned class with a word operation takes its value from the
  -- arguments' classes, including when the result is a read of an array.
  if !bvApps.isEmpty then
    let defined : Std.HashSet Nat := bvApps.foldl (fun rs (r, _, _) => rs.insert r) {}
    bvValues := fillBvClasses (bvClasses.filter fun (r, _) => !defined.contains r) bvValues
    let mut changed := true
    while changed do
      changed := false
      for (r, op, cs) in bvApps do
        if bvValues.contains r then continue
        let some vs := cs.toList.mapM (fun c => (id? c).bind bvValues.get?) | continue
        let v := match op with
          | .kind k => Model.combineBv k cs vs
          | .indexed k is => Model.combineIdx k is.toList cs vs
          | _ => none
        if let some value@(.bv ..) := v then
          bvValues := bvValues.insert r value
          changed := true
  bvValues := fillBvClasses bvClasses bvValues
  let mut sortValues : Std.HashMap Nat MVal := {}
  if finiteSorts then
    let mut sizes : Std.HashMap Nat Nat := {}
    for i in [0:n] do
      if ee.isInternal[i]! || find i != i then continue
      if let some (.sort s) := ee.nodes[i]!.typeHint then
        let j := sizes.getD s 0
        sizes := sizes.insert s (j + 1)
        sortValues := sortValues.insert i (.uval s j)
  -- an arithmetic class with an application of arithmetic (no leaf) takes
  -- its value from those of the arguments' classes, as the model builder
  -- evaluates the terms that are not assignable
  let ratOf (v : MVal) : Option Rat := match v with
    | .int k => some k
    | .rat q => some q
    | _ => none
  let rec evalArith (vals : Std.HashMap Nat MVal) : Nat → Node → Option Rat
    | 0, _ => none
    | fuel + 1, t =>
      match t with
      | .const (.integer k) => some k
      | .const (.rational q) => some q
      | _ =>
      match (id? t).bind vals.get? |>.bind ratOf with
      | some q => some q
      | none =>
        match t with
        -- a variable that only terms of the engine have below them: its value
        -- in the arithmetic solver, or the default (`buildModel`)
        | .var _ T =>
          if (id? t).isSome then none
          else match arithVals.get? ⟨t⟩ with
            | some q => some q
            | none => if T == .integer || T == .real then some 0 else none
        | .app (.kind k) cs => do
          let vs ← cs.toList.mapM (evalArith vals fuel)
          match k, vs with
          | .ADD, vs => some (vs.foldl (· + ·) 0)
          | .MULT, vs => some (vs.foldl (· * ·) 1)
          | .SUB, [a, b] => some (a - b)
          | .NEG, [a] => some (-a)
          | .TO_REAL, [a] => some a
          | .TO_INTEGER, [a] => some (a.floor : Int)
          | .ABS, [a] => some (if a < 0 then -a else a)
          | .DIVISION, [a, b] => if b == 0 then none else some (a / b)
          | _, _ => none
        -- another leaf (a skolem of preprocessing, as `(div t 2)` purified):
        -- its value in the arithmetic solver
        | _ => arithVals.get? ⟨t⟩
  let mut changed := true
  while changed do
    changed := false
    for h : i in [0:n] do
      if ee.isInternal[i]! || arithOf.contains (find i) then continue
      let t := ee.nodes[i]
      let .app (.kind _) _ := t | continue
      if let some q := evalArith arithOf 64 t then
        arithOf := arithOf.insert (find i) (if t.typeHint == some .integer then .int q.floor else .rat q)
        changed := true
  -- an arithmetic class with no value gets a fresh one, distinct from the
  -- others (as the model builder's type enumerators do): the least `k ≥ 0` not
  -- used. The values used only grow, so the least unused one only grows, and
  -- the search goes on from the last (as a `.rat`, a value is keyed by its
  -- numerator and denominator)
  let mut usedInt : Std.HashSet Int := {}
  let mut usedRat : Std.HashSet (Int × Nat) := {}
  for (_, v) in arithOf.toList do
    match v with
    | .int k => usedInt := usedInt.insert k
    | .rat q => usedRat := usedRat.insert (q.num, q.den)
    | _ => pure ()
  let mut nextInt : Int := 0
  let mut nextRat : Int := 0
  for h : i in [0:n] do
    if ee.isInternal[i]! || find i != i || arithOf.contains i then continue
    let t := ee.nodes[i]
    if t.typeHint == some .integer then
      while usedInt.contains nextInt do nextInt := nextInt + 1
      arithOf := arithOf.insert i (.int nextInt)
      usedInt := usedInt.insert nextInt
    else if t.typeHint == some .real then
      while usedRat.contains (nextRat, 1) do nextRat := nextRat + 1
      arithOf := arithOf.insert i (.rat nextRat)
      usedRat := usedRat.insert (nextRat, 1)
  -- the strings (`TheoryStrings::collectModelValues`): a class with a
  -- constant has it; a class whose normal form (of the last full-effort
  -- check) is one non-constant component, or which has none, is atomic, and
  -- has a string of its length (the value of its length term's class) of its
  -- own; another has the concatenation of the values of its normal form's
  -- components
  let mut strConst : Std.HashMap Nat (List Nat) := {}
  let mut lenClass : Std.HashMap Nat Nat := {}
  for h : i in [0:n] do
    if ee.isInternal[i]! then continue
    match ee.nodes[i] with
    | .const (.string w) => strConst := strConst.insert (find i) w
    | .app (.kind .STRING_LENGTH) #[a] =>
      if let some r := id? a then lenClass := lenClass.insert r (find i)
    | _ => pure ()
  let strNf (r : Nat) : Option (Array Node) :=
    (ee.strings.chk.normalForms.get? ⟨ee.nodes[r]!⟩).map (·.nf)
  let isAtomic (r : Nat) : Bool :=
    !strConst.contains r && match strNf r with
      | none => true
      | some nf => nf.size == 1 && !nf[0]!.isConst
  let lenOf (r : Nat) : Option Nat :=
    match (lenClass.get? r).bind arithOf.get? with
    | some (.int k) => some k.toNat
    | _ => none
  let mut usedStr : Array (List Nat) := strConst.fold (fun acc _ w => acc.push w) #[]
  let mut strOf : Std.HashMap Nat (List Nat) := strConst
  -- a class of length one with a code term: the character of the code's value
  -- (`hasStringCode`)
  for h : i in [0:n] do
    if ee.isInternal[i]! || find i != i || ee.nodes[i].typeHint != some .string || !isAtomic i then continue
    if lenOf i != some 1 then continue
    let some a := (ee.strings.getEqcInfo? ee.nodes[i]).bind (·.codeTerm) | continue
    match (id? (Node.mkNode .STRING_TO_CODE #[a])).bind arithOf.get? with
    | some (.int c) =>
      if c ≥ 0 then
        strOf := strOf.insert i [c.toNat]
        usedStr := usedStr.push [c.toNat]
    | _ => pure ()
  for h : i in [0:n] do
    if ee.isInternal[i]! || find i != i || ee.nodes[i].typeHint != some .string || !isAtomic i then continue
    if strOf.contains i then continue
    -- the first string, by length then in order, of letters from `a`
    let start := (lenOf i).getD 0
    -- (a string too long to write down has no value: the model is then not
    -- evaluated)
    if start > 1000000 then continue
    let mut found : Option (List Nat) := none
    for L in [start : start + 8] do
      if found.isSome then break
      -- (more letters, when those up to `z` do not suffice)
      -- (at most 8192 candidates are tried, so only the last three letters
      -- change, and the powers of longer lengths do not matter)
      let base := if 26 ^ min L 8 > usedStr.size then 26 else 10000
      let count := base ^ min L 8
      let pre := List.replicate (L - 3) 97
      for k in [0 : min count 8192] do
        let m := min L 3
        let w := pre ++ (List.range m).map fun j => 97 + (k / base ^ (m - 1 - j)) % base
        if !usedStr.contains w then
          found := some w
          break
      if (lenOf i).isSome then break
    if let some w := found then
      strOf := strOf.insert i w
      usedStr := usedStr.push w
  -- the other classes: their normal forms' components, in turn
  let mut strChanged := true
  while strChanged do
    strChanged := false
    for h : i in [0:n] do
      if ee.isInternal[i]! || find i != i || ee.nodes[i].typeHint != some .string || strOf.contains i then continue
      let some nf := strNf i | continue
      let ws := nf.toList.mapM fun c => match c with
        | .const (.string w) => some w
        | _ => (id? c).bind strOf.get?
      if let some ws := ws then
        strOf := strOf.insert i ws.flatten
        strChanged := true
  -- a constructor term of each class, and the constructors its testers exclude
  let mut cons : Std.HashMap Nat Nat := {}
  let mut excluded : Std.HashMap Nat (List Nat) := {}
  let falseRep := id? Node.mkFalse
  for h : i in [0:n] do
    if ee.isInternal[i]! then continue
    let t := ee.nodes[i]
    if (consTerm? t).isSome && !cons.contains (find i) then cons := cons.insert (find i) i
    if let .app (.node .APPLY_TESTER f) #[x] := t then
      if some (find i) == falseRep then
        if let (.const (.dtCons _ c), some r) := (f, id? x) then
          excluded := excluded.insert r (c :: excluded.getD r [])
  -- a class of a datatype with selector terms but no constructor term has a
  -- constructor applied to its selector terms (`getInstCons`, the constructors
  -- with an infinite field first): the values of their classes, or fresh ones
  -- for the fields with no selector term
  let mut selTerms : Std.HashMap Nat (List (Nat × Nat × Nat)) := {}
  for h : i in [0:n] do
    if ee.isInternal[i]! then continue
    if let .app (.node .APPLY_SELECTOR f) #[x] := ee.nodes[i] then
      if let (.const (.dtSel _ c j), some r) := (f, id? x) then
        if !cons.contains r then selTerms := selTerms.insert r ((c, j, find i) :: selTerms.getD r [])
  let infField (F : TypeNode) : Bool := infiniteType 16 F
  let mut virtual : Std.HashMap Nat (TypeNode × Nat × List (Sum Nat MVal)) := {}
  for (r, sels) in selTerms.toList do
    let some T := ee.nodes[r]!.typeHint | continue
    if !T.isDatatype && !T.isTuple then continue
    let conses := consesOf T
    let ex := excluded.getD r []
    let allowed := (List.range conses.length).filter (!ex.contains ·)
    let inf := allowed.filter fun c => (conses[c]!).any fun F => F == T || infField F
    let some c := (inf ++ allowed.filter (!inf.contains ·)).head? | continue
    let mut fields : List (Sum Nat MVal) := []
    let mut ok := true
    for (F, j) in (conses[c]!).zipIdx do
      match sels.find? fun (c', j', _) => c' == c && j' == j with
      | some (_, _, cls) => fields := fields ++ [.inl cls]
      | none =>
        -- (the least value not used, as for the classes)
        if F == .integer then
          while usedInt.contains nextInt do nextInt := nextInt + 1
          usedInt := usedInt.insert nextInt
          fields := fields ++ [.inr (.int nextInt)]
        else if F == .real then
          while usedRat.contains (nextRat, 1) do nextRat := nextRat + 1
          usedRat := usedRat.insert (nextRat, 1)
          fields := fields ++ [.inr (.rat nextRat)]
        else match groundValue 16 F with
          | some v => fields := fields ++ [.inr v]
          | none => ok := false
    if ok then virtual := virtual.insert r (T, c, fields)
  -- the members of each class of sets (`getMembers`, from the membership
  -- atoms that are true), by representative
  let trueRep := id? Node.mkTrue
  let mut members : Std.HashMap Nat (List Nat) := {}
  for h : i in [0:n] do
    if ee.isInternal[i]! then continue
    if let .app (.kind .SET_MEMBER) #[x, S] := ee.nodes[i] then
      if trueRep.isSome && some (find i) == trueRep then
        if let (some xr, some sr) := (id? x, id? S) then
          let ms := members.getD sr []
          if !ms.contains xr then members := members.insert sr (ms ++ [xr])
  -- the reads of each class of arrays: the classes of their indices and of
  -- the reads, by representative (`TheoryArrays::collectModelValues`)
  let mut reads : Std.HashMap Nat (List (Nat × Nat)) := {}
  for h : i in [0:n] do
    if ee.isInternal[i]! then continue
    if let .app (.kind .SELECT) #[x, j] := ee.nodes[i] then
      if let (some xr, some jr) := (id? x, id? j) then
        let rs := reads.getD xr []
        if !rs.any (·.1 == jr) then reads := reads.insert xr (rs ++ [(jr, find i)])
  -- the default of each class of arrays that may become equal
  -- (`d_mayEqualEqualityEngine`): the next value of the element type that no
  -- other such class has (`TypeSet::nextTypeEnum`), so that arrays that cannot
  -- become equal get different values. Finite index types use the canonical
  -- element default, with differences represented by stores.
  let mut mayDefault : Std.HashMap Key MVal := {}
  let mut usedDefaults : Array MVal := #[]
  for h : i in [0:n] do
    if ee.isInternal[i]! || find i != i then continue
    let some (.array I E) := ee.nodes[i].typeHint | continue
    let key : Key := ⟨ee.arrays.mayRep ee.nodes[i]⟩
    if mayDefault.contains key then continue
    let mut d := defaultValue E
    if !finiteArrIdx I then
      for k in [0:64] do
        let v? : Option MVal := match E with
          | .integer => some (.int k)
          | .real => some (.rat k)
          | .sort s => some (.uval s (n + 1 + k))
          | .boolean => if k < 2 then some (.bool (k == 1)) else none
          | _ => none
        match v? with
        | some v => if !usedDefaults.contains v then d := some v; break
        | none => break
    if let some v := d then
      mayDefault := mayDefault.insert key v
      usedDefaults := usedDefaults.push v
  -- the sequences: an atomic class (its normal form is one component that is
  -- not a unit, or it has none) has a value of its own
  let emptySeqs : Array Nat := Id.run do
    let mut out := #[]
    for h : i in [0:n] do
      if let .const (.emptySeq _) := ee.nodes[i] then out := out.push (find i)
    return out
  let seqAtomic (r : Nat) : Bool :=
    !emptySeqs.contains r && match strNf r with
      | none => true
      | some nf => nf.size == 1 && nf[0]!.getKind != .SEQ_UNIT && id? nf[0]! == some r
  -- the values, from those of the classes without constructor terms (`fresh`)
  let rec value (fuel : Nat) (fresh : Std.HashMap Nat MVal) (r : Nat) : Option MVal :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      match cons.get? r with
      | some i =>
        match consTerm? ee.nodes[i]! with
        | some (T, c, cs) =>
          (cs.toList.mapM fun x => (id? x).bind (value fuel fresh)).bind (dtValue T c)
        | none => none
      | none =>
      match virtual.get? r with
      | some (T, c, fields) =>
        (fields.mapM fun (x : Sum Nat MVal) => match x with | .inl cls => value fuel fresh cls | .inr v => some v).bind (dtValue T c)
      | none =>
        match ee.nodes[r]!.typeHint with
        | some (.datatype ..) | some .unitTuple | some (.tuple ..) => fresh.get? r
        | some .real | some .integer => arithOf.get? r
        | some (.bitVector _) => bvValues.get? r
        | some .string => (strOf.get? r).map .str
        | some (.sequence E) =>
          -- a sequence: the values of the components of its normal form (units,
          -- and atomic classes), or one of its own
          if seqAtomic r then fresh.get? r else
          let parts : Option (List (List MVal)) := ((strNf r).getD #[]).toList.mapM fun c =>
            match c with
            | .app (.kind .SEQ_UNIT) #[x] => ((id? x).bind (value fuel fresh)).map ([·])
            | .const (.emptySeq _) => some []
            | _ => (id? c).bind fun rc =>
              if rc == r then none else (value fuel fresh rc).bind fun v => v.seqElems.map (·.2)
          parts.bind fun ps => (ModelElement.of? E).map fun T => .mkSeq T ps.flatten
        | some (.set E) =>
          -- a set: the values of its members (`collectModelValues`)
          (Model.setEmptyValue E).bind fun s => ((members.getD r []).mapM (value fuel fresh)).map s.insAll
        | some (.array I E) =>
          -- an array: the default of its class of arrays that may become equal,
          -- stored to at the index of each read of the class
          -- (`TheoryArrays::collectModelValues`)
          (mayDefault.get? ⟨ee.arrays.mayRep ee.nodes[r]!⟩ <|> defaultValue E).bind fun d =>
            (reads.getD r []).foldlM (init := MVal.aconst I d) fun acc (jc, rc) => do
              let iv ← value fuel fresh jc
              let rv ← value fuel fresh rc
              pure (MVal.astore acc iv rv)
        | _ =>
          if finiteSorts then (sortValues.get? r).orElse fun _ => classValue ee r
          else classValue ee r
  let reps := (List.range n).filter fun i => !ee.isInternal[i]! && find i == i
  let dtRep (r : Nat) := ee.nodes[r]!.typeHint.filter (fun t => t.isDatatype || t.isTuple)
  -- Atomic sequences of a given length prefer fresh values. With a finite
  -- alphabet the available words can run out even when the classes may coincide.
  let mut seqFresh : Std.HashMap Nat MVal := {}
  let seqReps := reps.filter fun r => ee.nodes[r]!.typeHint matches some (.sequence _)
  let mut usedSeq : Array (Nat × MVal) :=
    (seqReps.filterMap fun r => (value 64 {} r).map fun v => (r, v)).toArray
  let seqDisequal (r s : Nat) : Bool :=
    ee.knownDisequal ee.nodes[r]! ee.nodes[s]!
  let mut counter := 0
  for r in seqReps do
    if !seqAtomic r then continue
    let some (.sequence E) := ee.nodes[r]!.typeHint | continue
    let some elemTy := ModelElement.of? E | continue
    let L := (lenOf r).getD 0
    if L > 100000 then continue
    if infiniteType 16 E then
      let mut es : List MVal := []
      for _ in [0:L] do
        -- (a number the arithmetic classes do not have)
        let mut ev := valueAt 16 E counter
        if E == .integer || E == .real then
          while (if E == .integer then usedInt.contains (counter : Int)
                 else usedRat.contains ((counter : Int), 1)) do
            counter := counter + 1
          ev := some (if E == .integer then MVal.int counter else MVal.rat (counter : Int))
        else if let .sort s := E then ev := some (.uval s (n + counter))
        counter := counter + 1
        if let some x := ev then es := es ++ [x]
      let sv := MVal.mkSeq elemTy es
      seqFresh := seqFresh.insert r sv
      usedSeq := usedSeq.push (r, sv)
    else
      let base := ((List.range 16).filterMap (valueAt 16 E)).eraseDups
      let m := base.length
      if m == 0 then continue
      let mut candidate : Option MVal := none
      for k in [0 : min (m ^ (min L 20)) 4096] do
        let v := MVal.mkSeq elemTy ((List.range L).map fun j => base[(k / m ^ j) % m]!)
        if !usedSeq.any (fun (_, u) => u == v) then
          candidate := some v
          break
        if candidate.isNone && !usedSeq.any (fun (s, u) => u == v && seqDisequal r s) then
          candidate := some v
      if let some v := candidate then
        seqFresh := seqFresh.insert r v
        usedSeq := usedSeq.push (r, v)
  -- the values that do not depend on fresh ones are taken
  let mut used : Array MVal := #[]
  for r in reps do
    if let some v := value 64 seqFresh r then
      if (dtRep r).isSome then used := used.push v
  -- a fresh value for each class without a constructor term, which makes no
  -- two classes equal that were not (the classes whose values depend on it,
  -- such as `(cons x t)` for a fresh `t`, included)
  let dtReps := reps.filter fun r => (dtRep r).isSome
  let collisions (fresh : Std.HashMap Nat MVal) : Nat := Id.run do
    let vs := dtReps.filterMap (value 64 fresh)
    let mut seen : Array MVal := #[]
    let mut k := 0
    for v in vs do
      if seen.contains v then k := k + 1 else seen := seen.push v
    return k
  let mut fresh : Std.HashMap Nat MVal := seqFresh
  let mut base := collisions fresh
  for r in reps do
    if cons.contains r || virtual.contains r then continue
    let some T := dtRep r | continue
    let ex := excluded.getD r []
    let allowed := (List.range (consesOf T).length).filter (!ex.contains ·)
    let mut found : Option MVal := none
    for k in [0:64] do
      if found.isSome then break
      for c in allowed do
        if let some v := consValueAt 16 T c k then
          if !used.contains v then
            let n := collisions (fresh.insert r v)
            if n ≤ base then
              found := some v
              base := n
              break
    if let some v := found then
      fresh := fresh.insert r v
      used := used.push v
  let mut out : Std.HashMap Nat MVal := {}
  for r in reps do
    if let some v := value 64 fresh r then out := out.insert r v
  return out

/-- The selectors applied in nodes. -/
partial def selectorsOf (ns : List Node) : List (TypeNode × Nat × Nat) :=
  let rec go (n : Node) : StateM (Std.HashSet Key × Array (TypeNode × Nat × Nat)) Unit := do
    if (← get).1.contains ⟨n⟩ then return
    modify fun (s, a) => (s.insert ⟨n⟩, a)
    if let .app (.node .APPLY_SELECTOR f) _ := n then
      if let .const (.dtSel T i j) := f then
        let sel := (T, i, j)
        modify fun (s, a) => (s, if a.contains sel then a else a.push sel)
    if let .app _ cs := n then for c in cs do go c
  ((ns.forM go).run ({}, #[])).2.2.toList

/-- A selector on the wrong constructor is an uninterpreted function. -/
private def selectorFunction (D : TypeNode) (c j : Nat) : Option (ModelSymbol × TypeNode) := do
  return (.wrongSel c j, ← Model.wrongSelSort D c j)

/-- The model symbol and sort for a division-by-zero skolem. -/
def byZeroFn : SkolemId → Option (ModelSymbol × TypeNode)
  | .INT_DIV_BY_ZERO => some (.divByZero, .function .integer .integer)
  | .MOD_BY_ZERO => some (.modByZero, .function .integer .integer)
  | .DIV_BY_ZERO => some (.qdivByZero, .function .real .real)
  | _ => none

/-- The functions of division by zero that the divisions of `ns` use. -/
partial def byZeroOf (ns : List Node) : List (ModelSymbol × TypeNode) :=
  let rec go (n : Node) : StateM (Std.HashSet Key × Array (ModelSymbol × TypeNode)) Unit := do
    if (← get).1.contains ⟨n⟩ then return
    modify fun (s, a) => (s.insert ⟨n⟩, a)
    let f : Option (ModelSymbol × TypeNode) := match n.getKind with
      | .INTS_DIVISION => byZeroFn .INT_DIV_BY_ZERO
      | .INTS_MODULUS => byZeroFn .MOD_BY_ZERO
      | .DIVISION => byZeroFn .DIV_BY_ZERO
      | _ => none
    if let some fT := f then modify fun (s, a) => (s, if a.contains fT then a else a.push fT)
    if let .app _ cs := n then for c in cs do go c
  ((ns.forM go).run ({}, #[])).2.2.toList

/-- Set the value of a constant. -/
def setConst (x : String) (T : TypeNode) (v : MVal) (b : Builder) : Builder :=
  { b with model := { b.model with consts := b.model.consts.insert (.const x) (T, v) } }

/-- The relevant terms (`Theory::computeRelevantTerms`): the subterms of the
asserted literals. Model construction considers only these, as cvc5's model
equality engine does. -/
partial def relevantTerms (asserted : Array Node) : Std.HashSet Key :=
  let rec go (n : Node) : StateM (Std.HashSet Key) Unit := do
    if (← get).contains ⟨n⟩ then return
    modify (·.insert ⟨n⟩)
    match n with
    | .app _ cs => for c in cs do go c
    | _ => pure ()
  ((asserted.forM go).run {}).2

/-- **Build a model** from the equality engine's classes of the relevant terms
`relevant`, for the free constants `syms` of the input assertions `inputs`,
and the definitions `defs` (`x := t`) of the variables solved by
preprocessing, in order; the Boolean variables the equality engine does not
have get their values from the literals `asserted` (the SAT solver's). -/
def buildModelWithValues (ee : Uf.EE.EqualityEngine) (vals : Std.HashMap Nat MVal)
    (relevant : Std.HashSet Key) (syms : List Node)
    (defs : List (Node × Node)) (inputs : List Node)
    (arith : Array (Node × Rat)) (asserted : Array Node) (bv : Array (Node × MVal) := #[]) : Model := Id.run do
  let mut b : Builder := {}
  let valOf (t : Node) : Option MVal := (ee.nodeIds.get? ⟨t⟩).bind fun j => vals.get? (Uf.EE.find ee j)
  -- Auxiliary functions can share a symbol across different declared sorts.
  let mut aux : Array (ModelSymbol × TypeNode) := #[]
  let mut seqReads : Array (Node × Node × MVal) := #[]
  -- the constants and applications of the engine that are relevant
  for h : i in [0:ee.nodes.size] do
    if ee.isInternal[i]! then continue
    let t := ee.nodes[i]
    if !relevant.contains ⟨t⟩ then continue
    let some v := vals.get? (Uf.EE.find ee i) | continue
    match t with
    | .var x T => b := setConst x T v b
    | .app (.kind .SEQ_NTH) #[s, j] => seqReads := seqReads.push (s, j, v)
    | .app (.node .APPLY_SELECTOR f) #[x] =>
      -- a selector applied to another constructor: an entry of the function
      -- of its wrong applications
      if let (.const (.dtSel D c j), some vx) := (f, valOf x) then
        if let .dtc U i := vx.head then
          if i == c && U.val == D then continue
        if let some entry@(key, T) := selectorFunction D c j then
          if !aux.contains entry then aux := aux.push entry
          b := ((addEntry key T [vx] v).run b).2
    | .app (.node .APPLY_UF (.skolem id #[])) #[x] =>
      if let (some entry@(key, T), some vx) := (byZeroFn id, valOf x) then
        if !aux.contains entry then aux := aux.push entry
        b := ((addEntry key T [vx] v).run b).2
    | _ => match ufApp? t with
      | some (f, T, cs) =>
        let args := cs.toList.filterMap valOf
        if args.length == cs.size then
          b := ((addEntry (.const f) T args v).run b).2
      | none => pure ()
  -- every selector applied in the input has one, so that each of its
  -- applications evaluates (to the table's default when the engine has no
  -- entry)
  -- every function of division by zero the input uses has one, too
  for entry in byZeroOf inputs do
    if !aux.contains entry then aux := aux.push entry
  for (D, c, j) in selectorsOf inputs do
    if let some entry := selectorFunction D c j then
      if !aux.contains entry then aux := aux.push entry
  for (key, T) in aux do
    let (fid, b') := (tableOf key T []).run b
    b := b'
    if let some fid := fid then
      let t := b.model.funs[fid]!
      b := { b with model := { b.model with others := b.model.others.push (key, T, .fn fid t.dom t.rng) } }
  -- the function symbols: their top table
  for f in syms do
    if let .var x T := f then
      if let .function _ _ := T then
        let (fid, b') := (tableOf (.const x) T []).run b
        b := b'
        if let some fid := fid then
          let t := b.model.funs[fid]!
          b := setConst x T (.fn fid t.dom t.rng) b
  -- the arithmetic solver's values of its variables
  for (x, q) in arith do
    if let .var name T := x then
      b := setConst name T (if T == .integer then .int q.floor else .rat q) b
  for (t, v) in bv do
    if let .var x T := t then
      if (b.model.const x T).isNone then b := setConst x T v b
  -- the Boolean variables the SAT solver assigned (not in the equality engine)
  for l in asserted do
    match l with
    | .var name .boolean =>
      if (b.model.const name .boolean).isNone then b := setConst name .boolean (.bool true) b
    | .app (.kind .NOT) #[.var name .boolean] =>
      if (b.model.const name .boolean).isNone then b := setConst name .boolean (.bool false) b
    | _ => pure ()
  -- the other constants: the defaults of those not defined, then the
  -- definitions (which may use them), then the defaults of the rest
  let defined := defs.map (·.1)
  for x in syms do
    if let .var name T := x then
      if (b.model.const name T).isNone && !defined.contains x then
        if let some v := defaultValue T then b := setConst name T v b
  -- Equal sequence values share a table of reads.
  for (s, j, v) in seqReads do
    let some seq := b.model.eval s <|> valOf s | continue
    let some (.int i) := b.model.eval j <|> valOf j | continue
    let some (T, es) := seq.seqElems | continue
    if (0 ≤ i && i.toNat < es.length) || seq.sort? != some (.sequence T.val) || v.sort? != some T.val then continue
    let entries := ((b.model.oobSeqNth.find? (·.1.veq seq)).map (·.2)).getD []
    let rest := b.model.oobSeqNth.filter fun (s', _) => !s'.veq seq
    let oobSeqNth := (seq, (i, v) :: entries) :: rest
    b := { b with model := { b.model with oobSeqNth } }
  -- (in passes: a definition may use one that comes later)
  let mut pending := defs
  for _ in [0:defs.length] do
    if pending.isEmpty then break
    let mut rest := []
    for (x, t) in pending do
      if let .var name T := x then
        match b.model.eval t with
        | some v => b := setConst name T v b
        | none => rest := rest ++ [(x, t)]
    pending := rest
  -- A purification skolem of a slice of `x` (`@purify ((_ extract hi lo) x)`,
  -- from a solved BV slice) evaluates as that slice of `x`. So `x`'s definition
  -- can't be evaluated before `x` has a value, and the default would lose the
  -- bit-blaster's value of the skolem. Seed `x` with those values instead.
  -- Evaluating the definition below then gives `x` a value that agrees with them.
  for (x, _) in pending do
    let .var name T := x | continue
    if (b.model.const name T).isSome then continue
    let .bitVector width := T | continue
    if width < 0 then continue
    let w := width.toNat
    let seed := bv.foldl (fun acc (t, v) => match t, v with
      | .skolem .PURIFY #[.app (.indexed .BITVECTOR_EXTRACT #[_, lo]) #[y]], .bv _ n _ =>
        if y == x then acc ||| (n <<< lo.toNat) else acc
      | _, _ => acc) 0
    if seed != 0 then
      b := setConst name T (.bv w (seed % 2 ^ w) (Nat.mod_lt _ (Nat.two_pow_pos w))) b
  for x in syms do
    if let .var name T := x then
      if (b.model.const name T).isNone then
        if let some v := defaultValue T then b := setConst name T v b
  -- A solved BV slice can retain an unconstrained slice of the original
  -- variable under a purification skolem. The default supplies that slice,
  -- and evaluating the definition then repairs the constrained bits.
  for (x, t) in pending do
    if let .var name T := x then
      if let some v := b.model.eval t then b := setConst name T v b
  return b.model

def buildModel (ee : Uf.EE.EqualityEngine) (relevant : Std.HashSet Key) (syms : List Node)
    (defs : List (Node × Node)) (inputs : List Node)
    (arith : Array (Node × Rat) := #[]) (asserted : Array Node := #[])
    (bv : Array (Node × MVal) := #[]) : Model :=
  buildModelWithValues ee (classValues ee arith (bv := bv)) relevant syms defs inputs arith asserted bv

/-- The finite interpretation of the equality engine's classes and function tables. -/
def buildFiniteModel (ee : Uf.EE.EqualityEngine) (vals : Std.HashMap Nat MVal) (syms : List Node)
    (defs : List (Node × Node)) (inputs : List Node) (asserted : Array Node)
    (bv : Array (Node × MVal) := #[]) : Model :=
  let model := buildModelWithValues ee vals (relevantTerms asserted) syms defs inputs #[] asserted bv
  let usortElements := vals.fold (fun dom _ v => match v with
    | .uval s (i + 1) => dom.alter s fun vs => some ((i + 1) :: vs.getD [])
    | .uval s 0 => if dom.contains s then dom else dom.insert s []
    | _ => dom) ({} : Std.HashMap Nat (List Nat))
  { model with usortElements := usortElements.map fun _ vs => vs.mergeSort }

/-- The free constants of nodes. -/
partial def freeConsts (ns : List Node) : List Node :=
  let rec go (n : Node) : StateM (Std.HashSet Key × Array Node) Unit := do
    if (← get).1.contains ⟨n⟩ then return
    modify fun (s, a) => (s.insert ⟨n⟩, a)
    match n with
    | .var .. => modify fun (s, a) => (s, a.push n)
    | .app op cs => do
      if let .node _ f := op then go f
      for c in cs do go c
    | .skolem _ cs => for c in cs do go c
    | _ => pure ()
  ((ns.forM go).run ({}, #[])).2.2.toList

end Telos.Solver
