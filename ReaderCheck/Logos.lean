import Cpc.Api
import Telos.Frontend.Script

/-!
# Reading a script's terms through Logos's parser

telos reads the terms of a script directly (`Telos/Frontend/Elab.lean`), as
Logos's parser reads them. This is the other path, kept off telos: the terms
read through Logos's parser, then translated to nodes (`Node.ofEo`), to check
that the two readers agree (`telos-reader-check`, `ReaderCheckMain.lean`).
Logos's parser defines what an SMT-LIB term means in CPC; the direct reader
copies its rules.

The script, read up to its terms (`prepareScript`), is rewritten into a Eunoia
input that Logos's parser accepts: declarations are kept, a declared constant
`x` becomes the assumption `(assume @sN (= x x))`, as does a query `t`, and an
assertion `t` becomes `(assume @sN t)`; each term is taken back from its
assumption. Logos numbers declared constants and sorts (`UConst i`, `USort i`)
in declaration order; that numbering is replayed to map constants back to
their names (`nameConsts`), so that they become `Node.var`s.
-/

open Eo Logos SmtEval

namespace Telos.ReaderCheck

open Telos.Frontend

private structure LetName where
  name : String
  isLocal : Bool

private structure LetLowering where
  used : Std.HashMap String Nat
  next : Nat := 0
  definitions : Array Sexp := #[]

private abbrev LetM := StateT LetLowering (Except String)

private def freshLetName : LetM String := do
  let st ← get
  let mut i := st.next
  while st.used.contains s!"@telos.let{i}" do i := i + 1
  modify fun s => { s with next := i + 1 }
  return s!"@telos.let{i}"

private def defineLet (name : String) (params : List String) (body : Sexp) : LetM Unit :=
  -- CPC reads the arguments before substituting them as terms. The declared
  -- parameter sorts have no effect on a macro.
  let args := params.map fun p => Sexp.expr [.atom p, .atom "Bool"]
  modify fun s => { s with definitions := s.definitions.push (.expr [.atom "define", .atom name, .expr args, body]) }

private def inBinder (env : Std.TreeMap String LetName) (bs : List Sexp) : Std.TreeMap String LetName :=
  bs.foldl (fun env b => match b with
    | .expr [.atom x, _] => env.insert x ⟨x, true⟩
    | _ => env) env

/-- Lower SMT-LIB `let` to CPC definitions. Outside binders a right-hand side
gets a shared definition. Under a binder a macro takes the binding values and
any enclosing variables its body uses. Each right-hand side is read in the
outer scope and is passed as a term, so repeated uses share the parsed term. -/
private partial def lowerLets (env : Std.TreeMap String LetName) (underBinder : Bool) (s : Sexp) : LetM Sexp := do
  match s with
  | .atom a => return .atom ((env[a]?).map (·.name) |>.getD a)
  | .expr [.atom "let", .expr bs, body] =>
    if bs.isEmpty then return ← lowerLets env underBinder body
    let mut bodyEnv := env
    let mut bindings : Array (String × Sexp) := #[]
    let mut names : Std.HashSet String := {}
    for b in bs do
      let .expr [name, t] := b | throw s!"Error: expected a let binding, got {b}"
      let (x, _) ← (Logos.Parser.parseSymbol (T := Term) name).run {}
      if names.contains x then throw s!"Error: repeated let binding {x}"
      names := names.insert x
      let p ← freshLetName
      let value ← lowerLets env underBinder t
      if !underBinder then defineLet p [] value
      bindings := bindings.push (p, value)
      bodyEnv := bodyEnv.insert x ⟨p, underBinder⟩
    if !underBinder then return ← lowerLets bodyEnv false body
    let mut captures : Array (String × String) := #[]
    for (x, binding) in env.toList do
      if !binding.isLocal || names.contains x then continue
      let p ← freshLetName
      captures := captures.push (p, binding.name)
      bodyEnv := bodyEnv.insert x ⟨p, true⟩
    let body ← lowerLets bodyEnv true body
    let used := countAtoms {} body
    captures := captures.filter fun (p, _) => used.contains p
    let f ← freshLetName
    defineLet f (bindings.toList.map Prod.fst ++ captures.toList.map Prod.fst) body
    return .expr (.atom f :: bindings.toList.map Prod.snd ++ captures.toList.map (Sexp.atom ∘ Prod.snd))
  | .expr [.atom q, .expr bs, body] =>
    if isBinderHead q then
      return .expr [.atom q, .expr bs, ← lowerLets (inBinder env bs) true body]
    if q == "as" || q == "_" then return s
    return .expr (← [.atom q, .expr bs, body].mapM (lowerLets env underBinder))
  | .expr xs =>
    if xs.head? == some (.atom "as") || xs.head? == some (.atom "_") then return s
    return .expr (← xs.mapM (lowerLets env underBinder))

def scriptAssume (name : String) (t : Sexp) : Sexp :=
  .expr [.atom "assume", .atom name, t]

def scriptQuery (i : Nat) (t : Sexp) : Sexp :=
  scriptAssume s!"@s{i}" (.expr [.atom "=", t, t])

def parseScriptTerms (cmds : Array Sexp) : Except String (List Term) := do
  let used := cmds.foldl countAtoms {}
  let cmds ← if !used.contains "let" then pure cmds else do
    let (out, _) ← (do
      let mut out := #[]
      for cmd in cmds do
        let cmd ← match cmd with
          | .expr [.atom "define", f, .expr ps, t] =>
            pure (.expr [.atom "define", f, .expr ps, ← lowerLets (inBinder {} ps) (!ps.isEmpty) t])
          | .expr [.atom "assume", .atom name, t] =>
            pure (scriptAssume name (← lowerLets {} false t))
          | _ => pure cmd
        out := (out ++ (← get).definitions).push cmd
        modify fun s => { s with definitions := #[] }
      return out : LetM _).run { used }
    pure out
  return (← parseProof ("\n".intercalate (cmds.toList.map Sexp.serialize))).1


/-- `nameConsts`, visiting each shared subterm once: the parser shares the terms
of `let`s, which a tree walk unfolds, and computes each constant's number once. -/
unsafe def nameConstsImpl (name : Nat → Option String) (t : Term) : Term :=
  (go t).run' ({}, {})
where
  go (t : Term) : StateM (Std.HashMap USize Term × Std.HashMap Nat Nat) Term := do
    let k := ptrAddrUnsafe t
    if let some r := (← get).1[k]? then return r
    let r ← match t with
      | .UConst i T => do
        let T ← go T
        match (← get).2[i]? with
        | some j => pure (.UConst j T)
        | none =>
          match name i with
          | some s =>
            let j := constId s
            modify fun (m, ids) => (m, ids.insert i j)
            pure (.UConst j T)
          | none => pure (.UConst i T)
      | .Apply f a => pure (.Apply (← go f) (← go a))
      | .Var n T => pure (.Var n (← go T))
      | .UOp1 op i => pure (.UOp1 op (← go i))
      | .UOp2 op i j => pure (.UOp2 op (← go i) (← go j))
      | .UOp3 op i j k => pure (.UOp3 op (← go i) (← go j) (← go k))
      | t => pure t
    modify fun (m, ids) => (m.insert k r, ids)
    return r

/-- Renumber the constants the parser numbered in declaration order by their
names (`constId`), as `Node.toEo` numbers them. -/
@[implemented_by nameConstsImpl]
partial def nameConsts (name : Nat → Option String) : Term → Term
  | .UConst i T =>
    let T := nameConsts name T
    match name i with
    | some s => .UConst (constId s) T
    | none => .UConst i T
  | .Apply f a => .Apply (nameConsts name f) (nameConsts name a)
  | .Var n T => .Var n (nameConsts name T)
  | .UOp1 op i => .UOp1 op (nameConsts name i)
  | .UOp2 op i j => .UOp2 op (nameConsts name i) (nameConsts name j)
  | .UOp3 op i j k => .UOp3 op (nameConsts name i) (nameConsts name j) (nameConsts name k)
  | t => t

/-- The left-hand side of `(= t t)`. -/
def eqLhs? : Term → Option Term
  | .Apply (.Apply (.UOp UserOp.eq) t) _ => some t
  | _ => none

/-- The innermost subterm of `t` that `Node.ofEo` does not read (one whose
arguments it reads), for the error: the operator telos does not support. -/
partial def unreadable (t : Term) : Term :=
  let (_, xs) := eoSpine t
  -- the arguments, with the elements of lists (of `distinct`, of a binder's
  -- variables) in place of the lists
  let rec elems (x : Term) : List Term :=
    match eoSpine x with
    | (.__eo_List_cons, [y, rest]) | (.UOp UserOp._at__at_TypedList_cons, [y, rest]) => y :: elems rest
    | (.__eo_List_cons, _) | (.UOp UserOp._at__at_TypedList_cons, _) => []
    | _ => if x == .__eo_List_nil then [] else [x]
  match (xs.flatMap elems).find? fun x => (Node.ofEo [] x).isNone with
  | some x => unreadable x
  | none => t

/-- The error for a term that `Node.ofEo` does not read. -/
def unsupportedTerm (t : Term) : String :=
  let s := Eunoia.print {} (unreadable t)
  s!"the term uses an operator telos does not support yet: {if s.length ≤ 160 then s else (s.take 160).toString ++ "…"}"

/-- Read a node from a term of the script, with the nodes of the declared
constants `consts` (`Node.ofEoIn`). -/
def toNode (name : Nat → Option String) (t : Term) (consts : Std.HashMap Nat Node := {}) :
    Except String Node :=
  match eqLhs? t with
  | none => .error "internal error: unexpected assumption"
  | some t =>
    let t := nameConsts name t
    match Node.ofEo [] t consts with
    | some n => .ok n
    | none => .error (unsupportedTerm t)

/-- `toNode`, with the cache `c` of `Node.ofEoWith`, and the cache after. -/
def toNodeWith (c : Node.OfEoCache) (name : Nat → Option String) (t : Term)
    (keepCacheOnError : Bool := true) :
    Except String Node × Node.OfEoCache :=
  match eqLhs? t with
  | none => (.error "internal error: unexpected assumption", c)
  | some t =>
    let t := nameConsts name t
    match Node.ofEoWith c [] t keepCacheOnError with
    | (some n, c) => (.ok n, c)
    | (none, c) => (.error (unsupportedTerm t), c)

/-! ### Annotations of quantifiers

Logos's parser has no attributes (`!`: CPC has no patterns). An annotated
quantifier `(forall bs (! body :pattern (p₁ … pₙ) :no-pattern t :qid n))` is
read without its annotation, and its annotation is read on the side: the
quantifier and each term of its annotation are read as assumptions of their
own, in the binders and `let`s around the quantifier (`Frame`), then put back
on the quantifier's node as its pattern list (`INST_PATTERN_LIST`). A `:named`
term is read as its term. -/

/-- A binder or `let` around a subterm. -/
inductive Frame where
  | binder (head : String) (bs : Sexp)
  | lets (bs : Sexp)

/-- `s` in the frames (the innermost first). -/
def wrapFrames (fs : List Frame) (s : Sexp) : Sexp :=
  fs.foldl (fun s f => match f with
    | .binder h bs => .expr [.atom h, bs, s]
    | .lets bs => .expr [.atom "let", bs, s]) s

/-- The number of binders of the frames. -/
def Frame.binders (fs : List Frame) : Nat := (fs.filter fun | .binder .. => true | _ => false).length

/-- An element of an annotation: a pattern, an excluded term, or `:qid`. -/
inductive AnnotElem where
  | pattern (ts : List Sexp)
  | noPattern (t : Sexp)
  | qid (name : String)

/-- An annotated quantifier: its frames, the quantifier without its
annotation, and the annotation. -/
structure Annot where
  /-- The command it is in. -/
  item : Nat := 0
  frames : List Frame
  quant : Sexp
  bs : Sexp
  elems : List AnnotElem

/-- The attributes of a `!`: the annotation's elements, and whether all are
supported. -/
partial def readAttrs : List Sexp → Except String (List AnnotElem)
  | [] => pure []
  -- (cvc5's parser ignores an empty pattern)
  | .atom ":pattern" :: .expr [] :: rest => readAttrs rest
  | .atom ":pattern" :: .expr ts :: rest => return .pattern ts :: (← readAttrs rest)
  | .atom ":no-pattern" :: t :: rest => return .noPattern t :: (← readAttrs rest)
  | .atom ":qid" :: .atom n :: rest => return .qid n :: (← readAttrs rest)
  | .atom ":named" :: .atom _ :: rest => readAttrs rest
  -- (cvc5 ignores these)
  | .atom ":skolemid" :: _ :: rest | .atom ":weight" :: _ :: rest => readAttrs rest
  | a :: _ => throw s!"unsupported attribute: {a.serialize}"

/-- `s` without its annotations, and the annotated quantifiers in it. -/
partial def stripAnnots (fs : List Frame) (s : Sexp) : Except String (Sexp × Array Annot) := do
  match s with
  | .expr [.atom q, bs, body] =>
    if q == "forall" || q == "exists" then
      let fs' := Frame.binder q bs :: fs
      match body with
      | .expr (.atom "!" :: b :: attrs) =>
        let (b', as) ← stripAnnots fs' b
        let elems ← readAttrs attrs
        let quant := Sexp.expr [.atom q, bs, b']
        if elems.isEmpty then return (quant, as)
        return (quant, as.push { frames := fs, quant, bs, elems })
      | _ =>
        let (b', as) ← stripAnnots fs' body
        return (.expr [.atom q, bs, b'], as)
    else if q == "let" then
      let (bs', as₁) ← stripAnnots fs bs
      -- the frame has the bindings without their annotations (`bs'`), since
      -- the terms read in it go to Logos's parser
      let (b', as₂) ← stripAnnots (Frame.lets bs' :: fs) body
      return (.expr [.atom q, bs', b'], as₁ ++ as₂)
    else
      let (cs, as) ← stripList fs [bs, body]
      return (.expr (.atom q :: cs), as)
  | .expr [.atom "!", t, .atom ":named", .atom _] => stripAnnots fs t
  | .expr (.atom "!" :: _) => throw s!"unsupported annotation: {s.serialize}"
  | .expr cs =>
    let (cs', as) ← stripList fs cs
    return (.expr cs', as)
  | s => return (s, #[])
where
  stripList (fs : List Frame) (cs : List Sexp) : Except String (List Sexp × Array Annot) :=
    cs.foldlM (fun (acc, as) c => do
      let (c', as') ← stripAnnots fs c
      return (acc ++ [c'], as ++ as')) ([], #[])

/-- The assumptions that read an annotation: its quantifier, then each term
of its patterns and excluded terms, each as `(forall bs (= t t))`, in the
frames. -/
def Annot.reads (a : Annot) : List Sexp :=
  let term (t : Sexp) := wrapFrames a.frames (.expr [.atom "forall", a.bs, .expr [.atom "=", t, t]])
  wrapFrames a.frames a.quant :: a.elems.flatMap fun
    | .pattern ts => ts.map term
    | .noPattern t => [term t]
    | .qid _ => []

/-- The node of `t` read in `k` binders: its body below them. -/
def peelBinders : Nat → Node → Node
  | 0, n => n
  | k + 1, n => peelBinders k (n.getChildren[1]?.getD n)

/-- The string constant of a name. -/
def strConst (s : String) : Node := .const (.string (s.toList.map Char.toNat))

/-- The quantifier and its pattern list, from the nodes its assumptions read
(`Annot.reads`). -/
def Annot.build (a : Annot) (nodes : List Node) : Option (Node × Node) := do
  let k := Frame.binders a.frames
  let q ← nodes.head?
  let q := peelBinders k q
  let mut rest := nodes.tail
  let term (n : Node) : Node := ((peelBinders (k + 1) n).getChildren[0]?).getD n
  let mut ps : Array Node := #[]
  for e in a.elems do
    match e with
    | .pattern ts =>
      let (here, more) := (rest.take ts.length, rest.drop ts.length)
      rest := more
      ps := ps.push (.app (.kind .INST_PATTERN) (here.map term).toArray)
    | .noPattern _ =>
      let some t := rest.head? | none
      rest := rest.tail
      ps := ps.push (.app (.kind .INST_NO_PATTERN) #[term t])
    | .qid n => ps := ps.push (.app (.kind .INST_ATTRIBUTE) #[strConst "qid", strConst n])
  let .app (.kind k) #[_, _] := q | none
  if !k.isQuantifier then none else
    return (q, .app (.kind .INST_PATTERN_LIST) ps)

/-- Attach the pattern lists in `σ`, looking up each quantifier before its
children change and attaching its list after visiting the nested quantifiers.
Cache each result to preserve sharing of `let` subterms. -/
partial def annotate (σ : Std.HashMap Key Node) (n : Node) : Node :=
  if σ.isEmpty then n else (visit n).run' {}
where
  visit (n : Node) : StateM (Std.HashMap Key Node) Node := do
    match n with
    | .app op cs =>
      let key : Key := ⟨n⟩
      if let some result := (← get)[key]? then return result
      let patterns := σ[key]?
      let cs ← cs.mapM visit
      let result := Node.app op (patterns.elim cs cs.push)
      modify (·.insert key result)
      return result
    | n => return n

/-! ## The check -/

/-- The Eunoia input that reads the items of the script, and the annotated
quantifiers of its terms (read after the items, `Annot.reads`). -/
def eunoiaInput (p : Prepared) : Except String (Array Sexp × Array Annot) := do
  let mut out : Array Sexp := #[]
  let mut annots : Array Annot := #[]
  let mut item := 0
  let mut sorts : Array String := #[]
  for i in p.inputs do
    match i with
    | .term t =>
      let some (k, _) := p.items[item]? | throw "internal error: a term without an item"
      match k with
      | .value => out := out.push (scriptQuery item t)
      | .simplify | .assert =>
        let (t, as) ← stripAnnots [] t
        annots := annots ++ as.map ({ · with item })
        out := out.push (if k == .simplify then scriptQuery item t else scriptAssume s!"@s{item}" t)
      | .decl => throw "internal error: a term read as a declaration"
      item := item + 1
    | .cmd s =>
      match s with
      | .expr [.atom "declare-const", .atom x, ty] =>
        out := out.push s
        -- (a sort, unless `Type` is a sort the script declared)
        if ty == .atom "Type" && !sorts.contains "Type" then sorts := sorts.push x
        else
          out := out.push (scriptQuery item (.atom (Eunoia.symbol x)))
          item := item + 1
      | .expr [.atom "declare-fun", .atom x, _, _] =>
        out := out.push s
        out := out.push (scriptQuery item (.atom (Eunoia.symbol x)))
        item := item + 1
      | .expr [.atom "declare-sort", .atom x, _] =>
        sorts := sorts.push x
        out := out.push s
      | .expr [.atom "declare-datatype", .atom name, body] =>
        -- as `declare-datatypes`, which Logos's parser reads
        let dd ← readConstructors body
        let arity := Sexp.atom (toString dd.params.length)
        out := out.push (.expr [.atom "declare-datatypes", .expr [.expr [.atom name, arity]], .expr [body]])
      -- a macro, as Eunoia's `define` (without the return type)
      | .expr [.atom "define-fun", f, args, _, body] =>
        out := out.push (.expr [.atom "define", f, args, body])
      | s => out := out.push s
  for a in annots do
    for r in a.reads do
      out := out.push (scriptAssume s!"@a{out.size}" r)
  return (out, annots)

/-- The items of the script as Logos's parser reads them (`none` for a
declared constant it does not read as that constant). -/
def logosReads (p : Prepared) : Except String (Array (Option (Except String Node))) := do
  let (eunoia, annots) ← eunoiaInput p
  let assums ← parseScriptTerms eunoia
  let constName := fun i => p.consts[i - 1]?
  let read := p.items.toList.zip assums
  -- the declared constants, each read once (only when no two declarations
  -- have the same name: they are keyed by `constId` of the name)
  let distinctNames := (p.consts.foldl (fun (m : Std.HashSet String) c => m.insert c) {}).size == p.consts.size
  let (cmap, c₀) : Std.HashMap Nat Node × Node.OfEoCache := if !distinctNames then ({}, {}) else
    read.foldl (init := ({}, {})) fun (m, c) ((k, src), t) =>
      if k != .decl then (m, c) else
      match toNodeWith c constName t (keepCacheOnError := false) with
      | (.ok n@(.var x _), c) => (if x == src then m.insert (constId x) n else m, c)
      | (_, c) => (m, c)
  let mut cache : Node.OfEoCache := { types := c₀.types, dtDecls := c₀.dtDecls, consts := cmap }
  -- the pattern lists of the annotated quantifiers, by item
  let mut aux := assums.drop p.items.size
  let mut σs : Std.HashMap Nat (Std.HashMap Key Node) := {}
  for a in annots do
    let k := a.reads.length
    let mut nodes : List Node := []
    for t in (aux.take k).reverse do
      let (r, c) := Node.ofEoWith cache [] (nameConsts constName t) (keepCacheOnError := false)
      cache := c
      if let some n := r then nodes := n :: nodes
    aux := aux.drop k
    if nodes.length == k then
      if let some (q, patterns) := a.build nodes then
        σs := σs.insert a.item (((σs.get? a.item).getD {}).insert ⟨q⟩ patterns)
  let mut out := #[]
  for (((k, src), t), i) in read.zipIdx do
    let σ := (σs.get? i).getD {}
    match k with
    | .simplify | .value =>
      let (r, c) := toNodeWith cache constName t (keepCacheOnError := false)
      cache := c
      out := out.push (some (r.map (annotate σ)))
    | .assert =>
      let t := nameConsts constName t
      let (r, c) := Node.ofEoWith cache [] t (keepCacheOnError := false)
      cache := c
      out := out.push (some (match r with
        | some n => .ok (annotate σ n)
        | none => .error (unsupportedTerm t)))
    | .decl =>
      let (r, c) := toNodeWith cache constName t (keepCacheOnError := false)
      cache := c
      out := out.push (match r with
        | .ok n@(.var x _) => if x == src then some (.ok n) else none
        | _ => none)
  return out

/-- Equality of nodes, each pair of shared subterms compared once (`==`
unfolds a DAG into its tree). -/
unsafe def nodeEqImpl (a b : Node) : Bool :=
  (go a b).run' {}
where
  go (a b : Node) : StateM (Std.HashSet (USize × USize)) Bool := do
    if ptrAddrUnsafe a == ptrAddrUnsafe b then return true
    if a.hash != b.hash then return false
    let key := (ptrAddrUnsafe a, ptrAddrUnsafe b)
    if (← get).contains key then return true
    let eq ← match a, b with
      | .app f cs, .app g ds =>
        if cs.size != ds.size then pure false else
        let opEq ← match f, g with
          | .node k x, .node l y => if k == l then go x y else pure false
          | f, g => pure (f == g)
        if !opEq then pure false else
        (cs.zip ds).allM fun (c, d) => go c d
      | .skolem i cs, .skolem j ds =>
        if i != j || cs.size != ds.size then pure false
        else (cs.zip ds).allM fun (c, d) => go c d
      | a, b => pure (a == b)
    if eq then modify (·.insert key)
    return eq

/-- Equality of nodes (`nodeEqImpl` when compiled). -/
@[implemented_by nodeEqImpl]
def nodeEq (a b : Node) : Bool := a == b

/-- The smallest subterms where two nodes differ. -/
partial def firstDiff (a b : Node) : Node × Node :=
  match a, b with
  | .app f cs, .app g ds =>
    if f == g && cs.size == ds.size then
      match (cs.zip ds).find? (fun (c, d) => !nodeEq c d) with
      | some (c, d) => firstDiff c d
      | none => (a, b)
    else
      match f, g with
      | .node _ x, .node _ y => if !nodeEq x y then firstDiff x y else (a, b)
      | _, _ => (a, b)
  | _, _ => (a, b)

/-- The first item read differently by the two readers, as an error. -/
def compareReads (items : Array (ItemKind × String)) (old new : Array (Except String Node)) :
    Except String Unit := do
  for i in [0:items.size] do
    let src := (items[i]!).2
    let src := if src.length ≤ 200 then src else (src.take 200).toString ++ "…"
    match old[i]?, new[i]? with
    | some (.ok a), some (.ok b) =>
      if !nodeEq a b then
        let (x, y) := firstDiff a b
        let shw (n : Node) : String := ((toString (repr n)).take 3000).toString
        throw s!"reader mismatch on item {i} ({src}):\n logos:  {a}\n direct: {b}\n at logos:  {shw x}\n at direct: {shw y}"
    | some (.error _), some (.error _) => pure ()
    | some (.ok a), some (.error e) =>
      throw s!"reader mismatch on item {i} ({src}): logos reads {a}, direct fails: {e}"
    | some (.error e), some (.ok b) =>
      throw s!"reader mismatch on item {i} ({src}): direct reads {b}, logos fails: {e}"
    | _, _ => throw s!"reader mismatch: item {i} ({src}) is missing"


/-- Check that the direct reader reads the items of a script as Logos's
parser does: the first item read differently, as an error; otherwise
`agree`, or `both refuse` with the direct reader's error if neither reads
the script. -/
def check (input : String) : Except String String := do
  let p ← prepareScript input
  let (direct, logos) ← match Elab.run p.inputs, logosReads p with
    | .ok d, .ok l => pure (d, l)
    | .error e, .error _ => return s!"both refuse: {e}"
    | .error e, .ok _ => throw s!"the direct reader refuses the script, Logos's parser reads it: {e}"
    | .ok _, .error e => throw s!"Logos's parser refuses the script, the direct reader reads it: {e}"
  -- (a declared constant Logos's path does not read as itself is not compared)
  let direct := direct.mapIdx fun i r => match logos[i]? with
    | some none => .error "not compared"
    | _ => r
  let logos := logos.map (·.getD (.error "not compared"))
  compareReads p.items logos direct
  return "agree"

end Telos.ReaderCheck
