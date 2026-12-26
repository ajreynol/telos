import Cpc.Parser
import ReaderCheck.Eunoia
import Telos.Frontend.Script

/-!
# Reading a script's terms through Logos's parser

telos reads the terms of a script directly (`Telos/Frontend/Elab.lean`), as
Logos's parser reads them. This is the other path, kept off telos: the terms
read through Logos's parser, then translated to nodes (`Node.ofEo`), to check
that the two readers agree (`telos-reader-check`, `ReaderCheckMain.lean`).
Logos's `readInputs` freshens every shadowed variable, telos only those that
would be captured, so compare binding sites rather than names.

`Logos.Parser.readInputs` reads declarations and SMT-LIB terms in order. It
handles `let` bindings, reports declared constants, and keeps errors local to
the term being read. Logos numbers declared constants and sorts (`UConst i`, `USort i`)
in declaration order; that numbering is replayed to map constants back to
their names (`nameConsts`), so that they become `Node.var`s.
-/

open Eo SmtEval

namespace Telos.ReaderCheck

open Telos.Frontend

/-- Use Logos syntax only at the independent parser boundary. -/
def toLogosSexp : Sexp → Logos.Sexp
  | .atom s => .atom s
  | .expr xs => .expr (xs.map toLogosSexp)

def ofLogosSexp : Logos.Sexp → Sexp
  | .atom s => .atom s
  | .expr xs => .expr (xs.map ofLogosSexp)

/-- Renumber the constants the parser numbered in declaration order by their
names (`constId`), as `Node.toEo` numbers them. -/
def nameConsts (name : Nat → Option String) : Term → Term
  | .UConst i T => .UConst (((name i).map constId).getD i) (nameConsts name T)
  | .Apply f a => .Apply (nameConsts name f) (nameConsts name a)
  | .Var n T => .Var n (nameConsts name T)
  | .UOp1 op i => .UOp1 op (nameConsts name i)
  | .UOp2 op i j => .UOp2 op (nameConsts name i) (nameConsts name j)
  | .UOp3 op i j k => .UOp3 op (nameConsts name i) (nameConsts name j) (nameConsts name k)
  | t => t
termination_by structural t => t

private abbrev Named (name : Nat → Option String) (t : Term) := { r : Term // r = nameConsts name t }
private instance (name : Nat → Option String) (t : Term) : Inhabited (Named name t) := ⟨⟨_, rfl⟩⟩

/-- `nameConsts`, visiting each shared subterm once: the parser shares the terms
of `let`s, which a tree walk unfolds. -/
partial def nameConstsM (name : Nat → Option String) (t : Term) :
    StateM (Node.TermMemo (nameConsts name)) (Named name t) :=
  Node.TermMemo.memo t fun _ => do
    match h : t with
    | .UConst i T => do
      let ⟨U, hU⟩ ← nameConstsM name T
      return ⟨.UConst (((name i).map constId).getD i) U, by rw [h, hU, nameConsts]⟩
    | .Apply f a => do
      let ⟨g, hg⟩ ← nameConstsM name f
      let ⟨b, hb⟩ ← nameConstsM name a
      return ⟨.Apply g b, by rw [h, hg, hb, nameConsts]⟩
    | .Var n T => do
      let ⟨U, hU⟩ ← nameConstsM name T
      return ⟨.Var n U, by rw [h, hU, nameConsts]⟩
    | _ => return ⟨nameConsts name t, by rw [h]⟩

/-- The constants of `t` named, by `nameConstsM`. -/
def namedConsts (name : Nat → Option String) (t : Term) : Term := ((nameConstsM name t).run' {}).1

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

/-- Read a parser result, sharing the declared constants and cached types. -/
def toNodeWith (c : Node.OfEoCache) (name : Nat → Option String) (result : Except String Term) :
    Except String Node × Node.OfEoCache :=
  match result with
  | .error e => (.error e, c)
  | .ok t =>
    let t := namedConsts name t
    match Node.ofEoWith c [] t (keepCacheOnError := false) with
    | (some n, c) => (.ok n, c)
    | (none, c) => (.error (unsupportedTerm t), c)

/-! ### Annotations of quantifiers

The CPC term builder drops attributes (`!`) since CPC has no patterns. An annotated
quantifier `(forall bs (! body :pattern (p₁ … pₙ) :no-pattern t :qid n))` is
read without its annotation, and its annotation is read on the side: the
quantifier and each term of its annotation are read as terms of their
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
  | a :: _ => throw s!"unsupported attribute: {sexpText a}"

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
  | .expr (.atom "!" :: _) => throw s!"unsupported annotation: {sexpText s}"
  | .expr cs =>
    let (cs', as) ← stripList fs cs
    return (.expr cs', as)
  | s => return (s, #[])
where
  stripList (fs : List Frame) (cs : List Sexp) : Except String (List Sexp × Array Annot) :=
    cs.foldlM (fun (acc, as) c => do
      let (c', as') ← stripAnnots fs c
      return (acc ++ [c'], as ++ as')) ([], #[])

/-- Read an annotation as its quantifier followed by each term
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

/-- The quantifier and its pattern list, from the nodes of its terms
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

/-- `s` with its numerals written as reals, for a logic without integers: Logos's
parser does not depend on the logic. Those of `(_ f 1 …)` and `(_ BitVec 8)` are
indices. -/
def realNumerals : Sexp → Sexp
  | .atom a => match Elab.literal a with
    | some (.const (.integer i)) => .atom s!"{i}/1"
    | _ => .atom a
  | s@(.expr (.atom "_" :: _)) => s
  | .expr xs => .expr (xs.attach.map fun ⟨x, _⟩ => realNumerals x)

/-- `n` with the casts of mixed arithmetic, which Logos's parser does not make. -/
def castMixedArith (n : Node) : Node :=
  n.rebuild fun op cs => Id.run (castApp (m := Id) id op cs)

/-- Use the same inputs as the direct reader. Translate the two declarations
that Logos expects in Eunoia syntax, then append the annotation terms. -/
def parserInputs (p : Prepared) : Except String (Array Logos.Parser.Input × Array Annot) := do
  let mut out : Array Logos.Parser.Input := #[]
  let mut annots : Array Annot := #[]
  let mut item := 0
  let real := match Preprocess.Logic.parse (p.logic.getD "ALL") with
    | .ok l => l.arith && !l.integers
    | .error _ => false
  let term (t : Sexp) : Sexp := if real then realNumerals t else t
  for i in p.inputs do
    match i with
    | .cmd (.expr (.atom "set-logic" :: _)) => pure ()
    | .term t =>
      -- Declarations that produce an item are reported by `readInputs` itself.
      while let some (.decl, _) := p.items[item]? do item := item + 1
      let (t, as) ← stripAnnots [] (term t)
      annots := annots ++ as.map ({ · with item })
      out := out.push (.term (toLogosSexp t))
      item := item + 1
    | .cmd (.expr [.atom "declare-datatype", .atom name, body]) =>
      let dd ← readConstructors body
      let arity := Sexp.atom (toString dd.params.length)
      out := out.push (.command (toLogosSexp (.expr [.atom "declare-datatypes",
        .expr [.expr [.atom name, arity]], .expr [body]])))
    | .cmd (.expr [.atom "define-fun", f, args, _, body]) =>
      out := out.push (.command (toLogosSexp (.expr [.atom "define", f, args, term body])))
    | .cmd s => out := out.push (.command (toLogosSexp s))
  for a in annots do
    for r in a.reads do out := out.push (.term (toLogosSexp r))
  return (out, annots)

/-- Logos's configuration, but that a term of a function type is no reading of an
overloaded symbol (`Elab.resolve`), and that the end of a list is known also if its
first element has no type before the casts (`castMixedArith`), as `(> x 1)` of a
real `x`: it is a formula. -/
def config :=
  { parserConfig with builder := { parserBuilder with
      nil := fun op seed =>
        let nil (seed : Option ParserTerm) : ParserTerm := parserBuilder.nil op seed
        if (nil seed).value == Term.Stuck then nil (some (.ofTerm (.Boolean true))) else nil seed
      wellTyped := some fun t => !(t.type.get matches .Apply (.Apply .FunType _) _) } }

/-- The items of the script as Logos's parser reads them (`none` for a
declared constant it does not read as that constant). -/
def logosReads (p : Prepared) : Except String (Array (Option (Except String Node))) := do
  let (inputs, annots) ← parserInputs p
  let results ← Id.run (Logos.Parser.readInputs config inputs.toList).run
  let terms := results.filterMap id |>.map (fun r => r.map (·.value))
  unless terms.length == p.items.size + (annots.map (·.reads.length)).sum do
    throw "reader mismatch: unexpected number of terms from Logos"
  let constName := fun i => p.consts[i - 1]?
  let read := p.items.toList.zip terms
  -- the declared constants, each read once (only when no two declarations
  -- have the same name: they are keyed by `constId` of the name)
  let distinctNames := (p.consts.foldl (fun (m : Std.HashSet String) c => m.insert c) {}).size == p.consts.size
  let (cmap, c₀) : Std.HashMap Nat Node × Node.OfEoCache := if !distinctNames then ({}, {}) else
    read.foldl (init := ({}, {})) fun (m, c) ((k, src), t) =>
      if k != .decl then (m, c) else
      match toNodeWith c constName t with
      | (.ok n@(.var x _), c) => (if x == src then m.insert (constId x) n else m, c)
      | (_, c) => (m, c)
  let mut cache : Node.OfEoCache := { types := c₀.types, dtDecls := c₀.dtDecls, consts := cmap }
  -- the pattern lists of the annotated quantifiers, by item
  let mut aux := terms.drop p.items.size
  let mut σs : Std.HashMap Nat (Std.HashMap Key Node) := {}
  for a in annots do
    let k := a.reads.length
    let mut nodes : List Node := []
    for t in (aux.take k).reverse do
      let (r, c) := toNodeWith cache constName t
      cache := c
      if let .ok n := r then nodes := castMixedArith n :: nodes
    aux := aux.drop k
    if nodes.length == k then
      if let some (q, patterns) := a.build nodes then
        σs := σs.insert a.item (((σs.get? a.item).getD {}).insert ⟨q⟩ patterns)
  let mut out := #[]
  for (((k, src), t), i) in read.zipIdx do
    let σ := (σs.get? i).getD {}
    let (r, c) := toNodeWith cache constName t
    cache := c
    match k with
    | .simplify | .value | .assert => out := out.push (some (r.map (annotate σ ∘ castMixedArith)))
    | .decl =>
      out := out.push (match r with
        | .ok n@(.var x _) => if x == src then some (.ok n) else none
        | _ => none)
  return out

/-- The smallest subterms where two nodes differ. -/
partial def firstDiff (a b : Node) : Node × Node :=
  match a, b with
  | .app f cs, .app g ds =>
    if f == g && cs.size == ds.size then
      match (cs.zip ds).find? (fun (c, d) => c != d) with
      | some (c, d) => firstDiff c d
      | none => (a, b)
    else
      match f, g with
      | .node _ x, .node _ y => if x != y then firstDiff x y else (a, b)
      | _, _ => (a, b)
  | _, _ => (a, b)

/-- The name a variable was renamed from: without the suffixes `!N`. -/
private partial def baseName (x : String) : String :=
  match (x.splitOn "!").reverse with
  | n :: y :: ys => if n.toNat?.isSome then baseName ("!".intercalate (y :: ys).reverse) else x
  | _ => x

/-- Allow either reader's fresh names for shadowed binders. Each variable occurrence
must refer to the same binder on both sides, including in patterns. Cache
shared subterms only within the same scope. -/
private partial def sameBindings (logos direct : Node) : Bool :=
  (go [] logos direct).run' {}
where
  go (env : List (Node × Node)) (a b : Node) : StateM (Std.HashSet (Key × Key)) Bool := do
    let key : Key × Key := (⟨a⟩, ⟨b⟩)
    if (← get).contains key then return true
    modify (·.insert key)
    match a, b with
    | .boundVar .., .boundVar .. =>
      match env.find? (fun (x, y) => x == a || y == b) with
      | some (x, y) => return x == a && y == b
      | none => return a == b
    | .app f cs, .app g ds =>
      if cs.size != ds.size then return false
      match f, g with
      | .node k u, .node l v =>
        if k != l || !(← go env u v) then return false
      | _, _ => if f != g then return false
      if f.getKind.isQuantifier then
        let some (Node.app (.kind .BOUND_VAR_LIST) xs) := cs[0]? | return false
        let some (Node.app (.kind .BOUND_VAR_LIST) ys) := ds[0]? | return false
        if xs.size != ys.size then return false
        let mut inner := env
        for (x, y) in xs.zip ys do
          let (.boundVar u t, .boundVar v s) := (x, y) | return false
          if t != s then return false
          if u != v then
            let shadowed := inner.any fun
              | (.boundVar w _, _) => baseName w == baseName v
              | _ => false
            unless shadowed && baseName u == baseName v do
              return false
          inner := (x, y) :: inner
        return (((cs.zip ds).extract 1).allM fun (c, d) => go inner c d).run' {}
      (cs.zip ds).allM fun (c, d) => go env c d
    | .skolem i cs, .skolem j ds =>
      if i != j || cs.size != ds.size then return false
      (cs.zip ds).allM fun (c, d) => go env c d
    | _, _ => return a == b

/-- The first item read differently, as an error; otherwise `agree`. -/
def compareReads (items : Array (ItemKind × String)) (old new : Array (Except String Node)) :
    Except String String := do
  for i in [0:items.size] do
    let src := (items[i]!).2
    let src := if src.length ≤ 200 then src else (src.take 200).toString ++ "…"
    match old[i]?, new[i]? with
    | some (.ok a), some (.ok b) =>
      if a != b && !sameBindings a b then
        let (x, y) := firstDiff a b
        let shw (n : Node) : String := ((toString (repr n)).take 3000).toString
        throw s!"reader mismatch on item {i} ({src}):\n logos:  {a}\n direct: {b}\n at logos:  {shw x}\n at direct: {shw y}"
    | some (.error _), some (.error _) => pure ()
    | some (.ok a), some (.error e) =>
      throw s!"reader mismatch on item {i} ({src}): logos reads {a}, direct fails: {e}"
    | some (.error e), some (.ok b) =>
      throw s!"reader mismatch on item {i} ({src}): direct reads {b}, logos fails: {e}"
    | _, _ => throw s!"reader mismatch: item {i} ({src}) is missing"
  return "agree"

/-- The script without the annotations of the quantifiers in its definitions:
Logos's parser has no place for them, and they are not in the script's items to
be read on the side (`stripAnnots`), but wherever a definition is used. -/
def plainDefinitions (p : Prepared) : Except String Prepared := do
  let inputs ← p.inputs.mapM fun
    | .cmd (.expr [.atom "define-fun", f, args, T, body]) => do
      return .cmd (.expr [.atom "define-fun", f, args, T, (← stripAnnots [] body).1])
    | i => return i
  return { p with inputs }

/-- Check that the direct reader reads the items of a script as Logos's
parser does: the first item read differently, as an error; otherwise
`agree`, or `both refuse` with the direct reader's error if neither reads the
script. The triggers of definitions are not compared (`plainDefinitions`). -/
def check (input : String) : Except String String := do
  let p ← plainDefinitions (← prepareScript input)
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

end Telos.ReaderCheck
