import Cpc.Parser
import Telos.Core.Node.OfEo
import Telos.Core.Proof.Eunoia

/-!
# Reading SMT-LIB terms into nodes

telos reads the terms of a script with Logos's parser
(`Logos.Parser.readInputs`), which defines what an SMT-LIB term means in CPC:
the symbols of CPC with their arities, overloads and indices (`Eo.parserOps`),
declarations, overloaded and shadowing operators, `define-fun` as a macro read
in the scope of its definition, datatypes and the instances of parametric ones,
SMT-LIB's `let`, and sorts in a namespace of their own. The parser builds CPC
terms (`Eo.parserBuilder`), shared as the script shares them, which
`Node.ofEo` reads back as nodes. The builder (`builder`) differs from
Logos's in four ways:

- a declared constant is numbered by its name (`constId`), as `Node.toEo`
  numbers a variable, so that it is read back as the variable of that name;
- the nil of a list is the one `Node.ofEo` reads (`telosNil`), which for a
  list of ill-typed CPC terms, such as mixed arithmetic, is not stuck;
- a partial application, which SMT-LIB does not have, is no reading of an
  overloaded symbol: `(f a)` is the unary `f`, even if a binary one is declared
  after it;
- the annotation of a quantifier's body, `(! body :pattern (…) :qid n)`, which
  CPC terms do not have, is kept as the quantifier's pattern list
  (`patternListEo`), read by `Node.ofEo` into `INST_PATTERN_LIST`.

Not read: `lambda`, and the CPC symbols whose nodes telos does not have (an
error of the term).
-/

namespace Telos.Frontend.Elab

open Eo Logos Logos.Parser

/-- An input of the reader: a command, or a term. -/
inductive Input where
  /-- A declaration or a definition. -/
  | cmd (s : Sexp)
  | term (t : Sexp)

/-- The string constant `s`. -/
private def strTerm (s : String) : Term := .String (SmtEval.native_string_lit s)

/-- The head of an annotated term `(@telos.annotated body ps)`, which only the
reader builds: a variable that no script can bind, since its type is `Type`. -/
private def annotatedHead : Term := .Var (strTerm "@telos.annotated") .Type

/-- The elements of the pattern list that the attributes of `(! t …)` give
(`patternKinds`), or the error of an attribute telos does not read. -/
def patternElems : List (String × Annotation ParserTerm) → Except String (List (Kind × List Term))
  | [] => pure []
  | (k, a) :: rest => do
    let elems ← patternElems rest
    match k, a with
    -- (cvc5's parser ignores an empty pattern)
    | ":pattern", .pattern [] => pure elems
    | ":pattern", .pattern ts => pure ((.INST_PATTERN, ts.map (·.value)) :: elems)
    | ":no-pattern", .noPattern t => pure ((.INST_NO_PATTERN, [t.value]) :: elems)
    | ":qid", .value (.atom n) => pure ((.INST_ATTRIBUTE, [strTerm "qid", strTerm n]) :: elems)
    | ":named", .value (.atom _) => pure elems
    -- (cvc5 ignores these)
    | ":skolemid", .value _ | ":weight", .value _ => pure elems
    | k, _ => throw s!"unsupported attribute: {k}"

/-- The quantifier `(q vs b)` whose body `b` is annotated, with its pattern list
as a third argument (`patternListEo`). -/
private def attachPatterns (t : Term) : Term :=
  match t with
  | .Apply (.Apply q@(.UOp op) vs) (.Apply (.Apply h b) ps) =>
    if (op == UserOp.forall || op == UserOp.exists) && h == annotatedHead then
      .Apply (.Apply (.Apply q vs) b) ps
    else t
  | t => t

/-- The kind whose CPC shape is a `:right-assoc-nil` application of `op`
(`Node.ofEo`'s `nary`). -/
private def rightAssocKind : UserOp → Option Kind
  | .and => some .AND
  | .or => some .OR
  | .plus => some .ADD
  | .mult => some .MULT
  | op => naryKindOf op

/-- The nil of a list of `op` whose first element is `x`, as `Node.ofEo` reads
it: the nil of the kind's shape (`Kind.eoShape`), and a typed one from the SMT
type of `x`, as Logos's `__eo_nil` from its CPC type for a well-typed `x`. An
ill-typed first element, `(> x 1.5)` for an integer `x`, makes Logos's nil
stuck, and is read by telos, which has mixed arithmetic. -/
private def telosNil (op : UserOp) (x : Term) : Option Term :=
  match (rightAssocKind op).map Kind.eoShape with
  | some (AppShape.rightAssocNil _ (.const t)) => some t
  | some (AppShape.rightAssocNil _ .typed) => some (typedNilOfType op (Node.termTyCached x))
  | _ =>
    if op == ._at__at_TypedList_cons then some (typedNilOfType op (Node.termTyCached x))
    else none

/-- The builder of the CPC terms of a script: Logos's (`Eo.parserBuilder`),
but for

- declared constants, numbered by name;
- the nils of lists (`telosNil`);
- overloading: a partial application, which SMT-LIB does not have, is not a
  reading of an overloaded symbol;
- annotations. The annotated body of a quantifier is `(@telos.annotated b ps)`,
  of the type of `b`, until the quantifier is built (`attachPatterns`);
  anywhere else it is no term telos reads (`unsupportedTerm`). -/
def builder : Builder Id ParserHead ParserTerm :=
  { parserBuilder with
    uconst := fun name _ ty => ParserTerm.ofTerm (.UConst (constId name) ty.value)
    nil := fun op seed =>
      match op.value, seed with
      | .UOp o, some x =>
        match telosNil o x.value with
        | some t => ParserTerm.ofTerm t
        | none => parserBuilder.nil op seed
      | _, _ => parserBuilder.nil op seed
    wellTyped := some fun t => !(t.type.get matches .Apply (.Apply .FunType _) _)
    app := fun f args =>
      let r := Id.run (parserBuilder.app f args)
      { r with value := attachPatterns r.value }
    annotate := some fun t attrs => pure do
      let elems ← patternElems attrs
      if elems.isEmpty then return t
      return { t with value := .Apply (.Apply annotatedHead t.value) (patternListEo elems) } }

/-- Logos's configuration, with telos's builder. -/
def config : Config Id ParserHead ParserTerm CRule CCmd CCmdList :=
  { parserConfig with builder }

/-! ## Errors -/

/-- The innermost subterm of `t` that `Node.ofEo` does not read (one whose
arguments it reads, or an annotated term), for the error: the operator telos
does not support. -/
partial def unreadable (t : Term) : Term :=
  let (h, xs) := eoSpine t
  if h == annotatedHead then t else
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
  let u := unreadable t
  match eoSpine u with
  | (h, [b, _]) =>
    if h == annotatedHead then
      s!"unsupported annotation: patterns of a term that is not the body of a quantifier: \
        {Eunoia.print {} b}"
    else unsupported u
  | _ => unsupported u
where
  unsupported (u : Term) : String :=
    let s := Eunoia.print {} u
    s!"the term uses an operator telos does not support yet: {if s.length ≤ 160 then s else (s.take 160).toString ++ "…"}"

/-! ## Reading -/

/-- The command Logos's parser reads for a command of the script. -/
def eunoiaCommand : Sexp → Sexp
  -- as `declare-datatypes`
  | .expr [.atom "declare-datatype", name, body] =>
    let arity := match body with
      | .expr [.atom "par", .expr ps, _] => ps.length
      | _ => 0
    .expr [.atom "declare-datatypes", .expr [.expr [name, .atom (toString arity)]], .expr [body]]
  -- a macro, Eunoia's `define` (without the return sort)
  | .expr [.atom "define-fun", f, args, _, body] => .expr [.atom "define", f, args, body]
  | s => s

/-- Read the inputs in order: the node of each term, and of each declared
constant, in order. The error of a term is its own; the error of a
declaration fails the whole script. -/
def run (inputs : Array Input) : Except String (Array (Except String Node)) := do
  let reads ← (readInputs config (inputs.toList.map fun
    | .cmd s => .command (eunoiaCommand s)
    | .term t => .term t)).run
  let mut cache : Node.OfEoCache := {}
  let mut out := #[]
  for r in reads do
    match r with
    | none => pure ()
    | some (.error e) => out := out.push (.error e)
    | some (.ok t) =>
      let (n, c) := Node.ofEoWith cache [] t.value (keepCacheOnError := false)
      cache := c
      out := out.push (match n with
        | some n => .ok n
        | none => .error (unsupportedTerm t.value))
  return out

end Telos.Frontend.Elab
