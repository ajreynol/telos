import Telos.Solver.Theory.ModelSeq
import Telos.Solver.Theory.Bv.BitBlast

/-!
# Evaluating terms in a model

cvc5 checks a model by evaluating the input assertions in it
(`src/smt/check_models.cpp`); telos does the same, with its own evaluation
(`Model.ev`), on nodes, memoized, so that it is linear in the size of the input
as a DAG. A model satisfies the input if every assertion evaluates to `true`
(`Model.satisfies`).

Its theorem (`verification/TelosProofs/Solver/Theory/Model.lean`) relates it to
Logos's model semantics. The model of the substitution (`toSmtModel`) is well
formed, and evaluates each node as `Model.ev` does. So a model that satisfies
the input assertions makes them satisfiable. The values of bound variables are
a stack (`Env`), as Logos pushes them (`native_model_push`), so the model of the
stack (`toSmtModelE`) is Logos's.

A quantifier is evaluated when a witness settles it (`quant`): an `exists` is
true, or a `forall` false, if its body evaluates to `true`, or `false`, for
some values of its variables among those of the model (`candidates`). A
`forall` that is true is not evaluated (the domains may be infinite).

Constructors, testers and selectors evaluate as in Logos; a selector applied to
the wrong constructor applies the model's function for those applications,
which Logos names `@wrong_apply_sel_i_j` (`wrongSelName`), kept with the
model's other symbols (`Model.others`).
-/

open Eo Smtm SmtEval

namespace Telos.Solver

namespace Model

/-- Compare a native sort with a type from a theory that still uses SMT
types. Only accept types with a faithful round trip. -/
def sameSort (t : TypeNode) (u : SmtType) : Bool :=
  simpleTy u && TypeNode.ofSmt u == some t

/-- Compare scalars and functions directly with their declared sorts.
Aggregate values still have SMT-typed payloads. -/
def matchesSort (v : MVal) (t : TypeNode) : Bool :=
  match v with
  | .bool _ => t == .boolean
  | .uval s _ => t == .sort s
  | .fn _ d r => t == .function d.val r.val
  | .int _ => t == .integer
  | .rat _ => t == .real
  | .bv w .. => t == .bitVector w
  | .str _ => t == .string
  | .re _ => t == .regExp
  | _ => sameSort t v.ty

/-- Search the auxiliary symbols first, then the named constants. -/
def lookupBy (M : Model) (x : native_String) (accept : TypeNode → Bool) : Option MVal :=
  match (M.others.find? fun (y, U, _) => y == x && accept U) with
  | some (_, _, v) => some v
  | none =>
    match M.consts.get? x with
    | some (U, v) => if accept U then some v else none
    | none => none

/-- Lookup by a declared sort, including internal function symbols. -/
def lookupSort (M : Model) (x : native_String) (T : TypeNode) : Option MVal :=
  if T.valid then M.lookupBy x (· == T) else none

def const (M : Model) (x : String) (T : TypeNode) : Option MVal :=
  M.lookupSort (keyName x) T

/-- The name and declaration of a user datatype. -/
def datatypeOf? : TypeNode → Option (native_String × SmtDatatypeDecl)
  | .datatype s d =>
    let name := native_string_lit s
    if __eo_to_smt_reserved_datatype_name name then none else some (name, d.smtLayout.smt)
  | _ => none

/-- The datatype and index of a constructor. -/
def consOf? : Node → Option (native_String × SmtDatatypeDecl × Nat)
  | .const (.dtCons T i) => (datatypeOf? T).map fun (s, d) => (s, d, i)
  | _ => none

/-- The datatype and indices of a selector. -/
def selOf? : Node → Option (native_String × SmtDatatypeDecl × Nat × Nat)
  | .const (.dtSel T i j) => (datatypeOf? T).map fun (s, d) => (s, d, i, j)
  | _ => none

/-- The name of the function of the wrong applications of selector `j` of
constructor `i` (Logos's `native_wrong_apply_sel_id`, which lives with Logos's
model semantics, outside what telos imports; the two are the same,
`wrongSelName_eq`). -/
def wrongSelName (n m : Nat) : native_String :=
  (native_string_lit "@wrong_apply_sel_") ++ (native_string_lit (toString n)) ++ (native_string_lit "_") ++
    (native_string_lit (toString m))

/-- The function used when a selector is applied to a different constructor. -/
def wrongSelSort (D : TypeNode) (i j : Nat) : Option TypeNode := do
  let field ← (← D.dtFields? i)[j]?
  return .function D field

def lookupWrongSel (M : Model) (D : TypeNode) (i j : Nat) : Option MVal := do
  M.lookupSort (wrongSelName i j) (← wrongSelSort D i j)

/-- Apply a function value to an argument. -/
def apply (M : Model) (f a : MVal) : Option MVal :=
  if a.notValue then none else
  match f with
  | .fn fid dom rng =>
    match M.funs[fid]? with
    | some t =>
      if t.dom == dom && t.rng == rng then
        match t.entries.find? (·.1.veq a) with
        | some (_, v) => some v
        | none => some t.default
      else none
    | none => none
  | _ => none


/-- The names of Logos's functions of division by zero
(`native_div_by_zero_id`, `native_mod_by_zero_id`, `native_qdiv_by_zero_id`;
equal, `divByZeroName_eq`). -/
def divByZeroName : native_String := native_string_lit "@div_by_zero"
def modByZeroName : native_String := native_string_lit "@mod_by_zero"
def qdivByZeroName : native_String := native_string_lit "@qdiv_by_zero"

/-- Integer division and modulus, total or not, and division by zero, as
Logos evaluates them: by a nonzero integer, `native_div_total` and
`native_mod_total`; by zero, the model's functions `@div_by_zero`,
`@mod_by_zero` and `@qdiv_by_zero` (the values of cvc5's
`@int_div_by_zero`, `@mod_by_zero` and `@div_by_zero` skolems) applied to the
dividend. `none` for the other operations (`combine`'s). -/
def divMod? (M : Model) (k : Kind) (vs : List MVal) : Option (Option MVal) :=
  match k, vs with
  | .INTS_DIVISION, [.int a, .int b] =>
    some (if b == 0 then (M.lookupSort divByZeroName (.function .integer .integer)).bind (M.apply · (.int a))
          else some (.int (native_div_total a b)))
  | .INTS_MODULUS, [.int a, .int b] =>
    some (if b == 0 then (M.lookupSort modByZeroName (.function .integer .integer)).bind (M.apply · (.int a))
          else some (.int (native_mod_total a b)))
  | .INTS_DIVISION_TOTAL, [.int a, .int b] => some (some (.int (native_div_total a b)))
  | .INTS_MODULUS_TOTAL, [.int a, .int b] => some (some (.int (native_mod_total a b)))
  | .DIVISION, [.rat a, .rat b] =>
    if b == 0 then some ((M.lookupSort qdivByZeroName (.function .real .real)).bind (M.apply · (.rat a)))
    else none
  | _, _ => none

/-- Apply a function value to arguments, left to right. -/
def applyAll (M : Model) (f : MVal) : List MVal → Option MVal
  | [] => some f
  | a :: as => match M.apply f a with
    | some g => M.applyAll g as
    | none => none

/-- The tables are well typed: their entries and their defaults have the
table's range. -/
def tablesOk (M : Model) : Bool :=
  M.funs.all fun t =>
    t.entries.all (fun (_, v) => matchesSort v t.rng.val) && matchesSort t.default t.rng.val

/-- Each constant, and each other symbol, has a value of its type. -/
def constsOk (M : Model) : Bool :=
  (M.consts.toList.all fun (_, T, v) => T.valid && matchesSort v T) &&
    M.others.all fun (_, T, v) => T.valid && matchesSort v T

/-- The memo of the evaluation: the value of each node evaluated, if any. -/
abbrev Memo := Std.HashMap Key (Option MVal)

/-- The Boolean values of a list of values. -/
def bools : List MVal → Option (List Bool)
  | [] => some []
  | .bool b :: vs => (bools vs).map (b :: ·)
  | _ => none

/-! ### Arithmetic, as Logos evaluates it (`__smtx_model_eval_plus`, ...): on two
integers or two reals, nothing otherwise -/

def plusV : MVal → MVal → Option MVal
  | .int a, .int b => some (.int (a + b))
  | .rat a, .rat b => some (.rat (a + b))
  | _, _ => none

def multV : MVal → MVal → Option MVal
  | .int a, .int b => some (.int (a * b))
  | .rat a, .rat b => some (.rat (a * b))
  | _, _ => none

def subV : MVal → MVal → Option MVal
  | .int a, .int b => some (.int (a + -b))
  | .rat a, .rat b => some (.rat (a + -b))
  | _, _ => none

/-- Division by a nonzero rational (Logos's `qdiv` then is `qdiv_total`; by
zero, its value is that of the model's `@div_by_zero` function: not
evaluated). -/
def divV : MVal → MVal → Option MVal
  | .rat a, .rat b => if b == 0 then none else some (.rat (a / b))
  | _, _ => none

def negV : MVal → Option MVal
  | .int a => some (.int (-a))
  | .rat a => some (.rat (-a))
  | _ => none

def absV : MVal → Option MVal
  | .int a => some (.int (if a < 0 then -a else a))
  | .rat a => some (.rat (if a < 0 then -a else a))
  | _ => none

def ltV : MVal → MVal → Option MVal
  | .int a, .int b => some (.bool (decide (a < b)))
  | .rat a, .rat b => some (.bool (decide (a < b)))
  | _, _ => none

def leqV : MVal → MVal → Option MVal
  | .int a, .int b => some (.bool (decide (a ≤ b)))
  | .rat a, .rat b => some (.bool (decide (a ≤ b)))
  | _, _ => none

/-- The empty sequence of a translated sort. -/
def seqEmptyValue : SmtType → Option MVal
  | .Seq E => some (.qempty E)
  | _ => none

/-- The neutral element of a sum or product follows the first operand. -/
def chainNil : Kind → Option TypeNode → Option MVal
  | .ADD, some .integer => some (.int 0)
  | .ADD, some .real => some (.rat 0)
  | .MULT, some .integer => some (.int 1)
  | .MULT, some .real => some (.rat 1)
  | _, _ => none

/-- `str.substr`, as Logos's `native_seq_extract`. -/
def strExtract (w : List Nat) (i n : Int) : List Nat :=
  let len : Int := Int.ofNat w.length
  if i < 0 || n <= 0 || i >= len then []
  else (w.drop (Int.toNat i)).take (Int.toNat (min n (len - i)))

/-- Logos's `impl_native_char_to_lower` and `impl_native_char_to_upper`. -/
def charToLower (c : Nat) : Nat := if 65 ≤ c && c ≤ 90 then c + 32 else c
def charToUpper (c : Nat) : Nat := if 97 ≤ c && c ≤ 122 then c - 32 else c

/-- `str.to_code` of a string: the code of its one character (clamped, as its
Logos value has it), else `-1`. -/
def strCode : List Nat → Int
  | [c] => Int.ofNat (MVal.clampChar c)
  | _ => -1

/-- The concatenation of two strings, or of two sequences. -/
def concatV : MVal → MVal → Option MVal
  | .str a, .str b => some (.str (a ++ b))
  | a, b =>
    match a.seqElems, b.seqElems with
    | some (T, l), some (_, m) => some (.mkSeq T (l ++ m))
    | _, _ => none

/-- The concatenation, union and intersection of two regular expressions. -/
def reConcatV : MVal → MVal → Option MVal
  | .re a, .re b => some (.re (TRe.mkConcat a b))
  | _, _ => none

def reUnionV : MVal → MVal → Option MVal
  | .re a, .re b => some (.re (TRe.mkUnion a b))
  | _, _ => none

def reInterV : MVal → MVal → Option MVal
  | .re a, .re b => some (.re (TRe.mkInter a b))
  | _, _ => none

/-- A right-associated chain of a binary operation, ending in `nil`. -/
def chainV (f : MVal → MVal → Option MVal) (nil : MVal) : List MVal → Option MVal
  | [] => some nil
  | v :: vs => (chainV f nil vs).bind (f v)

/-- The last sequence already has a terminator. Keep it instead of
converting the first argument's sort to build another empty sequence. -/
def concatSeq : List MVal → Option MVal
  | [] => none
  | [v] => if v.seqElems.isSome then some v else none
  | v :: w :: vs => (concatSeq (w :: vs)).bind (concatV v)

def combineConcat (x : Node) (vs : List MVal) : Option MVal :=
  match x.checkedType with
  | some .string => chainV concatV (.str []) vs
  | some t@(.sequence _) => if t.valid then concatSeq vs else none
  | _ => none

def bvBinV (f : Int → Int → Int) : MVal → MVal → Option MVal
  | .bv w a _, .bv u b _ => if w = u then some (MVal.bvOfInt w (f a b)) else none
  | _, _ => none

def bvUltV : MVal → MVal → Option MVal
  | .bv w a _, .bv u b _ => if w = u then some (.bool (a < b)) else none
  | _, _ => none

def bvConcatV : MVal → MVal → Option MVal
  | .bv w a ha, .bv v b hb =>
    let word := BitVec.ofNatLT a ha ++ BitVec.ofNatLT b hb
    some (.bv (w + v) word.toNat word.isLt)
  | _, _ => none

def isBvModelKind : Kind → Bool
  | .BITVECTOR_ADD | .BITVECTOR_MULT | .BITVECTOR_NEG | .BITVECTOR_SUB | .BITVECTOR_ULT
  | .BITVECTOR_CONCAT | .BITVECTOR_UBV_TO_INT | .BITVECTOR_SBV_TO_INT | .BITVECTOR_SLT | .BITVECTOR_COMP => true
  | .BITVECTOR_AND | .BITVECTOR_OR | .BITVECTOR_XOR | .BITVECTOR_NOT => true
  | .BITVECTOR_ITE => true
  | k => (Bv.BitBlast.wordBinOp k).isSome

def bvChain (f : Int → Int → Int) (initial : Int) (cs : Array Node) (vs : List MVal) : Option MVal := do
  if vs.length < 2 then none else
  let some w := (cs[0]?.getD default).checkedWidth | none
  chainV (bvBinV f) (MVal.bvOfInt w initial) vs

def combineBv (k : Kind) (cs : Array Node) (vs : List MVal) : Option MVal :=
  match k, vs with
  | .BITVECTOR_ADD, vs => bvChain (· + ·) 0 cs vs
  | .BITVECTOR_MULT, vs => bvChain (· * ·) 1 cs vs
  | .BITVECTOR_AND, vs => bvChain (fun x y => Int.ofNat (x.toNat &&& y.toNat)) (-1) cs vs
  | .BITVECTOR_OR, vs => bvChain (fun x y => Int.ofNat (x.toNat ||| y.toNat)) 0 cs vs
  | .BITVECTOR_XOR, vs => bvChain (fun x y => Int.ofNat (x.toNat ^^^ y.toNat)) 0 cs vs
  | .BITVECTOR_NOT, [.bv w x _] => some (MVal.bvOfInt w (-1 - x))
  | .BITVECTOR_NEG, [.bv w x _] => some (MVal.bvOfInt w (-(x : Int)))
  | .BITVECTOR_SUB, [x, y] => bvBinV (· - ·) x y
  | .BITVECTOR_ULT, [x, y] => bvUltV x y
  | .BITVECTOR_SLT, [.bv w x hx, .bv v y hy] =>
    if h : v = w then some (.bool ((BitVec.ofNatLT x hx).slt (h ▸ BitVec.ofNatLT y hy))) else none
  | .BITVECTOR_COMP, [.bv w x _, .bv v y _] =>
    if w = v then
      let value := BitVec.ofBool (x == y)
      some (.bv 1 value.toNat value.isLt)
    else none
  | .BITVECTOR_ITE, [.bv 1 c _, t@(.bv w ..), e@(.bv v ..)] =>
    if w = v then some (if c = 1 then t else e) else none
  | .BITVECTOR_CONCAT, vs => do
    if vs.length < 2 then none else
    let some _ := (cs[0]?.getD default).checkedWidth | none
    chainV bvConcatV (MVal.bvZero 0) vs
  | .BITVECTOR_UBV_TO_INT, [.bv _ x _] => some (.int x)
  | .BITVECTOR_SBV_TO_INT, [.bv w x _] =>
    some (.int (2 * (x % native_int_pow2 ((w : Int) - 1)) - x))
  | k, [.bv w x hx, .bv v y hy] => do
    let op ← Bv.BitBlast.wordBinOp k
    if h : v = w then
      let z := op.eval (BitVec.ofNatLT x hx) (h ▸ BitVec.ofNatLT y hy)
      some (.bv w z.toNat z.isLt)
    else none
  | _, _ => none

/-- Whether `k` is an operator of regular expressions, or membership in one
(`combineRe`). -/
def isReKind : Kind → Bool
  | .REGEXP_CONCAT | .REGEXP_UNION | .REGEXP_INTER | .STRING_TO_REGEXP | .STRING_IN_REGEXP
  | .REGEXP_NONE | .REGEXP_ALL | .REGEXP_ALLCHAR | .REGEXP_STAR | .REGEXP_PLUS | .REGEXP_OPT
  | .REGEXP_COMPLEMENT | .REGEXP_DIFF | .REGEXP_RANGE => true
  | _ => false

/-- The value of an operator of regular expressions, or of membership in one,
of kind `k` on the values `vs` of its children. -/
def combineRe (k : Kind) (vs : List MVal) : Option MVal :=
  match k, vs with
  | .REGEXP_CONCAT, vs => if 2 ≤ vs.length then chainV reConcatV (.re .epsilon) vs else none
  | .REGEXP_UNION, vs => if 2 ≤ vs.length then chainV reUnionV (.re .empty) vs else none
  | .REGEXP_INTER, vs => if 2 ≤ vs.length then chainV reInterV (.re (.star .allchar)) vs else none
  | .STRING_TO_REGEXP, [.str w] => some (.re (TRe.ofList w))
  | .STRING_IN_REGEXP, [.str w, .re r] => some (.bool (TRe.inRe w r))
  | .REGEXP_NONE, [] => some (.re .empty)
  | .REGEXP_ALL, [] => some (.re (.star .allchar))
  | .REGEXP_ALLCHAR, [] => some (.re .allchar)
  | .REGEXP_STAR, [.re r] => some (.re (TRe.mkStar r))
  | .REGEXP_PLUS, [.re r] => some (.re (TRe.mkConcat r (TRe.mkStar r)))
  | .REGEXP_OPT, [.re r] => some (.re (TRe.mkUnion r .epsilon))
  | .REGEXP_COMPLEMENT, [.re r] => some (.re (TRe.mkComp r))
  | .REGEXP_DIFF, [.re a, .re b] => some (.re (TRe.mkInter a (TRe.mkComp b)))
  | .REGEXP_RANGE, [.str a, .str b] => some (.re (TRe.mkRange a b))
  | _, _ => none

/-- Whether `k` is an operator of strings of `combineStr`. -/
def isStrFnKind : Kind → Bool
  | .STRING_CHARAT | .STRING_CONTAINS | .STRING_PREFIX | .STRING_SUFFIX | .STRING_LT | .STRING_LEQ
  | .STRING_INDEXOF | .STRING_REPLACE | .STRING_REPLACE_ALL | .STRING_UPDATE | .STRING_INDEXOF_RE
  | .STRING_REPLACE_RE | .STRING_REPLACE_RE_ALL | .STRING_FROM_CODE | .STRING_STOI | .STRING_ITOS => true
  | _ => false

/-- The order of strings (`native_str_lt`). -/
def strLt (w u : List Nat) : Bool := decide (w.map MVal.clampChar < u.map MVal.clampChar)

/-- `str.update` (`native_seq_update`). -/
def strUpdate (w : List Nat) (i : Int) (u : List Nat) : List Nat :=
  if i < 0 || Int.ofNat w.length <= i then w
  else w.take i.toNat ++ u.take (w.length - i.toNat) ++ w.drop (i.toNat + u.length)

/-- `str.to_int` (`native_str_to_int`). -/
def strToInt (w : List Nat) : Int :=
  match w with
  | [] => -1
  | _ => if w.all (fun c => 48 <= c && c <= 57) then
      Int.ofNat (w.foldl (fun acc c => 10 * acc + (c - 48)) 0) else -1

/-- A string of valid characters. -/
def validStr (w : List Nat) : Option MVal :=
  if w.all (fun c => decide (c < 196608)) then some (.str w) else none

/-- The value of an extended function of strings of kind `k` on the values `vs`
of its children, as Logos evaluates it: the searches by the regular expression
of the string searched for. -/
def combineStr (k : Kind) (vs : List MVal) : Option MVal :=
  match k, vs with
  | .STRING_CHARAT, [.str w, .int i] => some (.str (strExtract w i 1))
  | .STRING_CONTAINS, [.str w, .str u] => some (.bool (decide (0 ≤ TRe.indexOf w (TRe.ofList u) 0)))
  | .STRING_PREFIX, [.str u, .str w] => some (.bool ((MVal.str u).veq (.str (strExtract w 0 u.length))))
  | .STRING_SUFFIX, [.str u, .str w] =>
    some (.bool ((MVal.str u).veq (.str (strExtract w (w.length + -(u.length : Int)) u.length))))
  | .STRING_LT, [.str w, .str u] => some (.bool (strLt w u))
  | .STRING_LEQ, [.str w, .str u] => some (.bool ((MVal.str w).veq (.str u) || strLt w u))
  | .STRING_INDEXOF, [.str w, .str u, .int i] => some (.int (TRe.indexOf w (TRe.ofList u) i))
  | .STRING_INDEXOF_RE, [.str w, .re r, .int i] => some (.int (TRe.indexOf w r i))
  | .STRING_REPLACE, [.str w, .str u, .str z] => some (.str (TRe.replace w (TRe.ofList u) z))
  | .STRING_REPLACE_RE, [.str w, .re r, .str z] => some (.str (TRe.replace w r z))
  | .STRING_REPLACE_ALL, [.str w, .str u, .str z] => some (.str (TRe.replaceAll w (TRe.ofList u) z))
  | .STRING_REPLACE_RE_ALL, [.str w, .re r, .str z] => some (.str (TRe.replaceAll w r z))
  | .STRING_UPDATE, [.str w, .int i, .str u] => some (.str (strUpdate w i u))
  | .STRING_FROM_CODE, [.int i] => validStr (if 0 ≤ i && decide (i.toNat < 196608) then [i.toNat] else [])
  | .STRING_STOI, [.str w] => some (.int (strToInt (w.map MVal.clampChar)))
  | .STRING_ITOS, [.int i] => validStr (if i < 0 then [] else native_string_lit (toString i))
  | _, _ => none

/-- `native_seq_extract`. -/
def seqExtract (l : List MVal) (i n : Int) : List MVal :=
  let len : Int := Int.ofNat l.length
  if i < 0 || n <= 0 || i >= len then []
  else (l.drop (Int.toNat i)).take (Int.toNat (min n (len - i)))

/-- `native_seq_update`. -/
def seqUpdate (l : List MVal) (i : Int) (m : List MVal) : List MVal :=
  if i < 0 || Int.ofNat l.length <= i then l
  else l.take i.toNat ++ m.take (l.length - i.toNat) ++ l.drop (i.toNat + m.length)

/-- The value of an operator of sequences of kind `k` on the values `vs` of its
children; `none` for strings, and for the others (`seq.nth` out of bounds too). -/
def combineSeq (k : Kind) (vs : List MVal) : Option MVal :=
  match k, vs with
  | .SEQ_UNIT, [x] => some (.qcons x (.qempty x.ty))
  | .STRING_LENGTH, [s] => s.seqElems.map fun (_, l) => .int l.length
  | .STRING_REV, [s] => s.seqElems.map fun (T, l) => .mkSeq T l.reverse
  | .SEQ_NTH, [s, .int i] => s.seqElems.bind fun (_, l) => if 0 ≤ i then l[i.toNat]? else none
  | .STRING_SUBSTR, [s, .int i, .int n] => s.seqElems.map fun (T, l) => .mkSeq T (seqExtract l i n)
  | .STRING_CHARAT, [s, .int i] => s.seqElems.map fun (T, l) => .mkSeq T (seqExtract l i 1)
  | .STRING_UPDATE, [s, .int i, u] => s.seqElems.bind fun (T, l) => u.seqElems.map fun (_, m) =>
      .mkSeq T (seqUpdate l i m)
  | .STRING_PREFIX, [u, w] => u.seqElems.bind fun (_, m) => w.seqElems.map fun (T, l) =>
      .bool (u.veq (.mkSeq T (seqExtract l 0 m.length)))
  | .STRING_SUFFIX, [u, w] => u.seqElems.bind fun (_, m) => w.seqElems.map fun (T, l) =>
      .bool (u.veq (.mkSeq T (seqExtract l (l.length + -(m.length : Int)) m.length)))
  | .STRING_CONTAINS, [s, p] => s.seqElems.bind fun (_, xs) => p.seqElems.map fun (_, pat) =>
      .bool (decide (0 ≤ SequencePattern.indexOf xs pat 0))
  | .STRING_INDEXOF, [s, p, .int i] => s.seqElems.bind fun (_, xs) => p.seqElems.map fun (_, pat) =>
      .int (SequencePattern.indexOf xs pat i)
  | .STRING_REPLACE, [s, p, r] => s.seqElems.bind fun (T, xs) => p.seqElems.bind fun (_, pat) =>
      r.seqElems.map fun (_, repl) => .mkSeq T (SequencePattern.replace xs pat repl)
  | .STRING_REPLACE_ALL, [s, p, r] => s.seqElems.bind fun (T, xs) => p.seqElems.bind fun (_, pat) =>
      r.seqElems.map fun (_, repl) => .mkSeq T (SequencePattern.replaceAll xs pat repl)
  | _, _ => none

/-- The reserved map for out-of-bounds `seq.nth` values. -/
def oobSeqNthName : native_String := native_string_lit "@oob_seq_nth"

def lookupOobSeqNth (M : Model) (T : SmtType) : Option MVal :=
  M.lookupBy oobSeqNthName fun t =>
    simpleTy T && (TypeNode.ofSmt T).map (fun e => .array (.sequence e) (.array .integer e)) == some t

/-- Evaluate an out-of-bounds read using the choices recorded for this model.
An explicit interpretation of the reserved model symbol takes priority. -/
def evalOobSeqNth (M : Model) (k : Kind) (vs : List MVal) : Option MVal :=
  match k, vs with
  | .SEQ_NTH, [s, .int i] => do
    let (T, es) ← s.seqElems
    if (0 ≤ i && i.toNat < es.length) || s.ty != .Seq T ||
        (M.lookupOobSeqNth T).isSome then none
    else
      let (_, entries) ← M.oobSeqNth.find? fun (seq, _) => seq.ty == .Seq T && seq.veq s
      (entries.find? fun (j, v) => j == i && v.ty == T).map (·.2)
  | _, _ => none

/-! #### Tuples

A tuple is a value of Logos's datatype `@Tuple`, with one constructor. -/

/-- The name of the tuple datatypes and their constructor. -/
def tupleName : native_String := native_string_lit "@Tuple"

/-- `f` applied to the fields `0` to `n - 1` of the tuple `r`, which has `m`
(`__eo_to_smt_tuple_prepend_rec`). -/
def tupleRest (r : MVal) (m : Nat) : Nat → MVal → Option MVal
  | 0, f => some f
  | n + 1, f =>
    (tupleRest r m n f).bind fun g => (r.argNth n m).bind fun x => if x.notValue then none else some (.app g x)

/-- Match the fields already in the model's tuple constructor with the
checked Telos sort and count them for positional selection. -/
def tupleArity? : TypeNode → SmtDatatypeCons → Option Nat
  | .unitTuple, .unit => some 0
  | .tuple t ts, .cons u us =>
    if t.componentKind && t.valid && sameSort t u then (tupleArity? ts us).map Nat.succ
    else none
  | _, _ => none

def tupleInfo? (x : Node) (v : MVal) : Option (SmtDatatypeCons × Nat) :=
  match v.head with
  | .dtc s (.cons s' (.sum fields .null) .nil) 0 =>
    if s == tupleName && s' == tupleName then do
      return (fields, ← tupleArity? (← x.checkedType) fields)
    else none
  | _ => none

/-- Prepend the new field to the model value's existing declaration. -/
def tupleV (x y : Node) (a r : MVal) : Option MVal := do
  let (fields, size) ← tupleInfo? y r
  let u := a.ty
  if (x.checkedType.any fun t => t.componentKind && t.valid && sameSort t u) && !a.notValue then
    let dd := __eo_to_smt_tuple_decl (.sum (.cons u fields) .null)
    tupleRest r size size (.app (.dtc tupleName dd 0) a)
  else none

def tupleSel (x : Node) (i : Int) (v : MVal) : Option MVal := do
  if 0 ≤ i then
    let (_, size) ← tupleInfo? x v
    v.argNth i.toNat size
  else none

/-- Check the sort of a term against a type already present in its value. -/
def hasSort (n : Node) (u : SmtType) : Bool :=
  n.checkedType.any fun t => sameSort t u && t.valid

/-- The value of a connective (or equality, or `ite`, or an arithmetic, string,
set or regular expression operation) of kind `k` on the values `vs` of its
children `cs`. -/
def combine (k : Kind) (cs : Array Node) (vs : List MVal) : Option MVal :=
  if isReKind k then combineRe k vs else
  if isStrFnKind k then combineStr k vs else
  if isBvModelKind k then combineBv k cs vs else
  match k, vs with
  | .NOT, [.bool b] => some (.bool !b)
  | .AND, vs => if 2 ≤ vs.length then (bools vs).map fun bs => .bool (bs.all id) else none
  | .OR, vs => if 2 ≤ vs.length then (bools vs).map fun bs => .bool (bs.any id) else none
  | .IMPLIES, [.bool a, .bool b] => some (.bool (!a || b))
  | .XOR, [.bool a, .bool b] => some (.bool (a != b))
  -- (regular expressions are equal when their languages are: so when they are the
  -- same value, else not evaluated)
  | .EQUAL, [a, b] => if a.isRe then (if a.veq b then some (.bool true) else none) else some (.bool (a.veq b))
  | .ITE, [.bool c, a, b] => some (if c then a else b)
  | .ADD, vs => if 2 ≤ vs.length then
      (chainNil .ADD (cs[0]?.getD default).checkedType).bind fun nil => chainV plusV nil vs
    else none
  | .MULT, vs => if 2 ≤ vs.length then
      (chainNil .MULT (cs[0]?.getD default).checkedType).bind fun nil => chainV multV nil vs
    else none
  | .STRING_CONCAT, vs => if 2 ≤ vs.length then
      combineConcat (cs[0]?.getD default) vs
    else none
  | .SUB, [a, b] => subV a b
  | .DIVISION, [a, b] => divV a b
  | .NEG, [a] => negV a
  | .ABS, [a] => absV a
  | .LT, [a, b] => ltV a b
  | .LEQ, [a, b] => leqV a b
  | .GT, [a, b] => ltV b a
  | .GEQ, [a, b] => leqV b a
  | .TO_REAL, [.int i] => some (.rat i)
  | .TO_INTEGER, [.rat q] => some (.int q.floor)
  | .IS_INTEGER, [.rat q] => some (.bool (q.den == 1))
  | .STRING_LENGTH, [.str w] => some (.int w.length)
  | .STRING_TO_CODE, [.str w] => some (.int (strCode w))
  | .STRING_IS_DIGIT, [.str w] => some (.bool (decide (48 ≤ strCode w) && decide (strCode w ≤ 57)))
  | .STRING_REV, [.str w] => some (.str w.reverse)
  | .STRING_SUBSTR, [.str w, .int i, .int n] => some (.str (strExtract w i n))
  | .STRING_TO_LOWER, [.str w] => some (.str ((w.map MVal.clampChar).map charToLower))
  | .STRING_TO_UPPER, [.str w] => some (.str ((w.map MVal.clampChar).map charToUpper))
  | .SET_SINGLETON, [x] => some (.sins x (.sempty x.ty))
  | .SET_INSERT, [x, s] => setOp (.sins x (.sempty x.ty)) s fun _ => some (.sins x s)
  | .SET_UNION, [a, b] => setOp a b fun _ => some (b.insAll a.elems)
  | .SET_INTER, [a, b] => setOp a b fun T =>
    some ((MVal.sempty T).insAll (a.elems.filter fun e => b.elems.any (e.veq ·)))
  | .SET_MINUS, [a, b] => setOp a b fun T =>
    some ((MVal.sempty T).insAll (a.elems.filter fun e => !b.elems.any (e.veq ·)))
  | .SET_MEMBER, [x, s] =>
    match s.ty with
    | .Set _ => if s.isSet then some (.bool (s.elems.any (x.veq ·))) else none
    | _ => none
  | .SET_IS_SINGLETON, [s] =>
    match s.ty with
    | ty@(.Set _) =>
      if s.isSet && hasSort (cs[0]?.getD default) ty then
      match s.elems with
      | [] => some (.bool false)
      | e :: es =>
        let one := es.all (e.veq ·)
        if one && !e.isPrim then none else some (.bool one)
      else none
    | _ => none
  -- The element of a singleton, when it is canonical in every model.
  | .SET_CHOOSE, [s] =>
    match s.elems with
    | e :: es =>
      if s.isSet && e.isPrim && es.all (e.veq ·) && hasSort (cs[0]?.getD default) s.ty &&
          s.ty == .Set e.ty then some e
      else none
    | [] => none
  | .TUPLE, [a, r] => tupleV (cs[0]?.getD default) (cs[1]?.getD default) a r
  | .TUPLE_UNIT, [] => some (.dtc tupleName (__eo_to_smt_tuple_decl (.sum .unit .null)) 0)
  | .SELECT, [a, k] =>
    match a.ty with
    | .Map I _ => if a.isArr && I != .None && k.isAtom && k.ty == I then some (a.aget k) else none
    | _ => none
  | .STORE, [a, i, e] => if (MVal.astore a i e).ty != badArrTy then some (.astore a i e) else none
  -- `(divisible k t)`: `(= (mod_total t k) 0)`, as Logos evaluates it
  | .DIVISIBLE, [.int k, .int t] => some (.bool (native_mod_total t k == 0))
  | _, _ => none
where
  /-- An operation on two well-typed sets of one type `T`. -/
  setOp (a b : MVal) (f : SmtType → Option MVal) : Option MVal :=
    match a.ty, b.ty with
    | .Set T, .Set U => if a.isSet && b.isSet && T == U then f T else none
    | _, _ => none

/-- The value of an indexed operator of kind `k`, of indices `is`, on the
values `vs` of its children `cs`. -/
def combineIdx (k : Kind) (is : List Int) (cs : Array Node) (vs : List MVal) : Option MVal :=
  match k, is, vs with
  | .TUPLE_SELECT, [i], [v] => tupleSel (cs[0]?.getD default) i v
  | .REGEXP_REPEAT, [i], [.re r] => some (.re (r.exp i.toNat))
  | .REGEXP_LOOP, [i, j], [.re r] => some (.re (TRe.loop i j r))
  | .BITVECTOR_EXTRACT, [hi, lo], [.bv w x hx] =>
    if 0 ≤ lo && lo ≤ hi && hi < w then
      let v := hi.toNat + 1 - lo.toNat
      let word := (BitVec.ofNatLT x hx).extractLsb' lo.toNat v
      some (.bv v word.toNat word.isLt)
    else none
  | .BITVECTOR_ZERO_EXTEND, [count], [.bv w x hx] =>
    if 0 ≤ count then
      have fits : x < 2 ^ (count.toNat + w) :=
        Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
      some (.bv (count.toNat + w) x fits)
    else none
  | .BITVECTOR_SIGN_EXTEND, [count], [.bv w x hx] =>
    if 0 ≤ count then
      let v := count.toNat + w
      let word := (BitVec.ofNatLT x hx).signExtend v
      some (.bv v word.toNat word.isLt)
    else none
  | .INT_TO_BITVECTOR, [w], [.int x] =>
    if 0 ≤ w then some (MVal.bvOfInt w.toNat x) else none
  | _, _, _ => none

/-- The arguments of `distinct` have one type, including the type of the
implicit list terminator. -/
def distinctTyped (cs : Array Node) : Bool :=
  (Node.app (.kind .DISTINCT) cs).checkedBool

/-- The values are pairwise distinct. -/
def distinctVals : List MVal → Bool
  | [] => true
  | v :: vs => vs.all (fun w => !(v.veq w)) && distinctVals vs

/-- The values of the bound variables in scope: name, declared sort and value,
the innermost first (as Logos's `native_model_push` stacks them). -/
abbrev Env := List (native_String × TypeNode × MVal)

/-- Find the innermost binding of the indicated name and sort. -/
def Env.lookupBy : Env → native_String → (TypeNode → Bool) → Option MVal
  | [], _, _ => none
  | (y, U, v) :: env, x, accept =>
    if y == x && accept U then some v else Env.lookupBy env x accept

def Env.boundVar (env : Env) (x : String) (T : TypeNode) : Option MVal :=
  if T.valid then env.lookupBy (native_string_lit x) (· == T) else none

/-- The list without the values equal (`veq`) to a later one. -/
def dedupVals : List MVal → List MVal
  | [] => []
  | v :: vs => let r := dedupVals vs; if r.any (v.veq ·) then r else v :: r

/-- The witnesses tried for a bound variable of sort `T`: values from
the model together with small ground values of that type. -/
def candidates (M : Model) (T : TypeNode) : List MVal :=
  if !T.valid then [] else
  let bvDefaults := match T with
    | .bitVector w => [MVal.bvZero w.toNat]
    | .set (.bitVector w) =>
      let empty := MVal.sempty (.BitVec w.toNat)
      [empty, .sins (MVal.bvZero w.toNat) empty]
    | _ => []
  let vs := [MVal.bool true, .bool false, .int 0, .int 1, .int (-1), .rat 0, .rat 1, .str []] ++
    bvDefaults ++
    M.consts.toList.map (·.2.2) ++
    M.funs.toList.flatMap fun t => t.default :: t.entries.flatMap fun (a, b) => [a, b]
  dedupVals (vs.filter (matchesSort · T))

/-- The last binder position on which each subterm can depend. Names are used
conservatively, including names that a nested binder shadows. -/
abbrev WitnessLevels := Std.HashMap Key Nat

private partial def witnessLevelsM (binders : Std.HashMap String Nat) (t : Node) : StateM WitnessLevels Nat := do
  if let some level := (← get).get? ⟨t⟩ then return level
  let level ← match t with
    | .boundVar x _ => pure (binders.getD x 0)
    | .app (.node _ f) cs => do
      let level ← witnessLevelsM binders f
      cs.foldlM (fun level c => return max level (← witnessLevelsM binders c)) level
    | .app _ cs | .skolem _ cs =>
      cs.foldlM (fun level c => return max level (← witnessLevelsM binders c)) 0
    | _ => pure 0
  modify (·.insert ⟨t⟩ level)
  return level

private def witnessLevels (vs : Array Node) (body : Node) : WitnessLevels :=
  let binders := vs.zipIdx.foldl (fun (m : Std.HashMap String Nat) (v, i) =>
    match v with | .boundVar x _ => m.insert x (i + 1) | _ => m) {}
  ((witnessLevelsM binders body).run {}).2

def boolValue : Option MVal → Option Bool
  | some (.bool b) => some b
  | _ => none

theorem boolValue_beq_true {v : Option MVal} {p : Bool} (h : (boolValue v == some p) = true) :
    v = some (.bool p) := by
  cases v with
  | none => simp [boolValue] at h
  | some v => cases v <;> simp_all [boolValue]

/-- Evaluate what is determined by the current assignment for witness search.
Connectives can settle before all their children are determined. A complete
candidate is still checked by `ev`. -/
private partial def witnessValue (levels : WitnessLevels) (depth : Nat)
    (eval : Node → StateM Memo (Option MVal)) (t : Node) : StateM Memo (Option MVal) := do
  if levels.getD ⟨t⟩ 0 ≤ depth then return ← eval t
  match t with
  | .app (.kind .NOT) #[a] => return (boolValue (← witnessValue levels depth eval a)).map (MVal.bool ∘ not)
  | .app (.kind .ITE) #[c, a, b] =>
    match boolValue (← witnessValue levels depth eval c) with
    | some true => witnessValue levels depth eval a
    | some false => witnessValue levels depth eval b
    | none => pure none
  | .app (.kind .IMPLIES) #[a, b] =>
    let x := boolValue (← witnessValue levels depth eval a)
    if x == some false then return some (.bool true)
    let y := boolValue (← witnessValue levels depth eval b)
    if y == some true then return some (.bool true)
    return x.bind fun _ => y.map MVal.bool
  | .app (.kind k) cs =>
    if k == .AND || k == .OR then
      let decisive := k == .OR
      let mut unknown := false
      for c in cs do
        match boolValue (← witnessValue levels depth eval c) with
        | some b => if b == decisive then return some (.bool b)
        | none => unknown := true
      return if unknown || cs.size < 2 then none else some (.bool !decisive)
    else if k == .EQUAL then
      match cs with
      | #[a, b] =>
        let some x ← witnessValue levels depth eval a | return none
        let some y ← witnessValue levels depth eval b | return none
        return combine .EQUAL cs [x, y]
      | _ => return none
    else return none
  | _ => return none

mutual
  /-- Evaluate a node, memoized (the memo is threaded, so it is updated in
  place); `none` outside the fragment evaluated (Booleans, equalities, `ite`,
  declared constants and their applications) or when the fuel runs out. -/
  def ev (M : Model) (env : Env) : Nat → Node → Memo → Option MVal × Memo
    | 0, _, S => (none, S)
    | n + 1, t, S =>
      match S.get? ⟨t⟩ with
      | some v => (v, S)
      | none =>
        match evNode M env n t S with
        | (v, S) => (v, S.insert ⟨t⟩ v)
  termination_by n => (n, 0, 0)

  /-- Evaluate a node from its children. -/
  def evNode (M : Model) (env : Env) (n : Nat) (t : Node) (S : Memo) : Option MVal × Memo :=
    match t with
    | .const (.boolean b) => (some (.bool b), S)
    | .const (.integer i) => (some (.int i), S)
    | .const (.rational q) => (some (.rat q), S)
    | .const (.bitVector w v) => (MVal.ofBvLiteral w v, S)
    | .const (.string w) => (if w.all (fun c => decide (c < 196608)) then some (.str w) else none, S)
    | .const (.emptySeq T) => (seqEmptyValue (tyS (.sequence T)), S)
    | .const (.emptySet T) => (if tyS T == .None then none else some (.sempty (tyS T)), S)
    | .var x T => (M.const x T, S)
    | .boundVar x T => (env.boundVar x T, S)
    -- the purification skolem of `t` is `t`
    | .skolem .PURIFY cs =>
      match cs.toList with
      | [x] => ev M env n x S
      | _ => (none, S)
    | .app (.kind .ITE) cs =>
      match cs.toList with
      | [c, a, b] =>
        match ev M env n c S with
        | (some (.bool p), S) => ev M env n (if p then a else b) S
        | (_, S) => (none, S)
      | _ => (none, S)
    | .app (.kind .DISTINCT) cs =>
      if distinctTyped cs then
        match evList M env n cs.toList S with
        | (none, S) => (none, S)
        | (some vs, S) => (if 2 ≤ vs.length && !vs.any (·.isRe) then some (.bool (distinctVals vs)) else none, S)
      else (none, S)
    | .app (.kind k) cs =>
      if k == .FORALL || k == .EXISTS then (quant M env n (k == .EXISTS) cs, S) else
      match evList M env n cs.toList S with
      | (none, S) => (none, S)
      | (some vs, S) =>
        match combineSeq k vs with
        | some r => (some r, S)
        | none => match M.evalOobSeqNth k vs with
          | some r => (some r, S)
          | none => ((M.divMod? k vs).getD (combine k cs vs), S)
    | .app (.indexed k is) cs =>
      match evList M env n cs.toList S with
      | (none, S) => (none, S)
      | (some vs, S) => (combineIdx k is.toList cs vs, S)
    | .app (.node .APPLY_UF (.var f T)) cs =>
      match M.const f T with
      | none => (none, S)
      | some fv =>
        match evList M env n cs.toList S with
        | (none, S) => (none, S)
        | (some vs, S) => (if vs.isEmpty then none else M.applyAll fv vs, S)
    | .app (.node .APPLY_CONSTRUCTOR f@(.const (.dtCons ..))) cs =>
      match consOf? f with
      | none => (none, S)
      | some (s, dd, i) =>
        match evList M env n cs.toList S with
        | (none, S) => (none, S)
        | (some vs, S) => (if vs.any (·.notValue) then none else some (MVal.mkDt s dd i vs), S)
    | .app (.node .APPLY_TESTER f@(.const (.dtCons ..))) cs =>
      match consOf? f, cs.toList with
      | some (s, dd, i), [x] =>
        match ev M env n x S with
        | (none, S) => (none, S)
        | (some v, S) => (some (.bool (v.head == .dtc s dd i)), S)
      | _, _ => (none, S)
    | .app (.node .APPLY_SELECTOR f@(.const (.dtSel D ..))) cs =>
      match selOf? f, cs.toList with
      | some (s, dd, i, j), [x] =>
        match ev M env n x S with
        | (none, S) => (none, S)
        | (some v, S) =>
          (if v.head == .dtc s dd i then v.argNth j (__smtx_dt_num_sels (__smtx_dd_lookup s dd) i)
           else (M.lookupWrongSel D i j).bind (M.apply · v), S)
      | _, _ => (none, S)
    | .const (.dtCons ..) => (consOf? t |>.map fun (s, dd, i) => .dtc s dd i, S)
    | _ => (none, S)
  termination_by (n, 3, 0)

  /-- A quantifier, an `exists` (`pol`) or a `forall`, of the children `cs`, by
  a witness among the candidates (`candidates`): an `exists` is true if its
  body is true for one, a `forall` false if its body is false for one; else it
  is not evaluated. -/
  def quant (M : Model) (env : Env) (n : Nat) (pol : Bool) (cs : Array Node) : Option MVal :=
    match cs.toList with
    | [.app (.kind .BOUND_VAR_LIST) vs, body] =>
      if !vs.isEmpty && (witnessWith M env n pol body (witnessLevels vs body) 0 vs.toList).isSome then
        some (.bool pol) else none
    | _ => none
  termination_by (n, 2, 0)

  /-- Values of the bound variables `vs` (pushed on `env`) for which `body`
  evaluates to `pol` (with a memo of its own, as its value depends on them). -/
  def witnessWith (M : Model) (env : Env) (n : Nat) (pol : Bool) (body : Node) (levels : WitnessLevels) (depth : Nat) :
      List Node → Option Env
    | [] => match (ev M env n body {}).1 with
      | some (.bool b) => if b == pol then some env else none
      | _ => none
    | .boundVar x T :: rest =>
      let eval (t : Node) : StateM Memo (Option MVal) := fun memo => ev M env n t memo
      if boolValue ((witnessValue levels depth eval body).run' {}) == some (!pol) then none else
        (M.candidates T).findSome? fun v =>
          witnessWith M ((native_string_lit x, T, v) :: env) n pol body levels (depth + 1) rest
    | _ :: _ => none
  termination_by l => (n, 1, l.length)

  /-- Evaluate a list of nodes. -/
  def evList (M : Model) (env : Env) (n : Nat) : List Node → Memo → Option (List MVal) × Memo
    | [], S => (some [], S)
    | c :: cs, S =>
      match ev M env n c S with
      | (none, S) => (none, S)
      | (some v, S) =>
        match evList M env n cs S with
        | (none, S) => (none, S)
        | (some vs, S) => (some (v :: vs), S)
  termination_by l => (n, 1, l.length)
end

/-- Search for a complete environment that gives the body the requested truth value. -/
def witness (M : Model) (env : Env) (n : Nat) (pol : Bool) (body : Node) (vs : List Node) : Option Env :=
  witnessWith M env n pol body (witnessLevels vs.toArray body) 0 vs

/-- The fuel of the evaluation: a bound on the depth of the nodes. -/
def fuel : Nat := 1 <<< 20

/-- Either every node passes `check` or at least one does, with early exit. -/
def checkGoals (all : Bool) (check : Node → Memo → Bool × Memo) : List Node → Memo → Bool × Memo
  | [], S => (all, S)
  | t :: ts, S =>
    let (ok, S) := check t S
    if ok == all then checkGoals all check ts S else (ok, S)

/-- Use a decisive Boolean operand only when every operand has Boolean type.
This lets model validation discharge an `or` without evaluating its other
operands, and dually for `and`. -/
def boolChainOk (cs : Array Node) : Bool := 2 ≤ cs.size && Node.allCheckedBool cs.toList

/-- Check a Boolean goal using the checker for its immediate subgoals. -/
def checkGoalNode (M : Model) (n : Nat) (check : Bool → Node → Memo → Bool × Memo)
    (pol : Bool) (t : Node) (S : Memo) : Bool × Memo :=
  match t with
  | .app (.kind .AND) cs =>
    if boolChainOk cs then checkGoals pol (check pol) cs.toList S else (false, S)
  | .app (.kind .OR) cs =>
    if boolChainOk cs then checkGoals (!pol) (check pol) cs.toList S else (false, S)
  | .app (.kind .NOT) cs =>
    if h : cs.size = 1 then check (!pol) cs[0] S else (false, S)
  | .app (.kind .ITE) cs =>
    if h : cs.size = 3 then
      match M.ev [] n cs[0] S with
      | (some (.bool p), S) => check pol (if p then cs[1] else cs[2]) S
      | (_, S) => (false, S)
    else (false, S)
  | t =>
    if (pol && t.getKind == .FORALL) || (!pol && t.getKind == .EXISTS) then (false, S)
    else
      let (v, S) := M.ev [] (n + 1) t S
      (boolValue v == some pol, S)

/-- Check a Boolean goal in the model, reusing known values across assertions. -/
def checkGoal (M : Model) : Nat → Bool → Node → Memo → Bool × Memo
  | 0, _, _, S => (false, S)
  | n + 1, pol, t, S =>
    match S.get? ⟨t⟩ with
    | some (some v) => (boolValue (some v) == some pol, S)
    | _ =>
      let (ok, S) := M.checkGoalNode n (M.checkGoal n) pol t S
      (ok, if ok then S.insert ⟨t⟩ (some (.bool pol)) else S)

/-- Whether the expected polarity is within the evaluator's fragment. A
universal can only be evaluated to false, and an existential to true. -/
private partial def canEvaluateAsM (pol : Bool) (t : Node) : StateM (Std.HashMap (Key × Bool) Bool) Bool := do
  let key : Key × Bool := (⟨t⟩, pol)
  if let some answer := (← get).get? key then return answer
  let answer ← match t with
    | .app (.kind .FORALL) _ => pure (!pol)
    | .app (.kind .EXISTS) _ => pure pol
    | .app (.kind .NOT) #[c] => canEvaluateAsM (!pol) c
    | .app (.kind .AND) cs => if pol then cs.allM (canEvaluateAsM pol) else cs.anyM (canEvaluateAsM pol)
    | .app (.kind .OR) cs => if pol then cs.anyM (canEvaluateAsM pol) else cs.allM (canEvaluateAsM pol)
    | _ => pure true
  modify (·.insert key answer)
  return answer

/-- **The model satisfies the assertions**: its tables and constants are well
typed, and every assertion evaluates to `true`. -/
def satisfies (M : Model) (as : List Node) : Bool :=
  M.tablesOk && M.constsOk && ((as.allM (canEvaluateAsM true)).run' {}) &&
    (checkGoals true (M.checkGoal fuel true) as {}).1

/-- Evaluate one node. -/
def eval (M : Model) (t : Node) : Option MVal := (M.ev [] fuel t {}).1

end Model

end Telos.Solver
