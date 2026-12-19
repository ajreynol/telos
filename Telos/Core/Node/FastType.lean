import Telos.Core.Node.Node

/-!
# Type hints for strategies

`Node.typeHint` computes a result sort from the native node, assuming a
well-typed input. It returns `none` when the shape supplies no such hint.
No validation or CPC translation is needed for a strategy decision.

It is only for strategy decisions (which rewrite to try, such as `isInt` in the
arithmetic rewriter, and `theoryOf`). Nothing that is proved depends on it: a
wrong answer can only make telos miss a rewrite or differ from cvc5, since every
step is still justified by a check or a theorem that does not use it.
-/

namespace Telos.Node

/-- The width of a bit-vector type. -/
def bvWidth? : Option TypeNode → Option Int
  | some (.bitVector w) => some w
  | _ => none

/-- The type of a set operator's application, from the type of its first
child. -/
def setTypeOfFirst : Kind → Option TypeNode → Option TypeNode
  | .SET_UNION, T | .SET_INTER, T | .SET_MINUS, T => T
  | .SET_SINGLETON, some T | .SET_INSERT, some T => some (.set T)
  | .SET_CHOOSE, some (.set T) => some T
  | _, _ => none

/-- The type of the application of an operator of sequences, from that of its
first child: the same, but for `seq.unit` and `seq.nth`. -/
def seqTypeOfFirst : Kind → Option TypeNode → Option TypeNode
  | .SEQ_UNIT, some T => some (.sequence T)
  | .SEQ_NTH, some (.sequence T) => some T
  | .SEQ_UNIT, _ | .SEQ_NTH, _ => none
  | _, T => T

/-- The type of an application of a datatype operator, from its symbol. -/
def dtTypeHint : Kind → Const → Option TypeNode
  | .APPLY_CONSTRUCTOR, .dtCons T _ => some T
  | .APPLY_TESTER, .dtCons .. => some .boolean
  | .APPLY_SELECTOR, .dtSel T i j => (T.dtFields? i).bind (·[j]?)
  | .APPLY_UPDATER, .dtSel T .. => some T
  | _, _ => none

/-- The type of an application of a function of type `T` to `k` arguments. -/
def rangeAfter : Nat → Option TypeNode → Option TypeNode
  | 0, T => T
  | k + 1, some (.function _ r) => rangeAfter k (some r)
  | _, _ => none

/-- The type of a skolem when its identifier determines the type. -/
def skolemType? : SkolemId → Option TypeNode
  | .INT_DIV_BY_ZERO | .MOD_BY_ZERO => some (.function .integer .integer)
  | .DIV_BY_ZERO => some (.function .real .real)
  | .RE_UNFOLD_POS_COMPONENT => some .string
  | .STRINGS_STOI_RESULT | .STRINGS_ITOS_RESULT | .STRINGS_OCCUR_INDEX | .STRINGS_OCCUR_INDEX_RE =>
    some (.function .integer .integer)
  | .STRINGS_REPLACE_RE_ALL_RESULT => some (.function .integer .string)
  | .STRINGS_DEQ_DIFF | .STRINGS_STOI_NON_DIGIT | .STRINGS_NUM_OCCUR | .STRINGS_NUM_OCCUR_RE => some .integer
  | .PURIFY | .SETS_DEQ_DIFF | .ARRAY_DEQ_DIFF | .QUANTIFIERS_SKOLEMIZE | .STRINGS_REPLACE_ALL_RESULT => none

/-- The type of `(@quantifiers_skolemize q i)`: that of the `i`-th variable of
`q`. -/
def skolemizeType? (cs : Array Node) : Option TypeNode := do
  let q ← cs[0]?
  let i ← match cs[1]? with
    | some (Node.const (.integer i)) => some i.toNat
    | _ => none
  let vs ← q.getChildren[0]?
  match vs.getChildren[i]? with
  | some (Node.boundVar _ T) => some T
  | _ => none

-- The match over `Kind` is large; its compilation needs more than the default.
set_option maxHeartbeats 1000000 in
def typeHint : Node → Option TypeNode
  | .const (.boolean _) => some .boolean
  | .const (.integer _) => some .integer
  | .const (.rational _) => some .real
  | .const (.bitVector w _) => some (.bitVector w)
  | .const (.emptySet T) => some (.set T)
  | .const (.emptySeq T) => some (.sequence T)
  | .const (.string _) => some .string
  | .const (.dtCons T i) => if T.dtFields? i == some [] then some T else none
  | .const (.dtSel ..) => none
  | .app (.node k (.const c)) _ => dtTypeHint k c
  -- `(f t₁ … tₙ)`: the range of `f`'s type after `n` arguments
  | .app (.node .APPLY_UF f) cs =>
    rangeAfter cs.size (typeHint f)
  | .var _ T | .boundVar _ T => some T
  | .skolem id cs =>
    match id, h : cs.toList with
    | .PURIFY, [t] =>
      have : t ∈ cs := by rw [Array.mem_def, h]; simp
      typeHint t
    | .QUANTIFIERS_SKOLEMIZE, _ => skolemizeType? cs
    | .STRINGS_REPLACE_ALL_RESULT, [a, _, _] =>
      have : a ∈ cs := by rw [Array.mem_def, h]; simp
      TypeNode.function .integer <$> typeHint a
    | .SETS_DEQ_DIFF, [a, _] =>
      have : a ∈ cs := by rw [Array.mem_def, h]; simp
      match typeHint a with
      | some (.set E) => some E
      | _ => none
    | .ARRAY_DEQ_DIFF, [a, _] =>
      have : a ∈ cs := by rw [Array.mem_def, h]; simp
      match typeHint a with
      | some (.array I _) => some I
      | _ => none
    | _, _ => skolemType? id
  | .app (.kind .ADD) ⟨c :: _⟩ | .app (.kind .MULT) ⟨c :: _⟩ | .app (.kind .SUB) ⟨c :: _⟩
  | .app (.kind .NEG) ⟨c :: _⟩ | .app (.kind .ABS) ⟨c :: _⟩ => typeHint c
  | .app (.kind .ITE) ⟨[_, t, _]⟩ | .app (.kind .BITVECTOR_ITE) ⟨[_, t, _]⟩ => typeHint t
  | .app (.kind .SELECT) ⟨a :: _⟩ =>
    match typeHint a with
    | some (.array _ e) => some e
    | _ => none
  | .app (.kind .STORE) ⟨a :: _⟩ => typeHint a
  | .app (.kind .BITVECTOR_CONCAT) cs => do
    let ws ← cs.attach.toList.mapM fun ⟨c, _⟩ => bvWidth? (typeHint c)
    return .bitVector ws.sum
  | .app (.kind .TUPLE) ⟨[a, r]⟩ => .tuple <$> typeHint a <*> typeHint r
  | .app (.indexed k is) cs =>
    match k, is.toList, h : cs.toList with
    | .BITVECTOR_EXTRACT, [i, j], _ => some (.bitVector (i - j + 1))
    | .INT_TO_BITVECTOR, [w], _ => some (.bitVector w)
    | .BITVECTOR_ZERO_EXTEND, [k], [c] | .BITVECTOR_SIGN_EXTEND, [k], [c] =>
      have : c ∈ cs := by rw [Array.mem_def, h]; simp
      (bvWidth? (typeHint c)).map fun w => .bitVector (w + k)
    | .BITVECTOR_REPEAT, [k], [c] =>
      have : c ∈ cs := by rw [Array.mem_def, h]; simp
      (bvWidth? (typeHint c)).map fun w => .bitVector (w * k)
    | .BITVECTOR_ROTATE_LEFT, _, [c] | .BITVECTOR_ROTATE_RIGHT, _, [c] =>
      have : c ∈ cs := by rw [Array.mem_def, h]; simp
      typeHint c
    | .REGEXP_REPEAT, [i], [_] => if 0 ≤ i then some .regExp else none
    | .REGEXP_LOOP, [i, j], [_] => if 0 ≤ i && 0 ≤ j then some .regExp else none
    | .TUPLE_SELECT, [i], [t] => do
      have : t ∈ cs := by rw [Array.mem_def, h]; simp
      guard (0 ≤ i)
      let T ← typeHint t
      (← T.tupleFields?)[i.toNat]?
    | .TUPLE_UPDATE, [i], [t, _] => do
      have : t ∈ cs := by rw [Array.mem_def, h]; simp
      let T ← typeHint t
      guard (0 ≤ i && i.toNat < (← T.tupleFields?).length)
      return T
    | _, _, _ => none
  | .app (.kind k) cs =>
    match k with
    | .TUPLE_UNIT => some .unitTuple
    | .STRING_TO_REGEXP | .REGEXP_NONE | .REGEXP_ALL | .REGEXP_ALLCHAR
    | .REGEXP_CONCAT | .REGEXP_INTER | .REGEXP_UNION | .REGEXP_DIFF
    | .REGEXP_STAR | .REGEXP_PLUS | .REGEXP_OPT | .REGEXP_RANGE
    | .REGEXP_COMPLEMENT => some .regExp
    | .DIVISION | .DIVISION_TOTAL | .TO_REAL => some .real
    | .INTS_DIVISION | .INTS_MODULUS | .INTS_DIVISION_TOTAL | .INTS_MODULUS_TOTAL
    | .TO_INTEGER | .BITVECTOR_SIZE | .BITVECTOR_UBV_TO_INT | .BITVECTOR_SBV_TO_INT
    | .STRING_LENGTH | .STRING_INDEXOF | .STRING_INDEXOF_RE | .STRING_STOI
    | .POW2 | .INTS_LOG2 | .STRING_TO_CODE => some .integer
    | .STRING_REPLACE_RE | .STRING_REPLACE_RE_ALL | .STRING_TO_LOWER
    | .STRING_TO_UPPER | .STRING_ITOS | .STRING_FROM_CODE => some .string
    | .STRING_SUBSTR | .STRING_CHARAT | .STRING_REPLACE | .STRING_REPLACE_ALL
    | .STRING_UPDATE | .STRING_REV | .STRING_CONCAT | .SEQ_UNIT | .SEQ_NTH =>
      match h : cs.toList with
      | c :: _ =>
        have : c ∈ cs := by rw [Array.mem_def, h]; simp
        seqTypeOfFirst k (typeHint c)
      | [] => none
    | .EQUAL | .NOT | .AND | .OR | .IMPLIES | .XOR | .LT | .LEQ | .GT | .GEQ
    | .INTS_ISPOW2 | .IS_INTEGER | .DIVISIBLE | .FORALL | .EXISTS | .DISTINCT
    | .BITVECTOR_ULT | .BITVECTOR_ULE | .BITVECTOR_UGT | .BITVECTOR_UGE
    | .BITVECTOR_SLT | .BITVECTOR_SLE | .BITVECTOR_SGT | .BITVECTOR_SGE
    | .BITVECTOR_UADDO | .BITVECTOR_SADDO | .BITVECTOR_UMULO | .BITVECTOR_SMULO
    | .BITVECTOR_USUBO | .BITVECTOR_SSUBO | .BITVECTOR_SDIVO | .BITVECTOR_NEGO
    | .STRING_CONTAINS | .STRING_PREFIX | .STRING_SUFFIX | .STRING_IN_REGEXP | .STRING_LT
    | .STRING_LEQ | .STRING_IS_DIGIT | .SET_MEMBER | .SET_SUBSET | .SET_IS_EMPTY
    | .SET_IS_SINGLETON => some .boolean
    | .BITVECTOR_COMP | .BITVECTOR_REDOR | .BITVECTOR_REDAND | .BITVECTOR_ULTBV
    | .BITVECTOR_SLTBV => some (.bitVector 1)
    | .BITVECTOR_AND | .BITVECTOR_OR | .BITVECTOR_XOR | .BITVECTOR_ADD | .BITVECTOR_MULT
    | .BITVECTOR_NOT | .BITVECTOR_NEG | .BITVECTOR_NAND | .BITVECTOR_NOR | .BITVECTOR_XNOR
    | .BITVECTOR_SUB | .BITVECTOR_UDIV | .BITVECTOR_UREM | .BITVECTOR_SDIV | .BITVECTOR_SREM
    | .BITVECTOR_SMOD | .BITVECTOR_SHL | .BITVECTOR_LSHR | .BITVECTOR_ASHR =>
      match h : cs.toList with
      | c :: _ =>
        have : c ∈ cs := by rw [Array.mem_def, h]; simp
        typeHint c
      | [] => none
    | .SET_UNION | .SET_INTER | .SET_MINUS | .SET_SINGLETON | .SET_CHOOSE | .SET_INSERT =>
      match h : cs.toList with
      | c :: _ =>
        have : c ∈ cs := by rw [Array.mem_def, h]; simp
        setTypeOfFirst k (typeHint c)
      | [] => none
    | _ => none
  | .app (.node ..) _ => none
termination_by n => sizeOf n
decreasing_by
  all_goals first
    | (have := Array.sizeOf_lt_of_mem ‹_ ∈ _›; simp_all; omega)
    | (simp_all; omega)

end Telos.Node
