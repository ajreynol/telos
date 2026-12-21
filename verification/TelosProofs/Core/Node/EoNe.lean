import TelosProofs.Core.Node.CheckedTypeSound
import TelosProofs.Core.Template
import Telos.Core.Node.EoNe

/-!
# `Node.eoNe` is sound

`Node.eoNe a b = true` implies that the CPC terms of `a` and `b` differ
(`eoNe_sound`). A term has a head (`headOf`: below its applications) and
arguments (`argsOf`: those of its spine, or the elements of a right-associative
list); equal terms have equal heads and arguments. For a node with a view
(`Node.eoView`) whose term is not `Stuck`, the head determines the key of the
view (`keyOf`, through `opKey`, the inverse of the operator tables
`Kind.eoShape` and `SkolemId.eoShape`), and the arguments are the terms of the
view's arguments (`view_spec`). So nodes with different keys, numbers of
arguments, or (by induction) arguments have different terms.
-/

open Eo

namespace Telos.EoNeProof

/-- The head of a term, below its applications. -/
def headOf : Term → Term
  | .Apply f _ => headOf f
  | t => t

/-- The arguments that the head of a term is applied to. -/
def spineArgs : Term → List Term
  | .Apply f x => spineArgs f ++ [x]
  | _ => []

/-- The elements of a right-associative list of `op`. -/
def chainElems (op : UserOp) : Term → List Term
  | .Apply (.Apply (.UOp o) x) rest => if o = op then x :: chainElems op rest else []
  | _ => []

/-- The key of the operator of a kind or skolem (`Kind.eoShape`, `SkolemId.eoShape`). -/
def opKey : UserOp → Option EoKey
  | .eq => some (.kind .EQUAL)
  | .not => some (.kind .NOT)
  | .tuple => some (.kind .TUPLE)
  | .tuple_unit => some (.kind .TUPLE_UNIT)
  | .imp => some (.kind .IMPLIES)
  | .xor => some (.kind .XOR)
  | .ite => some (.kind .ITE)
  | .neg => some (.kind .SUB)
  | .__eoo_neg_2 => some (.kind .NEG)
  | .qdiv => some (.kind .DIVISION)
  | .div => some (.kind .INTS_DIVISION)
  | .mod => some (.kind .INTS_MODULUS)
  | .qdiv_total => some (.kind .DIVISION_TOTAL)
  | .div_total => some (.kind .INTS_DIVISION_TOTAL)
  | .mod_total => some (.kind .INTS_MODULUS_TOTAL)
  | .abs => some (.kind .ABS)
  | .lt => some (.kind .LT)
  | .leq => some (.kind .LEQ)
  | .gt => some (.kind .GT)
  | .geq => some (.kind .GEQ)
  | .to_real => some (.kind .TO_REAL)
  | .to_int => some (.kind .TO_INTEGER)
  | .is_int => some (.kind .IS_INTEGER)
  | .divisible => some (.kind .DIVISIBLE)
  | .int_pow2 => some (.kind .POW2)
  | .int_log2 => some (.kind .INTS_LOG2)
  | .int_ispow2 => some (.kind .INTS_ISPOW2)
  | .select => some (.kind .SELECT)
  | .str_len => some (.kind .STRING_LENGTH)
  | .str_substr => some (.kind .STRING_SUBSTR)
  | .str_update => some (.kind .STRING_UPDATE)
  | .str_at => some (.kind .STRING_CHARAT)
  | .str_contains => some (.kind .STRING_CONTAINS)
  | .str_lt => some (.kind .STRING_LT)
  | .str_leq => some (.kind .STRING_LEQ)
  | .str_indexof => some (.kind .STRING_INDEXOF)
  | .str_indexof_re => some (.kind .STRING_INDEXOF_RE)
  | .str_replace => some (.kind .STRING_REPLACE)
  | .str_replace_all => some (.kind .STRING_REPLACE_ALL)
  | .str_replace_re => some (.kind .STRING_REPLACE_RE)
  | .str_replace_re_all => some (.kind .STRING_REPLACE_RE_ALL)
  | .str_prefixof => some (.kind .STRING_PREFIX)
  | .str_suffixof => some (.kind .STRING_SUFFIX)
  | .str_is_digit => some (.kind .STRING_IS_DIGIT)
  | .str_from_int => some (.kind .STRING_ITOS)
  | .str_to_int => some (.kind .STRING_STOI)
  | .str_to_code => some (.kind .STRING_TO_CODE)
  | .str_from_code => some (.kind .STRING_FROM_CODE)
  | .str_to_lower => some (.kind .STRING_TO_LOWER)
  | .str_to_upper => some (.kind .STRING_TO_UPPER)
  | .str_rev => some (.kind .STRING_REV)
  | .seq_unit => some (.kind .SEQ_UNIT)
  | .seq_nth => some (.kind .SEQ_NTH)
  | .str_to_re => some (.kind .STRING_TO_REGEXP)
  | .str_in_re => some (.kind .STRING_IN_REGEXP)
  | .re_none => some (.kind .REGEXP_NONE)
  | .re_all => some (.kind .REGEXP_ALL)
  | .re_allchar => some (.kind .REGEXP_ALLCHAR)
  | .re_diff => some (.kind .REGEXP_DIFF)
  | .re_mult => some (.kind .REGEXP_STAR)
  | .re_plus => some (.kind .REGEXP_PLUS)
  | .re_opt => some (.kind .REGEXP_OPT)
  | .re_range => some (.kind .REGEXP_RANGE)
  | .re_comp => some (.kind .REGEXP_COMPLEMENT)
  | .store => some (.kind .STORE)
  | .set_singleton => some (.kind .SET_SINGLETON)
  | .set_union => some (.kind .SET_UNION)
  | .set_inter => some (.kind .SET_INTER)
  | .set_minus => some (.kind .SET_MINUS)
  | .set_member => some (.kind .SET_MEMBER)
  | .set_subset => some (.kind .SET_SUBSET)
  | .set_choose => some (.kind .SET_CHOOSE)
  | .set_is_empty => some (.kind .SET_IS_EMPTY)
  | .set_is_singleton => some (.kind .SET_IS_SINGLETON)
  | .set_insert => some (.kind .SET_INSERT)
  | .ubv_to_int => some (.kind .BITVECTOR_UBV_TO_INT)
  | .sbv_to_int => some (.kind .BITVECTOR_SBV_TO_INT)
  | .bvnot => some (.kind .BITVECTOR_NOT)
  | .bvneg => some (.kind .BITVECTOR_NEG)
  | .bvredor => some (.kind .BITVECTOR_REDOR)
  | .bvredand => some (.kind .BITVECTOR_REDAND)
  | .bvnego => some (.kind .BITVECTOR_NEGO)
  | ._at_bvsize => some (.kind .BITVECTOR_SIZE)
  | .bvnand => some (.kind .BITVECTOR_NAND)
  | .bvnor => some (.kind .BITVECTOR_NOR)
  | .bvxnor => some (.kind .BITVECTOR_XNOR)
  | .bvcomp => some (.kind .BITVECTOR_COMP)
  | .bvsub => some (.kind .BITVECTOR_SUB)
  | .bvudiv => some (.kind .BITVECTOR_UDIV)
  | .bvurem => some (.kind .BITVECTOR_UREM)
  | .bvsdiv => some (.kind .BITVECTOR_SDIV)
  | .bvsrem => some (.kind .BITVECTOR_SREM)
  | .bvsmod => some (.kind .BITVECTOR_SMOD)
  | .bvshl => some (.kind .BITVECTOR_SHL)
  | .bvlshr => some (.kind .BITVECTOR_LSHR)
  | .bvashr => some (.kind .BITVECTOR_ASHR)
  | .bvult => some (.kind .BITVECTOR_ULT)
  | .bvule => some (.kind .BITVECTOR_ULE)
  | .bvugt => some (.kind .BITVECTOR_UGT)
  | .bvuge => some (.kind .BITVECTOR_UGE)
  | .bvslt => some (.kind .BITVECTOR_SLT)
  | .bvsle => some (.kind .BITVECTOR_SLE)
  | .bvsgt => some (.kind .BITVECTOR_SGT)
  | .bvsge => some (.kind .BITVECTOR_SGE)
  | .bvultbv => some (.kind .BITVECTOR_ULTBV)
  | .bvsltbv => some (.kind .BITVECTOR_SLTBV)
  | .bvuaddo => some (.kind .BITVECTOR_UADDO)
  | .bvsaddo => some (.kind .BITVECTOR_SADDO)
  | .bvumulo => some (.kind .BITVECTOR_UMULO)
  | .bvsmulo => some (.kind .BITVECTOR_SMULO)
  | .bvusubo => some (.kind .BITVECTOR_USUBO)
  | .bvssubo => some (.kind .BITVECTOR_SSUBO)
  | .bvsdivo => some (.kind .BITVECTOR_SDIVO)
  | .bvite => some (.kind .BITVECTOR_ITE)
  | .and => some (.kind .AND)
  | .or => some (.kind .OR)
  | .plus => some (.kind .ADD)
  | .mult => some (.kind .MULT)
  | .str_concat => some (.kind .STRING_CONCAT)
  | .re_concat => some (.kind .REGEXP_CONCAT)
  | .re_inter => some (.kind .REGEXP_INTER)
  | .re_union => some (.kind .REGEXP_UNION)
  | .concat => some (.kind .BITVECTOR_CONCAT)
  | .bvand => some (.kind .BITVECTOR_AND)
  | .bvor => some (.kind .BITVECTOR_OR)
  | .bvxor => some (.kind .BITVECTOR_XOR)
  | .bvadd => some (.kind .BITVECTOR_ADD)
  | .bvmul => some (.kind .BITVECTOR_MULT)
  | ._at_purify => some (.skolem .PURIFY)
  | ._at_int_div_by_zero => some (.skolem .INT_DIV_BY_ZERO)
  | ._at_mod_by_zero => some (.skolem .MOD_BY_ZERO)
  | ._at_div_by_zero => some (.skolem .DIV_BY_ZERO)
  | ._at_sets_deq_diff => some (.skolem .SETS_DEQ_DIFF)
  | ._at_strings_deq_diff => some (.skolem .STRINGS_DEQ_DIFF)
  | ._at_array_deq_diff => some (.skolem .ARRAY_DEQ_DIFF)
  | ._at_strings_stoi_result => some (.skolem .STRINGS_STOI_RESULT)
  | ._at_strings_stoi_non_digit => some (.skolem .STRINGS_STOI_NON_DIGIT)
  | ._at_strings_itos_result => some (.skolem .STRINGS_ITOS_RESULT)
  | ._at_strings_num_occur => some (.skolem .STRINGS_NUM_OCCUR)
  | ._at_strings_num_occur_re => some (.skolem .STRINGS_NUM_OCCUR_RE)
  | ._at_strings_occur_index => some (.skolem .STRINGS_OCCUR_INDEX)
  | ._at_strings_occur_index_re => some (.skolem .STRINGS_OCCUR_INDEX_RE)
  | ._at_strings_replace_all_result => some (.skolem .STRINGS_REPLACE_ALL_RESULT)
  | ._at_strings_replace_re_all_result => some (.skolem .STRINGS_REPLACE_RE_ALL_RESULT)
  | _ => none

/-- The key of a head. -/
def keyOf : Term → Option EoKey
  | .UOp o => opKey o
  | .String w => some (.str w)
  | .Numeral i => some (.int i)
  | .Boolean b => some (.bool b)
  | .Rational q => some (.rat q)
  | .UOp1 .seq_empty _ => some .emptySeq
  | .UOp1 .set_empty _ => some .emptySet
  | .UConst id _ => some (.var id)
  | .Var (.String name) _ => some (.bound name)
  | .UOp2 ._at_quantifiers_skolemize _ _ => some (.skolem .QUANTIFIERS_SKOLEMIZE)
  | .UOp3 ._at_re_unfold_pos_component _ _ _ => some (.skolem .RE_UNFOLD_POS_COMPONENT)
  | _ => none

/-- The arguments of a term whose head has the key `k`. -/
def argsOf : EoKey → Term → List Term
  | .kind k, t => match k.eoShape with
    | .rightAssocNil op _ => chainElems op t
    | _ => spineArgs t
  | .skolem .QUANTIFIERS_SKOLEMIZE, .UOp2 _ q i => [q, i]
  | .skolem .RE_UNFOLD_POS_COMPONENT, .UOp3 _ s r i => [s, r, i]
  | _, t => spineArgs t

/-! ## The operator tables -/

/-- What `view_spec` asks of a kind: its operator has its key, and the nil of a
list is not an element of one. -/
def kindCheck (k : Kind) : Bool :=
  match k.eoShape with
  | .spine (.UOp o) _ => opKey o == some (.kind k)
  | .rightAssocNil op (.const t) => opKey op == some (.kind k) && chainElems op t == []
  | .rightAssocNil op .typed => opKey op == some (.kind k)
  | .none => true
  | _ => k.isEoOther

theorem kindCheck_all (k : Kind) : kindCheck k = true := by
  cases k <;> rfl

/-- What `view_spec` asks of a skolem. -/
def skCheck (id : SkolemId) : Bool :=
  match id.eoShape with
  | .spine (.UOp o) _ => opKey o == some (.skolem id)
  | .none => id.isEoOther
  | _ => false

theorem skCheck_all (id : SkolemId) : skCheck id = true := by
  cases id <;> rfl

/-! ## Heads and arguments -/

theorem headOf_foldl (h : Term) : ∀ xs : List Term, headOf (xs.foldl .Apply h) = headOf h
  | [] => rfl
  | x :: xs => by rw [List.foldl_cons, headOf_foldl _ xs]; rfl

theorem spineArgs_foldl (h : Term) : ∀ xs : List Term, spineArgs (xs.foldl .Apply h) = spineArgs h ++ xs
  | [] => by simp
  | x :: xs => by rw [List.foldl_cons, spineArgs_foldl _ xs]; simp [spineArgs]

theorem chainElems_chain {op : UserOp} {nil : Term} (hnil : chainElems op nil = []) :
    ∀ xs, chainElems op (eoRightAssocNil op nil xs) = xs
  | [] => hnil
  | x :: xs => by simp [eoRightAssocNil, eoApp2, chainElems, chainElems_chain hnil xs]

theorem chainElems_typedNil (op : UserOp) (T : Smtm.SmtType) : chainElems op (typedNilOfType op T) = [] := by
  unfold typedNilOfType
  split <;> (try split) <;> rfl

theorem headOf_chain (op : UserOp) (nil x : Term) (xs : List Term) :
    headOf (eoRightAssocNil op nil (x :: xs)) = .UOp op := rfl

/-! ## The view of a node -/

theorem kind_view {k : Kind} (hk : k.isEoOther = false) (cs : Array Node)
    (hs : (Node.app (.kind k) cs).toEo ≠ .Stuck) :
    keyOf (headOf (Node.app (.kind k) cs).toEo) = some (.kind k) ∧
      argsOf (.kind k) (Node.app (.kind k) cs).toEo = cs.toList.map Node.toEo := by
  have hc := kindCheck_all k
  rw [Node.toEo_app] at hs ⊢
  simp only [Op.eoShape] at hs ⊢
  unfold kindCheck at hc
  unfold argsOf
  -- a list: its head is the operator, its elements the children
  have chain : ∀ (op : UserOp) (nil : Nil), k.eoShape = .rightAssocNil op nil →
      opKey op = some (.kind k) → (∀ x, chainElems op (nil.eval op x) = []) →
      keyOf (headOf ((AppShape.rightAssocNil op nil).toEo (cs.toList.map Node.toEo))) = some (.kind k) ∧
        chainElems op ((AppShape.rightAssocNil op nil).toEo (cs.toList.map Node.toEo)) =
          cs.toList.map Node.toEo := by
    intro op nil heq hop hnil
    rw [heq] at hs
    simp only [AppShape.toEo] at hs ⊢
    have hlen : 2 ≤ (cs.toList.map Node.toEo).length := by
      by_contra h; simp only [h, ↓reduceIte] at hs; exact hs rfl
    simp only [hlen, ↓reduceIte]
    obtain ⟨x, xs, hxs⟩ : ∃ x xs, cs.toList.map Node.toEo = x :: xs := by
      cases h : cs.toList.map Node.toEo with
      | nil => rw [h] at hlen; simp at hlen
      | cons x xs => exact ⟨x, xs, rfl⟩
    refine ⟨by rw [hxs, headOf_chain]; simp [keyOf, hop], ?_⟩
    exact chainElems_chain (hnil _) _
  split at hc
  · rename_i o ar heq
    simp only [heq, AppShape.toEo] at hs ⊢
    have hacc : ar.accepts (cs.toList.map Node.toEo).length = true := by
      by_contra h; simp only [h, ↓reduceIte] at hs; exact hs rfl
    simp only [hacc, ↓reduceIte, headOf_foldl, spineArgs_foldl]
    simp [keyOf, headOf, spineArgs, beq_iff_eq.mp hc]
  · rename_i op t heq
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    simp only [heq]
    exact chain op (.const t) heq hc.1 (fun _ => hc.2)
  · rename_i op heq
    simp only [beq_iff_eq] at hc
    simp only [heq]
    exact chain op .typed heq hc (fun _ => by simp [Nil.eval, typedNil, chainElems_typedNil])
  · rename_i heq
    simp only [heq, AppShape.toEo] at hs; exact absurd rfl hs
  · rw [hk] at hc; cases hc

theorem spine_skolem {id : SkolemId} (hid : id.isEoOther = false) (xs : List Term) :
    SkolemId.toEo id xs = id.eoShape.toEo xs := by
  cases id <;> first | rfl | simp [SkolemId.isEoOther] at hid

theorem argsOf_skolem {id : SkolemId} (hid : id.isEoOther = false) (t : Term) :
    argsOf (.skolem id) t = spineArgs t := by
  cases id <;> first | rfl | simp [SkolemId.isEoOther] at hid

/-- The term of a skolem whose form is a spine. -/
theorem spineSk {id : SkolemId} (hid : id.isEoOther = false) (xs : List Term)
    (hs : id.eoShape.toEo xs ≠ .Stuck) :
    ∃ o, id.eoShape.toEo xs = xs.foldl .Apply (.UOp o) ∧ opKey o = some (.skolem id) := by
  have hc := skCheck_all id
  unfold skCheck at hc
  split at hc
  · rename_i o ar heq
    simp only [heq, AppShape.toEo] at hs ⊢
    have hacc : ar.accepts xs.length = true := by
      by_contra h; simp only [h, ↓reduceIte] at hs; exact hs rfl
    exact ⟨o, by simp [hacc], beq_iff_eq.mp hc⟩
  · rw [hid] at hc; cases hc
  · cases hc

/-- The term of a skolem whose form is a spine that takes its arguments. -/
theorem spineSkAcc {id : SkolemId} (hid : id.isEoOther = false) (xs : List Term)
    (hacc : id.spineAccepts xs.length = true) :
    ∃ o, id.eoShape.toEo xs = xs.foldl .Apply (.UOp o) ∧ opKey o = some (.skolem id) := by
  have hc := skCheck_all id
  unfold skCheck at hc
  split at hc
  · rename_i o ar heq
    have har : ar.accepts xs.length = true := by
      cases id <;> simp_all [SkolemId.spineAccepts, SkolemId.isEoOther, SkolemId.eoShape,
        SkolemId.numCacheVals, Arity.accepts]
      all_goals rw [← heq.2]; rfl
    simp only [heq, AppShape.toEo, har, ↓reduceIte]
    exact ⟨o, rfl, beq_iff_eq.mp hc⟩
  · rw [hid] at hc; cases hc
  · cases hc

theorem skolem_view (id : SkolemId) (cs : Array Node) (hs : (Node.skolem id cs).toEo ≠ .Stuck) :
    keyOf (headOf (Node.skolem id cs).toEo) = some (.skolem id) ∧
      argsOf (.skolem id) (Node.skolem id cs).toEo = cs.toList.map Node.toEo := by
  rw [Node.skolem_toEo] at hs ⊢
  cases hid : id.isEoOther
  · rw [spine_skolem hid] at hs ⊢
    obtain ⟨o, he, ho⟩ := spineSk hid _ hs
    rw [he, headOf_foldl, argsOf_skolem hid, spineArgs_foldl]
    simp [keyOf, headOf, ho, spineArgs]
  · cases id <;> simp [SkolemId.isEoOther] at hid
    all_goals
      generalize cs.toList.map Node.toEo = xs at hs ⊢
      rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
      all_goals first
        | exact ⟨rfl, rfl⟩
        | simp [SkolemId.toEo, SkolemId.eoShape, AppShape.toEo] at hs

theorem foldl_append (h : Term) (xs ys : List Term) :
    (xs ++ ys).foldl .Apply h = ys.foldl .Apply (xs.foldl .Apply h) := List.foldl_append

set_option linter.unusedSimpArgs false in
/-- **The head of a node's term has the key of its view, and its arguments are
the terms of the view's arguments.** -/
theorem view_spec {n : Node} {k : EoKey} {xs : List Node} (hv : n.eoView = some (k, xs))
    (hs : n.toEo ≠ .Stuck) :
    keyOf (headOf n.toEo) = some k ∧ argsOf k n.toEo = xs.map Node.toEo := by
  unfold Node.eoView at hv
  split at hv
  all_goals first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at hv
       obtain ⟨rfl, rfl⟩ := hv
       simp [Node.toEo, Const.toEo, keyOf, headOf, argsOf, spineArgs, SmtEval.native_string_lit]
       done)
    | skip
  · simp only [Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact skolem_view _ _ hs
  · rename_i k' cs
    split at hv
    · cases hv
    · rename_i hk
      simp only [Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact kind_view (by simpa using hk) cs hs
  -- A declared or bound function has the same argument spine.
  all_goals
    first
    | (rename_i name T xs'
       simp only [Option.some.injEq, Prod.mk.injEq] at hv
       obtain ⟨rfl, rfl⟩ := hv
       rw [Node.toEo_app] at hs ⊢
       simp only [Op.eoShape, nodeEoShape, Node.toEo, AppShape.toEo, List.length_map,
         Array.length_toList] at hs ⊢
       generalize (if isFnSkolemTerm _ then _ else _ : Arity) = ar at hs ⊢
       cases hacc : ar.accepts xs'.size
       · simp only [hacc, Bool.false_eq_true, ↓reduceIte] at hs; exact absurd rfl hs
       · simp [headOf_foldl, spineArgs_foldl, keyOf, headOf, argsOf, spineArgs, SmtEval.native_string_lit])
    | skip
  · rename_i id cs xs'
    split at hv
    · cases hv
    · rename_i hid
      have hacc : id.spineAccepts cs.size = true := by simpa using hid
      simp only [Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      have hid1 : id.isEoOther = false := by
        simpa using (Bool.and_eq_true_iff.mp hacc).1
      obtain ⟨o, he, ho⟩ := spineSkAcc hid1 (cs.toList.map Node.toEo) (by simpa using hacc)
      rw [Node.toEo_app] at hs ⊢
      simp only [Op.eoShape, nodeEoShape, Node.skolem_toEo, spine_skolem hid1] at hs ⊢
      rw [he] at hs ⊢
      simp only [AppShape.toEo, List.length_map, Array.length_toList] at hs ⊢
      generalize (if isFnSkolemTerm _ then _ else _ : Arity) = ar at hs ⊢
      cases hacc : ar.accepts xs'.size
      · simp only [hacc, Bool.false_eq_true, ↓reduceIte] at hs; exact absurd rfl hs
      · simp [headOf_foldl, spineArgs_foldl, argsOf_skolem hid1, keyOf, headOf, ho, spineArgs]
  · cases hv

theorem map_eq_of_zip {f : Node → Term} : ∀ {xs ys : List Node}, xs.map f = ys.map f →
    ∀ {x y : Node}, (x, y) ∈ xs.zip ys → f x = f y
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | a :: xs, b :: ys, he, x, y, h => by
    simp only [List.map_cons, List.cons.injEq] at he
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact he.1
    · exact map_eq_of_zip he.2 h

/-- **`Node.eoNeF` is sound.** -/
theorem eoNeF_sound : ∀ (fuel : Nat) (a b : Node), Node.eoNeF fuel a b = true → a.toEo ≠ b.toEo
  | 0, _, _, h => by simp [Node.eoNeF] at h
  | fuel + 1, a, b, h => by
    unfold Node.eoNeF at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨ha, hb⟩, h⟩ := h
    have ha := Node.checked_ne_none ha
    have hb := Node.checked_ne_none hb
    split at h
    · rename_i ka xs kb ys hva hvb
      intro heq
      obtain ⟨hka, hxa⟩ := view_spec hva (Template.toEo_ne_stuck ha)
      obtain ⟨hkb, hxb⟩ := view_spec hvb (Template.toEo_ne_stuck hb)
      rw [heq, hkb] at hka
      cases hka
      rw [heq, hxb] at hxa
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_true_eq_false, false_or, List.any_eq_true] at h
      rcases h with h | ⟨⟨x, y⟩, hmem, hxy⟩
      · exact h (by simpa using congrArg List.length hxa.symm)
      · exact eoNeF_sound fuel x y hxy (map_eq_of_zip hxa.symm hmem)
    · cases h

/-- **Nodes for which `Node.eoNe` holds have different CPC terms.** -/
theorem eoNe_sound {a b : Node} (h : Node.eoNe a b = true) : a.toEo ≠ b.toEo :=
  eoNeF_sound _ a b h

end Telos.EoNeProof
