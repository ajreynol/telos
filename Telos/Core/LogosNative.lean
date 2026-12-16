import Cpc.LogosTerm
import Cpc.SmtSyntax
import Cpc.SmtTyping

/-!
# Logos's equalities and primitives, compiled in telos

Logos's data types derive their decidable equality, and `SmtEval` defines
primitives on numbers and strings. Telos's code that compares terms or SMT
types, or calls a primitive, would run Logos's compiled code. This module
derives the same equalities (SMT types and datatype declarations are compared
by address first) and
copies the primitives, and its `@[csimp]` lemmas make the code compiled after
it (in the modules that import it) call these instead: a decider equals
Logos's as any two decisions of a proposition do, a primitive by definition.
It also gives Logos's typing of an application and of an equality
(`__smtx_typeof_apply`, `__smtx_typeof_eq`) by these equalities.

The typing rules below `Node` import it through `Native/SmtGen`, so
`Node.fastTy` uses the same equalities and primitives as the rest of telos.
It depends only on Logos's specification; the replacements are proved equal
and do not change the meaning of the specification files (TRUSTED.md).
`scripts/logos-runtime.py` counts the calls that miss these replacements.

Elaboration is unchanged. Logos's instances are registered again here, at a
higher priority, so that they, not the ones derived here, are found by the code
and proofs that import this module; the derived ones are reached only through
the `@[csimp]` lemmas.
-/

namespace Telos.LogosNative

open Eo Smtm

/-! ## Enumerations, by constructor index (as Logos's derived equality) -/

def decUserOp (x y : UserOp) : Decidable (x = y) :=
  if h : x.ctorIdx = y.ctorIdx then isTrue (by rw [← UserOp.ofNat_ctorIdx x, h, UserOp.ofNat_ctorIdx])
  else isFalse fun e => h (congrArg UserOp.ctorIdx e)

def decUserOp1 (x y : UserOp1) : Decidable (x = y) :=
  if h : x.ctorIdx = y.ctorIdx then isTrue (by rw [← UserOp1.ofNat_ctorIdx x, h, UserOp1.ofNat_ctorIdx])
  else isFalse fun e => h (congrArg UserOp1.ctorIdx e)

def decUserOp2 (x y : UserOp2) : Decidable (x = y) :=
  if h : x.ctorIdx = y.ctorIdx then isTrue (by rw [← UserOp2.ofNat_ctorIdx x, h, UserOp2.ofNat_ctorIdx])
  else isFalse fun e => h (congrArg UserOp2.ctorIdx e)

def decUserOp3 (x y : UserOp3) : Decidable (x = y) :=
  if h : x.ctorIdx = y.ctorIdx then isTrue (by rw [← UserOp3.ofNat_ctorIdx x, h, UserOp3.ofNat_ctorIdx])
  else isFalse fun e => h (congrArg UserOp3.ctorIdx e)

@[csimp] theorem decUserOp_csimp : @Eo.instDecidableEqUserOp = @decUserOp := by
  funext x y; exact Subsingleton.elim _ _
@[csimp] theorem decUserOp1_csimp : @Eo.instDecidableEqUserOp1 = @decUserOp1 := by
  funext x y; exact Subsingleton.elim _ _
@[csimp] theorem decUserOp2_csimp : @Eo.instDecidableEqUserOp2 = @decUserOp2 := by
  funext x y; exact Subsingleton.elim _ _
@[csimp] theorem decUserOp3_csimp : @Eo.instDecidableEqUserOp3 = @decUserOp3 := by
  funext x y; exact Subsingleton.elim _ _

/-! ## Terms and SMT types (derived, as Logos's) -/

deriving instance DecidableEq for Term, DatatypeDecl, Datatype, DatatypeCons
deriving instance DecidableEq for SmtType, SmtTerm, SmtBindings, SmtDatatype, SmtDatatypeCons,
  SmtDatatypeDecl

attribute [instance high] Eo.instDecidableEqTerm Eo.instDecidableEqDatatypeDecl
  Eo.instDecidableEqDatatype Eo.instDecidableEqDatatypeCons Smtm.instDecidableEqSmtType
  Smtm.instDecidableEqSmtTerm Smtm.instDecidableEqSmtBindings Smtm.instDecidableEqSmtDatatype
  Smtm.instDecidableEqSmtDatatypeCons Smtm.instDecidableEqSmtDatatypeDecl

@[csimp] theorem decTerm_csimp : @Eo.instDecidableEqTerm = @instDecidableEqTerm_telos := by
  funext x y; exact Subsingleton.elim _ _
@[csimp] theorem decSmtTerm_csimp : @Smtm.instDecidableEqSmtTerm = @instDecidableEqSmtTerm_telos := by
  funext x y; exact Subsingleton.elim _ _
@[csimp] theorem decSmtBindings_csimp :
    @Smtm.instDecidableEqSmtBindings = @instDecidableEqSmtBindings_telos := by
  funext x y; exact Subsingleton.elim _ _

/-! ## SMT types, by address first

Type wrappers and datatype declarations are often shared even when rebuilt.
These deciders compare addresses at each level, and fall back on the derived
ones. -/

/-- Compare the code points of a CPC name directly while borrowing both lists. -/
private def smtNameDecEq (a b : @& List Nat) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    match a, b with
    | c :: cs, d :: ds =>
      letI := smtNameDecEq cs ds
      decidable_of_iff (c = d ∧ cs = ds) (by simp)
    | a, b => inferInstanceAs (Decidable (a = b))

mutual

/-- Type wrappers and datatype declarations often have shared children even
when rebuilt as distinct objects. Check pointer equality at each level. -/
def smtTypeDecEq (A B : @& SmtType) : Decidable (A = B) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) A B fun _ =>
    match A, B with
    | .Datatype a d, .Datatype b e =>
      letI := smtNameDecEq a b
      letI := smtDeclDecEq d e
      decidable_of_iff (a = b ∧ d = e) (by simp)
    | .TypeRef a, .TypeRef b =>
      letI := smtNameDecEq a b
      decidable_of_iff (a = b) (by simp)
    | .Map a r, .Map b s | .FunType a r, .FunType b s | .DtcAppType a r, .DtcAppType b s =>
      letI := smtTypeDecEq a b
      letI := smtTypeDecEq r s
      decidable_of_iff (a = b ∧ r = s) (by simp)
    | .Seq a, .Seq b | .Set a, .Set b =>
      letI := smtTypeDecEq a b
      decidable_of_iff (a = b) (by simp)
    | A, B => instDecidableEqSmtType_telos A B
termination_by structural A

def smtDeclDecEq (D E : @& SmtDatatypeDecl) : Decidable (D = E) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) D E fun _ =>
    match D, E with
    | .cons a d ds, .cons b e es =>
      letI := smtNameDecEq a b
      letI := smtDatatypeDecEq d e
      letI := smtDeclDecEq ds es
      decidable_of_iff (a = b ∧ d = e ∧ ds = es) (by simp)
    | D, E => instDecidableEqSmtDatatypeDecl_telos D E
termination_by structural D

def smtDatatypeDecEq (D E : @& SmtDatatype) : Decidable (D = E) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) D E fun _ =>
    match D, E with
    | .sum c d, .sum k e =>
      letI := smtFieldsDecEq c k
      letI := smtDatatypeDecEq d e
      decidable_of_iff (c = k ∧ d = e) (by simp)
    | D, E => instDecidableEqSmtDatatype_telos D E
termination_by structural D

def smtFieldsDecEq (C K : @& SmtDatatypeCons) : Decidable (C = K) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) C K fun _ =>
    match C, K with
    | .cons a c, .cons b k =>
      letI := smtTypeDecEq a b
      letI := smtFieldsDecEq c k
      decidable_of_iff (a = b ∧ c = k) (by simp)
    | C, K => instDecidableEqSmtDatatypeCons_telos C K
termination_by structural C

end

@[csimp] theorem decSmtType_csimp : @Smtm.instDecidableEqSmtType = @smtTypeDecEq := by
  funext x y; exact Subsingleton.elim _ _
@[csimp] theorem decSmtDatatypeDecl_csimp : @Smtm.instDecidableEqSmtDatatypeDecl = @smtDeclDecEq := by
  funext x y; exact Subsingleton.elim _ _
@[csimp] theorem decSmtDatatype_csimp : @Smtm.instDecidableEqSmtDatatype = @smtDatatypeDecEq := by
  funext x y; exact Subsingleton.elim _ _
@[csimp] theorem decSmtDatatypeCons_csimp :
    @Smtm.instDecidableEqSmtDatatypeCons = @smtFieldsDecEq := by
  funext x y; exact Subsingleton.elim _ _

/-! ## Datatype declarations of CPC terms, by address first

Logos's parser builds the declaration of a parametric datatype again for each
instance of its constructors (`parserDeclBuild`), with the same field types.
These deciders compare addresses at each level of a declaration and of the
types in it, and fall back on the derived ones. -/

mutual

/-- A type in a datatype declaration, by address at each level. -/
def eoTypeDecEq (A B : @& Term) : Decidable (A = B) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) A B fun _ =>
    match A, B with
    | .DatatypeType a d, .DatatypeType b e =>
      letI := smtNameDecEq a b
      letI := eoDeclDecEq d e
      decidable_of_iff (a = b ∧ d = e) (by simp)
    | .Apply f x, .Apply g y | .DtcAppType f x, .DtcAppType g y =>
      letI := eoTypeDecEq f g
      letI := eoTypeDecEq x y
      decidable_of_iff (f = g ∧ x = y) (by simp)
    | A, B => instDecidableEqTerm_telos A B
termination_by structural A

def eoDeclDecEq (D E : @& DatatypeDecl) : Decidable (D = E) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) D E fun _ =>
    match D, E with
    | .cons a d ds, .cons b e es =>
      letI := smtNameDecEq a b
      letI := eoDatatypeDecEq d e
      letI := eoDeclDecEq ds es
      decidable_of_iff (a = b ∧ d = e ∧ ds = es) (by simp)
    | D, E => instDecidableEqDatatypeDecl_telos D E
termination_by structural D

def eoDatatypeDecEq (D E : @& Datatype) : Decidable (D = E) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) D E fun _ =>
    match D, E with
    | .sum c d, .sum k e =>
      letI := eoFieldsDecEq c k
      letI := eoDatatypeDecEq d e
      decidable_of_iff (c = k ∧ d = e) (by simp)
    | D, E => instDecidableEqDatatype_telos D E
termination_by structural D

def eoFieldsDecEq (C K : @& DatatypeCons) : Decidable (C = K) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) C K fun _ =>
    match C, K with
    | .cons a c, .cons b k =>
      letI := eoTypeDecEq a b
      letI := eoFieldsDecEq c k
      decidable_of_iff (a = b ∧ c = k) (by simp)
    | C, K => instDecidableEqDatatypeCons_telos C K
termination_by structural C

end

@[csimp] theorem decDatatypeDecl_csimp : @Eo.instDecidableEqDatatypeDecl = @eoDeclDecEq := by
  funext x y; exact Subsingleton.elim _ _
@[csimp] theorem decDatatype_csimp : @Eo.instDecidableEqDatatype = @eoDatatypeDecEq := by
  funext x y; exact Subsingleton.elim _ _
@[csimp] theorem decDatatypeCons_csimp : @Eo.instDecidableEqDatatypeCons = @eoFieldsDecEq := by
  funext x y; exact Subsingleton.elim _ _

/-- `Smtm.native_Teq`, by address first. -/
def native_Teq (A B : SmtType) : Bool := @decide (A = B) (smtTypeDecEq A B)
@[csimp] theorem native_Teq_csimp : @Smtm.native_Teq = @native_Teq := by
  funext A B
  rw [Smtm.native_Teq, native_Teq]
  congr

/-- `Smtm.__smtx_typeof_apply`. -/
def smtTypeApply : SmtType → SmtType → SmtType
  | .FunType A R, B | .DtcAppType A R, B =>
    if native_Teq A B && !native_Teq A .None then R else .None
  | _, _ => .None

@[csimp] theorem smtTypeApply_csimp : @__smtx_typeof_apply = @smtTypeApply := by
  funext F B
  cases F <;> simp only [__smtx_typeof_apply, smtTypeApply]
  all_goals simp [__smtx_typeof_guard, ← native_Teq_csimp, SmtEval.native_ite]
  all_goals split <;> simp_all

/-- `Smtm.__smtx_typeof_eq`. -/
def smtEqualityTy (A B : SmtType) : SmtType :=
  if native_Teq A B && !native_Teq A .None then .Bool else .None

@[csimp] theorem smtEqualityTy_csimp : @__smtx_typeof_eq = @smtEqualityTy := by
  funext A B
  simp [__smtx_typeof_eq, __smtx_typeof_guard, smtEqualityTy, ← native_Teq_csimp, SmtEval.native_ite]
  split <;> simp_all

/-! ## Printing of operators (derived, as Logos's) -/

deriving instance Repr for UserOp, UserOp1, UserOp2, UserOp3

attribute [instance high] Eo.instReprUserOp Eo.instReprUserOp1 Eo.instReprUserOp2 Eo.instReprUserOp3

-- On the instances: code reaches `repr` through them (`Repr.reprPrec inst`),
-- and the compiler unfolds an instance only after it applies `@[csimp]`.
@[csimp] theorem reprUserOp_csimp : @Eo.instReprUserOp = @instReprUserOp_telos := by
  have h : @Eo.instReprUserOp.repr = @instReprUserOp_telos.repr := by funext x n; cases x <;> rfl
  show (⟨Eo.instReprUserOp.repr⟩ : Repr UserOp) = ⟨instReprUserOp_telos.repr⟩
  rw [h]
@[csimp] theorem reprUserOp1_csimp : @Eo.instReprUserOp1 = @instReprUserOp1_telos := by
  have h : @Eo.instReprUserOp1.repr = @instReprUserOp1_telos.repr := by funext x n; cases x <;> rfl
  show (⟨Eo.instReprUserOp1.repr⟩ : Repr UserOp1) = ⟨instReprUserOp1_telos.repr⟩
  rw [h]
@[csimp] theorem reprUserOp2_csimp : @Eo.instReprUserOp2 = @instReprUserOp2_telos := by
  have h : @Eo.instReprUserOp2.repr = @instReprUserOp2_telos.repr := by funext x n; cases x <;> rfl
  show (⟨Eo.instReprUserOp2.repr⟩ : Repr UserOp2) = ⟨instReprUserOp2_telos.repr⟩
  rw [h]
@[csimp] theorem reprUserOp3_csimp : @Eo.instReprUserOp3 = @instReprUserOp3_telos := by
  have h : @Eo.instReprUserOp3.repr = @instReprUserOp3_telos.repr := by funext x n; cases x <;> rfl
  show (⟨Eo.instReprUserOp3.repr⟩ : Repr UserOp3) = ⟨instReprUserOp3_telos.repr⟩
  rw [h]

/-! ## Primitives -/

def native_string_lit (s : String) : List Nat := s.toList.map Char.toNat
@[csimp] theorem native_string_lit_csimp : @SmtEval.native_string_lit = @native_string_lit := rfl

def native_zeq (x y : Int) : Bool := decide (x = y)
@[csimp] theorem native_zeq_csimp : @SmtEval.native_zeq = @native_zeq := rfl

def native_zleq (x y : Int) : Bool := decide (x ≤ y)
@[csimp] theorem native_zleq_csimp : @SmtEval.native_zleq = @native_zleq := rfl

def native_zexp_total (x y : Int) : Int := if y < 0 then 0 else x ^ y.toNat
@[csimp] theorem native_zexp_total_csimp : @SmtEval.native_zexp_total = @native_zexp_total := rfl

def native_int_pow2 (n : Int) : Int := native_zexp_total 2 n
@[csimp] theorem native_int_pow2_csimp : @SmtEval.native_int_pow2 = @native_int_pow2 := rfl

def native_streq (x y : List Nat) : Bool := decide (x = y)
@[csimp] theorem native_streq_csimp : @SmtEval.native_streq = @native_streq := rfl

def native_z_max_code_point : Int := 196607
@[csimp] theorem native_z_max_code_point_csimp :
    @SmtEval.native_z_max_code_point = @native_z_max_code_point := rfl

def native_char_valid (c : Nat) : Bool := decide ((c : Int) ≤ 196607)
@[csimp] theorem native_char_valid_csimp : @SmtEval.native_char_valid = @native_char_valid := rfl

def native_string_valid (s : List Nat) : Bool := s.all native_char_valid
@[csimp] theorem native_string_valid_csimp : @SmtEval.native_string_valid = @native_string_valid := rfl

def native_str_to_code (s : List Nat) : Int :=
  match s with
  | [c] => if native_char_valid c then Int.ofNat c else -1
  | _ => -1
@[csimp] theorem native_str_to_code_csimp : @SmtEval.native_str_to_code = @native_str_to_code := rfl

def native_not (x : Bool) : Bool := Bool.not x
@[csimp] theorem native_not_csimp : @SmtEval.native_not = @native_not := rfl

def native_and (x y : Bool) : Bool := x && y
@[csimp] theorem native_and_csimp : @SmtEval.native_and = @native_and := rfl

def native_iff (x y : Bool) : Bool := decide (x = y)
@[csimp] theorem native_iff_csimp : @SmtEval.native_iff = @native_iff := rfl

def native_or (x y : Bool) : Bool := x || y
@[csimp] theorem native_or_csimp : @SmtEval.native_or = @native_or := rfl

def native_zplus (x y : Int) : Int := x + y
@[csimp] theorem native_zplus_csimp : @SmtEval.native_zplus = @native_zplus := rfl

def native_zmult (x y : Int) : Int := x * y
@[csimp] theorem native_zmult_csimp : @SmtEval.native_zmult = @native_zmult := rfl

def native_zneg (x : Int) : Int := -x
@[csimp] theorem native_zneg_csimp : @SmtEval.native_zneg = @native_zneg := rfl

def native_zlt (x y : Int) : Bool := decide (x < y)
@[csimp] theorem native_zlt_csimp : @SmtEval.native_zlt = @native_zlt := rfl

def native_div_total (x y : Int) : Int := x / y
@[csimp] theorem native_div_total_csimp : @SmtEval.native_div_total = @native_div_total := rfl

def native_mod_total (x y : Int) : Int := x % y
@[csimp] theorem native_mod_total_csimp : @SmtEval.native_mod_total = @native_mod_total := rfl

def native_piand (w x y : Int) : Int :=
  ((BitVec.ofInt (Int.toNat w) x) &&& (BitVec.ofInt (Int.toNat w) y)).toInt
@[csimp] theorem native_piand_csimp : @SmtEval.native_piand = @native_piand := rfl

def native_mk_rational (x y : Int) : Rat := x / y
@[csimp] theorem native_mk_rational_csimp : @SmtEval.native_mk_rational = @native_mk_rational := rfl

def native_qplus (x y : Rat) : Rat := x + y
@[csimp] theorem native_qplus_csimp : @SmtEval.native_qplus = @native_qplus := rfl

def native_qmult (x y : Rat) : Rat := x * y
@[csimp] theorem native_qmult_csimp : @SmtEval.native_qmult = @native_qmult := rfl

def native_qneg (x : Rat) : Rat := -x
@[csimp] theorem native_qneg_csimp : @SmtEval.native_qneg = @native_qneg := rfl

def native_qlt (x y : Rat) : Bool := decide (x < y)
@[csimp] theorem native_qlt_csimp : @SmtEval.native_qlt = @native_qlt := rfl

def native_qdiv_total (x y : Rat) : Rat := x / y
@[csimp] theorem native_qdiv_total_csimp : @SmtEval.native_qdiv_total = @native_qdiv_total := rfl

def native_to_int (x : Rat) : Int := Rat.floor x
@[csimp] theorem native_to_int_csimp : @SmtEval.native_to_int = @native_to_int := rfl

def native_to_real (x : Int) : Rat := native_mk_rational x 1
@[csimp] theorem native_to_real_csimp : @SmtEval.native_to_real = @native_to_real := rfl

def impl_native_pior (w x y : Int) : Int :=
  ((BitVec.ofInt (Int.toNat w) x) ||| (BitVec.ofInt (Int.toNat w) y)).toInt
@[csimp] theorem impl_native_pior_csimp : @SmtEval.impl_native_pior = @impl_native_pior := rfl

def impl_native_pixor (w x y : Int) : Int :=
  ((BitVec.ofInt (Int.toNat w) x) ^^^ (BitVec.ofInt (Int.toNat w) y)).toInt
@[csimp] theorem impl_native_pixor_csimp : @SmtEval.impl_native_pixor = @impl_native_pixor := rfl

def native_binary_and (w n1 n2 : Int) : Int := if native_zeq w 0 then 0 else native_piand w n1 n2
@[csimp] theorem native_binary_and_csimp : @SmtEval.native_binary_and = @native_binary_and := rfl

def native_binary_or (w n1 n2 : Int) : Int := if native_zeq w 0 then 0 else impl_native_pior w n1 n2
@[csimp] theorem native_binary_or_csimp : @SmtEval.native_binary_or = @native_binary_or := rfl

def native_binary_xor (w n1 n2 : Int) : Int := if native_zeq w 0 then 0 else impl_native_pixor w n1 n2
@[csimp] theorem native_binary_xor_csimp : @SmtEval.native_binary_xor = @native_binary_xor := rfl

def native_binary_not (w n : Int) : Int := native_int_pow2 w + -(n + 1)
@[csimp] theorem native_binary_not_csimp : @SmtEval.native_binary_not = @native_binary_not := rfl

def native_binary_max (w : Int) : Int := native_int_pow2 w + -1
@[csimp] theorem native_binary_max_csimp : @SmtEval.native_binary_max = @native_binary_max := rfl

def native_binary_concat (_w1 n1 w2 n2 : Int) : Int := n1 * native_int_pow2 w2 + n2
@[csimp] theorem native_binary_concat_csimp : @SmtEval.native_binary_concat = @native_binary_concat := rfl

def native_binary_extract (_w n _x1 x2 : Int) : Int := n / native_int_pow2 x2
@[csimp] theorem native_binary_extract_csimp :
    @SmtEval.native_binary_extract = @native_binary_extract := rfl

def native_int_to_nat (x : Int) : Nat := Int.toNat x
@[csimp] theorem native_int_to_nat_csimp : @SmtEval.native_int_to_nat = @native_int_to_nat := rfl

def native_nat_to_int (x : Nat) : Int := Int.ofNat x
@[csimp] theorem native_nat_to_int_csimp : @SmtEval.native_nat_to_int = @native_nat_to_int := rfl

def native_nateq (x y : Nat) : Bool := decide (x = y)
@[csimp] theorem native_nateq_csimp : @SmtEval.native_nateq = @native_nateq := rfl

def native_str_from_code (i : Int) : List Nat :=
  if (0 <= i && (native_char_valid (Int.toNat i))) then [Int.toNat i] else native_string_lit ""
@[csimp] theorem native_str_from_code_csimp : @SmtEval.native_str_from_code = @native_str_from_code := rfl

def native_string_prefix_eq : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | c :: cs, d :: ds => decide (c = d) && native_string_prefix_eq cs ds

theorem native_string_prefix_eq_same (x y : List Nat) :
    native_string_prefix_eq x y = SmtEval.native_string_prefix_eq x y := by
  induction x generalizing y <;> cases y <;>
    simp_all [native_string_prefix_eq, SmtEval.native_string_prefix_eq]

@[csimp] theorem native_string_prefix_eq_csimp :
    @SmtEval.native_string_prefix_eq = @native_string_prefix_eq := by
  funext x y; exact (native_string_prefix_eq_same x y).symm

end Telos.LogosNative
