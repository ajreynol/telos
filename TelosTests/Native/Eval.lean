import ReaderCheck.Native.ArithmeticGen
import ReaderCheck.Node.TermMemo
import ReaderCheck.Check.CheckType

/-! Evaluate common CPC operations with one cache for their shared arguments.
The operators are telos's copies of Logos's (`NativeArithmetic`), equal to them
by definition. -/

open Eo (Term UserOp __run_evaluate __eo_typeof __eo_prog_evaluate)
open Telos.NativeArithmetic

namespace Telos.NativeEval

private def add := __eo_add
private def neg := __eo_neg
private def isNeg := __eo_is_neg

private def nonpositive (t : Term) : Term :=
  __eo_or (isNeg t)
    (__eo_eq (__eo_to_q t)
      (.Rational (native_mk_rational 0 1)))

/-- `2 ^ w` as CPC writes it. -/
private abbrev pow2 (w : Term) : Term :=
  __eo_ite (__eo_is_z w) (__eo_ite (__eo_is_neg w) (.Numeral 0) (__eo_pow (.Numeral 2) w))
    (__eo_mk_apply (.UOp .int_pow2) w)

/-- The base-2 logarithm of `v` as CPC writes it. -/
private abbrev log2 (v : Term) : Term :=
  __eo_ite (__eo_is_z v) (__eo_ite (__eo_is_neg v) (.Numeral 0) (__eo_log (.Numeral 2) v))
    (__eo_mk_apply (.UOp .int_log2) v)

private def zeroQ : Term := .Rational (native_mk_rational 0 1)

/-- An equation of values: decided between two literals of one sort. -/
private def equal (a b : Term) : Term :=
  let e := __eo_eq a b
  __eo_ite (__eo_and (__eo_is_q a) (__eo_is_q b)) e
    (__eo_ite (__eo_and (__eo_is_z a) (__eo_is_z b)) e
      (__eo_ite (__eo_and (__eo_is_bin a) (__eo_is_bin b)) e
        (__eo_ite (__eo_and (__eo_is_str a) (__eo_is_str b)) e
          (__eo_ite (__eo_and (__eo_is_bool a) (__eo_is_bool b)) e
            (__eo_mk_apply (__eo_mk_apply (.UOp .eq) a) b)))))

private def unary : UserOp → Option (Term → Term)
  | .__eoo_neg_2 => some neg
  | .not => some __eo_not
  | .to_real => some __eo_to_q
  | .str_len => some __eo_len
  | .bvnot => some __eo_not
  | .bvneg => some __eo_neg
  | .to_int => some __eo_to_z
  | .is_int => some fun a => __eo_eq (__eo_to_q (__eo_to_z a)) (__eo_to_q a)
  | .abs => some fun a => __eo_ite (__eo_is_neg a) (__eo_neg a) a
  | .int_pow2 => some pow2
  | .int_log2 => some log2
  | .int_ispow2 => some fun a =>
    __eo_ite (__eo_is_z a)
      (__eo_ite (__eo_is_neg a) (.Boolean false) (__eo_eq a (__eo_pow (.Numeral 2) (log2 a))))
      (__eo_mk_apply (.UOp .int_ispow2) a)
  | _ => none

private def binary : UserOp → Option (Term → Term → Term)
  | .plus => some add
  | .neg => some fun a b => add a (neg b)
  | .mult => some __eo_mul
  | .lt => some fun a b => isNeg (add a (neg b))
  | .gt => some fun a b => isNeg (add b (neg a))
  | .leq => some fun a b => nonpositive (add a (neg b))
  | .geq => some fun a b => nonpositive (add b (neg a))
  | .and => some __eo_and
  | .or => some __eo_or
  | .str_concat => some __eo_concat
  | .bvadd => some __eo_add
  | .bvmul => some __eo_mul
  | .bvand => some __eo_and
  | .bvor => some __eo_or
  | .bvxor => some __eo_xor
  | .concat => some __eo_concat
  | .bvsub => some fun a b => __eo_add a (__eo_neg b)
  | .bvult => some fun a b => __eo_gt (__eo_to_z b) (__eo_to_z a)
  | .bvugt => some fun a b => __eo_gt (__eo_to_z a) (__eo_to_z b)
  | .bvule => some fun a b => __eo_or (__eo_gt b a) (__eo_eq a b)
  | .bvuge => some fun a b => __eo_or (__eo_gt a b) (__eo_eq a b)
  | .eq => some equal
  | .imp => some fun a b => __eo_or (__eo_not a) b
  | .xor => some __eo_xor
  | .div => some __eo_zdiv
  | .mod => some __eo_zmod
  | .div_total => some fun a b => __eo_ite (__eo_eq b (.Numeral 0)) (.Numeral 0) (__eo_zdiv a b)
  | .mod_total => some fun a b => __eo_ite (__eo_eq b (.Numeral 0)) a (__eo_zmod a b)
  | .qdiv => some fun a b => __eo_qdiv (__eo_to_q a) (__eo_to_q b)
  | .qdiv_total => some fun a b =>
    __eo_ite (__eo_eq (__eo_to_q b) zeroQ) zeroQ (__eo_qdiv (__eo_to_q a) (__eo_to_q b))
  | _ => none

/-- The copy of the logarithm recurses on its fuel, so it is equal to Logos's
by induction rather than by definition. -/
private theorem log_rec_eq (b f r : Nat) :
    impl_native_int_log_rec b f r = Eo.impl_native_int_log_rec b f r := by
  induction f generalizing r <;> simp_all [impl_native_int_log_rec, Eo.impl_native_int_log_rec]

private theorem log_eq (a b : Term) : __eo_log a b = Eo.__eo_log a b := by
  unfold __eo_log Eo.__eo_log
  split <;> simp [native_int_log, Eo.native_int_log, log_rec_eq, native_to_int, SmtEval.native_to_int]

private theorem unary_eq {op : UserOp} {f : Term → Term} (h : unary op = some f) (a : Term) :
    __run_evaluate (.Apply (.UOp op) a) = f (__run_evaluate a) := by
  cases op <;> simp_all only [unary, reduceCtorEq, Option.some.injEq] <;>
    subst f <;> rw [__run_evaluate] <;> (try simp only [log2, log_eq]) <;> rfl

private theorem binary_eq {op : UserOp} {f : Term → Term → Term}
    (h : binary op = some f) (a b : Term) :
    __run_evaluate (.Apply (.Apply (.UOp op) a) b) = f (__run_evaluate a) (__run_evaluate b) := by
  cases op <;> simp_all only [binary, reduceCtorEq, Option.some.injEq] <;>
    subst f <;> rw [__run_evaluate] <;> rfl

private abbrev Value (t : Term) := { v : Term // v = __run_evaluate t }
/-- The values of shared subterms, and the checker's types of those that
`__run_evaluate` types (the width of a shift's or a division's operand). -/
private structure Cache where
  values : Node.TermMemo __run_evaluate := {}
  types : CheckType.Cache := {}

private instance : Subsingleton Cache :=
  ⟨fun ⟨a, b⟩ ⟨c, d⟩ => by rw [Subsingleton.elim a c, Subsingleton.elim b d]⟩

private def typeOf (t : Term) : StateM Cache { T : Term // T = __eo_typeof t } :=
  fun c => let (T, types) := (CheckType.typeOfCached t).run c.types; (T, { c with types })

/-- The signed value of a bit-vector value `v` of width `w`, as CPC writes it. -/
private abbrev signed (v w : Term) : Term :=
  let low := __eo_to_z (__eo_extract v (.Numeral 0) (__eo_add w (.Numeral (-2))))
  let top := __eo_add w (.Numeral (-1))
  __eo_ite (__eo_eq (__eo_extract v top top) (.Binary 1 1)) (__eo_add (__eo_neg (pow2 top)) low) low
private instance (t : Term) : Inhabited (Value t) := ⟨⟨__run_evaluate t, rfl⟩⟩

private def isApp : Term → Bool
  | .Apply .. => true
  | _ => false

private theorem leaf_eq (t : Term) (h : ¬ isApp t) : t = __run_evaluate t := by
  cases t <;> first | rfl | simp [isApp] at h

private partial def eval (t : Term) : StateM Cache (Value t) := do
  if h : ¬ isApp t then return ⟨t, leaf_eq t h⟩
  Node.TermMemo.memoIn (·.values) (fun c g => { c with values := g c.values }) t fun _ => do
    match ht : t with
    | .Apply (.Apply (.UOp .bvudiv) a) b => do
      let ⟨x, hx⟩ ← eval a
      let ⟨y, hy⟩ ← eval b
      let ⟨T, hT⟩ ← typeOf a
      let w := __bv_bitwidth T
      pure ⟨__eo_ite (__eo_eq (__eo_to_z y) (.Numeral 0))
          (__eo_to_bin w (__eo_add (pow2 w) (.Numeral (-1)))) (__eo_zdiv x y), by
        subst hx hy hT; rw [ht, __run_evaluate] <;> rfl⟩
    | .Apply (.Apply (.UOp .bvurem) a) b => do
      let ⟨x, hx⟩ ← eval a
      let ⟨y, hy⟩ ← eval b
      pure ⟨__eo_ite (__eo_eq (__eo_to_z y) (.Numeral 0)) x (__eo_zmod x y), by
        subst hx hy; rw [ht, __run_evaluate] <;> rfl⟩
    | .Apply (.Apply (.UOp .bvshl) a) b => do
      let ⟨x, hx⟩ ← eval a
      let ⟨y, hy⟩ ← eval b
      let ⟨T, hT⟩ ← typeOf a
      let k := __eo_to_z y
      let w := __bv_bitwidth T
      pure ⟨__eo_ite (__eo_gt k w) (__eo_to_bin w (.Numeral 0))
          (__eo_to_bin w (__eo_mul (__eo_to_z x) (pow2 k))), by
        subst hx hy hT; rw [ht, __run_evaluate] <;> rfl⟩
    | .Apply (.Apply (.UOp .bvlshr) a) b => do
      let ⟨x, hx⟩ ← eval a
      let ⟨y, hy⟩ ← eval b
      let ⟨T, hT⟩ ← typeOf a
      let k := __eo_to_z y
      let w := __bv_bitwidth T
      pure ⟨__eo_ite (__eo_gt k w) (__eo_to_bin w (.Numeral 0))
          (__eo_to_bin w (__eo_zdiv (__eo_to_z x) (pow2 k))), by
        subst hx hy hT; rw [ht, __run_evaluate] <;> rfl⟩
    | .Apply (.Apply (.UOp .bvashr) a) b => do
      let ⟨x, hx⟩ ← eval a
      let ⟨y, hy⟩ ← eval b
      let ⟨T, hT⟩ ← typeOf a
      let ⟨Tx, hTx⟩ ← typeOf x
      pure ⟨__eo_to_bin (__bv_bitwidth T)
          (__eo_zdiv (signed x (__bv_bitwidth Tx)) (pow2 (__eo_to_z y))), by
        subst hx hy hT hTx; rw [ht, __run_evaluate] <;> rfl⟩
    | .Apply (.UOp1 .zero_extend n) a => do
      let ⟨x, hx⟩ ← eval a
      let ⟨k, hk⟩ ← eval n
      let ⟨Tx, hTx⟩ ← typeOf x
      pure ⟨__eo_to_bin (__eo_add (__bv_bitwidth Tx) k) (__eo_to_z x), by
        subst hx hk hTx; rw [ht, __run_evaluate] <;> rfl⟩
    | .Apply (.UOp1 .sign_extend n) a => do
      let ⟨x, hx⟩ ← eval a
      let ⟨k, hk⟩ ← eval n
      let ⟨Tx, hTx⟩ ← typeOf x
      let w := __bv_bitwidth Tx
      pure ⟨__eo_to_bin (__eo_add w k) (signed x w), by
        subst hx hk hTx; rw [ht, __run_evaluate] <;> rfl⟩
    | .Apply (.UOp ._at_bvsize) a => do
      let ⟨T, hT⟩ ← typeOf a
      pure ⟨__bv_bitwidth T, by subst hT; rw [ht, __run_evaluate] <;> rfl⟩
    | .Apply (.UOp .ubv_to_int) a => do
      let ⟨x, hx⟩ ← eval a
      pure ⟨__eo_to_z x, by subst hx; rw [ht, __run_evaluate] <;> rfl⟩
    | .Apply (.UOp op) a => do
      match hf : unary op with
      | none => pure ⟨__run_evaluate t, rfl⟩
      | some f => do
        let ⟨x, hx⟩ ← eval a
        pure ⟨f x, by rw [ht, unary_eq hf, hx]⟩
    | .Apply (.Apply (.UOp op) a) b => do
      match hf : binary op with
      | none => pure ⟨__run_evaluate t, rfl⟩
      | some f => do
        let ⟨x, hx⟩ ← eval a
        let ⟨y, hy⟩ ← eval b
        pure ⟨f x y, by rw [ht, binary_eq hf, hx, hy]⟩
    | .Apply (.UOp2 .extract i j) a => do
      let ⟨x, hx⟩ ← eval a
      pure ⟨__eo_extract x j i, by rw [ht, __run_evaluate, hx] <;> rfl⟩
    | .Apply (.Apply (.Apply (.UOp .ite) a) b) c => do
      let ⟨x, hx⟩ ← eval a
      let ⟨y, hy⟩ ← eval b
      let ⟨z, hz⟩ ← eval c
      pure ⟨__eo_ite x y z, by subst hx hy hz; rw [ht, __run_evaluate] <;> rfl⟩
    | .Apply (.Apply (.Apply (.UOp .str_substr) a) b) c => do
      let ⟨s, hs⟩ ← eval a
      let ⟨i, hi⟩ ← eval b
      let ⟨n, hn⟩ ← eval c
      let last := add (add i n) (.Numeral (-1))
      pure ⟨__eo_extract s i last, by
        rw [ht, __run_evaluate, ← hs, ← hi, ← hn]
        rfl⟩
    | _ => pure ⟨__run_evaluate t, rfl⟩

/-- Evaluate a CPC term, reusing results of the native cases on the same subterm. -/
def run (t : Term) : Value t := (eval t).run' {}

/-- Evaluate the argument of a CPC `evaluate` step and build its conclusion. -/
def step (t : Term) : { result : Term // result = __eo_prog_evaluate t } :=
  let ⟨v, hv⟩ := run t
  ⟨__eo_mk_apply (.Apply (.UOp .eq) t) v, by
    rw [hv]; cases t <;> rfl⟩

end Telos.NativeEval
