/-!
# Rational arithmetic, fast on integers

Lean's `Rat.mul`, `Rat.add` and `Rat.sub` reduce their result by a `Nat.gcd`,
which its runtime computes by GMP, for small numbers also. Nearly all the
coefficients and values of linear arithmetic are integers, whose sums and
products need no reduction; for fractions of small numbers, Euclid's algorithm
in machine words takes less than the conversion to GMP. The `@[csimp]` lemmas make the functions below the
compiled ones in each module that imports this one (directly or not).
-/

namespace Telos.RatFast

private def int (n : Int) : Rat := { num := n, den := 1, den_nz := Nat.one_ne_zero, reduced := Nat.coprime_one_right _ }

private theorem int_eq (n : Int) : int n = (n : Rat) := rfl

private theorem eq_int (a : Rat) (h : a.den = 1) : a = (a.num : Rat) := by
  rw [← int_eq]; exact Rat.ext rfl h

/-- Euclid's algorithm, which stays in machine words on small numbers. -/
def gcdLoop (a b : Nat) : Nat :=
  if _h : b = 0 then a else gcdLoop b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

theorem gcdLoop_eq (a b : Nat) : gcdLoop a b = Nat.gcd a b := by
  induction a, b using gcdLoop.induct with
  | case1 a => rw [gcdLoop]; simp
  | case2 a b h ih =>
    rw [gcdLoop]
    simp only [h, dite_false, ih]
    rw [Nat.gcd_comm b, ← Nat.gcd_rec, Nat.gcd_comm]

/-- `Nat.gcd`, by Euclid's algorithm if the numbers are small. -/
def gcd (a b : Nat) : Nat := if a < 4294967296 ∧ b < 4294967296 then gcdLoop a b else Nat.gcd a b

@[csimp] theorem gcd_csimp : @Nat.gcd = @gcd := by
  funext a b
  unfold gcd
  split
  · exact (gcdLoop_eq a b).symm
  · rfl

def lcm (a b : Nat) : Nat := a * b / gcd a b

@[csimp] theorem lcm_csimp : @Nat.lcm = @lcm := by
  funext a b
  rw [lcm, ← gcd_csimp]; rfl

def intGcd (a b : Int) : Nat := gcd a.natAbs b.natAbs

@[csimp] theorem intGcd_csimp : @Int.gcd = @intGcd := by
  funext a b
  rw [intGcd, ← gcd_csimp]; rfl

/-- `Rat.normalize`, for small numbers. -/
private def reduce (num : Int) (den : Nat) (h : den ≠ 0) : Rat :=
  have e := gcdLoop_eq num.natAbs den
  Rat.maybeNormalize num den (gcdLoop num.natAbs den) (Rat.normalize.dvd_num e)
    (Rat.normalize.dvd_den e) (Rat.normalize.den_nz h e) (Rat.normalize.reduced h e)

private theorem reduce_eq (num : Int) (den : Nat) (h : den ≠ 0) : reduce num den h = Rat.normalize num den h := by
  have general (g : Nat) (e : g = num.natAbs.gcd den) :
      Rat.maybeNormalize num den g (Rat.normalize.dvd_num e) (Rat.normalize.dvd_den e)
        (Rat.normalize.den_nz h e) (Rat.normalize.reduced h e) = Rat.normalize num den h := by
    subst e; rfl
  exact general _ (gcdLoop_eq _ _)

/-- Whether a product of two such numbers is small. -/
@[inline] private def small (a : Rat) : Bool := a.num.natAbs < 65536 && a.den < 65536

def mul (a b : Rat) : Rat :=
  if a.den = 1 ∧ b.den = 1 then int (a.num * b.num)
  else if a.den = 1 ∧ a.num = 1 then b
  else if b.den = 1 ∧ b.num = 1 then a
  else if small a && small b then
    reduce (a.num * b.num) (a.den * b.den) (Nat.mul_ne_zero a.den_nz b.den_nz)
  else Rat.mul a b

def add (a b : Rat) : Rat :=
  if a.den = 1 ∧ b.den = 1 then int (a.num + b.num)
  else if small a && small b then
    reduce (a.num * b.den + b.num * a.den) (a.den * b.den) (Nat.mul_ne_zero a.den_nz b.den_nz)
  else Rat.add a b

def sub (a b : Rat) : Rat :=
  if a.den = 1 ∧ b.den = 1 then int (a.num - b.num)
  else if small a && small b then
    reduce (a.num * b.den - b.num * a.den) (a.den * b.den) (Nat.mul_ne_zero a.den_nz b.den_nz)
  else Rat.sub a b

@[csimp] theorem mul_csimp : @Rat.mul = @mul := by
  funext a b
  unfold mul
  split
  · next h =>
    show a * b = _
    rw [int_eq, Rat.intCast_mul, ← eq_int a h.1, ← eq_int b h.2]
  split
  · next h =>
    show a * b = _
    rw [eq_int a h.1, h.2]; exact Rat.one_mul b
  split
  · next h =>
    show a * b = _
    rw [eq_int b h.1, h.2]; exact Rat.mul_one a
  split
  · rw [reduce_eq]; exact Rat.mul_def a b
  · rfl

@[csimp] theorem add_csimp : @Rat.add = @add := by
  funext a b
  unfold add
  split
  · next h =>
    show a + b = _
    rw [int_eq, Rat.intCast_add, ← eq_int a h.1, ← eq_int b h.2]
  · split
    · rw [reduce_eq]; exact Rat.add_def a b
    · rfl

@[csimp] theorem sub_csimp : @Rat.sub = @sub := by
  funext a b
  unfold sub
  split
  · next h =>
    show a - b = _
    rw [int_eq, Rat.intCast_sub, ← eq_int a h.1, ← eq_int b h.2]
  · split
    · rw [reduce_eq]; exact Rat.sub_def a b
    · rfl

/-- `Rat.blt` (`a < b`). -/
def blt (a b : Rat) : Bool := if a.den = 1 ∧ b.den = 1 then a.num < b.num else Rat.blt a b

@[csimp] theorem blt_csimp : @Rat.blt = @blt := by
  funext a b
  unfold blt
  split
  · next h =>
    rw [Bool.eq_iff_iff]
    simp only [Rat.blt, h.1, h.2]
    split
    · next h => simp only [Bool.and_eq_true, decide_eq_true_eq, true_iff] at h ⊢; omega
    · split
      · next h => simp only [h]
      · split
        · next h => simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, false_iff] at h ⊢; omega
        · simp
  · rfl

/-! The instances, which `a * b` names. -/

@[reducible] def instMul : Mul Rat := ⟨mul⟩
@[reducible] def instAdd : Add Rat := ⟨add⟩
@[reducible] def instSub : Sub Rat := ⟨sub⟩

@[csimp] theorem instMul_csimp : @Rat.instMul = @instMul := congrArg Mul.mk mul_csimp
@[csimp] theorem instAdd_csimp : @Rat.instAdd = @instAdd := congrArg Add.mk add_csimp
@[csimp] theorem instSub_csimp : @Rat.instSub = @instSub := congrArg Sub.mk sub_csimp

end Telos.RatFast
