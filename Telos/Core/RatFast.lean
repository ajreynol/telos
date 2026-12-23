/-!
# Rational arithmetic, fast on small numbers

Lean's `Rat.mul`, `Rat.add` and `Rat.sub` reduce their result by a `Nat.gcd`,
which its runtime computes by GMP, for small numbers also. Nearly all the
coefficients and values of linear arithmetic are integers, whose sums and
products need no reduction; for fractions, Euclid's algorithm in machine words
takes less than the conversion to GMP. The `@[csimp]` lemmas make the functions
below the compiled ones in each module that imports this one (directly or not).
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

/-- `Nat.gcd`, by Euclid's algorithm if one of the numbers is small: after its first
step both are. (The bound is not written `< 4294967296`: a literal that does not
fit in 32 bits is compiled to a string, parsed at each call.) -/
def gcd (a b : Nat) : Nat :=
  if b ≤ 4294967295 then gcdLoop a b else if a ≤ 4294967295 then gcdLoop b a else Nat.gcd a b

@[csimp] theorem gcd_csimp : @Nat.gcd = @gcd := by
  funext a b
  unfold gcd
  split
  · exact (gcdLoop_eq a b).symm
  · split
    · rw [gcdLoop_eq, Nat.gcd_comm]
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

/-! For fractions, the sign is apart, and the rest is computed on natural numbers:
these stay in machine words up to 63 bits, integers only up to 31. As in Lean's
operations, common factors are divided out first, so that the numbers stay small. -/

@[inline] private def signed (neg : Bool) (n : Nat) : Int := if neg then -(n : Int) else n
@[inline] private def isNeg (a : Rat) : Bool := decide (a.num < 0)
@[inline] private def divBy (n g : Nat) : Nat := if g = 1 then n else n / g

private theorem divBy_eq (n g : Nat) : divBy n g = n / g := by
  unfold divBy; split
  · next h => rw [h, Nat.div_one]
  · rfl

private theorem signed_num (a : Rat) : signed (isNeg a) a.num.natAbs = a.num := by
  by_cases h : a.num < 0 <;> simp [signed, isNeg, h] <;> omega

private theorem signed_not (s : Bool) (n : Nat) : signed (!s) n = -signed s n := by
  cases s <;> simp [signed]

private theorem signed_mul (s t : Bool) (m n : Nat) : signed (s != t) (m * n) = signed s m * signed t n := by
  cases s <;> cases t <;> simp [signed, Int.neg_mul, Int.mul_neg]

private theorem signed_mul_nat (s : Bool) (m n : Nat) : signed s (m * n) = signed s m * (n : Int) := by
  cases s <;> simp [signed, Int.neg_mul]

private theorem signed_div (s : Bool) (n g : Nat) : signed s (n / g) = (signed s n).tdiv g := by
  cases s <;> simp [signed, Int.neg_tdiv]

private theorem signed_add (s : Bool) (m n : Nat) : signed s (m + n) = signed s m + signed s n := by
  cases s <;> simp [signed, Int.neg_add]

private theorem signed_sub {s t : Bool} (h : s ≠ t) {m n : Nat} (hn : n ≤ m) :
    signed s (m - n) = signed s m + signed t n := by
  cases s <;> cases t <;> simp [signed, Int.ofNat_sub hn] at h ⊢ <;> omega

private theorem natAbs_signed (s : Bool) (n : Nat) : (signed s n).natAbs = n := by
  cases s <;> simp [signed]

/-! ### Products -/

private theorem mulFrac_num (a b : Rat) :
    signed (isNeg a != isNeg b) (divBy a.num.natAbs (gcd a.num.natAbs b.den) *
      divBy b.num.natAbs (gcd b.num.natAbs a.den)) = (Rat.mul a b).num := by
  rw [divBy_eq, divBy_eq, ← gcd_csimp, signed_mul, signed_div, signed_div, signed_num, signed_num]
  unfold Rat.mul; simp only [Int.divExact_eq_tdiv]

private theorem mulFrac_den (a b : Rat) :
    divBy a.den (gcd b.num.natAbs a.den) * divBy b.den (gcd a.num.natAbs b.den) = (Rat.mul a b).den := by
  rw [divBy_eq, divBy_eq, ← gcd_csimp]
  unfold Rat.mul; simp only [Nat.divExact_eq_div]

private def mulFrac (a b : Rat) : Rat :=
  let x := a.num.natAbs
  let y := b.num.natAbs
  let g₁ := gcd x b.den
  let g₂ := gcd y a.den
  { num := signed (isNeg a != isNeg b) (divBy x g₁ * divBy y g₂), den := divBy a.den g₂ * divBy b.den g₁
    den_nz := by rw [mulFrac_den]; exact (Rat.mul a b).den_nz
    reduced := by rw [mulFrac_num, mulFrac_den]; exact (Rat.mul a b).reduced }

private theorem mulFrac_eq (a b : Rat) : mulFrac a b = Rat.mul a b := Rat.ext (mulFrac_num a b) (mulFrac_den a b)

/-! ### Sums -/

/-- The sum of `a` and `b`, by the greatest common divisor `g` of the denominators
and that of the numerator before reduction and `g`. -/
private theorem add_parts (a b : Rat) (g : Nat) (hg : g = Nat.gcd a.den b.den) (n : Int)
    (hn : n = a.num * ((b.den / g : Nat) : Int) + b.num * ((a.den / g : Nat) : Int)) :
    (Rat.add a b).num = n.tdiv (Nat.gcd n.natAbs g) ∧
      (Rat.add a b).den = a.den / g * b.den / Nat.gcd n.natAbs g := by
  subst hg
  unfold Rat.add
  dsimp only
  split
  · next h =>
    simp only [h, Nat.div_one] at hn
    simp [h, hn]
  · unfold Rat.maybeNormalize
    simp only [← hn]
    split
    · next h => simp [h]
    · simp only [Int.divExact_eq_tdiv, Nat.divExact_eq_div, and_self]

/-- `n / den` with the sign `neg`, whose common factors divide `g`. -/
private def finish (neg : Bool) (n den g : Nat)
    (h : ∃ q : Rat, q.num = (signed neg n).tdiv (Nat.gcd n g) ∧ q.den = den / Nat.gcd n g) : Rat :=
  let g₁ := if g = 1 then 1 else gcd n g
  have hg : g₁ = Nat.gcd n g := by
    show (if g = 1 then 1 else gcd n g) = _
    split
    · next h => rw [h, Nat.gcd_one_right]
    · rw [← gcd_csimp]
  { num := signed neg (divBy n g₁), den := divBy den g₁
    den_nz := by obtain ⟨q, _, hd⟩ := h; rw [divBy_eq, hg, ← hd]; exact q.den_nz
    reduced := by
      obtain ⟨q, hn, hd⟩ := h
      rw [divBy_eq, divBy_eq, hg, signed_div, ← hn, ← hd]; exact q.reduced }

private theorem finish_eq (neg : Bool) (n den g : Nat) (h) (q : Rat)
    (hq : q.num = (signed neg n).tdiv (Nat.gcd n g) ∧ q.den = den / Nat.gcd n g) :
    finish neg n den g h = q := by
  have hg : (if g = 1 then 1 else gcd n g) = Nat.gcd n g := by
    split
    · next h => rw [h, Nat.gcd_one_right]
    · rw [← gcd_csimp]
  apply Rat.ext
  · show signed neg (divBy n (if g = 1 then 1 else gcd n g)) = _
    rw [divBy_eq, hg, signed_div, hq.1]
  · show divBy den (if g = 1 then 1 else gcd n g) = _
    rw [divBy_eq, hg, hq.2]

/-- The rational of a sign, a numerator and a denominator. -/
private def ofParts (nb : Bool) (y e : Nat) (he : e ≠ 0) (hr : y.Coprime e) : Rat :=
  { num := signed nb y, den := e, den_nz := he, reduced := by rw [natAbs_signed]; exact hr }

private theorem sum_parts (a : Rat) (nb : Bool) (y e : Nat) (he : e ≠ 0) (hr : y.Coprime e) (s : Bool) (n g : Nat)
    (hg : g = gcd a.den e)
    (hs : signed s n = signed (isNeg a) (a.num.natAbs * divBy e g) + signed nb (y * divBy a.den g)) :
    (Rat.add a (ofParts nb y e he hr)).num = (signed s n).tdiv (Nat.gcd n g) ∧
      (Rat.add a (ofParts nb y e he hr)).den = divBy a.den g * e / Nat.gcd n g := by
  rw [← gcd_csimp] at hg
  rw [signed_mul_nat, signed_mul_nat, signed_num, divBy_eq, divBy_eq] at hs
  have h := add_parts a (ofParts nb y e he hr) g hg (signed s n) hs
  rwa [natAbs_signed, ← divBy_eq a.den] at h

/-- `a` plus the fraction `y / e` with the sign `nb`. -/
private def addFrac (a : Rat) (nb : Bool) (y e : Nat) (he : e ≠ 0) (hr : y.Coprime e) : Rat :=
  let na := isNeg a
  let g := gcd a.den e
  let d := divBy a.den g
  let x' := a.num.natAbs * divBy e g
  let y' := y * d
  if h : na = nb then finish na (x' + y') (d * e) g ⟨_, sum_parts a nb y e he hr _ _ g rfl (h ▸ signed_add ..)⟩
  else if h' : y' ≤ x' then finish na (x' - y') (d * e) g ⟨_, sum_parts a nb y e he hr _ _ g rfl (signed_sub h h')⟩
  else finish nb (y' - x') (d * e) g ⟨_, sum_parts a nb y e he hr _ _ g rfl
    ((signed_sub (Ne.symm h) (Nat.le_of_not_le h')).trans (Int.add_comm ..))⟩

private theorem addFrac_eq (a : Rat) (nb : Bool) (y e : Nat) (he : e ≠ 0) (hr : y.Coprime e) :
    addFrac a nb y e he hr = Rat.add a (ofParts nb y e he hr) := by
  unfold addFrac
  dsimp only
  split
  · next h => exact finish_eq _ _ _ _ _ _ (sum_parts a nb y e he hr _ _ _ rfl (h ▸ signed_add ..))
  · next h =>
    split
    · next h' => exact finish_eq _ _ _ _ _ _ (sum_parts a nb y e he hr _ _ _ rfl (signed_sub h h'))
    · next h' =>
      exact finish_eq _ _ _ _ _ _ (sum_parts a nb y e he hr _ _ _ rfl
        ((signed_sub (Ne.symm h) (Nat.le_of_not_le h')).trans (Int.add_comm ..)))

/-- Whether a product of two such numbers is small. -/
@[inline] private def small (a : Rat) : Bool := a.num.natAbs < 65536 && a.den < 65536

def mul (a b : Rat) : Rat :=
  if a.den = 1 ∧ b.den = 1 then int (a.num * b.num)
  else if a.den = 1 ∧ a.num = 1 then b
  else if b.den = 1 ∧ b.num = 1 then a
  else if small a && small b then
    reduce (a.num * b.num) (a.den * b.den) (Nat.mul_ne_zero a.den_nz b.den_nz)
  else mulFrac a b

def add (a b : Rat) : Rat :=
  if a.den = 1 ∧ b.den = 1 then int (a.num + b.num)
  else addFrac a (isNeg b) b.num.natAbs b.den b.den_nz b.reduced

def sub (a b : Rat) : Rat :=
  if a.den = 1 ∧ b.den = 1 then int (a.num - b.num)
  else addFrac a (!isNeg b) b.num.natAbs b.den b.den_nz b.reduced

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
  · exact (mulFrac_eq a b).symm

@[csimp] theorem add_csimp : @Rat.add = @add := by
  funext a b
  unfold add
  split
  · next h =>
    show a + b = _
    rw [int_eq, Rat.intCast_add, ← eq_int a h.1, ← eq_int b h.2]
  · rw [addFrac_eq]
    congr 1
    exact Rat.ext (signed_num b).symm rfl

@[csimp] theorem sub_csimp : @Rat.sub = @sub := by
  funext a b
  unfold sub
  split
  · next h =>
    show a - b = _
    rw [int_eq, Rat.intCast_sub, ← eq_int a h.1, ← eq_int b h.2]
  · rw [addFrac_eq]
    show a - b = a + _
    rw [Rat.sub_eq_add_neg]
    congr 1
    refine Rat.ext ?_ rfl
    show (-b).num = signed (!isNeg b) b.num.natAbs
    rw [signed_not, signed_num, Rat.neg_num]

/-- `Rat.blt` (`a < b`). -/
def blt (a b : Rat) : Bool :=
  if a.den = 1 ∧ b.den = 1 then a.num < b.num
  else if isNeg a != isNeg b then isNeg a
  else if isNeg a then b.num.natAbs * a.den < a.num.natAbs * b.den
  else a.num.natAbs * b.den < b.num.natAbs * a.den

@[csimp] theorem blt_csimp : @Rat.blt = @blt := by
  funext a b
  have hb : Rat.blt a b = decide (a.num * (b.den : Int) < b.num * (a.den : Int)) :=
    Bool.eq_iff_iff.2 ((Rat.lt_iff a b).trans decide_eq_true_iff.symm)
  rw [hb]
  unfold blt
  split
  · next h => simp [h.1, h.2]
  · have ha : a.num * (b.den : Int) = signed (isNeg a) (a.num.natAbs * b.den) := by
      rw [signed_mul_nat, signed_num]
    have hb : b.num * (a.den : Int) = signed (isNeg b) (b.num.natAbs * a.den) := by
      rw [signed_mul_nat, signed_num]
    have pa : (0 : Int) < a.den := Int.ofNat_lt.2 a.den_pos
    have pb : (0 : Int) < b.den := Int.ofNat_lt.2 b.den_pos
    by_cases na : a.num < 0 <;> by_cases nb : b.num < 0
    · rw [ha, hb]; simp [isNeg, na, nb, signed]; omega
    · have h₁ := Int.mul_neg_of_neg_of_pos na pb
      have h₂ := Int.mul_nonneg (Int.not_lt.1 nb) (Int.le_of_lt pa)
      simp [isNeg, na, nb]; omega
    · have h₁ := Int.mul_neg_of_neg_of_pos nb pa
      have h₂ := Int.mul_nonneg (Int.not_lt.1 na) (Int.le_of_lt pb)
      simp [isNeg, na, nb]; omega
    · rw [ha, hb]; simp [isNeg, na, nb, signed]; omega

/-! The instances, which `a * b` names. -/

@[reducible] def instMul : Mul Rat := ⟨mul⟩
@[reducible] def instAdd : Add Rat := ⟨add⟩
@[reducible] def instSub : Sub Rat := ⟨sub⟩

@[csimp] theorem instMul_csimp : @Rat.instMul = @instMul := congrArg Mul.mk mul_csimp
@[csimp] theorem instAdd_csimp : @Rat.instAdd = @instAdd := congrArg Add.mk add_csimp
@[csimp] theorem instSub_csimp : @Rat.instSub = @instSub := congrArg Sub.mk sub_csimp

end Telos.RatFast
