import Telos.Core.Node.ToEo
import Telos.Core.LogosNative

/-!
# Numbers of declared constants, computed by chunks

No cvc5 counterpart (cvc5 names a constant by its node). `constId` numbers an
ASCII name by its codes in bijective base `128`: one multiplication of a big
number per character, each allocating a new one, at each translation of the
constant. `constIdChunked` adds up the digits of eight characters in a small
number and shifts the big one once per eight characters (`128 ^ 8 = 2 ^ 56`).
The `@[csimp]` lemma makes it the compiled `constId` in each module that
imports this one.
-/

namespace Telos

private def digit (acc : Nat) (c : Char) : Nat := acc * 128 + (c.toNat + 1)

private theorem foldl_digit (a : Nat) (l : List Char) :
    l.foldl digit a = a * 128 ^ l.length + l.foldl digit 0 := by
  induction l generalizing a with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (digit a c), ih (digit 0 c)]
    simp only [digit, Nat.zero_mul, Nat.zero_add, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc,
      Nat.add_assoc, Nat.mul_comm 128]

/-- `l.foldl digit acc`, eight characters at a time. -/
private def chunked (acc : Nat) : List Char → Nat
  | c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: rest@(_ :: _) =>
    chunked ((acc <<< 56) + [c1, c2, c3, c4, c5, c6, c7, c8].foldl digit 0) rest
  | l => (acc <<< (7 * l.length)) + l.foldl digit 0

private theorem shift_eq (a k : Nat) : a <<< (7 * k) = a * 128 ^ k := by
  rw [Nat.shiftLeft_eq, Nat.pow_mul]

private theorem chunked_eq (acc : Nat) (l : List Char) : chunked acc l = l.foldl digit acc := by
  fun_induction chunked acc l with
  | case1 acc c1 c2 c3 c4 c5 c6 c7 c8 rest _ ih =>
    have h : (acc <<< 56) + [c1, c2, c3, c4, c5, c6, c7, c8].foldl digit 0 =
        [c1, c2, c3, c4, c5, c6, c7, c8].foldl digit acc := by
      rw [show (56 : Nat) = 7 * [c1, c2, c3, c4, c5, c6, c7, c8].length from rfl, shift_eq]
      exact (foldl_digit acc _).symm
    rw [ih, h, ← List.foldl_append]
    rfl
  | case2 acc l _ =>
    rw [shift_eq]
    exact (foldl_digit acc l).symm

/-- `constId`, by chunks of eight characters for an ASCII name. -/
def constIdChunked (name : String) : Nat :=
  if name.toList.all (fun c : Char => c.toNat < 128) then 2 * chunked 0 name.toList
  else 2 * name.toList.foldl (fun acc c => acc * 0x110000 + (c.toNat + 1)) 0 + 1

@[csimp] theorem constId_csimp : @constId = @constIdChunked := by
  funext name
  unfold constId constIdChunked
  rw [chunked_eq]
  rfl

end Telos
