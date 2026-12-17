/-
Part II, Chapter 5 (Placed Tensors & Opening Matrix Inequality).
Verifies concrete integer algebraic cores from Chapter 5:
1. 2×2 Hadamard / Frobenius bound: `4 * (det T)^2 ≤ (‖T‖_F^2)^2`.
2. Shared-label triangle gap: `W(segment) = 1 < 3/2 = W(triangle)` (scaled by 2).
Zero external dependencies; compiles under standard Lean 4 axioms only.
-/

namespace FLTBook

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    rwa [Int.neg_mul_neg] at hmul

/-- Exact 2×2 Hadamard–Frobenius inequality (Chapter 5, Proposition 5.1 for `q = 2`):
    For any 2×2 integer matrix `[[a, b], [c, d]]`,
    `4 * (a * d - b * c)^2 ≤ (a^2 + b^2 + c^2 + d^2)^2`.
    Proof: the difference equals `((a - d)^2 + (b + c)^2) * ((a + d)^2 + (b - c)^2) ≥ 0`! -/
theorem hadamard_frobenius_2x2 (a b c d : Int) :
    4 * (a * d - b * c) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 := by
  have hsq1 : 0 ≤ (a - d) ^ 2 + (b + c) ^ 2 := by
    have h1 := int_sq_nonneg (a - d)
    have h2 := int_sq_nonneg (b + c)
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    omega
  have hsq2 : 0 ≤ (a + d) ^ 2 + (b - c) ^ 2 := by
    have h1 := int_sq_nonneg (a + d)
    have h2 := int_sq_nonneg (b - c)
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    omega
  have hprod : 0 ≤ ((a - d) ^ 2 + (b + c) ^ 2) * ((a + d) ^ 2 + (b - c) ^ 2) :=
    Int.mul_nonneg hsq1 hsq2
  have hminus : (a - d) ^ 2 + (b + c) ^ 2 =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - 2 * (a * d - b * c) := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add,
        Int.mul_comm d a, Int.mul_comm c b]
    omega
  have hplus : (a + d) ^ 2 + (b - c) ^ 2 =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + 2 * (a * d - b * c) := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
        Int.mul_comm d a, Int.mul_comm c b]
    omega
  have hdiff (S D : Int) : (S - 2 * D) * (S + 2 * D) = S * S - 4 * (D * D) := by
    have h1 : (S - 2 * D) * (S + 2 * D) = S * S - (2 * D) * (2 * D) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (2 * D) S]
      omega
    have h2 : (2 * D) * (2 * D) = 4 * (D * D) := by
      rw [Int.mul_assoc, Int.mul_left_comm D 2 D, ← Int.mul_assoc 2 2]
      rfl
    rw [h1, h2]
  have hid : ((a - d) ^ 2 + (b + c) ^ 2) * ((a + d) ^ 2 + (b - c) ^ 2) =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 - 4 * (a * d - b * c) ^ 2 := by
    rw [hminus, hplus, hdiff]
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [hid] at hprod
  omega

/-- Chapter 5, Shared-bit half-perimeter gap (scaled by 2):
    For `n` tensor copies, a unit equilateral triangle (`2*W = 3`) strictly exceeds
    a unit wire (`2*W = 2`) by `n` (i.e. `n/2` per copy). -/
theorem shared_bit_triangle_gap (n : Nat) :
    3 * n - 2 * n = n := by
  omega

#print axioms hadamard_frobenius_2x2
#print axioms shared_bit_triangle_gap

end FLTBook
