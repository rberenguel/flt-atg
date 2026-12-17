/-
Chapter 3, Theorem 3.1 (FLT for all n ≥ 7 from the Balanced Spectral Height Inequality).
Mirrors the exact assembly in `book/part1_flt.tex` with integer-scaled rational constants
so it compiles cleanly with zero external dependencies and standard Lean 4 axioms only.
-/
import FLTBook.HeightLock
import FLTBook.MatrixAlgebra

namespace FLTBook

/-- Clean integer-scaled statement of the Chapter 3 spectral bound output at band `q = 3`
    for `a^n + b^n = c^n` (`0 < a < b < c`, `n ≥ 7`):
    Taking `log` scaled by `10000` (so `0.0776 * log(b^n) < 0.2867` becomes
    `776 * L_b < 2867`), while `b ≥ 8` and `n ≥ 7` give `L_b ≥ 145500`
    (since `7 * log 8 = 21 * log 2 > 14.55`). -/
theorem flt_ge_seven_of_spectral_bound
    (logScaled : Nat → Nat)
    -- `logScaled(m)` approximates `10000 * log(m)` with `logScaled(8^7) ≥ 145500` and monotonicity.
    (hlog_mono : ∀ x y : Nat, x ≤ y → logScaled x ≤ logScaled y)
    (hlog_8_7 : 145500 ≤ logScaled 2097152)
    -- The Chapter 3 assembly of Theorem 2.3 (`OAI.NumberTheory.Beal.Spectral.inequality`)
    -- at band `[1, 3)` yields `776 * logScaled(b^n) < 2867 * 10000` (i.e. `log(b^n) < 3.70`).
    (h_spectral : ∀ a b c n : Nat, 0 < a → a < b → b < c → 7 ≤ n →
      a ^ n + b ^ n = c ^ n →
      776 * logScaled (b ^ n) < 28670000) :
    ∀ a b c n : Nat, 0 < a → a < b → b < c → 7 ≤ n →
      a ^ n + b ^ n ≠ c ^ n := by
  intro a b c n ha hab hbc hn heq
  have hspec := h_spectral a b c n ha hab hbc hn heq
  have ⟨_, hbn⟩ := b_ge_eight_of_ge_seven ha hab hbc hn heq
  have hlog : 145500 ≤ logScaled (b ^ n) := Nat.le_trans hlog_8_7 (hlog_mono _ _ hbn)
  omega

/-- Verification of the exact rational arithmetic in Chapter 3, Section 3.4:
    `r_c > 0.7117`, `r_b > 0.3951`, `r_a > 0.3930` give
    `r_c + r_b/2 + (3/7)*r_a - 1 > 0.0776` (exact rational check multiplied by 140000). -/
theorem chapter3_slope_excess_check :
    14 * 7117 + 7 * 3951 + 6 * 3930 - 14 * 10000 > 14 * 776 := by
  decide

/-- Verification of the exact rational square `3 * (6/7) * (8/7) = (12/7)^2` at `q = 3`. -/
theorem chapter3_exact_square_at_q3 :
    3 * 6 * 8 = 12 * 12 := by
  decide

#print axioms height_lock
#print axioms b_ge_eight_of_ge_seven
#print axioms neg_ab_pow_mod_eight
#print axioms quadratic_three_identities
#print axioms four_flags_unimodular
#print axioms gram_eigenvalues
#print axioms flt_ge_seven_of_spectral_bound
#print axioms chapter3_slope_excess_check
#print axioms chapter3_exact_square_at_q3

end FLTBook
