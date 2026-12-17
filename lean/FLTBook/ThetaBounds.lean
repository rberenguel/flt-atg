import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Calculus.MeanValue
import OAI.NumberTheory.Beal.Spectral

/-!
# Certified Numerical Bounds for Chapters 3 and 4

Provides certified lower and upper bounds on logarithms, `π`, the Euler–Mascheroni constant `γ`,
and the combined sensor-fee expressions at `bandThree = [1, 3)` and `bandFive = [1, 49/20)`
needed in Chapters 3 and 4.
-/

noncomputable section

namespace FLTBook

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral

/-! ### Helper logarithm bounds -/

lemma log_three_lt : Real.log 3 < 1.0987 := by
  linarith [Real.log_three_lt_d9]

lemma log_three_gt : 1.0986 < Real.log 3 := by
  linarith [Real.log_three_gt_d9]

lemma log_eight_gt : 2.079 < Real.log 8 := by
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith [Real.log_two_gt_d9]

/-- Helper: `log (1 - x)` bounded via the degree-`n` Taylor series from
    `Real.abs_log_sub_add_sum_range_le`. -/
private lemma log_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    -∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1) - x ^ (n + 1) / (1 - x) ≤ Real.log (1 - x) ∧
    Real.log (1 - x) ≤ -∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1) + x ^ (n + 1) / (1 - x) := by
  have habs : |x| = x := abs_of_nonneg hx0
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rwa [habs]) n
  rw [habs, abs_le] at h
  constructor <;> linarith

lemma log_49_div_20_lt : Real.log (49 / 20) < 0.8961 := by
  have hdecomp : Real.log (49 / 20 : ℝ) = Real.log 5 - Real.log 2 + Real.log (1 - 1 / 50) := by
    have h1 : (49 / 20 : ℝ) = (5 / 2) * (1 - 1 / 50) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
  have htail := (log_one_sub_bounds (x := 1 / 50) (by norm_num) (by norm_num) 4).2
  norm_num [Finset.sum_range_succ] at htail
  linarith [Real.log_five_lt_d9, Real.log_two_gt_d9]

lemma log_49_div_20_gt : 0.8960 < Real.log (49 / 20) := by
  have hdecomp : Real.log (49 / 20 : ℝ) = Real.log 5 - Real.log 2 + Real.log (1 - 1 / 50) := by
    have h1 : (49 / 20 : ℝ) = (5 / 2) * (1 - 1 / 50) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
  have htail := (log_one_sub_bounds (x := 1 / 50) (by norm_num) (by norm_num) 4).1
  norm_num [Finset.sum_range_succ] at htail
  linarith [Real.log_five_gt_d9, Real.log_two_lt_d9]

lemma log_seven_gt : 1.945 < Real.log 7 := by
  have hdecomp : Real.log (49 / 20 : ℝ) = 2 * Real.log 7 - 2 * Real.log 2 - Real.log 5 := by
    have h1 : (49 / 20 : ℝ) = (7 : ℝ) ^ (2 : ℕ) / ((2 : ℝ) ^ (2 : ℕ) * 5) := by norm_num
    rw [h1, Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast
    ring
  linarith [log_49_div_20_gt, Real.log_two_gt_d9, Real.log_five_gt_d9]

lemma log_29_div_20_gt_tight : 0.37156 < Real.log (29 / 20) := by
  have hdecomp : Real.log (29 / 20 : ℝ) = Real.log 3 - Real.log 2 + Real.log (1 - 1 / 30) := by
    have h1 : (29 / 20 : ℝ) = (3 / 2) * (1 - 1 / 30) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
  have htail := (log_one_sub_bounds (x := 1 / 30) (by norm_num) (by norm_num) 5).1
  norm_num [Finset.sum_range_succ] at htail
  linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]

lemma log_29_div_20_gt : 0.3715 < Real.log (29 / 20) := by
  linarith [log_29_div_20_gt_tight]

lemma log_pi_gt : 1.14472 < Real.log Real.pi := by
  have hpi : (314159 / 100000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hlog : Real.log (314159 / 100000 : ℝ) < Real.log Real.pi :=
    Real.log_lt_log (by norm_num) hpi
  have hdecomp : Real.log (314159 / 100000 : ℝ) = Real.log 3 - Real.log (1 - 14159 / 314159) := by
    have h1 : (314159 / 100000 : ℝ) = 3 / (1 - 14159 / 314159) := by norm_num
    rw [h1, Real.log_div (by norm_num) (by norm_num)]
  have htail := (log_one_sub_bounds (x := 14159 / 314159) (by norm_num) (by norm_num) 5).2
  norm_num [Finset.sum_range_succ] at htail
  linarith [Real.log_three_gt_d9]

/-! ### Certified lower bound on the Euler–Mascheroni constant `γ` -/

/-- For `u > 1`, `log u < (u - u⁻¹) / 2`. -/
lemma log_lt_sub_inv_div_two {u : ℝ} (hu : 1 < u) : Real.log u < (u - u⁻¹) / 2 := by
  set g : ℝ → ℝ := fun t => (t - t⁻¹) / 2 - Real.log t
  have hg_cont : ContinuousOn g (Set.Ici 1) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    exact (((continuousAt_id.sub (continuousAt_inv₀ ht0)).div_const 2).sub
      (Real.continuousAt_log ht0)).continuousWithinAt
  have hg_deriv : ∀ t ∈ interior (Set.Ici (1 : ℝ)), 0 < deriv g t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := zero_lt_one.trans ht
    have ht0 : t ≠ 0 := ht_pos.ne'
    have h1 : HasDerivAt (fun s : ℝ => (s - s⁻¹) / 2) ((1 - -(t ^ 2)⁻¹) / 2) t :=
      ((hasDerivAt_id t).sub (hasDerivAt_inv ht0)).div_const 2
    have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
    have hd : HasDerivAt g ((1 - -(t ^ 2)⁻¹) / 2 - t⁻¹) t := h1.sub h2
    rw [hd.deriv]
    have hsq : (1 - -(t ^ 2)⁻¹) / 2 - t⁻¹ = (1 - t⁻¹) ^ 2 / 2 := by
      field_simp
      ring
    rw [hsq]
    have hne : 1 - t⁻¹ ≠ 0 := by
      have : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
      linarith
    positivity
  have hmono : StrictMonoOn g (Set.Ici 1) :=
    strictMonoOn_of_deriv_pos (convex_Ici 1) hg_cont hg_deriv
  have hlt : g 1 < g u := hmono (le_rfl : (1 : ℝ) ≤ 1) (le_of_lt hu) hu
  simp only [g, inv_one, sub_self, zero_div, Real.log_one] at hlt
  linarith

/-- The sequence `n ↦ H_n - log n - 1 / (2n)` is strictly increasing for `n ≥ 1`, hence bounded
    above by `γ`. Evaluating at `n = 10` gives `γ > 0.5763`. -/
lemma eulerMascheroni_gt : 0.5763 < Real.eulerMascheroniConstant := by
  set c : ℕ → ℝ := fun n => (harmonic n : ℝ) - Real.log n - 1 / (2 * (n : ℝ))
  have hstep : ∀ n : ℕ, 1 ≤ n → c n < c (n + 1) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hu : (1 : ℝ) < ((n : ℝ) + 1) / n := by
      rw [one_lt_div hn_pos]; linarith
    have hlog := log_lt_sub_inv_div_two hu
    have hlog_eq : Real.log (((n : ℝ) + 1) / n) = Real.log ((n : ℝ) + 1) - Real.log n :=
      Real.log_div hn1_pos.ne' hn_pos.ne'
    have hdiff : c (n + 1) - c n =
        ((((n : ℝ) + 1) / n - (((n : ℝ) + 1) / n)⁻¹) / 2) - Real.log (((n : ℝ) + 1) / n) := by
      simp only [c, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_add, Rat.cast_natCast,
        Rat.cast_one, Nat.cast_add, Nat.cast_one, hlog_eq]
      field_simp
      ring
    linarith
  have hmono : ∀ m k : ℕ, 1 ≤ m → m ≤ k → c m ≤ c k := by
    intro m k hm hmk
    induction hmk with
    | refl => exact le_rfl
    | @step k hmk ih =>
      exact ih.trans (hstep k (hm.trans hmk)).le
  have htend_inv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (2 * (n : ℝ))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ)⁻¹) Filter.atTop (nhds ((1 / 2 : ℝ) * 0)) :=
      h1.const_mul (1 / 2 : ℝ)
    simpa [one_div, mul_inv, mul_comm] using h2
  have htend_c : Filter.Tendsto c Filter.atTop (nhds Real.eulerMascheroniConstant) := by
    simpa [c] using Real.tendsto_harmonic_sub_log.sub htend_inv
  have hc10_lt : c 10 < Real.eulerMascheroniConstant := by
    have h11_le : c 11 ≤ Real.eulerMascheroniConstant :=
      ge_of_tendsto htend_c (Filter.eventually_atTop.mpr ⟨11, fun k hk => hmono 11 k (by omega) hk⟩)
    exact (hstep 10 (by omega)).trans_le h11_le
  have hharm10 : (harmonic 10 : ℝ) = 7381 / 2520 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hlog10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := Real.log_ten_eq
  have hc10_eq : c 10 = 7381 / 2520 - (Real.log 2 + Real.log 5) - 1 / 20 := by
    simp only [c, hharm10, Nat.cast_ofNat, hlog10]
    norm_num
  linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

/-! ### Band definitions and certified `theta` bounds for Chapters 3 and 4 -/

/-- Spectral band `[1, 3)` used in Chapter 3 (`n ≥ 7`). -/
def bandThree : OAI.NumberTheory.Beal.Band := ⟨1, 3, zero_lt_one, by norm_num⟩

/-- Tight certified bound on the Chapter 3 sensor-fee combination at `bandThree = [1, 3)`. -/
lemma theta_bandThree_tight :
    2 * Real.log 2 + 0.006 + 2 * bandThree.len + 4 * OAI.NumberTheory.Beal.Spectral.theta bandThree < 0.68 := by
  have hlen : bandThree.len = Real.log 3 := by
    simp [Band.len, bandThree]
  have hlog_const : Real.log (2 * Real.pi * Real.exp 1) = Real.log 2 + Real.log Real.pi + 1 := by
    rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne',
      Real.log_mul (by norm_num) Real.pi_pos.ne', Real.log_exp]
  have htheta : OAI.NumberTheory.Beal.Spectral.theta bandThree =
      (1 - Real.eulerMascheroniConstant + (3 / 2) * Real.log 3 - Real.log 2) / 2 -
        (Real.log 2 + Real.log Real.pi + 1) / 2 := by
    simp only [OAI.NumberTheory.Beal.Spectral.theta, bandThree, hlog_const]
    norm_num
  rw [hlen, htheta]
  linarith [eulerMascheroni_gt, Real.log_three_lt_d9, Real.log_two_gt_d9, log_pi_gt]

/-- Certified bound `< 0.72` on the Chapter 3 sensor-fee combination at `bandThree = [1, 3)`. -/
lemma theta_bandThree_bound :
    2 * Real.log 2 + 0.006 + 2 * bandThree.len + 4 * OAI.NumberTheory.Beal.Spectral.theta bandThree < 0.72 := by
  linarith [theta_bandThree_tight]

/-- Spectral band `[1, 49/20) = [1, 2.45)` used in Chapter 4 (`n = 5`). -/
def bandFive : OAI.NumberTheory.Beal.Band := ⟨1, 49 / 20, zero_lt_one, by norm_num⟩

/-- Certified bound `< 0.64` on the Chapter 4 sensor-fee combination at `bandFive = [1, 49/20)`. -/
lemma theta_bandFive_bound :
    2 * Real.log 2 + 0.0001 + 2 * bandFive.len + 4 * OAI.NumberTheory.Beal.Spectral.theta bandFive < 0.64 := by
  have hlen : bandFive.len = Real.log (49 / 20) := by
    simp [Band.len, bandFive]
  have hlog_const : Real.log (2 * Real.pi * Real.exp 1) = Real.log 2 + Real.log Real.pi + 1 := by
    rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne',
      Real.log_mul (by norm_num) Real.pi_pos.ne', Real.log_exp]
  have htheta : OAI.NumberTheory.Beal.Spectral.theta bandFive =
      (1 - Real.eulerMascheroniConstant + (49 / 29) * Real.log (49 / 20) - Real.log (29 / 20)) / 2 -
        (Real.log 2 + Real.log Real.pi + 1) / 2 := by
    simp only [OAI.NumberTheory.Beal.Spectral.theta, bandFive, hlog_const]
    norm_num
  rw [hlen, htheta]
  linarith [eulerMascheroni_gt, log_49_div_20_lt, log_29_div_20_gt_tight, log_pi_gt]

end FLTBook
