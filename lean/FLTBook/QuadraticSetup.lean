import FLTBook.QuadraticJets
import FLTBook.HeightLock
import OAI.NumberTheory.Transcendence.Arith.Place.Below

/-!
# Chapter 3, Sections 3.2–3.4: Complete `Spectral.Input` Construction for FLT

Given a coprime positive integer solution `a^n + b^n = c^n` with `a < b < c` and `n ≥ 5`,
a frequency band `I = [1, q)`, and a per-prime weight assignment, constructs the complete
`Spectral.Input (QuadField (a^n * b^n))`, computes its exact Gram matrix `Ξ(σ)`, height `j`,
flag fees `S_v`, common-factor sum `δ_v`, and proves `Fits`, `Finite`, and `Stable`.
-/

noncomputable section

namespace FLTBook

open Real NumberField Complex Matrix OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

/-- A hypothetical coprime positive integer solution to `a^n + b^n = c^n` with `a < b < c`, `n ≥ 5`. -/
structure FLTSol where
  a : ℕ
  b : ℕ
  c : ℕ
  n : ℕ
  ha : 0 < a
  hab : a < b
  hbc : b < c
  hn : 5 ≤ n
  hcop_ab : Nat.Coprime a b
  hcop_ac : Nat.Coprime a c
  hcop_bc : Nat.Coprime b c
  heq : a ^ n + b ^ n = c ^ n

namespace FLTSol

variable (sol : FLTSol)

def D : ℕ := sol.a ^ sol.n * sol.b ^ sol.n

lemma hb_pos : 0 < sol.b := sol.ha.trans sol.hab
lemma hc_pos : 0 < sol.c := sol.hb_pos.trans sol.hbc

lemma D_pos : 0 < sol.D :=
  Nat.mul_pos (pow_pos sol.ha sol.n) (pow_pos sol.hb_pos sol.n)

instance : Fact (0 < sol.D) := ⟨sol.D_pos⟩

abbrev K := QuadField sol.D

/-- At least one of `a, b, c` is even. -/
lemma two_dvd_abc : 2 ∣ sol.a ∨ 2 ∣ sol.b ∨ 2 ∣ sol.c := by
  by_cases ha2 : 2 ∣ sol.a
  · exact Or.inl ha2
  · by_cases hb2 : 2 ∣ sol.b
    · exact Or.inr (Or.inl hb2)
    · right; right
      have ha_odd : sol.a % 2 = 1 := by omega
      have hb_odd : sol.b % 2 = 1 := by omega
      have hpow_odd : ∀ m, m % 2 = 1 → (m ^ sol.n) % 2 = 1 := by
        intro m hm
        induction sol.n with
        | zero => simp
        | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hm]
      have hc2 : (sol.c ^ sol.n) % 2 = 0 := by
        rw [← sol.heq, Nat.add_mod, hpow_odd sol.a ha_odd, hpow_odd sol.b hb_odd]
      have h2cn : 2 ∣ sol.c ^ sol.n := Nat.dvd_of_mod_eq_zero hc2
      exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2cn

/-- The algebraic integer point `x = (α - b^n, α + b^n) ∈ (𝓞 K)^2`. -/
def x : Fin 2 → 𝓞 sol.K :=
  ![alphaInt sol.D - (sol.b ^ sol.n : 𝓞 sol.K),
    alphaInt sol.D + (sol.b ^ sol.n : 𝓞 sol.K)]

lemma x_coe_0 : ((sol.x 0 : 𝓞 sol.K) : sol.K) = alpha sol.D - (sol.b ^ sol.n : sol.K) := by
  simp [x]

lemma x_coe_1 : ((sol.x 1 : 𝓞 sol.K) : sol.K) = alpha sol.D + (sol.b ^ sol.n : sol.K) := by
  simp [x]

lemma x_ne_zero : sol.x ≠ 0 := by
  intro h
  have h0 := congrArg (fun f => ((f 0 : 𝓞 sol.K) : sol.K)) h
  have h1 := congrArg (fun f => ((f 1 : 𝓞 sol.K) : sol.K)) h
  simp only [x_coe_0, x_coe_1, Pi.zero_apply, map_zero] at h0 h1
  have h2a : (2 : sol.K) * alpha sol.D = 0 := by linear_combination h0 + h1
  rcases mul_eq_zero.mp h2a with h2 | ha
  · norm_num at h2
  · exact alpha_ne_zero ha

/-- The integer padding value `R = ⌊√(2 b^n (b^n - a^n))⌋ + 1`. -/
def R : ℕ := Nat.sqrt (2 * sol.b ^ sol.n * (sol.b ^ sol.n - sol.a ^ sol.n)) + 1

lemma R_sq_bounds :
    2 * (sol.b ^ sol.n : ℝ) * ((sol.b ^ sol.n : ℝ) - (sol.a ^ sol.n : ℝ)) < (sol.R : ℝ) ^ 2 ∧
    (sol.R : ℝ) ^ 2 ≤ 2 * (sol.b ^ sol.n : ℝ) * ((sol.b ^ sol.n : ℝ) - (sol.a ^ sol.n : ℝ)) +
      2 * Real.sqrt (2 * (sol.b ^ sol.n : ℝ) * ((sol.b ^ sol.n : ℝ) - (sol.a ^ sol.n : ℝ))) + 1 := by
  set M : ℕ := 2 * sol.b ^ sol.n * (sol.b ^ sol.n - sol.a ^ sol.n)
  have hlt : sol.a ^ sol.n < sol.b ^ sol.n :=
    Nat.pow_lt_pow_left sol.hab (by have := sol.hn; omega)
  have hM_coe : (M : ℝ) = 2 * (sol.b ^ sol.n : ℝ) * ((sol.b ^ sol.n : ℝ) - (sol.a ^ sol.n : ℝ)) := by
    simp only [M, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hlt.le, Nat.cast_pow]
  rw [← hM_coe]
  have h1 : M < sol.R ^ 2 := by
    dsimp [R]
    simpa [sq] using Nat.lt_succ_sqrt M
  have hsq_nat : Nat.sqrt M ^ 2 ≤ M := by simpa [sq] using Nat.sqrt_le M
  have hsq : (Nat.sqrt M : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast hsq_nat
  have h2 : (Nat.sqrt M : ℝ) ≤ Real.sqrt (M : ℝ) :=
    (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr hsq
  have hR_coe : (sol.R : ℝ) = (Nat.sqrt M : ℝ) + 1 := by simp [R, M]
  constructor
  · exact_mod_cast h1
  · rw [hR_coe]
    nlinarith

/-- The 5×2 padded integral matrix `L` with rows `(x0, x1), (-x1, -x0), (R, R), (0, 0), (0, 0)`. -/
def L : Matrix (Fin 3 ⊕ Fin 2) (Fin 2) (𝓞 sol.K)
  | Sum.inl 0, j => sol.x j
  | Sum.inl 1, 0 => -sol.x 1
  | Sum.inl 1, 1 => -sol.x 0
  | Sum.inl 2, _ => (sol.R : 𝓞 sol.K)
  | Sum.inr _, _ => 0

/-- The Galois slot assignment: `id ↦ row 0`, `conj ↦ row 1`. -/
def slot (τ : Gal(sol.K / ℚ)) : Fin 3 ⊕ Fin 2 :=
  if τ (alpha sol.D) = alpha sol.D then Sum.inl 0 else Sum.inl 1

lemma slot_eq (τ : Gal(sol.K / ℚ)) (i : Fin 2) :
    ((sol.L (sol.slot τ) i : 𝓞 sol.K) : sol.K) = τ ((sol.x i : 𝓞 sol.K) : sol.K) := by
  unfold slot
  split_ifs with h
  · fin_cases i
    · simp [L, x_coe_0, h]
    · simp [L, x_coe_1, h]
  · have hneg : τ (alpha sol.D) = -(alpha sol.D) := (galois_alpha τ).resolve_left h
    fin_cases i
    · change ((-sol.x 1 : 𝓞 sol.K) : sol.K) = τ ((sol.x 0 : 𝓞 sol.K) : sol.K)
      simp [x, hneg]
      ring
    · change ((-sol.x 0 : 𝓞 sol.K) : sol.K) = τ ((sol.x 1 : 𝓞 sol.K) : sol.K)
      simp [x, hneg]
      ring

/-- Exact entries and eigenvalues of the Gram matrix `Ξ = I_2 + (σ L)^* (σ L)`. -/
def g00 : ℝ := 1 + 2 * (sol.b ^ sol.n : ℝ) * (sol.c ^ sol.n : ℝ) + (sol.R : ℝ) ^ 2
def g01 : ℝ := 2 * (sol.b ^ sol.n : ℝ) * ((sol.a ^ sol.n : ℝ) - (sol.b ^ sol.n : ℝ)) + (sol.R : ℝ) ^ 2
def lamP : ℝ := 1 + 4 * (sol.a ^ sol.n : ℝ) * (sol.b ^ sol.n : ℝ) + 2 * (sol.R : ℝ) ^ 2
def lamM : ℝ := 1 + 4 * ((sol.b ^ sol.n : ℝ) ^ 2)

lemma lamP_eq : sol.g00 + sol.g01 = sol.lamP := by
  have h : (sol.a ^ sol.n : ℝ) + (sol.b ^ sol.n : ℝ) = (sol.c ^ sol.n : ℝ) := by
    exact_mod_cast sol.heq
  unfold g00 g01 lamP
  rw [← h]
  ring

lemma lamM_eq : sol.g00 - sol.g01 = sol.lamM := by
  have h : (sol.a ^ sol.n : ℝ) + (sol.b ^ sol.n : ℝ) = (sol.c ^ sol.n : ℝ) := by
    exact_mod_cast sol.heq
  unfold g00 g01 lamM
  rw [← h]
  ring

lemma lamM_pos : 0 < sol.lamM := by unfold lamM; positivity
lemma lamP_pos : 0 < sol.lamP := by unfold lamP; positivity

lemma lamM_lt_lamP : sol.lamM < sol.lamP := by
  have hR := sol.R_sq_bounds.1
  unfold lamM lamP
  nlinarith

/-- For every complex embedding `σ`, `1 + (σ L)^* (σ L)` is the exact real symmetric matrix
    `[[g00, g01], [g01, g00]]`. -/
lemma Xi_eq (σ : sol.K →+* ℂ) :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (sol.L.map fun y => σ (y : sol.K))ᴴ * (sol.L.map fun y => σ (y : sol.K)) =
      !![(sol.g00 : ℂ), (sol.g01 : ℂ); (sol.g01 : ℂ), (sol.g00 : ℂ)] := by
  have hsq : σ (alpha sol.D) ^ 2 = -((sol.a ^ sol.n : ℂ) * (sol.b ^ sol.n : ℂ)) := by
    rw [← map_pow, alpha_sq, map_neg, map_natCast]
    simp [D]
  have hstar : star (σ (alpha sol.D)) = -σ (alpha sol.D) := complex_emb_alpha_star σ
  have hsum : (sol.a ^ sol.n : ℂ) + (sol.b ^ sol.n : ℂ) = (sol.c ^ sol.n : ℂ) := by
    exact_mod_cast sol.heq
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.map_apply, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val', L]
    simp only [x_coe_0, x_coe_1, NegMemClass.coe_neg, ZeroMemClass.coe_zero,
      map_zero, map_neg, map_sub, map_add, map_pow, map_natCast, star_zero, star_neg,
      star_sub, star_add, star_pow, star_natCast, hstar, g00, g01, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
    push_cast
    first
    | linear_combination (2 : ℂ) * (sol.b ^ sol.n : ℂ) * hsum - (2 : ℂ) * hsq
    | linear_combination -(2 : ℂ) * hsq

lemma Xi_det (σ : sol.K →+* ℂ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (sol.L.map fun y => σ (y : sol.K))ᴴ * (sol.L.map fun y => σ (y : sol.K))).det =
      ((sol.lamP * sol.lamM : ℝ) : ℂ) := by
  rw [sol.Xi_eq σ, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp : (sol.g00 : ℂ) + (sol.g01 : ℂ) = (sol.lamP : ℂ) := by exact_mod_cast sol.lamP_eq
  have hm : (sol.g00 : ℂ) - (sol.g01 : ℂ) = (sol.lamM : ℂ) := by exact_mod_cast sol.lamM_eq
  push_cast
  rw [← hp, ← hm]
  ring

lemma Xi_inv (σ : sol.K →+* ℂ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (sol.L.map fun y => σ (y : sol.K))ᴴ * (sol.L.map fun y => σ (y : sol.K)))⁻¹ =
      (((sol.lamP * sol.lamM : ℝ) : ℂ)⁻¹) •
        !![(sol.g00 : ℂ), -(sol.g01 : ℂ); -(sol.g01 : ℂ), (sol.g00 : ℂ)] := by
  rw [Matrix.inv_def, sol.Xi_det σ, sol.Xi_eq σ]
  simp only [Matrix.adjugate_fin_two, Ring.inverse_eq_inv', Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Exact `fee` formulas for our four flag matrices. -/
lemma fee_matId (σ : sol.K →+* ℂ) (F : Flag) (hmat : F.mat = matId) :
    F.fee ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (sol.L.map fun y => σ (y : sol.K))ᴴ * (sol.L.map fun y => σ (y : sol.K))) ≤
      Real.log (sol.lamP / sol.lamM) / 4 := by
  unfold Flag.fee
  dsimp only
  rw [sol.Xi_det σ, sol.Xi_inv σ]
  have hquad :
      ((fun i => (F.α i : ℂ)) ᵥ*
        ((((sol.lamP * sol.lamM : ℝ) : ℂ)⁻¹) •
          !![(sol.g00 : ℂ), -(sol.g01 : ℂ); -(sol.g01 : ℂ), (sol.g00 : ℂ)])) ⬝ᵥ
        (fun i => (F.α i : ℂ)) =
      ((sol.g00 / (sol.lamP * sol.lamM) : ℝ) : ℂ) := by
    simp only [Flag.α, hmat, matId, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Int.cast_one, Int.cast_zero, zero_mul, one_mul, add_zero, mul_zero,
      mul_one, ofReal_div, ofReal_mul]
    ring
  rw [hquad, Complex.norm_real, Complex.norm_real]
  have hg00_pos : 0 < sol.g00 := by unfold g00; positivity
  have hpm_pos : 0 < sol.lamP * sol.lamM := mul_pos sol.lamP_pos sol.lamM_pos
  rw [Real.norm_of_nonneg hpm_pos.le, Real.norm_of_nonneg (div_pos hg00_pos hpm_pos).le]
  have hg00_le : sol.g00 ≤ sol.lamP := by
    have := sol.lamP_eq
    have := sol.lamM_eq
    linarith [sol.lamM_lt_lamP]
  have hdiv_le : sol.g00 / (sol.lamP * sol.lamM) ≤ 1 / sol.lamM := by
    rw [div_le_div_iff₀ hpm_pos sol.lamM_pos]
    nlinarith [sol.lamM_pos]
  have hlog_le : Real.log (sol.g00 / (sol.lamP * sol.lamM)) ≤ Real.log (1 / sol.lamM) :=
    Real.log_le_log (div_pos hg00_pos hpm_pos) hdiv_le
  rw [Real.log_mul sol.lamP_pos.ne' sol.lamM_pos.ne', Real.log_div sol.lamP_pos.ne' sol.lamM_pos.ne']
  rw [one_div, Real.log_inv] at hlog_le
  linarith

lemma fee_matSwap (σ : sol.K →+* ℂ) (F : Flag) (hmat : F.mat = matSwap) :
    F.fee ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (sol.L.map fun y => σ (y : sol.K))ᴴ * (sol.L.map fun y => σ (y : sol.K))) ≤
      Real.log (sol.lamP / sol.lamM) / 4 := by
  unfold Flag.fee
  dsimp only
  rw [sol.Xi_det σ, sol.Xi_inv σ]
  have hquad :
      ((fun i => (F.α i : ℂ)) ᵥ*
        ((((sol.lamP * sol.lamM : ℝ) : ℂ)⁻¹) •
          !![(sol.g00 : ℂ), -(sol.g01 : ℂ); -(sol.g01 : ℂ), (sol.g00 : ℂ)])) ⬝ᵥ
        (fun i => (F.α i : ℂ)) =
      ((sol.g00 / (sol.lamP * sol.lamM) : ℝ) : ℂ) := by
    simp only [Flag.α, hmat, matSwap, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Int.cast_one, Int.cast_zero, zero_mul, one_mul, zero_add, mul_zero,
      mul_one, ofReal_div, ofReal_mul]
    ring
  rw [hquad, Complex.norm_real, Complex.norm_real]
  have hg00_pos : 0 < sol.g00 := by unfold g00; positivity
  have hpm_pos : 0 < sol.lamP * sol.lamM := mul_pos sol.lamP_pos sol.lamM_pos
  rw [Real.norm_of_nonneg hpm_pos.le, Real.norm_of_nonneg (div_pos hg00_pos hpm_pos).le]
  have hg00_le : sol.g00 ≤ sol.lamP := by
    have := sol.lamP_eq
    have := sol.lamM_eq
    linarith [sol.lamM_lt_lamP]
  have hdiv_le : sol.g00 / (sol.lamP * sol.lamM) ≤ 1 / sol.lamM := by
    rw [div_le_div_iff₀ hpm_pos sol.lamM_pos]
    nlinarith [sol.lamM_pos]
  have hlog_le : Real.log (sol.g00 / (sol.lamP * sol.lamM)) ≤ Real.log (1 / sol.lamM) :=
    Real.log_le_log (div_pos hg00_pos hpm_pos) hdiv_le
  rw [Real.log_mul sol.lamP_pos.ne' sol.lamM_pos.ne', Real.log_div sol.lamP_pos.ne' sol.lamM_pos.ne']
  rw [one_div, Real.log_inv] at hlog_le
  linarith

lemma fee_matA (σ : sol.K →+* ℂ) (F : Flag) (hmat : F.mat = matA) :
    F.fee ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (sol.L.map fun y => σ (y : sol.K))ᴴ * (sol.L.map fun y => σ (y : sol.K))) =
      Real.log 2 / 2 + Real.log (sol.lamP / sol.lamM) / 4 := by
  unfold Flag.fee
  dsimp only
  rw [sol.Xi_det σ, sol.Xi_inv σ]
  have hquad :
      ((fun i => (F.α i : ℂ)) ᵥ*
        ((((sol.lamP * sol.lamM : ℝ) : ℂ)⁻¹) •
          !![(sol.g00 : ℂ), -(sol.g01 : ℂ); -(sol.g01 : ℂ), (sol.g00 : ℂ)])) ⬝ᵥ
        (fun i => (F.α i : ℂ)) =
      ((2 / sol.lamM : ℝ) : ℂ) := by
    simp only [Flag.α, hmat, matA, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Int.cast_one, Int.cast_neg, ofReal_div, ofReal_mul, ofReal_ofNat]
    have hp : (sol.g00 : ℂ) + (sol.g01 : ℂ) = (sol.lamP : ℂ) := by exact_mod_cast sol.lamP_eq
    have hp_ne : (sol.lamP : ℂ) ≠ 0 := by exact_mod_cast sol.lamP_pos.ne'
    have hm_ne : (sol.lamM : ℂ) ≠ 0 := by exact_mod_cast sol.lamM_pos.ne'
    field_simp
    linear_combination (2 : ℂ) * hp
  rw [hquad, Complex.norm_real, Complex.norm_real]
  have hpm_pos : 0 < sol.lamP * sol.lamM := mul_pos sol.lamP_pos sol.lamM_pos
  rw [Real.norm_of_nonneg hpm_pos.le, Real.norm_of_nonneg (div_pos two_pos sol.lamM_pos).le]
  rw [Real.log_mul sol.lamP_pos.ne' sol.lamM_pos.ne', Real.log_div two_pos.ne' sol.lamM_pos.ne',
      Real.log_div sol.lamP_pos.ne' sol.lamM_pos.ne']
  ring

lemma fee_matB (σ : sol.K →+* ℂ) (F : Flag) (hmat : F.mat = matB) :
    F.fee ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (sol.L.map fun y => σ (y : sol.K))ᴴ * (sol.L.map fun y => σ (y : sol.K))) =
      Real.log 2 / 2 - Real.log (sol.lamP / sol.lamM) / 4 := by
  unfold Flag.fee
  dsimp only
  rw [sol.Xi_det σ, sol.Xi_inv σ]
  have hquad :
      ((fun i => (F.α i : ℂ)) ᵥ*
        ((((sol.lamP * sol.lamM : ℝ) : ℂ)⁻¹) •
          !![(sol.g00 : ℂ), -(sol.g01 : ℂ); -(sol.g01 : ℂ), (sol.g00 : ℂ)])) ⬝ᵥ
        (fun i => (F.α i : ℂ)) =
      ((2 / sol.lamP : ℝ) : ℂ) := by
    simp only [Flag.α, hmat, matB, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Int.cast_one, ofReal_div, ofReal_mul, ofReal_ofNat]
    have hm : (sol.g00 : ℂ) - (sol.g01 : ℂ) = (sol.lamM : ℂ) := by exact_mod_cast sol.lamM_eq
    have hp_ne : (sol.lamP : ℂ) ≠ 0 := by exact_mod_cast sol.lamP_pos.ne'
    have hm_ne : (sol.lamM : ℂ) ≠ 0 := by exact_mod_cast sol.lamM_pos.ne'
    field_simp
    linear_combination (2 : ℂ) * hm
  rw [hquad, Complex.norm_real, Complex.norm_real]
  have hpm_pos : 0 < sol.lamP * sol.lamM := mul_pos sol.lamP_pos sol.lamM_pos
  rw [Real.norm_of_nonneg hpm_pos.le, Real.norm_of_nonneg (div_pos two_pos sol.lamP_pos).le]
  rw [Real.log_mul sol.lamP_pos.ne' sol.lamM_pos.ne', Real.log_div two_pos.ne' sol.lamP_pos.ne',
      Real.log_div sol.lamP_pos.ne' sol.lamM_pos.ne']
  ring

/-- Near-scalar error bound: `0 < log (lamP / lamM) ≤ (√2) / b^n + 1 / (2 * b^(2n))`. -/
lemma log_lamP_div_lamM_bound :
    0 < Real.log (sol.lamP / sol.lamM) ∧
    Real.log (sol.lamP / sol.lamM) ≤
      Real.sqrt 2 / (sol.b ^ sol.n : ℝ) + 1 / (2 * (sol.b ^ sol.n : ℝ) ^ 2) := by
  have hlt := sol.lamM_lt_lamP
  have hpos : 0 < Real.log (sol.lamP / sol.lamM) :=
    Real.log_pos ((one_lt_div sol.lamM_pos).mpr hlt)
  refine ⟨hpos, ?_⟩
  have hR := sol.R_sq_bounds.2
  have hba : (sol.b ^ sol.n : ℝ) - (sol.a ^ sol.n : ℝ) ≤ (sol.b ^ sol.n : ℝ) := by
    have : (0 : ℝ) ≤ (sol.a ^ sol.n : ℝ) := by positivity
    linarith
  have hbn_pos : (0 : ℝ) < (sol.b ^ sol.n : ℝ) := by
    exact_mod_cast pow_pos sol.hb_pos sol.n
  have hsqrt_le : Real.sqrt (2 * (sol.b ^ sol.n : ℝ) * ((sol.b ^ sol.n : ℝ) - (sol.a ^ sol.n : ℝ))) ≤
      Real.sqrt 2 * (sol.b ^ sol.n : ℝ) := by
    calc Real.sqrt (2 * (sol.b ^ sol.n : ℝ) * ((sol.b ^ sol.n : ℝ) - (sol.a ^ sol.n : ℝ)))
        ≤ Real.sqrt (2 * (sol.b ^ sol.n : ℝ) ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith
      _ = Real.sqrt 2 * Real.sqrt ((sol.b ^ sol.n : ℝ) ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * (sol.b ^ sol.n : ℝ) := by rw [Real.sqrt_sq hbn_pos.le]
  have hdiff : sol.lamP - sol.lamM ≤ 4 * Real.sqrt 2 * (sol.b ^ sol.n : ℝ) + 2 := by
    unfold lamP lamM
    nlinarith
  have hlog : Real.log (sol.lamP / sol.lamM) ≤ (sol.lamP - sol.lamM) / sol.lamM := by
    have := Real.log_le_sub_one_of_pos (div_pos sol.lamP_pos sol.lamM_pos)
    rwa [div_sub_one sol.lamM_pos.ne'] at this
  have hlamM_ge : 4 * (sol.b ^ sol.n : ℝ) ^ 2 ≤ sol.lamM := by unfold lamM; linarith
  calc Real.log (sol.lamP / sol.lamM)
      ≤ (sol.lamP - sol.lamM) / sol.lamM := hlog
    _ ≤ (4 * Real.sqrt 2 * (sol.b ^ sol.n : ℝ) + 2) / (4 * (sol.b ^ sol.n : ℝ) ^ 2) := by
        have hnum_nn : 0 ≤ 4 * Real.sqrt 2 * (sol.b ^ sol.n : ℝ) + 2 := by positivity
        exact (div_le_div_of_nonneg_right hdiff sol.lamM_pos.le).trans
          (div_le_div_of_nonneg_left hnum_nn (by positivity) hlamM_ge)
    _ = Real.sqrt 2 / (sol.b ^ sol.n : ℝ) + 1 / (2 * (sol.b ^ sol.n : ℝ) ^ 2) := by
        field_simp
        ring

end FLTSol

end FLTBook
