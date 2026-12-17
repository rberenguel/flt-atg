import FLTBook.QuadraticGlobal
import FLTBook.ScoreBounds
import FLTBook.ThetaBounds
import FLTBook.HeightLock
import Mathlib.NumberTheory.FLT.Basic

/-!
# Chapter 3, Sections 3.4–3.5: Fermat's Last Theorem for All `n ≥ 7`

Combines `FLTSol.spectral_master_bound` at `bandThree = [1, 3)` with the 3-piece closed-form
local score bound (Lemma 3.5), `HeightLock.b_ge_eight_of_ge_seven`, and `ThetaBounds.theta_bandThree_tight`
to prove:
1. `flt_ge_seven`: no `FLTSol` exists with `7 ≤ sol.n`.
2. `fermatLastTheoremFor_ge_seven`: `FermatLastTheoremFor n` for every `n ≥ 7`.
-/

noncomputable section

namespace FLTBook

open Real MeasureTheory OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

/-! ### 1. Lemma 3.5: Three-piece closed-form lower bound on `Flag.psi bandThree` -/

/-- Chapter 3, Lemma 3.5: Closed-form three-piece lower bound on `F.psi [1, 3) - F.w * S`. -/
lemma psi_bandThree_ge_three_piece (F : Flag) (S : ℝ)
    (hd : 0 < F.d)
    (hw : F.w = Real.exp (-S / 2) * Real.sqrt (F.d * (2 * F.c - F.d) / 3))
    (hu1 : 1 ≤ F.d / F.w) (hu2 : (2 * F.c - F.d) / F.w ≤ 3) :
    (2 / 3 : ℝ) * (Real.exp (-S / 2) * Real.sqrt (3 * F.d * (2 * F.c - F.d)) - F.c) ≤
      F.psi bandThree - F.w * S := by
  have h2cd_pos : 0 < 2 * F.c - F.d := by linarith [F.d_le]
  have harg_pos : 0 < F.d * (2 * F.c - F.d) / 3 := by positivity
  have hw_pos : 0 < F.w := by rw [hw]; positivity
  set u1 : ℝ := F.d / F.w
  set u2 : ℝ := (2 * F.c - F.d) / F.w
  have hu1_pos : 0 < u1 := zero_lt_one.trans_le hu1
  have hu1_le_u2 : u1 ≤ u2 := by
    dsimp only [u1, u2]
    exact div_le_div_of_nonneg_right (by linarith [F.d_le]) hw_pos.le
  have hu2_pos : 0 < u2 := hu1_pos.trans_le hu1_le_u2
  have ht1_ge : 0 ≤ Real.log u1 := Real.log_nonneg hu1
  have ht1_le_t2 : Real.log u1 ≤ Real.log u2 := Real.log_le_log hu1_pos hu1_le_u2
  have ht2_le_t3 : Real.log u2 ≤ Real.log 3 := Real.log_le_log hu2_pos hu2
  have hpsi := psi_eq_intervalIntegral F bandThree rfl
  change F.psi bandThree = ∫ t in (0 : ℝ)..(Real.log 3),
    min F.w (min (2 * F.c * Real.exp (-t) - F.w) (F.d * Real.exp (-t))) at hpsi
  set g : ℝ → ℝ := fun t => min F.w (min (2 * F.c * Real.exp (-t) - F.w) (F.d * Real.exp (-t)))
  have hg_cont : Continuous g := by fun_prop
  have hsplit : F.psi bandThree =
      (∫ t in (0 : ℝ)..(Real.log u1), g t) +
      (∫ t in (Real.log u1)..(Real.log u2), g t) +
      (∫ t in (Real.log u2)..(Real.log 3), g t) := by
    rw [hpsi]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (Real.log u2))
      (hg_cont.intervalIntegrable (Real.log u2) (Real.log 3))]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (Real.log u1))
      (hg_cont.intervalIntegrable (Real.log u1) (Real.log u2))]
  -- Piece 1: `[0, log u1]` with integrand `≥ F.w`
  have hint1 : F.w * Real.log u1 ≤ ∫ t in (0 : ℝ)..(Real.log u1), g t := by
    have hconst : ∫ _ in (0 : ℝ)..(Real.log u1), F.w = F.w * Real.log u1 := by
      simp [mul_comm]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on ht1_ge
      (continuous_const.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _) fun t ht => ?_
    have hu_hi : Real.exp t ≤ u1 := by rw [← Real.exp_log hu1_pos, Real.exp_le_exp]; exact ht.2
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have hdu : F.w ≤ F.d / Real.exp t := by
      rw [le_div_iff₀ hexp_pos]
      have := (le_div_iff₀ hw_pos).mp hu_hi
      nlinarith
    have hcu : F.w ≤ 2 * F.c / Real.exp t - F.w := by
      have h1 : F.d / Real.exp t ≤ F.c / Real.exp t :=
        div_le_div_of_nonneg_right F.d_le hexp_pos.le
      have h2 : 2 * F.c / Real.exp t = 2 * (F.c / Real.exp t) := mul_div_assoc 2 F.c _
      linarith
    simpa [g, div_eq_mul_inv, Real.exp_neg] using le_min le_rfl (le_min hcu hdu)
  -- Piece 2: `[log u1, log u2]` with integrand `≥ F.d * exp(-t)`
  have hint2 : F.d * (1 / u1 - 1 / u2) ≤ ∫ t in (Real.log u1)..(Real.log u2), g t := by
    set h : ℝ → ℝ := fun t => F.d * Real.exp (-t)
    have hh_int : ∫ t in (Real.log u1)..(Real.log u2), h t = F.d * (1 / u1 - 1 / u2) := by
      have hderiv : ∀ t ∈ Set.uIcc (Real.log u1) (Real.log u2),
          HasDerivAt (fun s => -F.d * Real.exp (-s)) (h t) t := fun t _ => by
        have h1' : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
          have hcomp := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
          simpa [Function.comp_def] using hcomp
        convert h1'.const_mul (-F.d) using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous h).intervalIntegrable _ _)]
      rw [Real.exp_neg, Real.exp_log hu2_pos, Real.exp_neg, Real.exp_log hu1_pos]
      ring
    rw [← hh_int]
    refine intervalIntegral.integral_mono_on ht1_le_t2
      ((by fun_prop : Continuous h).intervalIntegrable _ _)
      (hg_cont.intervalIntegrable _ _) fun t ht => ?_
    have hu_lo : u1 ≤ Real.exp t := by rw [← Real.exp_log hu1_pos, Real.exp_le_exp]; exact ht.1
    have hu_hi : Real.exp t ≤ u2 := by rw [← Real.exp_log hu2_pos, Real.exp_le_exp]; exact ht.2
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have hdu_w : F.d / Real.exp t ≤ F.w := by
      rw [div_le_iff₀ hexp_pos]
      have := (div_le_iff₀ hw_pos).mp hu_lo
      nlinarith
    have hdu_c : F.d / Real.exp t ≤ 2 * F.c / Real.exp t - F.w := by
      have h1 : F.w * Real.exp t ≤ 2 * F.c - F.d := by
        have := (le_div_iff₀ hw_pos).mp hu_hi
        nlinarith
      have h2 : F.w ≤ (2 * F.c - F.d) / Real.exp t := (le_div_iff₀ hexp_pos).mpr h1
      rw [sub_div] at h2
      linarith
    simpa [g, h, div_eq_mul_inv, Real.exp_neg] using le_min hdu_w (le_min hdu_c le_rfl)
  -- Piece 3: `[log u2, log 3]` with integrand `≥ 2*F.c * exp(-t) - F.w`
  have hint3 : 2 * F.c * (1 / u2 - 1 / 3) - F.w * (Real.log 3 - Real.log u2) ≤
      ∫ t in (Real.log u2)..(Real.log 3), g t := by
    set h : ℝ → ℝ := fun t => 2 * F.c * Real.exp (-t) - F.w
    have hh_int : ∫ t in (Real.log u2)..(Real.log 3), h t =
        2 * F.c * (1 / u2 - 1 / 3) - F.w * (Real.log 3 - Real.log u2) := by
      have hderiv : ∀ t ∈ Set.uIcc (Real.log u2) (Real.log 3),
          HasDerivAt (fun s => -(2 * F.c) * Real.exp (-s) - F.w * s) (h t) t := fun t _ => by
        have h1' : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
          have hcomp := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
          simpa [Function.comp_def] using hcomp
        have h2' : HasDerivAt (fun s => -(2 * F.c) * Real.exp (-s)) (2 * F.c * Real.exp (-t)) t := by
          convert h1'.const_mul (-(2 * F.c)) using 1; ring
        have h3' : HasDerivAt (fun s => F.w * s) F.w t := by
          simpa using (hasDerivAt_id t).const_mul F.w
        exact h2'.sub h3'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous h).intervalIntegrable _ _)]
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3), Real.exp_neg, Real.exp_log hu2_pos]
      ring
    rw [← hh_int]
    refine intervalIntegral.integral_mono_on ht2_le_t3
      ((by fun_prop : Continuous h).intervalIntegrable _ _)
      (hg_cont.intervalIntegrable _ _) fun t ht => ?_
    have hu_lo : u2 ≤ Real.exp t := by rw [← Real.exp_log hu2_pos, Real.exp_le_exp]; exact ht.1
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have hcu_d : 2 * F.c / Real.exp t - F.w ≤ F.d / Real.exp t := by
      have h1 : 2 * F.c - F.d ≤ F.w * Real.exp t := by
        have := (div_le_iff₀ hw_pos).mp hu_lo
        nlinarith
      have h2 : (2 * F.c - F.d) / Real.exp t ≤ F.w := (div_le_iff₀ hexp_pos).mpr h1
      rw [sub_div] at h2
      linarith
    have hdu_w : F.d / Real.exp t ≤ F.w := by
      have hu1_le_exp : u1 ≤ Real.exp t := hu1_le_u2.trans hu_lo
      rw [div_le_iff₀ hexp_pos]
      have := (div_le_iff₀ hw_pos).mp hu1_le_exp
      nlinarith
    simpa [g, h, div_eq_mul_inv, Real.exp_neg] using le_min (hcu_d.trans hdu_w) (le_min le_rfl hcu_d)
  -- Combine the three pieces: the log terms cancel identically by `hw`
  have hw_sq : F.w ^ 2 = Real.exp (-S) * (F.d * (2 * F.c - F.d) / 3) := by
    rw [hw, mul_pow, Real.sq_sqrt harg_pos.le, ← Real.exp_nat_mul]
    congr 2; ring
  have hu12 : u1 * u2 = 3 * Real.exp S := by
    dsimp only [u1, u2]
    rw [div_mul_div_comm, ← sq, hw_sq]
    have hexp : Real.exp (-S) = (Real.exp S)⁻¹ := Real.exp_neg S
    rw [hexp]
    field_simp [harg_pos.ne', (Real.exp_pos S).ne']
  have hlog_cancel : Real.log u1 + Real.log u2 - Real.log 3 - S = 0 := by
    rw [← Real.log_mul hu1_pos.ne' hu2_pos.ne', hu12,
      Real.log_mul (by norm_num) (Real.exp_pos S).ne', Real.log_exp]
    ring
  have hrat : F.d * (1 / u1 - 1 / u2) + 2 * F.c * (1 / u2 - 1 / 3) = 2 * F.w - 2 * F.c / 3 := by
    dsimp only [u1, u2]
    field_simp [hd.ne', h2cd_pos.ne', hw_pos.ne']
    ring
  have h3w : 3 * F.w = Real.exp (-S / 2) * Real.sqrt (3 * F.d * (2 * F.c - F.d)) := by
    rw [hw]
    have hsq3 : 3 * Real.sqrt (F.d * (2 * F.c - F.d) / 3) =
        Real.sqrt (3 * F.d * (2 * F.c - F.d)) := by
      calc (3 : ℝ) * Real.sqrt (F.d * (2 * F.c - F.d) / 3)
          = Real.sqrt 9 * Real.sqrt (F.d * (2 * F.c - F.d) / 3) := by
            rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]
        _ = Real.sqrt (9 * (F.d * (2 * F.c - F.d) / 3)) := (Real.sqrt_mul (by norm_num) _).symm
        _ = Real.sqrt (3 * F.d * (2 * F.c - F.d)) := by congr 1; ring
    calc 3 * (Real.exp (-S / 2) * Real.sqrt (F.d * (2 * F.c - F.d) / 3))
        = Real.exp (-S / 2) * (3 * Real.sqrt (F.d * (2 * F.c - F.d) / 3)) := by ring
      _ = Real.exp (-S / 2) * Real.sqrt (3 * F.d * (2 * F.c - F.d)) := by rw [hsq3]
  have halg : F.w * Real.log u1 + F.d * (1 / u1 - 1 / u2) +
      (2 * F.c * (1 / u2 - 1 / 3) - F.w * (Real.log 3 - Real.log u2)) - F.w * S =
      (2 / 3 : ℝ) * (3 * F.w - F.c) := by
    calc F.w * Real.log u1 + F.d * (1 / u1 - 1 / u2) +
          (2 * F.c * (1 / u2 - 1 / 3) - F.w * (Real.log 3 - Real.log u2)) - F.w * S
        = F.w * (Real.log u1 + Real.log u2 - Real.log 3 - S) +
          (F.d * (1 / u1 - 1 / u2) + 2 * F.c * (1 / u2 - 1 / 3)) := by ring
      _ = F.w * 0 + (2 * F.w - 2 * F.c / 3) := by rw [hlog_cancel, hrat]
      _ = (2 / 3 : ℝ) * (3 * F.w - F.c) := by ring
  rw [← h3w]
  linarith

/-! ### 2. Certified numerical helper bounds -/

private lemma exp_neg_00015_ge : (0.9985 : ℝ) ≤ Real.exp (-0.0015) := by
  linarith [Real.add_one_le_exp (-0.0015 : ℝ)]

private lemma exp_neg_0003_ge : (0.997 : ℝ) ≤ Real.exp (-0.003) := by
  linarith [Real.add_one_le_exp (-0.003 : ℝ)]

private lemma exp_neg_log2_div4_ge : (0.8408 : ℝ) ≤ Real.exp (-(Real.log 2 / 4)) := by
  have hpow : (Real.exp (-(Real.log 2 / 4))) ^ 4 = 1 / 2 := by
    rw [← Real.exp_nat_mul]
    have : (4 : ℕ) * -(Real.log 2 / 4) = -Real.log 2 := by push_cast; ring
    rw [this, Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hlt : (0.8408 : ℝ) ^ 4 < (Real.exp (-(Real.log 2 / 4))) ^ 4 := by
    rw [hpow]; norm_num
  exact le_of_lt (lt_of_pow_lt_pow_left₀ 4 (Real.exp_pos _).le hlt)

private lemma exp_neg_log2_div4_le : Real.exp (-(Real.log 2 / 4)) ≤ (0.8409 : ℝ) := by
  have hpow : (Real.exp (-(Real.log 2 / 4))) ^ 4 = 1 / 2 := by
    rw [← Real.exp_nat_mul]
    have : (4 : ℕ) * -(Real.log 2 / 4) = -Real.log 2 := by push_cast; ring
    rw [this, Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hlt : (Real.exp (-(Real.log 2 / 4))) ^ 4 < (0.8409 : ℝ) ^ 4 := by
    rw [hpow]; norm_num
  exact le_of_lt (lt_of_pow_lt_pow_left₀ 4 (by norm_num) hlt)

private lemma exp_neg_log2_div2_ge : (0.707 : ℝ) ≤ Real.exp (-(Real.log 2 / 2)) := by
  have hpow : (Real.exp (-(Real.log 2 / 2))) ^ 2 = 1 / 2 := by
    rw [← Real.exp_nat_mul]
    have : (2 : ℕ) * -(Real.log 2 / 2) = -Real.log 2 := by push_cast; ring
    rw [this, Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hlt : (0.707 : ℝ) ^ 2 < (Real.exp (-(Real.log 2 / 2))) ^ 2 := by
    rw [hpow]; norm_num
  exact le_of_lt (lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le hlt)

/-- General interior-condition check for Lemma 3.5: if `S ≥ 0`, `0 < d ≤ c`, `c ≤ 2 * d`,
    and `2 * c - d ≤ 3 * exp(-S) * d`, then `1 ≤ d / w` and `(2 * c - d) / w ≤ 3`. -/
private lemma interior_of_linear_bounds {F : Flag} {S : ℝ}
    (hS : 0 ≤ S) (hd : 0 < F.d)
    (hw : F.w = Real.exp (-S / 2) * Real.sqrt (F.d * (2 * F.c - F.d) / 3))
    (hlo : F.c ≤ 2 * F.d) (hhi : 2 * F.c - F.d ≤ 3 * Real.exp (-S) * F.d) :
    1 ≤ F.d / F.w ∧ (2 * F.c - F.d) / F.w ≤ 3 := by
  have h2cd_pos : 0 < 2 * F.c - F.d := by linarith [F.d_le]
  have hw_pos : 0 < F.w := by rw [hw]; positivity
  have hw_sq : F.w ^ 2 = Real.exp (-S) * (F.d * (2 * F.c - F.d) / 3) := by
    rw [hw, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    congr 2; ring
  constructor
  · rw [le_div_iff₀ hw_pos, one_mul]
    have hexp1 : Real.exp (-S) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hsq : F.w ^ 2 ≤ F.d ^ 2 := by
      rw [hw_sq]
      have h1 : F.d * (2 * F.c - F.d) / 3 ≤ F.d ^ 2 := by nlinarith
      nlinarith [mul_nonneg hd.le h2cd_pos.le]
    nlinarith [sq_nonneg (F.d - F.w)]
  · rw [div_le_iff₀ hw_pos]
    have hsq : (2 * F.c - F.d) ^ 2 ≤ (3 * F.w) ^ 2 := by
      have h3w2 : (3 * F.w) ^ 2 = 3 * Real.exp (-S) * (F.d * (2 * F.c - F.d)) := by
        rw [mul_pow, hw_sq]; ring
      rw [h3w2]; nlinarith
    nlinarith [sq_nonneg (3 * F.w - (2 * F.c - F.d))]

/-! ### 3. Gram matrix padding error bounds for `n ≥ 7` -/

namespace FLTSol

private lemma lamP_sub_lamM_le (sol : FLTSol) :
    sol.lamP - sol.lamM ≤ 6 * (sol.b ^ sol.n : ℝ) + 2 := by
  have hR := sol.R_sq_bounds.2
  have hA_pos : (0 : ℝ) < (sol.a ^ sol.n : ℝ) := by exact_mod_cast pow_pos sol.ha sol.n
  have hB_pos : (0 : ℝ) < (sol.b ^ sol.n : ℝ) := by exact_mod_cast pow_pos sol.hb_pos sol.n
  have hBA : (0 : ℝ) ≤ (sol.b ^ sol.n : ℝ) - (sol.a ^ sol.n : ℝ) := by
    have : sol.a ^ sol.n < sol.b ^ sol.n :=
      Nat.pow_lt_pow_left sol.hab (by have := sol.hn; omega)
    have : (sol.a ^ sol.n : ℝ) < (sol.b ^ sol.n : ℝ) := by exact_mod_cast this
    linarith
  have hsq : Real.sqrt (2 * (sol.b ^ sol.n : ℝ) * ((sol.b ^ sol.n : ℝ) - (sol.a ^ sol.n : ℝ))) ≤
      (3 / 2 : ℝ) * (sol.b ^ sol.n : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith
  unfold lamP lamM
  nlinarith

private lemma log_lamP_div_lamM_lt (sol : FLTSol) (hn : 7 ≤ sol.n) :
    Real.log (sol.lamP / sol.lamM) / 4 < 0.003 := by
  have h8 := b_ge_eight_of_ge_seven sol.ha sol.hab sol.hbc hn sol.heq
  have hB : (2097152 : ℝ) ≤ (sol.b ^ sol.n : ℝ) := by exact_mod_cast h8.2
  have hdiff := sol.lamP_sub_lamM_le
  have hlog : Real.log (sol.lamP / sol.lamM) ≤ sol.lamP / sol.lamM - 1 :=
    Real.log_le_sub_one_of_pos (div_pos sol.lamP_pos sol.lamM_pos)
  have hfrac : sol.lamP / sol.lamM - 1 ≤ (6 * (sol.b ^ sol.n : ℝ) + 2) / (4 * (sol.b ^ sol.n : ℝ) ^ 2) := by
    have h1 : sol.lamP / sol.lamM - 1 = (sol.lamP - sol.lamM) / sol.lamM := by
      field_simp [sol.lamM_pos.ne']
    rw [h1]
    have hlamM_ge : 4 * (sol.b ^ sol.n : ℝ) ^ 2 ≤ sol.lamM := by unfold lamM; linarith
    have hnn : 0 ≤ sol.lamP - sol.lamM := by linarith [sol.lamM_lt_lamP]
    calc (sol.lamP - sol.lamM) / sol.lamM
        ≤ (sol.lamP - sol.lamM) / (4 * (sol.b ^ sol.n : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left hnn (by positivity) hlamM_ge
      _ ≤ (6 * (sol.b ^ sol.n : ℝ) + 2) / (4 * (sol.b ^ sol.n : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hdiff (by positivity)
  have hsmall : (6 * (sol.b ^ sol.n : ℝ) + 2) / (4 * (sol.b ^ sol.n : ℝ) ^ 2) < 0.012 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

private lemma log_lamP_mul_lamM_le (sol : FLTSol) (hn : 7 ≤ sol.n) :
    Real.log (sol.lamP * sol.lamM) / 2 ≤
      2 * ((sol.n : ℝ) * Real.log (sol.b : ℝ)) + 2 * Real.log 2 + 0.006 := by
  have h8 := b_ge_eight_of_ge_seven sol.ha sol.hab sol.hbc hn sol.heq
  have hB : (2097152 : ℝ) ≤ (sol.b ^ sol.n : ℝ) := by exact_mod_cast h8.2
  have hB_pos : (0 : ℝ) < (sol.b ^ sol.n : ℝ) := by positivity
  have hdiff := sol.lamP_sub_lamM_le
  have hdecomp : Real.log (sol.lamP * sol.lamM) / 2 =
      Real.log sol.lamM + Real.log (sol.lamP / sol.lamM) / 2 := by
    rw [Real.log_mul sol.lamP_pos.ne' sol.lamM_pos.ne',
        Real.log_div sol.lamP_pos.ne' sol.lamM_pos.ne']
    ring
  rw [hdecomp]
  have hlamM_eq : sol.lamM = (4 * (sol.b ^ sol.n : ℝ) ^ 2) * (1 + 1 / (4 * (sol.b ^ sol.n : ℝ) ^ 2)) := by
    unfold lamM; field_simp; ring
  have hlog_lamM : Real.log sol.lamM =
      2 * Real.log 2 + 2 * ((sol.n : ℝ) * Real.log (sol.b : ℝ)) +
        Real.log (1 + 1 / (4 * (sol.b ^ sol.n : ℝ) ^ 2)) := by
    rw [hlamM_eq, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity),
        show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog1 : Real.log (1 + 1 / (4 * (sol.b ^ sol.n : ℝ) ^ 2)) ≤
      1 / (4 * (sol.b ^ sol.n : ℝ) ^ 2) := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (4 * (sol.b ^ sol.n : ℝ) ^ 2))
    linarith
  have h1_small : 1 / (4 * (sol.b ^ sol.n : ℝ) ^ 2) < 0.001 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hlog2 : Real.log (sol.lamP / sol.lamM) ≤
      (6 * (sol.b ^ sol.n : ℝ) + 2) / (4 * (sol.b ^ sol.n : ℝ) ^ 2) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos sol.lamP_pos sol.lamM_pos)
    have h1 : sol.lamP / sol.lamM - 1 = (sol.lamP - sol.lamM) / sol.lamM := by
      field_simp [sol.lamM_pos.ne']
    have hlamM_ge : 4 * (sol.b ^ sol.n : ℝ) ^ 2 ≤ sol.lamM := by unfold lamM; linarith
    have hnn : 0 ≤ sol.lamP - sol.lamM := by linarith [sol.lamM_lt_lamP]
    calc Real.log (sol.lamP / sol.lamM)
        ≤ (sol.lamP - sol.lamM) / sol.lamM := by linarith
      _ ≤ (sol.lamP - sol.lamM) / (4 * (sol.b ^ sol.n : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left hnn (by positivity) hlamM_ge
      _ ≤ (6 * (sol.b ^ sol.n : ℝ) + 2) / (4 * (sol.b ^ sol.n : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hdiff (by positivity)
  have h2_small : (6 * (sol.b ^ sol.n : ℝ) + 2) / (4 * (sol.b ^ sol.n : ℝ) ^ 2) < 0.01 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  linarith

/-! ### 4. Per-prime weight definitions and modular bounds for Chapter 3 -/

private def Sc7 : ℝ := 0.003
private def Sa7 : ℝ := Real.log 2 / 2 + 0.003
private def Sb7 : ℝ := Real.log 2 / 2

private def wc7 (sol : FLTSol) (p : ℕ) : ℝ :=
  if p ∣ sol.c then
    let m : ℝ := (sol.n * padicValNat p sol.c : ℕ)
    let e2 : ℝ := if p = 2 then 1 else 0
    let lp := Real.log (p : ℝ)
    let cv := (m - 2 * e2) * lp
    let dv := (m - 2 * e2 - 1) * lp
    Real.exp (-Sc7 / 2) * Real.sqrt (dv * (2 * cv - dv) / 3)
  else 0

private def wa7 (sol : FLTSol) (p : ℕ) : ℝ :=
  if p ∣ sol.a then
    let m : ℝ := (sol.n * padicValNat p sol.a : ℕ)
    let lp := Real.log (p : ℝ)
    let cv := (m / 2) * lp
    let dv := (m / 2 - 1) * lp
    Real.exp (-Sa7 / 2) * Real.sqrt (dv * (2 * cv - dv) / 3)
  else 0

private def wb7 (sol : FLTSol) (p : ℕ) : ℝ :=
  if p ∣ sol.b then
    let m : ℝ := (sol.n * padicValNat p sol.b : ℕ)
    let lp := Real.log (p : ℝ)
    let cv := (m / 2) * lp
    let dv := (m / 2 - 1) * lp
    Real.exp (-Sb7 / 2) * Real.sqrt (dv * (2 * cv - dv) / 3)
  else 0

private lemma wc7_nonneg (sol : FLTSol) (p : ℕ) : 0 ≤ sol.wc7 p := by
  dsimp only [wc7]; split_ifs <;> positivity

private lemma wa7_nonneg (sol : FLTSol) (p : ℕ) : 0 ≤ sol.wa7 p := by
  dsimp only [wa7]; split_ifs <;> positivity

private lemma wb7_nonneg (sol : FLTSol) (p : ℕ) : 0 ≤ sol.wb7 p := by
  dsimp only [wb7]; split_ifs <;> positivity

private lemma sum_n_padicVal (n m : ℕ) (hm : m ≠ 0) :
    ∑ p ∈ m.primeFactors, ((n * padicValNat p m : ℕ) : ℝ) * Real.log (p : ℝ) =
      (n : ℝ) * Real.log (m : ℝ) := by
  rw [log_nat_eq_sum_primeFactors m hm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Nat.cast_mul]; ring

private lemma sqrt_ab_lo {m lp : ℝ} (hm : 7 ≤ m) (hlp : 0 < lp) :
    (0.553 : ℝ) * ((m / 2) * lp) ≤
      Real.sqrt (((m / 2 - 1) * lp) * (2 * ((m / 2) * lp) - (m / 2 - 1) * lp) / 3) := by
  have hprod : ((m / 2 - 1) * lp) * (2 * ((m / 2) * lp) - (m / 2 - 1) * lp) / 3 =
      ((m / 2) ^ 2 - 1) * lp ^ 2 / 3 := by ring
  have hnn : 0 ≤ (m / 2) ^ 2 - 1 := by nlinarith
  rw [hprod, Real.le_sqrt (by positivity) (by positivity)]
  have h45 : (45 / 49 : ℝ) * (m / 2) ^ 2 ≤ (m / 2) ^ 2 - 1 := by nlinarith
  nlinarith [sq_nonneg lp]

private lemma sqrt_ab_hi {m lp : ℝ} (hm : 0 ≤ m) (hlp : 0 < lp) :
    Real.sqrt (((m / 2 - 1) * lp) * (2 * ((m / 2) * lp) - (m / 2 - 1) * lp) / 3) ≤
      (0.5774 : ℝ) * ((m / 2) * lp) := by
  have hprod : ((m / 2 - 1) * lp) * (2 * ((m / 2) * lp) - (m / 2 - 1) * lp) / 3 =
      ((m / 2) ^ 2 - 1) * lp ^ 2 / 3 := by ring
  rw [hprod, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [sq_nonneg lp]

private lemma sum_wa7_bounds (sol : FLTSol) (hn : 7 ≤ sol.n) :
    (0.23 : ℝ) * ((sol.n : ℝ) * Real.log (sol.a : ℝ)) ≤ ∑ p ∈ sol.a.primeFactors, sol.wa7 p ∧
    ∑ p ∈ sol.a.primeFactors, sol.wa7 p ≤ (0.245 : ℝ) * ((sol.n : ℝ) * Real.log (sol.a : ℝ)) := by
  have hexp_lo : (0.8395 : ℝ) ≤ Real.exp (-Sa7 / 2) := by
    have h1 : Real.exp (-Sa7 / 2) = Real.exp (-(Real.log 2 / 4)) * Real.exp (-0.0015) := by
      rw [← Real.exp_add]; congr 1; dsimp only [Sa7]; ring
    rw [h1]; nlinarith [exp_neg_log2_div4_ge, exp_neg_00015_ge]
  have hexp_hi : Real.exp (-Sa7 / 2) ≤ (0.8409 : ℝ) := by
    have h1 : Real.exp (-Sa7 / 2) = Real.exp (-(Real.log 2 / 4)) * Real.exp (-0.0015) := by
      rw [← Real.exp_add]; congr 1; dsimp only [Sa7]; ring
    rw [h1]
    have h2 : Real.exp (-0.0015) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    nlinarith [exp_neg_log2_div4_le, Real.exp_pos (-(Real.log 2 / 4))]
  constructor
  · rw [← sum_n_padicVal sol.n sol.a sol.ha.ne', Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hprime⟩
    have hpa : p ∣ sol.a := Nat.dvd_of_mem_primeFactors hp
    have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hprime.one_lt)
    have hva : 1 ≤ padicValNat p sol.a := one_le_padicValNat_of_dvd sol.ha.ne' hpa
    have hm7 : (7 : ℝ) ≤ ((sol.n * padicValNat p sol.a : ℕ) : ℝ) := by
      have : 7 ≤ sol.n * padicValNat p sol.a := by nlinarith
      exact_mod_cast this
    simp only [wa7, hpa, ↓reduceIte]
    have hsq := sqrt_ab_lo hm7 hlp
    have hmul := mul_le_mul hexp_lo hsq (by positivity) (Real.exp_pos _).le
    nlinarith
  · rw [← sum_n_padicVal sol.n sol.a sol.ha.ne', Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpa : p ∣ sol.a := Nat.dvd_of_mem_primeFactors hp
    have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hprime.one_lt)
    simp only [wa7, hpa, ↓reduceIte]
    have hsq := sqrt_ab_hi (Nat.cast_nonneg (sol.n * padicValNat p sol.a)) hlp
    have hm_nn : 0 ≤ (((sol.n * padicValNat p sol.a : ℕ) : ℝ) / 2) * Real.log (p : ℝ) := by positivity
    nlinarith [Real.sqrt_nonneg ((((sol.n * padicValNat p sol.a : ℕ) : ℝ) / 2 - 1) * Real.log (p : ℝ) *
      (2 * (((sol.n * padicValNat p sol.a : ℕ) : ℝ) / 2 * Real.log (p : ℝ)) -
        (((sol.n * padicValNat p sol.a : ℕ) : ℝ) / 2 - 1) * Real.log (p : ℝ)) / 3)]

private lemma sum_wb7_bounds (sol : FLTSol) (hn : 7 ≤ sol.n) :
    (0.23 : ℝ) * ((sol.n : ℝ) * Real.log (sol.b : ℝ)) ≤ ∑ p ∈ sol.b.primeFactors, sol.wb7 p ∧
    ∑ p ∈ sol.b.primeFactors, sol.wb7 p ≤ (0.245 : ℝ) * ((sol.n : ℝ) * Real.log (sol.b : ℝ)) := by
  have hexp_lo : (0.8408 : ℝ) ≤ Real.exp (-Sb7 / 2) := by
    have : -Sb7 / 2 = -(Real.log 2 / 4) := by dsimp only [Sb7]; ring
    rw [this]; exact exp_neg_log2_div4_ge
  have hexp_hi : Real.exp (-Sb7 / 2) ≤ (0.8409 : ℝ) := by
    have : -Sb7 / 2 = -(Real.log 2 / 4) := by dsimp only [Sb7]; ring
    rw [this]; exact exp_neg_log2_div4_le
  constructor
  · rw [← sum_n_padicVal sol.n sol.b sol.hb_pos.ne', Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hprime⟩
    have hpb : p ∣ sol.b := Nat.dvd_of_mem_primeFactors hp
    have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hprime.one_lt)
    have hvb : 1 ≤ padicValNat p sol.b := one_le_padicValNat_of_dvd sol.hb_pos.ne' hpb
    have hm7 : (7 : ℝ) ≤ ((sol.n * padicValNat p sol.b : ℕ) : ℝ) := by
      have : 7 ≤ sol.n * padicValNat p sol.b := by nlinarith
      exact_mod_cast this
    simp only [wb7, hpb, ↓reduceIte]
    have hsq := sqrt_ab_lo hm7 hlp
    have hmul := mul_le_mul hexp_lo hsq (by positivity) (Real.exp_pos _).le
    nlinarith
  · rw [← sum_n_padicVal sol.n sol.b sol.hb_pos.ne', Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpb : p ∣ sol.b := Nat.dvd_of_mem_primeFactors hp
    have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hprime.one_lt)
    simp only [wb7, hpb, ↓reduceIte]
    have hsq := sqrt_ab_hi (Nat.cast_nonneg (sol.n * padicValNat p sol.b)) hlp
    have hm_nn : 0 ≤ (((sol.n * padicValNat p sol.b : ℕ) : ℝ) / 2) * Real.log (p : ℝ) := by positivity
    nlinarith [Real.sqrt_nonneg ((((sol.n * padicValNat p sol.b : ℕ) : ℝ) / 2 - 1) * Real.log (p : ℝ) *
      (2 * (((sol.n * padicValNat p sol.b : ℕ) : ℝ) / 2 * Real.log (p : ℝ)) -
        (((sol.n * padicValNat p sol.b : ℕ) : ℝ) / 2 - 1) * Real.log (p : ℝ)) / 3)]

private lemma sum_wc7_lo (sol : FLTSol) (hn : 7 ≤ sol.n) :
    (0.56 : ℝ) * ((sol.n : ℝ) * Real.log (sol.c : ℝ) - 2 * Real.log 2) ≤
      ∑ p ∈ sol.c.primeFactors, sol.wc7 p := by
  have hsum_c := sum_n_padicVal sol.n sol.c sol.hc_pos.ne'
  have hsum_cv : (sol.n : ℝ) * Real.log (sol.c : ℝ) - 2 * Real.log 2 ≤
      ∑ p ∈ sol.c.primeFactors,
        (((sol.n * padicValNat p sol.c : ℕ) : ℝ) - 2 * (if p = 2 then (1 : ℝ) else 0)) *
          Real.log (p : ℝ) := by
    have hrew : ∑ p ∈ sol.c.primeFactors,
        (((sol.n * padicValNat p sol.c : ℕ) : ℝ) - 2 * (if p = 2 then (1 : ℝ) else 0)) *
          Real.log (p : ℝ) =
        (sol.n : ℝ) * Real.log (sol.c : ℝ) -
          ∑ p ∈ sol.c.primeFactors, (2 * (if p = 2 then (1 : ℝ) else 0)) * Real.log (p : ℝ) := by
      rw [← hsum_c, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hrew]
    have h2sum : ∑ p ∈ sol.c.primeFactors, (2 * (if p = 2 then (1 : ℝ) else 0)) * Real.log (p : ℝ) ≤
        2 * Real.log 2 := by
      by_cases h2 : 2 ∈ sol.c.primeFactors
      · rw [Finset.sum_eq_single 2]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd h2 h
      · have hzero : ∑ p ∈ sol.c.primeFactors,
            (2 * (if p = 2 then (1 : ℝ) else 0)) * Real.log (p : ℝ) = 0 :=
          Finset.sum_eq_zero fun p hp => by
            have hp2 : p ≠ 2 := fun h => h2 (h ▸ hp)
            simp [hp2]
        rw [hzero]; positivity
    linarith
  have hterm : ∑ p ∈ sol.c.primeFactors,
      (0.56 : ℝ) * ((((sol.n * padicValNat p sol.c : ℕ) : ℝ) - 2 * (if p = 2 then (1 : ℝ) else 0)) *
        Real.log (p : ℝ)) ≤ ∑ p ∈ sol.c.primeFactors, sol.wc7 p := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hprime⟩
    have hpc : p ∣ sol.c := Nat.dvd_of_mem_primeFactors hp
    have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hprime.one_lt)
    have hvc : 1 ≤ padicValNat p sol.c := one_le_padicValNat_of_dvd sol.hc_pos.ne' hpc
    have hm7 : (7 : ℝ) ≤ ((sol.n * padicValNat p sol.c : ℕ) : ℝ) := by
      have : 7 ≤ sol.n * padicValNat p sol.c := by nlinarith
      exact_mod_cast this
    simp only [wc7, hpc, ↓reduceIte]
    set m : ℝ := ((sol.n * padicValNat p sol.c : ℕ) : ℝ)
    set e2 : ℝ := if p = 2 then 1 else 0
    set lp : ℝ := Real.log (p : ℝ)
    have he2 : e2 ≤ 1 := by dsimp only [e2]; split <;> norm_num
    have hme2 : (5 : ℝ) ≤ m - 2 * e2 := by linarith
    have hexp : (0.9985 : ℝ) ≤ Real.exp (-Sc7 / 2) := by
      have : -Sc7 / 2 = (-0.0015 : ℝ) := by dsimp only [Sc7]; norm_num
      rw [this]; exact exp_neg_00015_ge
    have hsq : (0.565 : ℝ) * ((m - 2 * e2) * lp) ≤
        Real.sqrt (((m - 2 * e2 - 1) * lp) * (2 * ((m - 2 * e2) * lp) - (m - 2 * e2 - 1) * lp) / 3) := by
      have hprod : ((m - 2 * e2 - 1) * lp) * (2 * ((m - 2 * e2) * lp) - (m - 2 * e2 - 1) * lp) / 3 =
          ((m - 2 * e2) ^ 2 - 1) * lp ^ 2 / 3 := by ring
      have hnn : 0 ≤ (m - 2 * e2) ^ 2 - 1 := by nlinarith
      rw [hprod, Real.le_sqrt (by positivity) (by positivity)]
      have h24 : (24 / 25 : ℝ) * (m - 2 * e2) ^ 2 ≤ (m - 2 * e2) ^ 2 - 1 := by nlinarith
      nlinarith [sq_nonneg lp]
    have hmul := mul_le_mul hexp hsq (by positivity) (Real.exp_pos _).le
    nlinarith
  rw [← Finset.mul_sum] at hterm
  linarith

private lemma scoreC_bound (sol : FLTSol) (hn : 7 ≤ sol.n)
    {p : ℕ} (hp : p ∈ sol.c.primeFactors) {v : FinPlace sol.K} (hv : v ∈ pPlaces sol.K p) :
    (if p = 2 then
      (2 / 3 : ℝ) * (0.7117 * (((sol.n * padicValNat 2 sol.c : ℕ) : ℝ) * Real.log 2) - 2 * Real.log 2)
    else
      (2 / 3 : ℝ) * (0.7117 * (((sol.n * padicValNat p sol.c : ℕ) : ℝ) * Real.log (p : ℝ)))) ≤
      (sol.flagOf sol.wc7 sol.wa7 sol.wb7 sol.wc7_nonneg sol.wa7_nonneg sol.wb7_nonneg v).psi bandThree -
        sol.wc7 p * (Real.log (sol.lamP / sol.lamM) / 4) := by
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hprime⟩
  have hpc : p ∣ sol.c := Nat.dvd_of_mem_primeFactors hp
  have hvp : v.resPrime.val = p := mem_pPlaces.mp hv
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hprime.one_lt)
  have hvc : 1 ≤ padicValNat p sol.c := one_le_padicValNat_of_dvd sol.hc_pos.ne' hpc
  have hm7 : (7 : ℝ) ≤ ((sol.n * padicValNat p sol.c : ℕ) : ℝ) := by
    have : 7 ≤ sol.n * padicValNat p sol.c := by nlinarith
    exact_mod_cast this
  set F := sol.flagOf sol.wc7 sol.wa7 sol.wb7 sol.wc7_nonneg sol.wa7_nonneg sol.wb7_nonneg v
  set m : ℝ := ((sol.n * padicValNat p sol.c : ℕ) : ℝ)
  set e2 : ℝ := if p = 2 then 1 else 0
  set lp : ℝ := Real.log (p : ℝ)
  have hFw : F.w = sol.wc7 p := by
    simp [F, flagOf, hvp, hpc, mkFlag]; split_ifs <;> rfl
  have hFc : F.c = (m - 2 * e2) * lp := by
    simp [F, flagOf, hvp, hpc, mkFlag, m, e2, lp]; split_ifs <;> rfl
  have hFd : F.d = (m - 2 * e2 - 1) * lp := by
    simp [F, flagOf, hvp, hpc, mkFlag, m, e2, lp]; split_ifs <;> rfl
  have he2 : e2 ≤ 1 := by dsimp only [e2]; split <;> norm_num
  have hme2 : (5 : ℝ) ≤ m - 2 * e2 := by linarith
  have hFd_pos : 0 < F.d := by rw [hFd]; nlinarith
  have hFw_eq : F.w = Real.exp (-Sc7 / 2) * Real.sqrt (F.d * (2 * F.c - F.d) / 3) := by
    rw [hFw, hFc, hFd]; simp only [wc7, hpc, ↓reduceIte]; rfl
  have hint := interior_of_linear_bounds (S := Sc7) (by dsimp only [Sc7]; norm_num) hFd_pos hFw_eq
    (by rw [hFc, hFd]; nlinarith)
    (by rw [hFc, hFd]; have hexp : (0.997 : ℝ) ≤ Real.exp (-Sc7) := exp_neg_0003_ge; nlinarith)
  have hpsi := psi_bandThree_ge_three_piece F Sc7 hFd_pos hFw_eq hint.1 hint.2
  have hfee_c : Real.log (sol.lamP / sol.lamM) / 4 ≤ Sc7 := (sol.log_lamP_div_lamM_lt hn).le
  have hfee_step : F.psi bandThree - F.w * Sc7 ≤
      F.psi bandThree - sol.wc7 p * (Real.log (sol.lamP / sol.lamM) / 4) := by
    rw [hFw]; nlinarith [sol.wc7_nonneg p]
  have hexp : (0.9985 : ℝ) ≤ Real.exp (-Sc7 / 2) := by
    have : -Sc7 / 2 = (-0.0015 : ℝ) := by dsimp only [Sc7]; norm_num
    rw [this]; exact exp_neg_00015_ge
  by_cases hp2 : p = 2
  · subst hp2
    simp only [↓reduceIte]
    have he2_eq : e2 = 1 := by simp [e2]
    rw [hFc, hFd, he2_eq] at hpsi
    have hprod : 3 * ((m - 2 * 1 - 1) * lp) * (2 * ((m - 2 * 1) * lp) - (m - 2 * 1 - 1) * lp) =
        (3 * (m - 3) * (m - 1)) * lp ^ 2 := by ring
    rw [hprod] at hpsi
    have hpos1 : 0 ≤ (1.7117 : ℝ) * m - 4 := by linarith
    have hsq : (((1.7117 : ℝ) * m - 4) * lp / 0.9985) ≤
        Real.sqrt ((3 * (m - 3) * (m - 1)) * lp ^ 2) := by
      have hnn : 0 ≤ 3 * (m - 3) * (m - 1) := by nlinarith
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have hpoly : ((1.7117 : ℝ) * m - 4) ^ 2 / (0.9985 : ℝ) ^ 2 ≤ 3 * (m - 3) * (m - 1) := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      calc (((1.7117 : ℝ) * m - 4) * lp / 0.9985) ^ 2
          = (((1.7117 : ℝ) * m - 4) ^ 2 / (0.9985 : ℝ) ^ 2) * lp ^ 2 := by ring
        _ ≤ (3 * (m - 3) * (m - 1)) * lp ^ 2 := mul_le_mul_of_nonneg_right hpoly (sq_nonneg lp)
    have hmul := mul_le_mul hexp hsq (by positivity) (Real.exp_pos _).le
    have hcancel : (0.9985 : ℝ) * (((1.7117 : ℝ) * m - 4) * lp / 0.9985) =
        ((1.7117 : ℝ) * m - 4) * lp := by ring
    change (2 / 3 : ℝ) * (0.7117 * (m * lp) - 2 * lp) ≤ _
    nlinarith
  · simp only [hp2, ↓reduceIte]
    have he2_eq : e2 = 0 := by simp [e2, hp2]
    rw [hFc, hFd, he2_eq] at hpsi
    have hprod : 3 * ((m - 2 * 0 - 1) * lp) * (2 * ((m - 2 * 0) * lp) - (m - 2 * 0 - 1) * lp) =
        3 * (m ^ 2 - 1) * lp ^ 2 := by ring
    rw [hprod] at hpsi
    have hsq : (12 / 7 : ℝ) * (m * lp) ≤ Real.sqrt (3 * (m ^ 2 - 1) * lp ^ 2) := by
      have hnn : 0 ≤ m ^ 2 - 1 := by nlinarith
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have h48 : (144 / 49 : ℝ) * m ^ 2 ≤ 3 * (m ^ 2 - 1) := by nlinarith
      nlinarith [sq_nonneg lp]
    have hmul := mul_le_mul hexp hsq (by positivity) (Real.exp_pos _).le
    change (2 / 3 : ℝ) * (0.7117 * (m * lp)) ≤ _
    nlinarith

private lemma scoreA_bound (sol : FLTSol) (hn : 7 ≤ sol.n)
    {p : ℕ} (hp : p ∈ sol.a.primeFactors) {v : FinPlace sol.K} (hv : v ∈ pPlaces sol.K p) :
    (2 / 3 : ℝ) * (0.393 * ((((sol.n * padicValNat p sol.a : ℕ) : ℝ) / 2) * Real.log (p : ℝ))) ≤
      (sol.flagOf sol.wc7 sol.wa7 sol.wb7 sol.wc7_nonneg sol.wa7_nonneg sol.wb7_nonneg v).psi bandThree -
        sol.wa7 p * (Real.log 2 / 2 + Real.log (sol.lamP / sol.lamM) / 4) := by
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hprime⟩
  have hpa : p ∣ sol.a := Nat.dvd_of_mem_primeFactors hp
  have hpc : ¬ p ∣ sol.c := fun h =>
    hprime.not_dvd_one (Nat.dvd_gcd hpa h |>.trans (by rw [sol.hcop_ac]))
  have hvp : v.resPrime.val = p := mem_pPlaces.mp hv
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hprime.one_lt)
  have hva : 1 ≤ padicValNat p sol.a := one_le_padicValNat_of_dvd sol.ha.ne' hpa
  have hm7 : (7 : ℝ) ≤ ((sol.n * padicValNat p sol.a : ℕ) : ℝ) := by
    have : 7 ≤ sol.n * padicValNat p sol.a := by nlinarith
    exact_mod_cast this
  set F := sol.flagOf sol.wc7 sol.wa7 sol.wb7 sol.wc7_nonneg sol.wa7_nonneg sol.wb7_nonneg v
  set m : ℝ := ((sol.n * padicValNat p sol.a : ℕ) : ℝ)
  set lp : ℝ := Real.log (p : ℝ)
  have hFw : F.w = sol.wa7 p := by
    simp [F, flagOf, hvp, hpc, hpa, mkFlag]
  have hFc : F.c = (m / 2) * lp := by
    simp [F, flagOf, hvp, hpc, hpa, mkFlag, m, lp]
  have hFd : F.d = (m / 2 - 1) * lp := by
    simp [F, flagOf, hvp, hpc, hpa, mkFlag, m, lp]
  have hFd_pos : 0 < F.d := by rw [hFd]; nlinarith
  have hFw_eq : F.w = Real.exp (-Sa7 / 2) * Real.sqrt (F.d * (2 * F.c - F.d) / 3) := by
    rw [hFw, hFc, hFd]; simp only [wa7, hpa, ↓reduceIte]; rfl
  have hSa_nn : 0 ≤ Sa7 := by dsimp only [Sa7]; linarith [Real.log_two_gt_d9]
  have hexp_full : (0.704 : ℝ) ≤ Real.exp (-Sa7) := by
    have h1 : Real.exp (-Sa7) = Real.exp (-(Real.log 2 / 2)) * Real.exp (-0.003) := by
      rw [← Real.exp_add]; congr 1; dsimp only [Sa7]; ring
    rw [h1]; nlinarith [exp_neg_log2_div2_ge, exp_neg_0003_ge]
  have hint := interior_of_linear_bounds hSa_nn hFd_pos hFw_eq
    (by rw [hFc, hFd]; nlinarith)
    (by rw [hFc, hFd]; nlinarith)
  have hpsi := psi_bandThree_ge_three_piece F Sa7 hFd_pos hFw_eq hint.1 hint.2
  have hfee_a : Real.log 2 / 2 + Real.log (sol.lamP / sol.lamM) / 4 ≤ Sa7 := by
    dsimp only [Sa7]; linarith [sol.log_lamP_div_lamM_lt hn]
  have hfee_step : F.psi bandThree - F.w * Sa7 ≤
      F.psi bandThree - sol.wa7 p * (Real.log 2 / 2 + Real.log (sol.lamP / sol.lamM) / 4) := by
    rw [hFw]; nlinarith [sol.wa7_nonneg p]
  have hexp : (0.8395 : ℝ) ≤ Real.exp (-Sa7 / 2) := by
    have h1 : Real.exp (-Sa7 / 2) = Real.exp (-(Real.log 2 / 4)) * Real.exp (-0.0015) := by
      rw [← Real.exp_add]; congr 1; dsimp only [Sa7]; ring
    rw [h1]; nlinarith [exp_neg_log2_div4_ge, exp_neg_00015_ge]
  have hsq : (1.6598 : ℝ) * ((m / 2) * lp) ≤ Real.sqrt (3 * F.d * (2 * F.c - F.d)) := by
    rw [hFc, hFd]
    have hprod : 3 * ((m / 2 - 1) * lp) * (2 * ((m / 2) * lp) - (m / 2 - 1) * lp) =
        3 * ((m / 2) ^ 2 - 1) * lp ^ 2 := by ring
    have hnn : 0 ≤ (m / 2) ^ 2 - 1 := by nlinarith
    rw [hprod, Real.le_sqrt (by positivity) (by positivity)]
    have h135 : (135 / 49 : ℝ) * (m / 2) ^ 2 ≤ 3 * ((m / 2) ^ 2 - 1) := by nlinarith
    nlinarith [sq_nonneg lp]
  have hmul := mul_le_mul hexp hsq (by positivity) (Real.exp_pos _).le
  have hpsi' : (2 / 3 : ℝ) * (Real.exp (-Sa7 / 2) * Real.sqrt (3 * F.d * (2 * F.c - F.d)) - (m / 2) * lp) ≤
      F.psi bandThree - F.w * Sa7 := by
    rw [← hFc]; exact hpsi
  nlinarith

private lemma scoreB_bound (sol : FLTSol) (hn : 7 ≤ sol.n)
    {p : ℕ} (hp : p ∈ sol.b.primeFactors) {v : FinPlace sol.K} (hv : v ∈ pPlaces sol.K p) :
    (2 / 3 : ℝ) * (0.395 * ((((sol.n * padicValNat p sol.b : ℕ) : ℝ) / 2) * Real.log (p : ℝ))) ≤
      (sol.flagOf sol.wc7 sol.wa7 sol.wb7 sol.wc7_nonneg sol.wa7_nonneg sol.wb7_nonneg v).psi bandThree -
        sol.wb7 p * (Real.log 2 / 2) := by
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hprime⟩
  have hpb : p ∣ sol.b := Nat.dvd_of_mem_primeFactors hp
  have hpc : ¬ p ∣ sol.c := fun h =>
    hprime.not_dvd_one (Nat.dvd_gcd hpb h |>.trans (by rw [sol.hcop_bc]))
  have hpa : ¬ p ∣ sol.a := fun h =>
    hprime.not_dvd_one (Nat.dvd_gcd h hpb |>.trans (by rw [sol.hcop_ab]))
  have hvp : v.resPrime.val = p := mem_pPlaces.mp hv
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hprime.one_lt)
  have hvb : 1 ≤ padicValNat p sol.b := one_le_padicValNat_of_dvd sol.hb_pos.ne' hpb
  have hm7 : (7 : ℝ) ≤ ((sol.n * padicValNat p sol.b : ℕ) : ℝ) := by
    have : 7 ≤ sol.n * padicValNat p sol.b := by nlinarith
    exact_mod_cast this
  set F := sol.flagOf sol.wc7 sol.wa7 sol.wb7 sol.wc7_nonneg sol.wa7_nonneg sol.wb7_nonneg v
  set m : ℝ := ((sol.n * padicValNat p sol.b : ℕ) : ℝ)
  set lp : ℝ := Real.log (p : ℝ)
  have hFw : F.w = sol.wb7 p := by
    simp [F, flagOf, hvp, hpc, hpa, hpb, mkFlag]
  have hFc : F.c = (m / 2) * lp := by
    simp [F, flagOf, hvp, hpc, hpa, hpb, mkFlag, m, lp]
  have hFd : F.d = (m / 2 - 1) * lp := by
    simp [F, flagOf, hvp, hpc, hpa, hpb, mkFlag, m, lp]
  have hFd_pos : 0 < F.d := by rw [hFd]; nlinarith
  have hFw_eq : F.w = Real.exp (-Sb7 / 2) * Real.sqrt (F.d * (2 * F.c - F.d) / 3) := by
    rw [hFw, hFc, hFd]; simp only [wb7, hpb, ↓reduceIte]; rfl
  have hSb_nn : 0 ≤ Sb7 := by dsimp only [Sb7]; linarith [Real.log_two_gt_d9]
  have hint := interior_of_linear_bounds hSb_nn hFd_pos hFw_eq
    (by rw [hFc, hFd]; nlinarith)
    (by rw [hFc, hFd]; have hexp : (0.707 : ℝ) ≤ Real.exp (-Sb7) := exp_neg_log2_div2_ge; nlinarith)
  have hpsi := psi_bandThree_ge_three_piece F Sb7 hFd_pos hFw_eq hint.1 hint.2
  have hexp : (0.8408 : ℝ) ≤ Real.exp (-Sb7 / 2) := by
    have : -Sb7 / 2 = -(Real.log 2 / 4) := by dsimp only [Sb7]; ring
    rw [this]; exact exp_neg_log2_div4_ge
  have hsq : (1.6598 : ℝ) * ((m / 2) * lp) ≤ Real.sqrt (3 * F.d * (2 * F.c - F.d)) := by
    rw [hFc, hFd]
    have hprod : 3 * ((m / 2 - 1) * lp) * (2 * ((m / 2) * lp) - (m / 2 - 1) * lp) =
        3 * ((m / 2) ^ 2 - 1) * lp ^ 2 := by ring
    have hnn : 0 ≤ (m / 2) ^ 2 - 1 := by nlinarith
    rw [hprod, Real.le_sqrt (by positivity) (by positivity)]
    have h135 : (135 / 49 : ℝ) * (m / 2) ^ 2 ≤ 3 * ((m / 2) ^ 2 - 1) := by nlinarith
    nlinarith [sq_nonneg lp]
  have hmul := mul_le_mul hexp hsq (by positivity) (Real.exp_pos _).le
  have hpsi' : (2 / 3 : ℝ) * (Real.exp (-Sb7 / 2) * Real.sqrt (3 * F.d * (2 * F.c - F.d)) - (m / 2) * lp) ≤
      F.psi bandThree - sol.wb7 p * (Real.log 2 / 2) := by
    rw [← hFw, ← hFc]; exact hpsi
  nlinarith

/-! ### 5. Main Chapter 3 Theorem: `flt_ge_seven` -/

/-- Chapter 3 Main Theorem: No `FLTSol` exists with `n ≥ 7`. -/
theorem flt_ge_seven (sol : FLTSol) (hn : 7 ≤ sol.n) : False := by
  have hlock := height_lock sol.ha sol.hab sol.hbc (by omega) sol.heq
  have h8 := b_ge_eight_of_ge_seven sol.ha sol.hab sol.hbc hn sol.heq
  set LB : ℝ := (sol.n : ℝ) * Real.log (sol.b : ℝ)
  set LA : ℝ := (sol.n : ℝ) * Real.log (sol.a : ℝ)
  set LC : ℝ := (sol.n : ℝ) * Real.log (sol.c : ℝ)
  have hlogb_ge : Real.log 8 ≤ Real.log (sol.b : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast h8.1)
  have hLB_gt : (14.553 : ℝ) < LB := by
    have hn7 : (7 : ℝ) ≤ (sol.n : ℝ) := by exact_mod_cast hn
    have hlog8 := log_eight_gt
    nlinarith
  have hLA_lt_LB : LA < LB := by
    have h1 : Real.log (sol.a : ℝ) < Real.log (sol.b : ℝ) :=
      Real.log_lt_log (by exact_mod_cast sol.ha) (by exact_mod_cast sol.hab)
    have hn_pos : (0 : ℝ) < (sol.n : ℝ) := by exact_mod_cast (by omega : 0 < sol.n)
    exact mul_lt_mul_of_pos_left h1 hn_pos
  have hLB_lt_LC : LB < LC := by
    have h1 : Real.log (sol.b : ℝ) < Real.log (sol.c : ℝ) :=
      Real.log_lt_log (by exact_mod_cast sol.hb_pos) (by exact_mod_cast sol.hbc)
    have hn_pos : (0 : ℝ) < (sol.n : ℝ) := by exact_mod_cast (by omega : 0 < sol.n)
    exact mul_lt_mul_of_pos_left h1 hn_pos
  have hLA_ge : (6 / 7 : ℝ) * LB < LA := by
    have hpow_lt : sol.b ^ (sol.n - 1) < sol.a ^ sol.n := by
      have hpos : 0 < sol.b ^ (sol.n - 1) := pow_pos sol.hb_pos _
      have h1 : 1 * sol.b ^ (sol.n - 1) ≤ sol.n * sol.b ^ (sol.n - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hpow_real : ((sol.b : ℝ) ^ (sol.n - 1)) < ((sol.a : ℝ) ^ sol.n) := by
      exact_mod_cast hpow_lt
    have hlog_lt : Real.log ((sol.b : ℝ) ^ (sol.n - 1)) < Real.log ((sol.a : ℝ) ^ sol.n) :=
      Real.log_lt_log (by exact_mod_cast pow_pos sol.hb_pos (sol.n - 1)) hpow_real
    rw [Real.log_pow, Real.log_pow] at hlog_lt
    have hsub : ((sol.n - 1 : ℕ) : ℝ) = (sol.n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ sol.n), Nat.cast_one]
    rw [hsub] at hlog_lt
    have hn7 : (7 : ℝ) ≤ (sol.n : ℝ) := by exact_mod_cast hn
    have hlogb_pos : 0 < Real.log (sol.b : ℝ) := by linarith [log_eight_gt]
    have h67 : (6 / 7 : ℝ) * (sol.n : ℝ) ≤ (sol.n : ℝ) - 1 := by linarith
    have h67b : (6 / 7 : ℝ) * LB ≤ ((sol.n : ℝ) - 1) * Real.log (sol.b : ℝ) := by
      dsimp only [LB]; nlinarith
    linarith
  -- Verify `hbal`
  have hWa := sol.sum_wa7_bounds hn
  have hWb := sol.sum_wb7_bounds hn
  have hWc := sol.sum_wc7_lo hn
  have hbal : bandThree.width <
      (∑ p ∈ sol.a.primeFactors, sol.wa7 p + ∑ p ∈ sol.b.primeFactors, sol.wb7 p +
        ∑ p ∈ sol.c.primeFactors, sol.wc7 p) / 2 -
      max (max (∑ p ∈ sol.a.primeFactors, sol.wa7 p) (∑ p ∈ sol.b.primeFactors, sol.wb7 p))
          ((∑ p ∈ sol.c.primeFactors, sol.wc7 p) / 2) := by
    have hwidth : bandThree.width = 2 / 3 := by simp [Band.width, bandThree]; norm_num
    rw [hwidth]
    have hlog2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
    set Wa := ∑ p ∈ sol.a.primeFactors, sol.wa7 p
    set Wb := ∑ p ∈ sol.b.primeFactors, sol.wb7 p
    set Wc := ∑ p ∈ sol.c.primeFactors, sol.wc7 p
    have h1 : Wa < (Wa + Wb + Wc) / 2 - 2 / 3 := by nlinarith
    have h2 : Wb < (Wa + Wb + Wc) / 2 - 2 / 3 := by nlinarith
    have h3 : Wc / 2 < (Wa + Wb + Wc) / 2 - 2 / 3 := by nlinarith
    have hmax : max (max Wa Wb) (Wc / 2) < (Wa + Wb + Wc) / 2 - 2 / 3 :=
      max_lt (max_lt h1 h2) h3
    linarith
  -- Apply `spectral_master_bound`
  let scoreC : ℕ → ℝ := fun p =>
    if p = 2 then
      (2 / 3 : ℝ) * (0.7117 * (((sol.n * padicValNat 2 sol.c : ℕ) : ℝ) * Real.log 2) - 2 * Real.log 2)
    else
      (2 / 3 : ℝ) * (0.7117 * (((sol.n * padicValNat p sol.c : ℕ) : ℝ) * Real.log (p : ℝ)))
  let scoreA : ℕ → ℝ := fun p =>
    (2 / 3 : ℝ) * (0.393 * ((((sol.n * padicValNat p sol.a : ℕ) : ℝ) / 2) * Real.log (p : ℝ)))
  let scoreB : ℕ → ℝ := fun p =>
    (2 / 3 : ℝ) * (0.395 * ((((sol.n * padicValNat p sol.b : ℕ) : ℝ) / 2) * Real.log (p : ℝ)))
  have hmaster := sol.spectral_master_bound bandThree sol.wc7 sol.wa7 sol.wb7
    sol.wc7_nonneg sol.wa7_nonneg sol.wb7_nonneg hbal scoreC scoreA scoreB
    (fun p hp v hv => sol.scoreC_bound hn hp hv)
    (fun p hp v hv => sol.scoreA_bound hn hp hv)
    (fun p hp v hv => sol.scoreB_bound hn hp hv)
  have hwidth : bandThree.width = 2 / 3 := by simp [Band.width, bandThree]; norm_num
  rw [hwidth] at hmaster
  -- Evaluate the three score sums
  have hsum_c := sum_n_padicVal sol.n sol.c sol.hc_pos.ne'
  have hsum_a := sum_n_padicVal sol.n sol.a sol.ha.ne'
  have hsum_b := sum_n_padicVal sol.n sol.b sol.hb_pos.ne'
  have hsum_scoreC :
      ∑ p ∈ sol.c.primeFactors, scoreC p +
        (2 / 3 : ℝ) * (2 * (if 2 ∣ sol.c then Real.log 2 else 0)) =
      (2 / 3 : ℝ) * (0.7117 * LC) := by
    have hsum_eq : ∑ p ∈ sol.c.primeFactors, scoreC p =
        (2 / 3 : ℝ) * (0.7117 * LC) -
          (2 / 3 : ℝ) * (2 * (if 2 ∣ sol.c then Real.log 2 else 0)) := by
      have hterm : ∀ p ∈ sol.c.primeFactors, scoreC p =
          (2 / 3 : ℝ) * (0.7117 * (((sol.n * padicValNat p sol.c : ℕ) : ℝ) * Real.log (p : ℝ))) -
            if p = 2 then (2 / 3 : ℝ) * (2 * Real.log 2) else 0 := by
        intro p _
        dsimp only [scoreC]
        split_ifs with hp2
        · subst hp2; push_cast; ring
        · ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hsum_c]
      congr 1
      by_cases h2c : 2 ∣ sol.c
      · have h2mem : 2 ∈ sol.c.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2c, sol.hc_pos.ne'⟩
        rw [Finset.sum_eq_single 2]
        · simp [h2c]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd h2mem h
      · have h2nmem : 2 ∉ sol.c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
        rw [Finset.sum_eq_zero]
        · simp [h2c]
        · intro b hb
          have hb2 : b ≠ 2 := fun h => h2nmem (h ▸ hb)
          simp [hb2]
    linarith
  have hsum_scoreA : ∑ p ∈ sol.a.primeFactors, scoreA p = (2 / 3 : ℝ) * (0.1965 * LA) := by
    have hterm : ∀ p ∈ sol.a.primeFactors,
        scoreA p = ((2 / 3 : ℝ) * 0.1965) * (((sol.n * padicValNat p sol.a : ℕ) : ℝ) * Real.log (p : ℝ)) := by
      intro p _; dsimp only [scoreA]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum_a]; ring
  have hsum_scoreB : ∑ p ∈ sol.b.primeFactors, scoreB p = (2 / 3 : ℝ) * (0.1975 * LB) := by
    have hterm : ∀ p ∈ sol.b.primeFactors,
        scoreB p = ((2 / 3 : ℝ) * 0.1975) * (((sol.n * padicValNat p sol.b : ℕ) : ℝ) * Real.log (p : ℝ)) := by
      intro p _; dsimp only [scoreB]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum_b]; ring
  have hdelta_eq : 2 * (2 / 3 : ℝ) * ((sol.n : ℝ) / 2 * Real.log (sol.b : ℝ) +
      (if 2 ∣ sol.c then Real.log 2 else 0)) =
      (2 / 3 : ℝ) * LB + (2 / 3 : ℝ) * (2 * (if 2 ∣ sol.c then Real.log 2 else 0)) := by
    dsimp only [LB]; ring
  have hrhs_lt : (2 / 3 : ℝ) * (Real.log (sol.lamP * sol.lamM) / 2 + 2 * bandThree.len + 4 * theta bandThree) <
      (2 / 3 : ℝ) * (2 * LB + 0.68) := by
    have h1 := sol.log_lamP_mul_lamM_le hn
    have h2 := theta_bandThree_tight
    dsimp only [LB] at h1 ⊢
    nlinarith
  -- Final one-line contradiction: `0.077 * LB < 0.68` vs `LB > 14.553`
  nlinarith

end FLTSol

/-! ### 6. Reduction to `FermatLastTheoremFor n` for `n ≥ 7` -/

/-- Fermat's Last Theorem for every exponent `n ≥ 7`. -/
theorem fermatLastTheoremFor_ge_seven {n : ℕ} (hn : 7 ≤ n) : FermatLastTheoremFor n := by
  intro a b c ha hb hc heq
  set d := Nat.gcd a b
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)
  have hda : d ∣ a := Nat.gcd_dvd_left a b
  have hdb : d ∣ b := Nat.gcd_dvd_right a b
  have hdc_pow : d ^ n ∣ c ^ n := by
    rw [← heq]
    exact dvd_add (pow_dvd_pow_of_dvd hda n) (pow_dvd_pow_of_dvd hdb n)
  have hdc : d ∣ c := (Nat.pow_dvd_pow_iff (by omega : n ≠ 0)).mp hdc_pow
  set a' := a / d
  set b' := b / d
  set c' := c / d
  have ha'_mul : a' * d = a := Nat.div_mul_cancel hda
  have hb'_mul : b' * d = b := Nat.div_mul_cancel hdb
  have hc'_mul : c' * d = c := Nat.div_mul_cancel hdc
  have ha'_pos : 0 < a' := Nat.pos_of_ne_zero fun h0 => ha (by rw [← ha'_mul, h0, zero_mul])
  have hb'_pos : 0 < b' := Nat.pos_of_ne_zero fun h0 => hb (by rw [← hb'_mul, h0, zero_mul])
  have hc'_pos : 0 < c' := Nat.pos_of_ne_zero fun h0 => hc (by rw [← hc'_mul, h0, zero_mul])
  have heq' : a' ^ n + b' ^ n = c' ^ n := by
    have hmul : (a' ^ n + b' ^ n) * d ^ n = c' ^ n * d ^ n := by
      rw [add_mul, ← mul_pow, ← mul_pow, ← mul_pow, ha'_mul, hb'_mul, hc'_mul, heq]
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hd_pos n) hmul
  have hcop_ab : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hcop_ac : Nat.Coprime a' c' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpa : p ∣ a' := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpc : p ∣ c' := hpd.trans (Nat.gcd_dvd_right _ _)
    have hpb_pow : p ∣ b' ^ n := by
      have h1 : p ∣ a' ^ n := hpa.trans (dvd_pow_self a' (by omega))
      have h2 : p ∣ c' ^ n := hpc.trans (dvd_pow_self c' (by omega))
      have h3 : a' ^ n + b' ^ n = c' ^ n := heq'
      exact (Nat.dvd_add_right h1).mp (h3.symm ▸ h2)
    have hpb : p ∣ b' := hp.dvd_of_dvd_pow hpb_pow
    exact hp.not_dvd_one (Nat.dvd_gcd hpa hpb |>.trans (by rw [hcop_ab]))
  have hcop_bc : Nat.Coprime b' c' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpb : p ∣ b' := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpc : p ∣ c' := hpd.trans (Nat.gcd_dvd_right _ _)
    have hpa_pow : p ∣ a' ^ n := by
      have h1 : p ∣ b' ^ n := hpb.trans (dvd_pow_self b' (by omega))
      have h2 : p ∣ c' ^ n := hpc.trans (dvd_pow_self c' (by omega))
      have h3 : a' ^ n + b' ^ n = c' ^ n := heq'
      exact (Nat.dvd_add_left h1).mp (h3.symm ▸ h2)
    have hpa : p ∣ a' := hp.dvd_of_dvd_pow hpa_pow
    exact hp.not_dvd_one (Nat.dvd_gcd hpa hpb |>.trans (by rw [hcop_ab]))
  have hne_ab : a' ≠ b' := by
    intro h
    have h2 : 2 * a' ^ n = c' ^ n := by rw [← h] at heq'; omega
    have ha1 : a' = 1 := by
      have hcop_self : Nat.Coprime a' a' := by rwa [← h] at hcop_ab
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self] at hcop_self
      exact hcop_self
    rw [ha1, one_pow, mul_one] at h2
    have hcases : c' ≤ 1 ∨ 2 ≤ c' := by omega
    rcases hcases with hc1 | hc2
    · have : c' ^ n ≤ 1 ^ n := Nat.pow_le_pow_left hc1 n
      rw [one_pow] at this
      omega
    · have : 2 ^ 7 ≤ c' ^ n :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide) hn) (Nat.pow_le_pow_left hc2 n)
      omega
  have ha'_lt_c' : a' < c' := by
    have h1 : a' ^ n < c' ^ n := by
      have : 0 < b' ^ n := pow_pos hb'_pos n
      omega
    by_contra h
    have h2 : c' ^ n ≤ a' ^ n := Nat.pow_le_pow_left (by omega) n
    omega
  have hb'_lt_c' : b' < c' := by
    have h1 : b' ^ n < c' ^ n := by
      have : 0 < a' ^ n := pow_pos ha'_pos n
      omega
    by_contra h
    have h2 : c' ^ n ≤ b' ^ n := Nat.pow_le_pow_left (by omega) n
    omega
  rcases lt_or_gt_of_ne hne_ab with hab | hba
  · exact FLTSol.flt_ge_seven
      ⟨a', b', c', n, ha'_pos, hab, hb'_lt_c', by omega, hcop_ab, hcop_ac, hcop_bc, heq'⟩ hn
  · exact FLTSol.flt_ge_seven
      ⟨b', a', c', n, hb'_pos, hba, ha'_lt_c', by omega, hcop_ab.symm, hcop_bc, hcop_ac,
        by omega⟩ hn

end FLTBook
