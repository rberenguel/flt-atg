import FLTBook.QuadraticGlobal
import FLTBook.ScoreBounds
import FLTBook.ThetaBounds
import FLTBook.HeightLock
import FLTBook.AbelFive
import Mathlib.NumberTheory.FLT.Basic

/-!
# Chapter 4, Section 4.1: Fermat's Last Theorem for `n = 5`

Proves:
1. `flt_five_c_le`: for any hypothetical coprime positive solution `sol : FLTSol` with `sol.n = 5`,
   the quadratic spectral bound at `bandFive = [1, 49/20)` forces `sol.c ≤ 7414`.
2. `fermatLastTheoremFor_five`: combining `flt_five_c_le` with Abel's finite-range elimination
   `AbelFive.flt_five_of_le` yields `FermatLastTheoremFor 5`.
-/

noncomputable section

namespace FLTBook

open Real MeasureTheory OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

/-! ### 1. Three-piece and proxy two-piece spectral score lower bounds -/

/-- Three-piece interior lower bound on `Flag.psi` for `band = [1, q)`:
    when `0 < F.w`, `u1 = F.d / F.w`, `u2 = (2 * F.c - F.d) / F.w` satisfy `1 ≤ u1 ≤ u2 ≤ q`,
    integrating `w` on `[1, u1]`, `d/u` on `[u1, u2]`, and `2c/u - w` on `[u2, q)` gives
    `F.psi [1, q) ≥ F.w * log (F.d * (2 * F.c - F.d) / (q * F.w ^ 2)) + 2 * F.w - 2 * F.c / q`. -/
private lemma psi_ge_three_piece (F : Flag) (band : Band) (hlo : band.lo = 1)
    (hw : 0 < F.w)
    (hu1_lo : 1 ≤ F.d / F.w)
    (hu2_hi : (2 * F.c - F.d) / F.w ≤ band.hi) :
    F.w * Real.log (F.d * (2 * F.c - F.d) / (band.hi * F.w ^ 2)) +
        2 * F.w - 2 * F.c / band.hi ≤ F.psi band := by
  have hhi : 1 < band.hi := hlo ▸ band.lt
  have hhi_pos : 0 < band.hi := zero_lt_one.trans hhi
  set u1 : ℝ := F.d / F.w
  set u2 : ℝ := (2 * F.c - F.d) / F.w
  have hu1_pos : 0 < u1 := zero_lt_one.trans_le hu1_lo
  have hu1_le_u2 : u1 ≤ u2 := by
    dsimp only [u1, u2]
    exact div_le_div_of_nonneg_right (by linarith [F.d_le]) hw.le
  have hu2_pos : 0 < u2 := hu1_pos.trans_le hu1_le_u2
  have hd_pos : 0 < F.d := by
    have := (le_div_iff₀ hw).mp hu1_lo
    linarith
  have h2cd_pos : 0 < 2 * F.c - F.d := by linarith [F.d_le]
  have ht1_ge : 0 ≤ Real.log u1 := Real.log_nonneg hu1_lo
  have ht1_le_t2 : Real.log u1 ≤ Real.log u2 := Real.log_le_log hu1_pos hu1_le_u2
  have ht2_le_hi : Real.log u2 ≤ Real.log band.hi := Real.log_le_log hu2_pos hu2_hi
  rw [psi_eq_intervalIntegral F band hlo]
  set g : ℝ → ℝ := fun t => min F.w (min (2 * F.c * Real.exp (-t) - F.w) (F.d * Real.exp (-t)))
  have hg_cont : Continuous g := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 (Real.log u2))
        (hg_cont.intervalIntegrable (Real.log u2) (Real.log band.hi)),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 (Real.log u1))
        (hg_cont.intervalIntegrable (Real.log u1) (Real.log u2))]
  -- Piece 1: `[0, log u1]`, integrand ≥ F.w
  have hint1 : F.w * Real.log u1 ≤ ∫ t in (0 : ℝ)..(Real.log u1), g t := by
    have hconst : ∫ _ in (0 : ℝ)..(Real.log u1), F.w = F.w * Real.log u1 := by
      simp [mul_comm]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on ht1_ge
      (continuous_const.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _) fun t ht => ?_
    have hu_lo : 1 ≤ Real.exp t := by rw [← Real.exp_zero, Real.exp_le_exp]; exact ht.1
    have hu_hi : Real.exp t ≤ u1 := by rw [← Real.exp_log hu1_pos, Real.exp_le_exp]; exact ht.2
    have hu_pos : 0 < Real.exp t := Real.exp_pos t
    have hdu : F.w ≤ F.d / Real.exp t := by
      rw [le_div_iff₀ hu_pos]
      have := (le_div_iff₀ hw).mp hu_hi
      nlinarith
    have hcu : F.w ≤ 2 * F.c / Real.exp t - F.w := by
      have h1 : F.d / Real.exp t ≤ F.c / Real.exp t :=
        div_le_div_of_nonneg_right F.d_le hu_pos.le
      have h2 : 2 * F.c / Real.exp t = 2 * (F.c / Real.exp t) := mul_div_assoc 2 F.c _
      linarith
    simpa [g, div_eq_mul_inv, Real.exp_neg] using le_min le_rfl (le_min hcu hdu)
  -- Piece 2: `[log u1, log u2]`, integrand ≥ F.d * exp (-t)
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
    have hu_pos : 0 < Real.exp t := Real.exp_pos t
    have hdu : F.d / Real.exp t ≤ F.w := by
      rw [div_le_iff₀ hu_pos]
      have := (div_le_iff₀ hw).mp hu_lo
      nlinarith
    have hbranch : F.d / Real.exp t ≤ 2 * F.c / Real.exp t - F.w := by
      have h1 : F.w * Real.exp t ≤ 2 * F.c - F.d := by
        have := (le_div_iff₀ hw).mp hu_hi
        nlinarith
      have h2 : (F.d + F.w * Real.exp t) / Real.exp t ≤ (2 * F.c) / Real.exp t :=
        div_le_div_of_nonneg_right (by linarith) hu_pos.le
      rw [add_div, mul_div_cancel_right₀ _ hu_pos.ne'] at h2
      linarith
    simpa [g, h, div_eq_mul_inv, Real.exp_neg] using le_min hdu (le_min hbranch le_rfl)
  -- Piece 3: `[log u2, log q]`, integrand ≥ 2 * F.c * exp (-t) - F.w
  have hint3 : 2 * F.c * (1 / u2 - 1 / band.hi) - F.w * (Real.log band.hi - Real.log u2) ≤
      ∫ t in (Real.log u2)..(Real.log band.hi), g t := by
    set h : ℝ → ℝ := fun t => 2 * F.c * Real.exp (-t) - F.w
    have hh_int : ∫ t in (Real.log u2)..(Real.log band.hi), h t =
        2 * F.c * (1 / u2 - 1 / band.hi) - F.w * (Real.log band.hi - Real.log u2) := by
      have hderiv : ∀ t ∈ Set.uIcc (Real.log u2) (Real.log band.hi),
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
      rw [Real.exp_neg, Real.exp_log hhi_pos, Real.exp_neg, Real.exp_log hu2_pos]
      ring
    rw [← hh_int]
    refine intervalIntegral.integral_mono_on ht2_le_hi
      ((by fun_prop : Continuous h).intervalIntegrable _ _)
      (hg_cont.intervalIntegrable _ _) fun t ht => ?_
    have hu_lo : u2 ≤ Real.exp t := by rw [← Real.exp_log hu2_pos, Real.exp_le_exp]; exact ht.1
    have hu_pos : 0 < Real.exp t := Real.exp_pos t
    have h1 : 2 * F.c - F.d ≤ F.w * Real.exp t := by
      have := (div_le_iff₀ hw).mp hu_lo
      nlinarith
    have hbranch : 2 * F.c / Real.exp t - F.w ≤ F.d / Real.exp t := by
      have h2 : (2 * F.c) / Real.exp t ≤ (F.d + F.w * Real.exp t) / Real.exp t :=
        div_le_div_of_nonneg_right (by linarith) hu_pos.le
      rw [add_div, mul_div_cancel_right₀ _ hu_pos.ne'] at h2
      linarith
    have hdu : F.d / Real.exp t ≤ F.w := by
      rw [div_le_iff₀ hu_pos]
      have := (div_le_iff₀ hw).mp (hu1_le_u2.trans hu_lo)
      nlinarith
    simpa [g, h, div_eq_mul_inv, Real.exp_neg] using
      le_min (hbranch.trans hdu) (le_min le_rfl hbranch)
  -- Combine the three pieces and simplify logarithms
  have hlog_eq : Real.log u1 + Real.log u2 - Real.log band.hi =
      Real.log (F.d * (2 * F.c - F.d) / (band.hi * F.w ^ 2)) := by
    rw [← Real.log_mul hu1_pos.ne' hu2_pos.ne', ← Real.log_div (mul_pos hu1_pos hu2_pos).ne' hhi_pos.ne']
    congr 1
    dsimp only [u1, u2]
    field_simp
  have halg : F.d * (1 / u1 - 1 / u2) + 2 * F.c * (1 / u2 - 1 / band.hi) =
      2 * F.w - 2 * F.c / band.hi := by
    dsimp only [u1, u2]
    field_simp [hd_pos.ne', h2cd_pos.ne', hw.ne', hhi_pos.ne']
    ring
  have hcomb :
      F.w * Real.log (F.d * (2 * F.c - F.d) / (band.hi * F.w ^ 2)) + 2 * F.w - 2 * F.c / band.hi =
      F.w * Real.log u1 + F.d * (1 / u1 - 1 / u2) +
        (2 * F.c * (1 / u2 - 1 / band.hi) - F.w * (Real.log band.hi - Real.log u2)) := by
    rw [← hlog_eq]
    linarith [halg]
  linarith

/-- Optimal three-piece score: when `F.w = exp (-S / 2) * sqrt (F.d * (2 * F.c - F.d) / q)`,
    `F.psi [1, q) - F.w * S ≥ 2 * F.w - 2 * F.c / q`. -/
private lemma psi_sub_fee_three_piece (F : Flag) (band : Band) (hlo : band.lo = 1) (S : ℝ)
    (hd_pos : 0 < F.d)
    (hw_eq : F.w = Real.exp (-S / 2) * Real.sqrt (F.d * (2 * F.c - F.d) / band.hi))
    (hu1_lo : 1 ≤ F.d / F.w)
    (hu2_hi : (2 * F.c - F.d) / F.w ≤ band.hi) :
    2 * F.w - 2 * F.c / band.hi ≤ F.psi band - F.w * S := by
  have hhi : 1 < band.hi := hlo ▸ band.lt
  have hhi_pos : 0 < band.hi := zero_lt_one.trans hhi
  have h2cd_pos : 0 < 2 * F.c - F.d := by linarith [F.d_le]
  have hrad_pos : 0 < F.d * (2 * F.c - F.d) / band.hi := by positivity
  have hw_pos : 0 < F.w := by rw [hw_eq]; positivity
  have hbase := psi_ge_three_piece F band hlo hw_pos hu1_lo hu2_hi
  have hw_sq : F.w ^ 2 = Real.exp (-S) * (F.d * (2 * F.c - F.d) / band.hi) := by
    rw [hw_eq, mul_pow, Real.sq_sqrt hrad_pos.le, ← Real.exp_nat_mul]
    congr 2
    ring
  have harg : F.d * (2 * F.c - F.d) / (band.hi * F.w ^ 2) = Real.exp S := by
    rw [hw_sq]
    have hexp_ne : Real.exp (-S) ≠ 0 := (Real.exp_pos _).ne'
    have h1 : F.d * (2 * F.c - F.d) / (band.hi * (Real.exp (-S) * (F.d * (2 * F.c - F.d) / band.hi))) =
        (Real.exp (-S))⁻¹ := by
      field_simp [hhi_pos.ne', hd_pos.ne', h2cd_pos.ne', hexp_ne]
    rw [h1, ← Real.exp_neg, neg_neg]
  rw [harg, Real.log_exp] at hbase
  linarith

/-- Two-piece `d'/u` score for a lower proxy `d' ≤ F.d` with `F.w = d' * exp (-S)`:
    gives `F.psi [1, q) - F.w * S ≥ d' * (exp (-S) - 1 / q)`. -/
private lemma psi_sub_fee_two_piece_proxy (F : Flag) (band : Band) (hlo : band.lo = 1)
    (d' S : ℝ) (hd'_pos : 0 < d') (hd'_le : d' ≤ F.d)
    (hS_nn : 0 ≤ S) (hexpS_le : Real.exp S ≤ band.hi)
    (hw_eq : F.w = d' * Real.exp (-S))
    (hbranch : d' * Real.exp (-S) * band.hi ≤ 2 * F.c - d') :
    d' * (Real.exp (-S) - 1 / band.hi) ≤ F.psi band - F.w * S := by
  have hhi : 1 < band.hi := hlo ▸ band.lt
  have hhi_pos : 0 < band.hi := zero_lt_one.trans hhi
  have hu0_lo : 1 ≤ Real.exp S := Real.one_le_exp hS_nn
  have h2p := psi_ge_two_piece F band hlo (Real.exp S) d' 0 hu0_lo hexpS_le
    (fun u hu1 hu2 => by
      have hu_pos : 0 < u := zero_lt_one.trans_le hu1
      have hwu : F.w * u ≤ d' := by
        rw [hw_eq]
        calc d' * Real.exp (-S) * u ≤ d' * Real.exp (-S) * Real.exp S :=
              mul_le_mul_of_nonneg_left hu2 (by positivity)
          _ = d' := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have hd'u : F.w ≤ d' / u := (le_div_iff₀ hu_pos).mpr hwu
      have hdu : F.w ≤ F.d / u := hd'u.trans (div_le_div_of_nonneg_right hd'_le hu_pos.le)
      have hcu : F.w ≤ 2 * F.c / u - F.w := by
        have h1 : F.d / u ≤ F.c / u := div_le_div_of_nonneg_right F.d_le hu_pos.le
        have h2 : 2 * F.c / u = 2 * (F.c / u) := mul_div_assoc 2 F.c u
        linarith
      exact le_min le_rfl (le_min hcu hdu))
    (fun u hu1 hu2 => by
      have hu_pos : 0 < u := (zero_lt_one.trans_le hu0_lo).trans_le hu1
      have hd'u_le_w : d' / u ≤ F.w := by
        rw [div_le_iff₀ hu_pos, hw_eq]
        calc d' = d' * Real.exp (-S) * Real.exp S := by
              rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          _ ≤ d' * Real.exp (-S) * u := mul_le_mul_of_nonneg_left hu1 (by positivity)
      have hd'u_le_d : d' / u ≤ F.d / u := div_le_div_of_nonneg_right hd'_le hu_pos.le
      have hbr : d' / u ≤ 2 * F.c / u - F.w := by
        have hwu : F.w * u ≤ 2 * F.c - d' := by
          rw [hw_eq]
          calc d' * Real.exp (-S) * u ≤ d' * Real.exp (-S) * band.hi :=
                mul_le_mul_of_nonneg_left hu2 (by positivity)
            _ ≤ 2 * F.c - d' := hbranch
        have h1 : (d' + F.w * u) / u ≤ (2 * F.c) / u :=
          div_le_div_of_nonneg_right (by linarith) hu_pos.le
        rw [add_div, mul_div_cancel_right₀ _ hu_pos.ne'] at h1
        linarith
      simpa using le_min hd'u_le_w (le_min hbr hd'u_le_d))
  rw [Real.log_exp] at h2p
  have heq : F.w * S + d' * (1 / Real.exp S - 1 / band.hi) - 0 * (Real.log band.hi - S) =
      F.w * S + d' * (Real.exp (-S) - 1 / band.hi) := by
    rw [one_div, ← Real.exp_neg]
    ring
  linarith

/-! ### 2. Certified numerical inequalities for `n = 5` -/

private lemma exp_neg_log_two_div_two : Real.exp (-(Real.log 2 / 2)) = (Real.sqrt 2)⁻¹ := by
  have hsq : Real.exp (Real.log 2 / 2) ^ 2 = Real.sqrt 2 ^ 2 := by
    rw [← Real.exp_nat_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have : (2 : ℕ) * (Real.log 2 / 2) = Real.log 2 := by push_cast; ring
    rw [this, Real.exp_log (by norm_num)]
  have heq : Real.exp (Real.log 2 / 2) = Real.sqrt 2 := by
    have h1 : 0 ≤ Real.exp (Real.log 2 / 2) := (Real.exp_pos _).le
    have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith [sq_nonneg (Real.exp (Real.log 2 / 2) - Real.sqrt 2)]
  rw [Real.exp_neg, heq]

private lemma sqrt_two_lt : Real.sqrt 2 < 1.4142136 := by
  have h : (2 : ℝ) < (1.4142136 : ℝ) ^ 2 := by norm_num
  have h2 := Real.sqrt_lt_sqrt (by norm_num) h
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4142136)] at h2

private lemma sqrt_two_gt : 1.414 < Real.sqrt 2 := by
  have h : (1.414 : ℝ) ^ 2 < 2 := by norm_num
  have h2 := Real.sqrt_lt_sqrt (by norm_num) h
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.414)] at h2

private lemma inv_sqrt_two_gt : 0.70710675 < (Real.sqrt 2)⁻¹ := by
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [← one_div, lt_div_iff₀ hpos]
  nlinarith [sqrt_two_lt]

private lemma inv_sqrt_two_lt : (Real.sqrt 2)⁻¹ < 0.71 := by
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [inv_lt_comm₀ hpos (by norm_num)]
  nlinarith [sqrt_two_gt]

private lemma log_7414_gt : 8.9107 < Real.log 7414 := by
  have hdecomp : (7414 : ℝ) =
      (2 : ℝ) ^ (5 : ℕ) * (3 : ℝ) ^ (2 : ℕ) * (5 : ℝ) ^ (2 : ℕ) * (3707 / 3600) := by
    norm_num
  have hlog_eq : Real.log (7414 : ℝ) =
      5 * Real.log 2 + 2 * Real.log 3 + 2 * Real.log 5 + Real.log (3707 / 3600) := by
    rw [hdecomp, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hfrac : 107 / 3707 ≤ Real.log (3707 / 3600 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3600 / 3707 by norm_num)
    have hinv : Real.log (3707 / 3600 : ℝ) = -Real.log (3600 / 3707 : ℝ) := by
      rw [← Real.log_inv]
      congr 1
      norm_num
    linarith
  rw [hlog_eq]
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]

/-- Tight sensor-fee bound at `bandFive = [1, 49/20)` with tiny `j`-error `1e-8`:
    using only the existing bounds in `ThetaBounds`, `2*log 2 + 1e-8 + 2*len + 4*theta < 0.63525`. -/
private lemma theta_bandFive_tiny_err :
    2 * Real.log 2 + (1 : ℝ) / 10 ^ 8 + 2 * bandFive.len + 4 * theta bandFive < 0.63525 := by
  have hlen : bandFive.len = Real.log (49 / 20) := by
    simp [Band.len, bandFive]
  have hlog_const : Real.log (2 * Real.pi * Real.exp 1) = Real.log 2 + Real.log Real.pi + 1 := by
    rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne',
      Real.log_mul (by norm_num) Real.pi_pos.ne', Real.log_exp]
  have htheta : theta bandFive =
      (1 - Real.eulerMascheroniConstant + (49 / 29) * Real.log (49 / 20) - Real.log (29 / 20)) / 2 -
        (Real.log 2 + Real.log Real.pi + 1) / 2 := by
    simp only [theta, bandFive, hlog_const]
    norm_num
  rw [hlen, htheta]
  linarith [eulerMascheroni_gt, log_49_div_20_lt, log_29_div_20_gt_tight, log_pi_gt]

/-! ### 3. Modular weight definitions and per-prime bounds for `n = 5` -/

private def wcFive (sol : FLTSol) (p : ℕ) : ℝ :=
  let Sc : ℝ := Real.log (sol.lamP / sol.lamM) / 4
  let e2 : ℝ := if p = 2 then 1 else 0
  let m : ℝ := ((sol.n * padicValNat p sol.c : ℕ) : ℝ)
  let c_v : ℝ := (m - 2 * e2) * Real.log (p : ℝ)
  let d_v : ℝ := (m - 2 * e2 - 1) * Real.log (p : ℝ)
  Real.exp (-Sc / 2) * Real.sqrt (d_v * (2 * c_v - d_v) / (49 / 20))

private def waFive (sol : FLTSol) (p : ℕ) : ℝ :=
  let Sa : ℝ := Real.log 2 / 2 + Real.log (sol.lamP / sol.lamM) / 4
  (3 / 5 : ℝ) * (((sol.n * padicValNat p sol.a : ℕ) : ℝ) / 2 * Real.log (p : ℝ)) * Real.exp (-Sa)

private def wbFive (sol : FLTSol) (p : ℕ) : ℝ :=
  let Sb : ℝ := Real.log 2 / 2
  (3 / 5 : ℝ) * (((sol.n * padicValNat p sol.b : ℕ) : ℝ) / 2 * Real.log (p : ℝ)) * Real.exp (-Sb)

private lemma wcFive_nonneg (sol : FLTSol) (p : ℕ) : 0 ≤ wcFive sol p := by
  dsimp only [wcFive]; positivity

private lemma waFive_nonneg (sol : FLTSol) (p : ℕ) : 0 ≤ waFive sol p := by
  dsimp only [waFive]
  by_cases hp0 : p = 0
  · simp [hp0]
  · have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp0)
    positivity

private lemma wbFive_nonneg (sol : FLTSol) (p : ℕ) : 0 ≤ wbFive sol p := by
  dsimp only [wbFive]
  by_cases hp0 : p = 0
  · simp [hp0]
  · have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp0)
    positivity

/-- Lower bound on each `wcFive sol p` term for `p ∈ sol.c.primeFactors`. -/
private lemma wcFive_term_ge (sol : FLTSol) (hn : sol.n = 5)
    (heps_le : Real.log (sol.lamP / sol.lamM) ≤ (1 : ℝ) / 10 ^ 8)
    {p : ℕ} (hp : p ∈ sol.c.primeFactors) :
    3.1 * (padicValNat p sol.c : ℝ) * Real.log (p : ℝ) - (if p = 2 then (1 : ℝ) else 0) ≤
      wcFive sol p := by
  set Sc : ℝ := Real.log (sol.lamP / sol.lamM) / 4
  have hexp_Sc_half_gt : 1 - 1 / (8 * 10 ^ 8 : ℝ) ≤ Real.exp (-Sc / 2) := by
    have h1 := Real.add_one_le_exp (-Sc / 2)
    dsimp only [Sc] at h1 ⊢
    linarith
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hprime⟩
  have hpc : p ∣ sol.c := Nat.dvd_of_mem_primeFactors hp
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hprime.one_lt)
  have hvc : 1 ≤ padicValNat p sol.c := one_le_padicValNat_of_dvd sol.hc_pos.ne' hpc
  set m : ℝ := ((sol.n * padicValNat p sol.c : ℕ) : ℝ)
  have hm_eq : m = 5 * (padicValNat p sol.c : ℝ) := by
    dsimp only [m]; rw [hn, Nat.cast_mul, Nat.cast_ofNat]
  have hm5 : (5 : ℝ) ≤ m := by
    have hvc_r : (1 : ℝ) ≤ (padicValNat p sol.c : ℝ) := by exact_mod_cast hvc
    linarith
  change _ ≤ Real.exp (-Sc / 2) * Real.sqrt
    (((m - 2 * (if p = 2 then (1 : ℝ) else 0) - 1) * Real.log (p : ℝ)) *
      (2 * ((m - 2 * (if p = 2 then (1 : ℝ) else 0)) * Real.log (p : ℝ)) -
        (m - 2 * (if p = 2 then (1 : ℝ) else 0) - 1) * Real.log (p : ℝ)) / (49 / 20))
  by_cases hp2 : p = 2
  · subst hp2
    simp only [↓reduceIte, mul_one]
    have hrad : ((m - 11 / 5) * Real.log (2 : ℝ)) ^ 2 * (20 / 49 : ℝ) ≤
        ((m - 2 - 1) * Real.log (2 : ℝ)) *
          (2 * ((m - 2) * Real.log (2 : ℝ)) - (m - 2 - 1) * Real.log (2 : ℝ)) / (49 / 20) := by
      have h1 : (m - 11 / 5) ^ 2 ≤ (m - 3) * (m - 1) := by nlinarith
      have h2 : ((m - 11 / 5) * Real.log (2 : ℝ)) ^ 2 * (20 / 49 : ℝ) =
          (m - 11 / 5) ^ 2 * ((Real.log (2 : ℝ)) ^ 2 * (20 / 49 : ℝ)) := by ring
      have h3 : ((m - 2 - 1) * Real.log (2 : ℝ)) *
          (2 * ((m - 2) * Real.log (2 : ℝ)) - (m - 2 - 1) * Real.log (2 : ℝ)) / (49 / 20) =
          ((m - 3) * (m - 1)) * ((Real.log (2 : ℝ)) ^ 2 * (20 / 49 : ℝ)) := by ring
      rw [h2, h3]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hsq_pos : 0 ≤ (m - 11 / 5) * Real.log (2 : ℝ) := mul_nonneg (by linarith) hlp.le
    have hsqrt_ge : (m - 11 / 5) * Real.log (2 : ℝ) * Real.sqrt (20 / 49 : ℝ) ≤
        Real.sqrt (((m - 2 - 1) * Real.log (2 : ℝ)) *
          (2 * ((m - 2) * Real.log (2 : ℝ)) - (m - 2 - 1) * Real.log (2 : ℝ)) / (49 / 20)) := by
      have h1 := Real.sqrt_le_sqrt hrad
      rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsq_pos] at h1
    have hsqrt_const : (0.63 : ℝ) ≤ Real.sqrt (20 / 49 : ℝ) := by
      have h : (0.63 : ℝ) ^ 2 ≤ 20 / 49 := by norm_num
      have h2 := Real.sqrt_le_sqrt h
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.63)] at h2
    have h1 : (0.62 : ℝ) ≤ Real.exp (-Sc / 2) * Real.sqrt (20 / 49 : ℝ) := by nlinarith
    have h2 : Real.exp (-Sc / 2) * ((m - 11 / 5) * Real.log (2 : ℝ) * Real.sqrt (20 / 49 : ℝ)) ≤
        Real.exp (-Sc / 2) * Real.sqrt (((m - 2 - 1) * Real.log (2 : ℝ)) *
          (2 * ((m - 2) * Real.log (2 : ℝ)) - (m - 2 - 1) * Real.log (2 : ℝ)) / (49 / 20)) :=
      mul_le_mul_of_nonneg_left hsqrt_ge (Real.exp_pos _).le
    have h3 : 0.62 * ((m - 11 / 5) * Real.log (2 : ℝ)) ≤
        Real.exp (-Sc / 2) * ((m - 11 / 5) * Real.log (2 : ℝ) * Real.sqrt (20 / 49 : ℝ)) := by
      nlinarith
    have hlog2 : Real.log (2 : ℝ) < 0.7 := by linarith [Real.log_two_lt_d9]
    have h4 : 0.62 * m * Real.log (2 : ℝ) - 1 ≤ 0.62 * ((m - 11 / 5) * Real.log (2 : ℝ)) := by
      nlinarith
    have h5 : 3.1 * (padicValNat 2 sol.c : ℝ) * Real.log (2 : ℝ) = 0.62 * m * Real.log (2 : ℝ) := by
      rw [hm_eq]; ring
    have hcast2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [hcast2]
    linarith
  · simp only [hp2, ↓reduceIte, mul_zero, sub_zero]
    have hrad : (m * Real.log (p : ℝ)) ^ 2 * (96 / 245 : ℝ) ≤
        ((m - 1) * Real.log (p : ℝ)) *
          (2 * (m * Real.log (p : ℝ)) - (m - 1) * Real.log (p : ℝ)) / (49 / 20) := by
      have h1 : (24 / 25 : ℝ) * m ^ 2 ≤ (m - 1) * (m + 1) := by nlinarith
      have h2 : (m * Real.log (p : ℝ)) ^ 2 * (96 / 245 : ℝ) =
          ((24 / 25 : ℝ) * m ^ 2) * ((Real.log (p : ℝ)) ^ 2 * (20 / 49 : ℝ)) := by ring
      have h3 : ((m - 1) * Real.log (p : ℝ)) *
          (2 * (m * Real.log (p : ℝ)) - (m - 1) * Real.log (p : ℝ)) / (49 / 20) =
          ((m - 1) * (m + 1)) * ((Real.log (p : ℝ)) ^ 2 * (20 / 49 : ℝ)) := by ring
      rw [h2, h3]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hsq_pos : 0 ≤ m * Real.log (p : ℝ) := mul_nonneg (by linarith) hlp.le
    have hsqrt_ge : m * Real.log (p : ℝ) * Real.sqrt (96 / 245 : ℝ) ≤
        Real.sqrt (((m - 1) * Real.log (p : ℝ)) *
          (2 * (m * Real.log (p : ℝ)) - (m - 1) * Real.log (p : ℝ)) / (49 / 20)) := by
      have h1 := Real.sqrt_le_sqrt hrad
      rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsq_pos] at h1
    have hsqrt_const : (0.625 : ℝ) ≤ Real.sqrt (96 / 245 : ℝ) := by
      have h : (0.625 : ℝ) ^ 2 ≤ 96 / 245 := by norm_num
      have h2 := Real.sqrt_le_sqrt h
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.625)] at h2
    have h1 : (0.62 : ℝ) ≤ Real.exp (-Sc / 2) * Real.sqrt (96 / 245 : ℝ) := by nlinarith
    have h2 : Real.exp (-Sc / 2) * (m * Real.log (p : ℝ) * Real.sqrt (96 / 245 : ℝ)) ≤
        Real.exp (-Sc / 2) * Real.sqrt (((m - 1) * Real.log (p : ℝ)) *
          (2 * (m * Real.log (p : ℝ)) - (m - 1) * Real.log (p : ℝ)) / (49 / 20)) :=
      mul_le_mul_of_nonneg_left hsqrt_ge (Real.exp_pos _).le
    have h3 : 0.62 * (m * Real.log (p : ℝ)) ≤
        Real.exp (-Sc / 2) * (m * Real.log (p : ℝ) * Real.sqrt (96 / 245 : ℝ)) := by
      nlinarith
    have h4 : 3.1 * (padicValNat p sol.c : ℝ) * Real.log (p : ℝ) = 0.62 * (m * Real.log (p : ℝ)) := by
      rw [hm_eq]; ring
    linarith

/-- Pure real-number score bound for `p = 2 ∣ c` (`m ≥ 5`). -/
private lemma scoreC_two_arith {m Sc lp : ℝ} (hm5 : 5 ≤ m) (hlp : 0 < lp)
    (hexp_Sc_half_gt : 1 - 1 / (8 * 10 ^ 8 : ℝ) ≤ Real.exp (-Sc / 2)) :
    (29 / 49 : ℝ) * (0.73603 * m - 2) * lp ≤
      2 * (Real.exp (-Sc / 2) * Real.sqrt
        (((m - 2 - 1) * lp) * (2 * ((m - 2) * lp) - (m - 2 - 1) * lp) / (49 / 20))) -
      2 * ((m - 2) * lp) / (49 / 20) := by
  set t : ℝ := m - 2
  have ht3 : 3 ≤ t := by dsimp only [t]; linarith
  have hrad : ((t - 1 / 5) * lp) ^ 2 * (20 / 49 : ℝ) ≤
      ((m - 2 - 1) * lp) * (2 * ((m - 2) * lp) - (m - 2 - 1) * lp) / (49 / 20) := by
    have h1 : (t - 1 / 5) ^ 2 ≤ (t - 1) * (t + 1) := by nlinarith
    have h2 : ((t - 1 / 5) * lp) ^ 2 * (20 / 49 : ℝ) =
        (t - 1 / 5) ^ 2 * (lp ^ 2 * (20 / 49 : ℝ)) := by ring
    have h3 : ((m - 2 - 1) * lp) * (2 * ((m - 2) * lp) - (m - 2 - 1) * lp) / (49 / 20) =
        ((t - 1) * (t + 1)) * (lp ^ 2 * (20 / 49 : ℝ)) := by
      dsimp only [t]; ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hsq_pos : 0 ≤ (t - 1 / 5) * lp := mul_nonneg (by linarith) hlp.le
  have hsqrt_ge : (t - 1 / 5) * lp * Real.sqrt (20 / 49 : ℝ) ≤
      Real.sqrt (((m - 2 - 1) * lp) * (2 * ((m - 2) * lp) - (m - 2 - 1) * lp) / (49 / 20)) := by
    have h1 := Real.sqrt_le_sqrt hrad
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsq_pos] at h1
  have hsqrt_const : (1.565247 / (49 / 20) : ℝ) ≤ Real.sqrt (20 / 49 : ℝ) := by
    have h : (1.565247 / (49 / 20) : ℝ) ^ 2 ≤ 20 / 49 := by norm_num
    have h2 := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.565247 / (49 / 20))] at h2
  have hcoeff : (1.565246 / (49 / 20) : ℝ) ≤ Real.exp (-Sc / 2) * Real.sqrt (20 / 49 : ℝ) := by
    nlinarith
  have h1 : Real.exp (-Sc / 2) * ((t - 1 / 5) * lp * Real.sqrt (20 / 49 : ℝ)) ≤
      Real.exp (-Sc / 2) * Real.sqrt
        (((m - 2 - 1) * lp) * (2 * ((m - 2) * lp) - (m - 2 - 1) * lp) / (49 / 20)) :=
    mul_le_mul_of_nonneg_left hsqrt_ge (Real.exp_pos _).le
  have h2 : (1.565246 / (49 / 20) : ℝ) * ((t - 1 / 5) * lp) ≤
      Real.exp (-Sc / 2) * ((t - 1 / 5) * lp * Real.sqrt (20 / 49 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hcoeff hsq_pos
    linarith
  have hlin : (29 / 49 : ℝ) * (0.73603 * (t + 2) - 2) ≤
      2 * (1.565246 / (49 / 20) : ℝ) * (t - 1 / 5) - 2 * t / (49 / 20) := by linarith
  have hstep2 := mul_le_mul_of_nonneg_right hlin hlp.le
  have hmt : m = t + 2 := by dsimp only [t]; ring
  rw [hmt]
  dsimp only [t] at h1 h2 hstep2 ⊢
  linarith

/-- Pure real-number score bound for odd `p ∣ c` (`m ≥ 5`). -/
private lemma scoreC_odd_arith {m Sc lp : ℝ} (hm5 : 5 ≤ m) (hlp : 0 < lp)
    (hexp_Sc_half_gt : 1 - 1 / (8 * 10 ^ 8 : ℝ) ≤ Real.exp (-Sc / 2)) :
    (29 / 49 : ℝ) * 0.73603 * m * lp ≤
      2 * (Real.exp (-Sc / 2) * Real.sqrt
        (((m - 1) * lp) * (2 * (m * lp) - (m - 1) * lp) / (49 / 20))) -
      2 * (m * lp) / (49 / 20) := by
  have hrad : (m * lp) ^ 2 * (96 / 245 : ℝ) ≤
      ((m - 1) * lp) * (2 * (m * lp) - (m - 1) * lp) / (49 / 20) := by
    have h1 : (24 / 25 : ℝ) * m ^ 2 ≤ (m - 1) * (m + 1) := by nlinarith
    have h2 : (m * lp) ^ 2 * (96 / 245 : ℝ) =
        ((24 / 25 : ℝ) * m ^ 2) * (lp ^ 2 * (20 / 49 : ℝ)) := by ring
    have h3 : ((m - 1) * lp) * (2 * (m * lp) - (m - 1) * lp) / (49 / 20) =
        ((m - 1) * (m + 1)) * (lp ^ 2 * (20 / 49 : ℝ)) := by ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hsq_pos : 0 ≤ m * lp := mul_nonneg (by linarith) hlp.le
  have hsqrt_ge : m * lp * Real.sqrt (96 / 245 : ℝ) ≤
      Real.sqrt (((m - 1) * lp) * (2 * (m * lp) - (m - 1) * lp) / (49 / 20)) := by
    have h1 := Real.sqrt_le_sqrt hrad
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsq_pos] at h1
  have hsqrt_const : (1.533623 / (49 / 20) : ℝ) ≤ Real.sqrt (96 / 245 : ℝ) := by
    have h : (1.533623 / (49 / 20) : ℝ) ^ 2 ≤ 96 / 245 := by norm_num
    have h2 := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.533623 / (49 / 20))] at h2
  have hcoeff : (1.533622 / (49 / 20) : ℝ) ≤ Real.exp (-Sc / 2) * Real.sqrt (96 / 245 : ℝ) := by
    nlinarith
  have h1 : Real.exp (-Sc / 2) * (m * lp * Real.sqrt (96 / 245 : ℝ)) ≤
      Real.exp (-Sc / 2) * Real.sqrt
        (((m - 1) * lp) * (2 * (m * lp) - (m - 1) * lp) / (49 / 20)) :=
    mul_le_mul_of_nonneg_left hsqrt_ge (Real.exp_pos _).le
  have h2 : (1.533622 / (49 / 20) : ℝ) * (m * lp) ≤
      Real.exp (-Sc / 2) * (m * lp * Real.sqrt (96 / 245 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hcoeff hsq_pos
    linarith
  have hlin : (29 / 49 : ℝ) * 0.73603 ≤
      2 * (1.533622 / (49 / 20) : ℝ) - 2 / (49 / 20) := by norm_num
  have hstep2 := mul_le_mul_of_nonneg_right hlin hsq_pos
  linarith

/-- Per-prime score lower bound at `p ∣ sol.c`. -/
private lemma scoreC_five_le (sol : FLTSol) (hn : sol.n = 5)
    (heps_le : Real.log (sol.lamP / sol.lamM) ≤ (1 : ℝ) / 10 ^ 8)
    {p : ℕ} (hp : p ∈ sol.c.primeFactors) {v : FinPlace sol.K} (hv : v ∈ pPlaces sol.K p) :
    (if p = 2 then
      (29 / 49 : ℝ) * (0.73603 * ((5 * padicValNat p sol.c : ℕ) : ℝ) - 2) * Real.log 2
    else
      (29 / 49 : ℝ) * 0.73603 * ((5 * padicValNat p sol.c : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
      (sol.flagOf (wcFive sol) (waFive sol) (wbFive sol)
        (wcFive_nonneg sol) (waFive_nonneg sol) (wbFive_nonneg sol) v).psi bandFive -
        wcFive sol p * (Real.log (sol.lamP / sol.lamM) / 4) := by
  set Sc : ℝ := Real.log (sol.lamP / sol.lamM) / 4
  have heps_pos : 0 < Real.log (sol.lamP / sol.lamM) := sol.log_lamP_div_lamM_bound.1
  have hSc_pos : 0 < Sc := by positivity
  have hexp_Sc_half_gt : 1 - 1 / (8 * 10 ^ 8 : ℝ) ≤ Real.exp (-Sc / 2) := by
    have h1 := Real.add_one_le_exp (-Sc / 2)
    dsimp only [Sc] at h1 ⊢
    linarith
  have hvp : v.resPrime.val = p := mem_pPlaces.mp hv
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hprime⟩
  have hpc : p ∣ sol.c := Nat.dvd_of_mem_primeFactors hp
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hprime.one_lt)
  have hvc : 1 ≤ padicValNat p sol.c := one_le_padicValNat_of_dvd sol.hc_pos.ne' hpc
  set m : ℝ := ((sol.n * padicValNat p sol.c : ℕ) : ℝ)
  have hm_eq : m = ((5 * padicValNat p sol.c : ℕ) : ℝ) := by dsimp only [m]; rw [hn]
  have hm5 : (5 : ℝ) ≤ m := by
    have : 5 ≤ sol.n * padicValNat p sol.c := by rw [hn]; nlinarith
    dsimp only [m]; exact_mod_cast this
  set F : Flag := sol.flagOf (wcFive sol) (waFive sol) (wbFive sol)
    (wcFive_nonneg sol) (waFive_nonneg sol) (wbFive_nonneg sol) v
  set e2 : ℝ := if p = 2 then 1 else 0
  have hFw : F.w = wcFive sol p := by
    dsimp only [F, FLTSol.flagOf]; simp only [hvp, hpc, ↓reduceDIte]; split_ifs <;> rfl
  have hFc : F.c = (m - 2 * e2) * Real.log (p : ℝ) := by
    dsimp only [F, FLTSol.flagOf, e2]; simp only [hvp, hpc, ↓reduceDIte]; split_ifs <;> rfl
  have hFd : F.d = (m - 2 * e2 - 1) * Real.log (p : ℝ) := by
    dsimp only [F, FLTSol.flagOf, e2]; simp only [hvp, hpc, ↓reduceDIte]; split_ifs <;> rfl
  have he2_le : e2 ≤ 1 := by dsimp only [e2]; split_ifs <;> norm_num
  have hFd_pos : 0 < F.d := by rw [hFd]; exact mul_pos (by linarith) hlp
  have h2cd_pos : 0 < 2 * F.c - F.d := by linarith [F.d_le]
  have hq_eq : bandFive.hi = 49 / 20 := rfl
  have hFw_eq : F.w = Real.exp (-Sc / 2) * Real.sqrt (F.d * (2 * F.c - F.d) / bandFive.hi) := by
    rw [hFw, hFc, hFd, hq_eq]; rfl
  have hFw_pos : 0 < F.w := by rw [hFw_eq, hq_eq]; positivity
  have hd_ge_23 : 2 * F.c ≤ 3 * F.d := by
    rw [hFc, hFd]
    have : 2 * (m - 2 * e2) ≤ 3 * (m - 2 * e2 - 1) := by linarith
    nlinarith
  have hu1_lo : 1 ≤ F.d / F.w := by
    rw [one_le_div hFw_pos]
    have hsq : F.w ^ 2 ≤ F.d ^ 2 := by
      rw [hFw_eq, mul_pow, Real.sq_sqrt (by rw [hq_eq]; positivity), hq_eq]
      have hexp_sq : Real.exp (-Sc / 2) ^ 2 ≤ 1 := by
        have h1 : Real.exp (-Sc / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        nlinarith [Real.exp_pos (-Sc / 2)]
      have hfrac : F.d * (2 * F.c - F.d) / (49 / 20) ≤ F.d ^ 2 := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 49 / 20)]
        nlinarith
      nlinarith [sq_nonneg F.d]
    nlinarith
  have hu2_hi : (2 * F.c - F.d) / F.w ≤ bandFive.hi := by
    rw [div_le_iff₀ hFw_pos]
    have hsq : (2 * F.c - F.d) ^ 2 ≤ (bandFive.hi * F.w) ^ 2 := by
      rw [mul_pow, hFw_eq, mul_pow, Real.sq_sqrt (by rw [hq_eq]; positivity), hq_eq]
      have h1 : Real.exp (-Sc / 2) ^ 2 * ((49 / 20 : ℝ) * (F.d * (2 * F.c - F.d))) =
          (49 / 20 : ℝ) ^ 2 * (Real.exp (-Sc / 2) ^ 2 * (F.d * (2 * F.c - F.d) / (49 / 20))) := by ring
      rw [← h1]
      have hexp_sq : (0.99 : ℝ) ≤ Real.exp (-Sc / 2) ^ 2 := by nlinarith
      have h2 : 2 * F.c - F.d ≤ 2 * F.d := by linarith
      have h3 : (2 * F.c - F.d) ^ 2 ≤ 2 * (F.d * (2 * F.c - F.d)) := by nlinarith
      nlinarith
    have hhi_pos : 0 < bandFive.hi := by rw [hq_eq]; norm_num
    have hprod_pos : 0 < bandFive.hi * F.w := mul_pos hhi_pos hFw_pos
    nlinarith [hsq, hprod_pos, h2cd_pos]
  have h3p := psi_sub_fee_three_piece F bandFive rfl Sc hFd_pos hFw_eq hu1_lo hu2_hi
  rw [hFw] at h3p
  refine le_trans ?_ h3p
  rw [← hFw, hFw_eq, hFc, hFd, hq_eq]
  by_cases hp2 : p = 2
  · subst hp2
    dsimp only [e2]
    simp only [↓reduceIte, mul_one]
    rw [← hm_eq]
    have hcast2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [hcast2]
    exact scoreC_two_arith hm5 (by rwa [hcast2] at hlp) hexp_Sc_half_gt
  · dsimp only [e2]
    simp only [hp2, ↓reduceIte, mul_zero, sub_zero]
    rw [← hm_eq]
    exact scoreC_odd_arith hm5 hlp hexp_Sc_half_gt

/-- Per-prime score lower bound at `p ∣ sol.a`. -/
private lemma scoreA_five_le (sol : FLTSol) (hn : sol.n = 5)
    (heps_le : Real.log (sol.lamP / sol.lamM) ≤ (1 : ℝ) / 10 ^ 8)
    {p : ℕ} (hp : p ∈ sol.a.primeFactors) {v : FinPlace sol.K} (hv : v ∈ pPlaces sol.K p) :
    (29 / 49 : ℝ) * (0.303066 / 2) * ((5 * padicValNat p sol.a : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      (sol.flagOf (wcFive sol) (waFive sol) (wbFive sol)
        (wcFive_nonneg sol) (waFive_nonneg sol) (wbFive_nonneg sol) v).psi bandFive -
        waFive sol p * (Real.log 2 / 2 + Real.log (sol.lamP / sol.lamM) / 4) := by
  set Sc : ℝ := Real.log (sol.lamP / sol.lamM) / 4
  set Sa : ℝ := Real.log 2 / 2 + Real.log (sol.lamP / sol.lamM) / 4
  have heps_pos : 0 < Real.log (sol.lamP / sol.lamM) := sol.log_lamP_div_lamM_bound.1
  have hSc_pos : 0 < Sc := by positivity
  have hexp_Sc_gt : 1 - 1 / (4 * 10 ^ 8 : ℝ) ≤ Real.exp (-Sc) := by
    have h1 := Real.add_one_le_exp (-Sc)
    dsimp only [Sc] at h1 ⊢
    linarith
  have hexp_Sc_le : Real.exp (-Sc) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp_Sc_pos_lt : Real.exp Sc ≤ 1.01 := by
    have h1 : Real.exp (-Sc) * Real.exp Sc = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hpos : 0 < Real.exp Sc := Real.exp_pos Sc
    nlinarith
  have hexp_Sa_eq : Real.exp (-Sa) = (Real.sqrt 2)⁻¹ * Real.exp (-Sc) := by
    have : -Sa = -(Real.log 2 / 2) + -Sc := by dsimp only [Sa, Sc]; ring
    rw [this, Real.exp_add, exp_neg_log_two_div_two]
  have hvp : v.resPrime.val = p := mem_pPlaces.mp hv
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hprime⟩
  have hpa : p ∣ sol.a := Nat.dvd_of_mem_primeFactors hp
  have hpc : ¬ p ∣ sol.c := fun h =>
    hprime.not_dvd_one (Nat.dvd_gcd hpa h |>.trans (by rw [sol.hcop_ac]))
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hprime.one_lt)
  have hva : 1 ≤ padicValNat p sol.a := one_le_padicValNat_of_dvd sol.ha.ne' hpa
  set m : ℝ := ((sol.n * padicValNat p sol.a : ℕ) : ℝ)
  have hm_eq : m = ((5 * padicValNat p sol.a : ℕ) : ℝ) := by dsimp only [m]; rw [hn]
  have hm5 : (5 : ℝ) ≤ m := by
    have : 5 ≤ sol.n * padicValNat p sol.a := by rw [hn]; nlinarith
    dsimp only [m]; exact_mod_cast this
  set F : Flag := sol.flagOf (wcFive sol) (waFive sol) (wbFive sol)
    (wcFive_nonneg sol) (waFive_nonneg sol) (wbFive_nonneg sol) v
  have hFw : F.w = waFive sol p := by
    dsimp only [F, FLTSol.flagOf]; simp only [hvp, hpc, hpa, ↓reduceDIte]; rfl
  have hFc : F.c = (m / 2) * Real.log (p : ℝ) := by
    dsimp only [F, FLTSol.flagOf]; simp only [hvp, hpc, hpa, ↓reduceDIte]; rfl
  have hFd : F.d = (m / 2 - 1) * Real.log (p : ℝ) := by
    dsimp only [F, FLTSol.flagOf]; simp only [hvp, hpc, hpa, ↓reduceDIte]; rfl
  set d' : ℝ := (3 / 5 : ℝ) * F.c
  have hFc_pos : 0 < F.c := by rw [hFc]; positivity
  have hd'_pos : 0 < d' := by dsimp only [d']; positivity
  have hd'_le : d' ≤ F.d := by
    dsimp only [d']; rw [hFc, hFd]; nlinarith
  have hSa_nn : 0 ≤ Sa := by
    dsimp only [Sa]; have : 0 < Real.log 2 := Real.log_pos (by norm_num); linarith
  have hq_eq : bandFive.hi = 49 / 20 := rfl
  have hexpSa_le : Real.exp Sa ≤ bandFive.hi := by
    have h1 : Real.exp Sa = Real.sqrt 2 * Real.exp Sc := by
      have hmul : Real.exp (-Sa) * (Real.sqrt 2 * Real.exp Sc) = 1 := by
        rw [hexp_Sa_eq]
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        calc (Real.sqrt 2)⁻¹ * Real.exp (-Sc) * (Real.sqrt 2 * Real.exp Sc)
            = ((Real.sqrt 2)⁻¹ * Real.sqrt 2) * (Real.exp (-Sc) * Real.exp Sc) := by ring
          _ = 1 * 1 := by rw [inv_mul_cancel₀ hs2, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
          _ = 1 := mul_one 1
      have h2 : Real.exp (-Sa) * Real.exp Sa = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact mul_left_cancel₀ (Real.exp_pos (-Sa)).ne' (h2.trans hmul.symm)
    rw [h1, hq_eq]
    nlinarith [sqrt_two_lt, Real.exp_pos Sc]
  have hFw_eq : F.w = d' * Real.exp (-Sa) := by
    rw [hFw, show d' = (3 / 5 : ℝ) * ((m / 2) * Real.log (p : ℝ)) by dsimp only [d']; rw [hFc]]; rfl
  have hbranch : d' * Real.exp (-Sa) * bandFive.hi ≤ 2 * F.c - d' := by
    rw [hq_eq]
    have hexp_le : Real.exp (-Sa) ≤ 0.71 := by
      rw [hexp_Sa_eq]
      nlinarith [inv_sqrt_two_lt, Real.exp_pos (-Sc)]
    dsimp only [d']
    nlinarith
  have h2p := psi_sub_fee_two_piece_proxy F bandFive rfl d' Sa hd'_pos hd'_le
    hSa_nn hexpSa_le hFw_eq hbranch
  rw [hFw] at h2p
  refine le_trans ?_ h2p
  rw [hq_eq]
  have hexp_gt : 0.7071067 < Real.exp (-Sa) := by
    rw [hexp_Sa_eq]
    nlinarith [inv_sqrt_two_gt, hexp_Sc_gt]
  have hstep : (29 / 49 : ℝ) * 0.303066 * F.c ≤ d' * (Real.exp (-Sa) - 1 / (49 / 20)) := by
    dsimp only [d']; nlinarith
  rw [hFc, hm_eq] at hstep
  linarith

/-- Per-prime score lower bound at `p ∣ sol.b`. -/
private lemma scoreB_five_le (sol : FLTSol) (hn : sol.n = 5)
    {p : ℕ} (hp : p ∈ sol.b.primeFactors) {v : FinPlace sol.K} (hv : v ∈ pPlaces sol.K p) :
    (29 / 49 : ℝ) * (0.303066 / 2) * ((5 * padicValNat p sol.b : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      (sol.flagOf (wcFive sol) (waFive sol) (wbFive sol)
        (wcFive_nonneg sol) (waFive_nonneg sol) (wbFive_nonneg sol) v).psi bandFive -
        wbFive sol p * (Real.log 2 / 2) := by
  set Sb : ℝ := Real.log 2 / 2
  have hexp_Sb_eq : Real.exp (-Sb) = (Real.sqrt 2)⁻¹ := exp_neg_log_two_div_two
  have hvp : v.resPrime.val = p := mem_pPlaces.mp hv
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hprime⟩
  have hpb : p ∣ sol.b := Nat.dvd_of_mem_primeFactors hp
  have hpc : ¬ p ∣ sol.c := fun h =>
    hprime.not_dvd_one (Nat.dvd_gcd hpb h |>.trans (by rw [sol.hcop_bc]))
  have hpa : ¬ p ∣ sol.a := fun h =>
    hprime.not_dvd_one (Nat.dvd_gcd h hpb |>.trans (by rw [sol.hcop_ab]))
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hprime.one_lt)
  have hvb : 1 ≤ padicValNat p sol.b := one_le_padicValNat_of_dvd sol.hb_pos.ne' hpb
  set m : ℝ := ((sol.n * padicValNat p sol.b : ℕ) : ℝ)
  have hm_eq : m = ((5 * padicValNat p sol.b : ℕ) : ℝ) := by dsimp only [m]; rw [hn]
  have hm5 : (5 : ℝ) ≤ m := by
    have : 5 ≤ sol.n * padicValNat p sol.b := by rw [hn]; nlinarith
    dsimp only [m]; exact_mod_cast this
  set F : Flag := sol.flagOf (wcFive sol) (waFive sol) (wbFive sol)
    (wcFive_nonneg sol) (waFive_nonneg sol) (wbFive_nonneg sol) v
  have hFw : F.w = wbFive sol p := by
    dsimp only [F, FLTSol.flagOf]; simp only [hvp, hpc, hpa, hpb, ↓reduceDIte]; rfl
  have hFc : F.c = (m / 2) * Real.log (p : ℝ) := by
    dsimp only [F, FLTSol.flagOf]; simp only [hvp, hpc, hpa, hpb, ↓reduceDIte]; rfl
  have hFd : F.d = (m / 2 - 1) * Real.log (p : ℝ) := by
    dsimp only [F, FLTSol.flagOf]; simp only [hvp, hpc, hpa, hpb, ↓reduceDIte]; rfl
  set d' : ℝ := (3 / 5 : ℝ) * F.c
  have hFc_pos : 0 < F.c := by rw [hFc]; positivity
  have hd'_pos : 0 < d' := by dsimp only [d']; positivity
  have hd'_le : d' ≤ F.d := by
    dsimp only [d']; rw [hFc, hFd]; nlinarith
  have hSb_nn : 0 ≤ Sb := by
    dsimp only [Sb]; have : 0 < Real.log 2 := Real.log_pos (by norm_num); linarith
  have hq_eq : bandFive.hi = 49 / 20 := rfl
  have hexpSb_le : Real.exp Sb ≤ bandFive.hi := by
    have h1 : Real.exp Sb = Real.sqrt 2 := by
      have hmul : Real.exp (-Sb) * Real.sqrt 2 = 1 := by
        rw [hexp_Sb_eq, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne']
      have h2 : Real.exp (-Sb) * Real.exp Sb = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact mul_left_cancel₀ (Real.exp_pos (-Sb)).ne' (h2.trans hmul.symm)
    rw [h1, hq_eq]
    linarith [sqrt_two_lt]
  have hFw_eq : F.w = d' * Real.exp (-Sb) := by
    rw [hFw, show d' = (3 / 5 : ℝ) * ((m / 2) * Real.log (p : ℝ)) by dsimp only [d']; rw [hFc]]; rfl
  have hbranch : d' * Real.exp (-Sb) * bandFive.hi ≤ 2 * F.c - d' := by
    rw [hq_eq, hexp_Sb_eq]
    dsimp only [d']
    nlinarith [inv_sqrt_two_lt]
  have h2p := psi_sub_fee_two_piece_proxy F bandFive rfl d' Sb hd'_pos hd'_le
    hSb_nn hexpSb_le hFw_eq hbranch
  rw [hFw] at h2p
  refine le_trans ?_ h2p
  rw [hq_eq, hexp_Sb_eq]
  have hstep : (29 / 49 : ℝ) * 0.303066 * F.c ≤ d' * ((Real.sqrt 2)⁻¹ - 1 / (49 / 20)) := by
    dsimp only [d']; nlinarith [inv_sqrt_two_gt]
  rw [hFc, hm_eq] at hstep
  linarith

/-! ### 4. Step 1: Quadratic ATG forces `sol.c ≤ 7414` for `n = 5` -/

/-- Chapter 4, Step 1 of Theorem 4.1:
    Any hypothetical coprime positive solution `sol : FLTSol` with `sol.n = 5` satisfies `sol.c ≤ 7414`. -/
theorem flt_five_c_le (sol : FLTSol) (hn : sol.n = 5) : sol.c ≤ 7414 := by
  by_contra hlt
  have hc_ge : 7415 ≤ sol.c := by omega
  -- 1. Size bounds on `b^5`, `lamP / lamM`, and `log (lamP * lamM) / 2`
  have hbn_gt : 10 ^ 19 < sol.b ^ 5 := by
    have ha_lt_b : sol.a ^ 5 < sol.b ^ 5 := Nat.pow_lt_pow_left sol.hab (by omega)
    have hc_pow : 7415 ^ 5 ≤ sol.c ^ 5 := Nat.pow_le_pow_left hc_ge 5
    have heq5 : sol.a ^ 5 + sol.b ^ 5 = sol.c ^ 5 := hn ▸ sol.heq
    have h7415 : 2 * 10 ^ 19 < 7415 ^ 5 := by norm_num
    omega
  have hb_gt_512 : 512 < sol.b := by
    by_contra hle
    have h1 : sol.b ≤ 512 := by omega
    have h2 : sol.b ^ 5 ≤ 512 ^ 5 := Nat.pow_le_pow_left h1 5
    have h3 : 512 ^ 5 < 10 ^ 19 := by norm_num
    omega
  have hbn_real : (10 ^ 19 : ℝ) ≤ (sol.b ^ sol.n : ℝ) := by
    rw [hn]; exact_mod_cast hbn_gt.le
  have hbn_pos : (0 : ℝ) < (sol.b ^ sol.n : ℝ) := by positivity
  have heps_pos : 0 < Real.log (sol.lamP / sol.lamM) := sol.log_lamP_div_lamM_bound.1
  have heps_le : Real.log (sol.lamP / sol.lamM) ≤ (1 : ℝ) / 10 ^ 8 := by
    have h1 := sol.log_lamP_div_lamM_bound.2
    have hs2 : Real.sqrt 2 ≤ 2 := by linarith [sqrt_two_lt]
    have hdiv1 : Real.sqrt 2 / (sol.b ^ sol.n : ℝ) ≤ 2 / (10 ^ 19 : ℝ) :=
      (div_le_div_of_nonneg_right hs2 hbn_pos.le).trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hbn_real)
    have hdiv2 : 1 / (2 * (sol.b ^ sol.n : ℝ) ^ 2) ≤ 1 / (2 * (10 ^ 19 : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    linarith
  have hj_le : Real.log (sol.lamP * sol.lamM) / 2 ≤
      10 * Real.log (sol.b : ℝ) + 2 * Real.log 2 + (1 : ℝ) / 10 ^ 8 := by
    have hsplit : Real.log (sol.lamP * sol.lamM) / 2 =
        Real.log sol.lamM + Real.log (sol.lamP / sol.lamM) / 2 := by
      rw [Real.log_mul sol.lamP_pos.ne' sol.lamM_pos.ne',
          Real.log_div sol.lamP_pos.ne' sol.lamM_pos.ne']
      ring
    have hlamM_eq : sol.lamM =
        (4 * (sol.b ^ sol.n : ℝ) ^ 2) * (1 + 1 / (4 * (sol.b ^ sol.n : ℝ) ^ 2)) := by
      unfold FLTSol.lamM; field_simp [hbn_pos.ne']; ring
    have hlog_lamM : Real.log sol.lamM ≤ 10 * Real.log (sol.b : ℝ) + 2 * Real.log 2 +
        1 / (4 * (sol.b ^ sol.n : ℝ) ^ 2) := by
      rw [hlamM_eq, Real.log_mul (by positivity) (by positivity)]
      have h1 : Real.log (4 * (sol.b ^ sol.n : ℝ) ^ 2) =
          10 * Real.log (sol.b : ℝ) + 2 * Real.log 2 := by
        have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
        rw [Real.log_mul (by norm_num) (by positivity), h4, Real.log_pow, Real.log_pow,
            Real.log_pow, hn]
        push_cast; ring
      have h2 : Real.log (1 + 1 / (4 * (sol.b ^ sol.n : ℝ) ^ 2)) ≤
          1 / (4 * (sol.b ^ sol.n : ℝ) ^ 2) := by
        have := Real.log_le_sub_one_of_pos
          (show (0 : ℝ) < 1 + 1 / (4 * (sol.b ^ sol.n : ℝ) ^ 2) by positivity)
        linarith
      linarith
    have hsmall : 1 / (4 * (sol.b ^ sol.n : ℝ) ^ 2) ≤ 1 / (4 * (10 ^ 19 : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    linarith
  -- 2. Verify the 4-direction balance condition `hbal`
  have hwidth : bandFive.width = 29 / 49 := by simp [Band.width, bandFive]; norm_num
  set Sc : ℝ := Real.log (sol.lamP / sol.lamM) / 4
  set Sa : ℝ := Real.log 2 / 2 + Real.log (sol.lamP / sol.lamM) / 4
  set Sb : ℝ := Real.log 2 / 2
  have hexp_Sa_eq : Real.exp (-Sa) = (Real.sqrt 2)⁻¹ * Real.exp (-Sc) := by
    have : -Sa = -(Real.log 2 / 2) + -Sc := by dsimp only [Sa, Sc]; ring
    rw [this, Real.exp_add, exp_neg_log_two_div_two]
  have hexp_Sb_eq : Real.exp (-Sb) = (Real.sqrt 2)⁻¹ := exp_neg_log_two_div_two
  have hexp_Sc_le : Real.exp (-Sc) ≤ 1 := Real.exp_le_one_iff.mpr (by dsimp only [Sc]; linarith)
  have hWa_eq : ∑ p ∈ sol.a.primeFactors, waFive sol p =
      (3 / 2 : ℝ) * Real.exp (-Sa) * Real.log (sol.a : ℝ) := by
    rw [FLTSol.log_nat_eq_sum_primeFactors sol.a sol.ha.ne', Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [waFive, Sa]; rw [hn, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hWb_eq : ∑ p ∈ sol.b.primeFactors, wbFive sol p =
      (3 / 2 : ℝ) * Real.exp (-Sb) * Real.log (sol.b : ℝ) := by
    rw [FLTSol.log_nat_eq_sum_primeFactors sol.b sol.hb_pos.ne', Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [wbFive, Sb]; rw [hn, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hWc_ge : 3.1 * Real.log (sol.c : ℝ) - 1 ≤ ∑ p ∈ sol.c.primeFactors, wcFive sol p := by
    have hsum := Finset.sum_le_sum (fun p hp => wcFive_term_ge sol hn heps_le hp)
    rw [Finset.sum_sub_distrib] at hsum
    have hlogc_sum : ∑ p ∈ sol.c.primeFactors, 3.1 * (padicValNat p sol.c : ℝ) * Real.log (p : ℝ) =
        3.1 * Real.log (sol.c : ℝ) := by
      rw [FLTSol.log_nat_eq_sum_primeFactors sol.c sol.hc_pos.ne', Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    have hind_le : ∑ p ∈ sol.c.primeFactors, (if p = 2 then (1 : ℝ) else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
    linarith
  have hlogc_gt : 8.9107 < Real.log (sol.c : ℝ) := by
    have h1 : (7414 : ℝ) ≤ (sol.c : ℝ) := by exact_mod_cast (by omega : 7414 ≤ sol.c)
    exact log_7414_gt.trans_le (Real.log_le_log (by norm_num) h1)
  have hlogb_gt : 6 < Real.log (sol.b : ℝ) := by
    have h1 : (512 : ℝ) ≤ (sol.b : ℝ) := by exact_mod_cast hb_gt_512.le
    have h512 : Real.log (512 : ℝ) = 9 * Real.log 2 := by
      rw [show (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) by norm_num, Real.log_pow]; norm_num
    have h2 : 6 < Real.log (512 : ℝ) := by rw [h512]; linarith [Real.log_two_gt_d9]
    exact h2.trans_le (Real.log_le_log (by norm_num) h1)
  have hWa_nn : 0 ≤ ∑ p ∈ sol.a.primeFactors, waFive sol p :=
    Finset.sum_nonneg fun p _ => waFive_nonneg sol p
  have hWb_nn : 0 ≤ ∑ p ∈ sol.b.primeFactors, wbFive sol p :=
    Finset.sum_nonneg fun p _ => wbFive_nonneg sol p
  have hWa_le : ∑ p ∈ sol.a.primeFactors, waFive sol p ≤ 1.1 * Real.log (sol.c : ℝ) := by
    rw [hWa_eq, hexp_Sa_eq]
    have hloga_le : Real.log (sol.a : ℝ) ≤ Real.log (sol.c : ℝ) :=
      Real.log_le_log (by exact_mod_cast sol.ha) (by exact_mod_cast (sol.hab.trans sol.hbc).le)
    have hloga_nn : 0 ≤ Real.log (sol.a : ℝ) := Real.log_nonneg (by exact_mod_cast sol.ha)
    have hcoeff : (3 / 2 : ℝ) * ((Real.sqrt 2)⁻¹ * Real.exp (-Sc)) ≤ 1.1 := by
      have : (Real.sqrt 2)⁻¹ * Real.exp (-Sc) ≤ 0.71 := by nlinarith [inv_sqrt_two_lt, Real.exp_pos (-Sc)]
      linarith
    nlinarith
  have hWb_le : ∑ p ∈ sol.b.primeFactors, wbFive sol p ≤ 1.1 * Real.log (sol.c : ℝ) := by
    rw [hWb_eq, hexp_Sb_eq]
    have hlogb_le : Real.log (sol.b : ℝ) ≤ Real.log (sol.c : ℝ) :=
      Real.log_le_log (by exact_mod_cast sol.hb_pos) (by exact_mod_cast sol.hbc.le)
    nlinarith [inv_sqrt_two_lt]
  have hWb_ge : 1.05 * Real.log (sol.b : ℝ) ≤ ∑ p ∈ sol.b.primeFactors, wbFive sol p := by
    rw [hWb_eq, hexp_Sb_eq]
    nlinarith [inv_sqrt_two_gt]
  have hbal : bandFive.width <
      (∑ p ∈ sol.a.primeFactors, waFive sol p + ∑ p ∈ sol.b.primeFactors, wbFive sol p +
        ∑ p ∈ sol.c.primeFactors, wcFive sol p) / 2 -
      max (max (∑ p ∈ sol.a.primeFactors, waFive sol p) (∑ p ∈ sol.b.primeFactors, wbFive sol p))
          ((∑ p ∈ sol.c.primeFactors, wcFive sol p) / 2) := by
    rw [hwidth]
    have hmax_lt :
        max (max (∑ p ∈ sol.a.primeFactors, waFive sol p) (∑ p ∈ sol.b.primeFactors, wbFive sol p))
            ((∑ p ∈ sol.c.primeFactors, wcFive sol p) / 2) <
        (∑ p ∈ sol.a.primeFactors, waFive sol p + ∑ p ∈ sol.b.primeFactors, wbFive sol p +
          ∑ p ∈ sol.c.primeFactors, wcFive sol p) / 2 - 29 / 49 := by
      refine max_lt (max_lt ?_ ?_) ?_ <;> linarith
    linarith
  -- 3. Apply `spectral_master_bound` and simplify sums
  let scoreC : ℕ → ℝ := fun p =>
    if p = 2 then
      (29 / 49 : ℝ) * (0.73603 * ((5 * padicValNat p sol.c : ℕ) : ℝ) - 2) * Real.log 2
    else
      (29 / 49 : ℝ) * 0.73603 * ((5 * padicValNat p sol.c : ℕ) : ℝ) * Real.log (p : ℝ)
  let scoreA : ℕ → ℝ := fun p =>
    (29 / 49 : ℝ) * (0.303066 / 2) * ((5 * padicValNat p sol.a : ℕ) : ℝ) * Real.log (p : ℝ)
  let scoreB : ℕ → ℝ := fun p =>
    (29 / 49 : ℝ) * (0.303066 / 2) * ((5 * padicValNat p sol.b : ℕ) : ℝ) * Real.log (p : ℝ)
  have hmaster := sol.spectral_master_bound bandFive (wcFive sol) (waFive sol) (wbFive sol)
    (wcFive_nonneg sol) (waFive_nonneg sol) (wbFive_nonneg sol) hbal
    scoreC scoreA scoreB
    (fun p hp v hv => scoreC_five_le sol hn heps_le hp hv)
    (fun p hp v hv => scoreA_five_le sol hn heps_le hp hv)
    (fun p hp v hv => scoreB_five_le sol hn hp hv)
  have hsumC :
      ∑ p ∈ sol.c.primeFactors, scoreC p +
        2 * (29 / 49 : ℝ) * (if 2 ∣ sol.c then Real.log 2 else 0) =
      (29 / 49 : ℝ) * (0.73603 * (5 * Real.log (sol.c : ℝ))) := by
    have hsplit : ∀ p ∈ sol.c.primeFactors,
        scoreC p = (29 / 49 : ℝ) * 0.73603 * (5 * (padicValNat p sol.c : ℝ)) * Real.log (p : ℝ) -
          (if p = 2 then 2 * (29 / 49 : ℝ) * Real.log 2 else 0) := by
      intro p _
      dsimp only [scoreC]
      split_ifs with hp2
      · subst hp2; push_cast; ring
      · push_cast; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
    have h1 : ∑ p ∈ sol.c.primeFactors,
          (29 / 49 : ℝ) * 0.73603 * (5 * (padicValNat p sol.c : ℝ)) * Real.log (p : ℝ) =
        (29 / 49 : ℝ) * (0.73603 * (5 * Real.log (sol.c : ℝ))) := by
      rw [FLTSol.log_nat_eq_sum_primeFactors sol.c sol.hc_pos.ne', Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    have h2 : ∑ p ∈ sol.c.primeFactors, (if p = 2 then 2 * (29 / 49 : ℝ) * Real.log 2 else 0) =
        2 * (29 / 49 : ℝ) * (if 2 ∣ sol.c then Real.log 2 else 0) := by
      rw [Finset.sum_ite_eq']
      by_cases h2c : 2 ∣ sol.c
      · have hmem : 2 ∈ sol.c.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2c, sol.hc_pos.ne'⟩
        simp [hmem, h2c]
      · have hnmem : 2 ∉ sol.c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
        simp [hnmem, h2c]
    rw [h1, h2]; ring
  have hsumA : ∑ p ∈ sol.a.primeFactors, scoreA p =
      (29 / 49 : ℝ) * (0.303066 / 2 * (5 * Real.log (sol.a : ℝ))) := by
    rw [FLTSol.log_nat_eq_sum_primeFactors sol.a sol.ha.ne', Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [scoreA]; push_cast; ring
  have hsumB : ∑ p ∈ sol.b.primeFactors, scoreB p =
      (29 / 49 : ℝ) * (0.303066 / 2 * (5 * Real.log (sol.b : ℝ))) := by
    rw [FLTSol.log_nat_eq_sum_primeFactors sol.b sol.hb_pos.ne', Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [scoreB]; push_cast; ring
  -- 4. Divide out `bandFive.width = 29 / 49 > 0`
  have hscaled :
      0.73603 * (5 * Real.log (sol.c : ℝ)) +
      (0.303066 / 2) * (5 * Real.log (sol.a : ℝ)) +
      (0.303066 / 2 - 1) * (5 * Real.log (sol.b : ℝ)) < 0.63525 := by
    rw [hwidth, hn] at hmaster
    have hlhs :
        ∑ p ∈ sol.c.primeFactors, scoreC p + ∑ p ∈ sol.a.primeFactors, scoreA p +
          ∑ p ∈ sol.b.primeFactors, scoreB p +
          2 * (29 / 49 : ℝ) * (((5 : ℕ) : ℝ) / 2 * Real.log (sol.b : ℝ) +
            (if 2 ∣ sol.c then Real.log 2 else 0)) =
        (29 / 49 : ℝ) * (0.73603 * (5 * Real.log (sol.c : ℝ)) +
          (0.303066 / 2) * (5 * Real.log (sol.a : ℝ)) +
          (0.303066 / 2) * (5 * Real.log (sol.b : ℝ)) +
          5 * Real.log (sol.b : ℝ)) := by
      have h5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
      rw [h5]
      linarith [hsumC, hsumA, hsumB]
    have hdiv :
        0.73603 * (5 * Real.log (sol.c : ℝ)) +
          (0.303066 / 2) * (5 * Real.log (sol.a : ℝ)) +
          (0.303066 / 2) * (5 * Real.log (sol.b : ℝ)) +
          5 * Real.log (sol.b : ℝ) ≤
        Real.log (sol.lamP * sol.lamM) / 2 + 2 * bandFive.len + 4 * theta bandFive := by
      linarith [hmaster, hlhs]
    linarith [hdiv, hj_le, theta_bandFive_tiny_err]
  -- 5. Monotonicity in `b ≤ c - 1` and final numerical contradiction
  have hcm1_pos : (0 : ℝ) < ((sol.c - 1 : ℕ) : ℝ) := by
    have : 0 < sol.c - 1 := by omega
    exact_mod_cast this
  have hlog_cm1_ge : 8.9107 < Real.log ((sol.c - 1 : ℕ) : ℝ) := by
    have h1 : (7414 : ℝ) ≤ ((sol.c - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 7414 ≤ sol.c - 1)
    exact log_7414_gt.trans_le (Real.log_le_log (by norm_num) h1)
  have hlogc_ge_cm1 : Real.log ((sol.c - 1 : ℕ) : ℝ) ≤ Real.log (sol.c : ℝ) :=
    Real.log_le_log hcm1_pos (by exact_mod_cast (by omega : sol.c - 1 ≤ sol.c))
  have hlogb_le_cm1 : Real.log (sol.b : ℝ) ≤ Real.log ((sol.c - 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast sol.hb_pos) (by exact_mod_cast (by have := sol.hbc; omega : sol.b ≤ sol.c - 1))
  have hloga_ge : Real.log 5 + 4 * Real.log ((sol.c - 1 : ℕ) : ℝ) ≤ 5 * Real.log (sol.a : ℝ) := by
    have hpow_nat : 5 * (sol.c - 1) ^ 4 ≤ sol.a ^ 5 := by
      have hbin : (sol.c - 1) ^ 5 + 5 * (sol.c - 1) ^ 4 < ((sol.c - 1) + 1) ^ 5 :=
        succ_pow_gt_add_mul (by omega : 1 ≤ sol.c - 1) (by omega : 2 ≤ 5)
      have hcs : (sol.c - 1) + 1 = sol.c := by omega
      rw [hcs] at hbin
      have hb_le : sol.b ^ 5 ≤ (sol.c - 1) ^ 5 := Nat.pow_le_pow_left (by have := sol.hbc; omega) 5
      have heq5 : sol.a ^ 5 + sol.b ^ 5 = sol.c ^ 5 := hn ▸ sol.heq
      omega
    have hpow_real : (5 : ℝ) * ((sol.c - 1 : ℕ) : ℝ) ^ (4 : ℕ) ≤ (sol.a : ℝ) ^ (5 : ℕ) := by
      exact_mod_cast hpow_nat
    have hlog_ineq := Real.log_le_log (by positivity) hpow_real
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hlog_ineq
    push_cast at hlog_ineq
    exact hlog_ineq
  have hlog5_gt : 1.6094379 < Real.log 5 := by linarith [Real.log_five_gt_d9]
  linarith [hscaled, hlog_cm1_ge, hlogc_ge_cm1, hlogb_le_cm1, hloga_ge, hlog5_gt]

/-! ### 5. Step 2: Complete proof of `FermatLastTheoremFor 5` -/

/-- Chapter 4, Theorem 4.1: Fermat's Last Theorem for exponent `n = 5`. -/
theorem fermatLastTheoremFor_five : FermatLastTheoremFor 5 := by
  intro a b c ha hb hc heq
  -- Reduce to pairwise coprime positive integers by dividing by `g = gcd a b`
  set g : ℕ := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hgc : g ∣ c := by
    have hg5 : g ^ 5 ∣ c ^ 5 := by
      rw [← heq]
      exact dvd_add (pow_dvd_pow_of_dvd hga 5) (pow_dvd_pow_of_dvd hgb 5)
    exact (Nat.pow_dvd_pow_iff (by norm_num : 5 ≠ 0)).mp hg5
  set a' : ℕ := a / g
  set b' : ℕ := b / g
  set c' : ℕ := c / g
  have ha'_mul : a' * g = a := Nat.div_mul_cancel hga
  have hb'_mul : b' * g = b := Nat.div_mul_cancel hgb
  have hc'_mul : c' * g = c := Nat.div_mul_cancel hgc
  have ha'_pos : 0 < a' := Nat.pos_of_ne_zero fun h0 => ha (by rw [← ha'_mul, h0, zero_mul])
  have hb'_pos : 0 < b' := Nat.pos_of_ne_zero fun h0 => hb (by rw [← hb'_mul, h0, zero_mul])
  have hc'_pos : 0 < c' := Nat.pos_of_ne_zero fun h0 => hc (by rw [← hc'_mul, h0, zero_mul])
  have heq' : a' ^ 5 + b' ^ 5 = c' ^ 5 := by
    have hmul : (a' ^ 5 + b' ^ 5) * g ^ 5 = c' ^ 5 * g ^ 5 := by
      calc (a' ^ 5 + b' ^ 5) * g ^ 5
          = (a' * g) ^ 5 + (b' * g) ^ 5 := by ring
        _ = a ^ 5 + b ^ 5 := by rw [ha'_mul, hb'_mul]
        _ = c ^ 5 := heq
        _ = (c' * g) ^ 5 := by rw [hc'_mul]
        _ = c' ^ 5 * g ^ 5 := by ring
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hg_pos 5) hmul
  have hcop_ab : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop_ac : Nat.Coprime a' c' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpa : p ∣ a' := dvd_trans hpd (Nat.gcd_dvd_left a' c')
    have hpc : p ∣ c' := dvd_trans hpd (Nat.gcd_dvd_right a' c')
    have hpb5 : p ∣ b' ^ 5 := by
      have h1 : p ∣ a' ^ 5 := dvd_pow hpa (by norm_num)
      have h2 : p ∣ c' ^ 5 := dvd_pow hpc (by norm_num)
      have hsub : b' ^ 5 = c' ^ 5 - a' ^ 5 := by omega
      rw [hsub]
      exact Nat.dvd_sub h2 h1
    have hpb : p ∣ b' := hp.dvd_of_dvd_pow hpb5
    exact hp.not_dvd_one (Nat.dvd_gcd hpa hpb |>.trans (by rw [hcop_ab]))
  have hcop_bc : Nat.Coprime b' c' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpb : p ∣ b' := dvd_trans hpd (Nat.gcd_dvd_left b' c')
    have hpc : p ∣ c' := dvd_trans hpd (Nat.gcd_dvd_right b' c')
    have hpa5 : p ∣ a' ^ 5 := by
      have h1 : p ∣ b' ^ 5 := dvd_pow hpb (by norm_num)
      have h2 : p ∣ c' ^ 5 := dvd_pow hpc (by norm_num)
      have hsub : a' ^ 5 = c' ^ 5 - b' ^ 5 := by omega
      rw [hsub]
      exact Nat.dvd_sub h2 h1
    have hpa : p ∣ a' := hp.dvd_of_dvd_pow hpa5
    exact hp.not_dvd_one (Nat.dvd_gcd hpa hpb |>.trans (by rw [hcop_ab]))
  have hab_ne : a' ≠ b' := by
    intro h
    have ha1 : a' = 1 := by
      have h1 := hcop_ab.gcd_eq_one
      rw [h, Nat.gcd_self] at h1
      omega
    have hc2 : c' ^ 5 = 2 := by
      rw [← h, ha1] at heq'
      omega
    have : c' ≤ 1 ∨ 2 ≤ c' := by omega
    rcases this with h1 | h2
    · have : c' ^ 5 ≤ 1 ^ 5 := Nat.pow_le_pow_left h1 5
      omega
    · have : 2 ^ 5 ≤ c' ^ 5 := Nat.pow_le_pow_left h2 5
      omega
  -- WLOG order the two smaller terms so `x < y < c'`
  have hcontra_ordered : ∀ x y : ℕ, 0 < x → x < y →
      Nat.Coprime x y → Nat.Coprime x c' → Nat.Coprime y c' → x ^ 5 + y ^ 5 = c' ^ 5 → False := by
    intro x y hx hxy hxy_cop hxc_cop hyc_cop hxy_eq
    have hyc : y < c' := by
      by_contra hge
      have h1 : c' ≤ y := by omega
      have h2 : c' ^ 5 ≤ y ^ 5 := Nat.pow_le_pow_left h1 5
      have hx5 : 0 < x ^ 5 := pow_pos hx 5
      omega
    let sol : FLTSol :=
      { a := x
        b := y
        c := c'
        n := 5
        ha := hx
        hab := hxy
        hbc := hyc
        hn := le_rfl
        hcop_ab := hxy_cop
        hcop_ac := hxc_cop
        hcop_bc := hyc_cop
        heq := hxy_eq }
    have hc_le : c' ≤ 7414 := flt_five_c_le sol rfl
    exact flt_five_of_le x y c' hx hxy hyc hc_le hxy_cop hxc_cop hyc_cop hxy_eq
  rcases lt_or_gt_of_ne hab_ne with hlt | hgt
  · exact hcontra_ordered a' b' ha'_pos hlt hcop_ab hcop_ac hcop_bc heq'
  · exact hcontra_ordered b' a' hb'_pos hgt hcop_ab.symm hcop_bc hcop_ac (by omega)

end FLTBook
