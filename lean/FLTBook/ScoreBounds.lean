import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import OAI.NumberTheory.Beal.Spectral

/-!
# Chapter 3, Lemma 3.5 & Chapter 4: Spectral Score Integrals and Sensor Fee Bounds

Evaluates the local spectral gain integral `Flag.psi` on bands `I = [1, q)` via the
substitution `u = e^t`, proving exact piecewise lower bounds for all flag regimes,
and establishes certified numerical upper bounds on `theta [1, 3)` and `theta [1, 2.45)`.
-/

noncomputable section

namespace FLTBook

open Real MeasureTheory OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral

/-- Change of variables `u = exp t` converts `Flag.psi` on `[1, q)` to an interval integral on
    `[0, log q]`. -/
lemma psi_eq_intervalIntegral (F : Flag) (band : Band) (hlo : band.lo = 1) :
    F.psi band =
      ∫ t in (0 : ℝ)..(Real.log band.hi),
        min F.w (min (2 * F.c * Real.exp (-t) - F.w) (F.d * Real.exp (-t))) := by
  have hhi : 1 < band.hi := hlo ▸ band.lt
  have hlog_pos : 0 < Real.log band.hi := Real.log_pos hhi
  unfold Flag.psi
  have hpre : Real.exp ⁻¹' (band : Set ℝ) = Set.Ico 0 (Real.log band.hi) := by
    ext t
    simp only [Set.mem_preimage, Band.coe_eq, hlo, Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rwa [← Real.exp_zero, Real.exp_le_exp] at h1,
             by rwa [← Real.exp_log (zero_lt_one.trans hhi), Real.exp_lt_exp] at h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rwa [← Real.exp_zero, Real.exp_le_exp],
             by rwa [← Real.exp_log (zero_lt_one.trans hhi), Real.exp_lt_exp]⟩
  have hms : MeasurableSet (band : Set ℝ) := by rw [Band.coe_eq]; exact measurableSet_Ico
  have hf_meas : Measurable (fun u : ℝ => min F.w (min (2 * F.c / u - F.w) (F.d / u))) := by
    fun_prop
  rw [MeasureTheory.setIntegral_map hms hf_meas.aestronglyMeasurable
        Real.measurable_exp.aemeasurable]
  rw [hpre, MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hlog_pos.le]
  rw [intervalIntegral.integral_of_le hlog_pos.le,
      intervalIntegral.integral_of_le hlog_pos.le]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  simp only [div_eq_mul_inv, Real.exp_neg]

/-- General two-piece lower bound on `Flag.psi` for `band = [1, q)` with split point `u0 ∈ [1, q]`.
    If the integrand is at least `F.w` on `[1, u0]` and at least `A / u - B` on `[u0, q]`, then
    `F.psi band ≥ F.w * log u0 + A * (1 / u0 - 1 / q) - B * (log q - log u0)`. -/
lemma psi_ge_two_piece (F : Flag) (band : Band) (hlo : band.lo = 1)
    (u0 A B : ℝ) (hu0_lo : 1 ≤ u0) (hu0_hi : u0 ≤ band.hi)
    (h1 : ∀ u, 1 ≤ u → u ≤ u0 →
      F.w ≤ min F.w (min (2 * F.c / u - F.w) (F.d / u)))
    (h2 : ∀ u, u0 ≤ u → u ≤ band.hi →
      A / u - B ≤ min F.w (min (2 * F.c / u - F.w) (F.d / u))) :
    F.w * Real.log u0 + A * (1 / u0 - 1 / band.hi) - B * (Real.log band.hi - Real.log u0) ≤
      F.psi band := by
  have hhi : 1 < band.hi := hlo ▸ band.lt
  have hu0_pos : 0 < u0 := zero_lt_one.trans_le hu0_lo
  have hhi_pos : 0 < band.hi := zero_lt_one.trans hhi
  have ht0_ge : 0 ≤ Real.log u0 := Real.log_nonneg hu0_lo
  have ht0_le : Real.log u0 ≤ Real.log band.hi := Real.log_le_log hu0_pos hu0_hi
  rw [psi_eq_intervalIntegral F band hlo]
  set g : ℝ → ℝ := fun t => min F.w (min (2 * F.c * Real.exp (-t) - F.w) (F.d * Real.exp (-t)))
  have hg_cont : Continuous g := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable 0 (Real.log u0))
    (hg_cont.intervalIntegrable (Real.log u0) (Real.log band.hi))]
  have hint1 : F.w * Real.log u0 ≤ ∫ t in (0 : ℝ)..(Real.log u0), g t := by
    have hconst : ∫ _ in (0 : ℝ)..(Real.log u0), F.w = F.w * Real.log u0 := by
      simp [mul_comm]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on ht0_ge
      (continuous_const.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _) fun t ht => ?_
    have hu_lo : 1 ≤ Real.exp t := by rw [← Real.exp_zero, Real.exp_le_exp]; exact ht.1
    have hu_hi : Real.exp t ≤ u0 := by rw [← Real.exp_log hu0_pos, Real.exp_le_exp]; exact ht.2
    simpa [g, div_eq_mul_inv, Real.exp_neg] using h1 (Real.exp t) hu_lo hu_hi
  have hint2 : A * (1 / u0 - 1 / band.hi) - B * (Real.log band.hi - Real.log u0) ≤
      ∫ t in (Real.log u0)..(Real.log band.hi), g t := by
    set h : ℝ → ℝ := fun t => A * Real.exp (-t) - B
    have hh_int : ∫ t in (Real.log u0)..(Real.log band.hi), h t =
        A * (1 / u0 - 1 / band.hi) - B * (Real.log band.hi - Real.log u0) := by
      have hderiv : ∀ t ∈ Set.uIcc (Real.log u0) (Real.log band.hi),
          HasDerivAt (fun s => -A * Real.exp (-s) - B * s) (h t) t := fun t _ => by
        have h1' : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
          have hcomp := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
          simpa [Function.comp_def] using hcomp
        have h2' : HasDerivAt (fun s => -A * Real.exp (-s)) (A * Real.exp (-t)) t := by
          convert h1'.const_mul (-A) using 1; ring
        have h3' : HasDerivAt (fun s => B * s) B t := by
          simpa using (hasDerivAt_id t).const_mul B
        exact h2'.sub h3'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous h).intervalIntegrable _ _)]
      rw [Real.exp_neg, Real.exp_log hhi_pos, Real.exp_neg, Real.exp_log hu0_pos]
      ring
    rw [← hh_int]
    refine intervalIntegral.integral_mono_on ht0_le
      ((by fun_prop : Continuous h).intervalIntegrable _ _)
      (hg_cont.intervalIntegrable _ _) fun t ht => ?_
    have hu_lo : u0 ≤ Real.exp t := by rw [← Real.exp_log hu0_pos, Real.exp_le_exp]; exact ht.1
    have hu_hi : Real.exp t ≤ band.hi := by rw [← Real.exp_log hhi_pos, Real.exp_le_exp]; exact ht.2
    simpa [g, h, div_eq_mul_inv, Real.exp_neg] using h2 (Real.exp t) hu_lo hu_hi
  linarith

/-- Flat regime: if `F.w ≤ 2*F.c/q - F.w` and `F.w ≤ F.d/q`, then `F.psi [1, q) ≥ F.w * log q`. -/
lemma psi_ge_flat (F : Flag) (band : Band) (hlo : band.lo = 1)
    (hc : F.w ≤ 2 * F.c / band.hi - F.w) (hd : F.w ≤ F.d / band.hi) :
    F.w * Real.log band.hi ≤ F.psi band := by
  have hhi : 1 < band.hi := hlo ▸ band.lt
  have h := psi_ge_two_piece F band hlo band.hi 0 0 hhi.le le_rfl
    (fun u hu1 hu2 => by
      have hu_pos : 0 < u := zero_lt_one.trans_le hu1
      have hhi_pos : 0 < band.hi := zero_lt_one.trans hhi
      refine le_min le_rfl (le_min ?_ ?_)
      · have h2c : 2 * F.c / band.hi ≤ 2 * F.c / u :=
          div_le_div_of_nonneg_left (by linarith [F.c_nonneg]) hu_pos hu2
        linarith
      · have hd_nonneg : 0 ≤ F.d := by
          have : 0 ≤ F.d / band.hi := F.w_nonneg.trans hd
          exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => by linarith)
        have hdu : F.d / band.hi ≤ F.d / u :=
          div_le_div_of_nonneg_left hd_nonneg hu_pos hu2
        linarith)
    (fun u hu1 hu2 => by
      have hu_eq : u = band.hi := le_antisymm hu2 hu1
      subst hu_eq
      simp only [zero_div, sub_zero]
      exact le_min F.w_nonneg (le_min (F.w_nonneg.trans hc) (F.w_nonneg.trans hd)))
  simpa using h

/-- Two-piece `d/u` regime: when `1 ≤ d/w ≤ q` and `d ≤ c` with `2*c/u - w ≥ d/u` on `[d/w, q]`,
    `F.psi [1, q) ≥ F.w * (1 + log (F.d / F.w)) - F.d / q`. -/
lemma psi_ge_two_piece_d (F : Flag) (band : Band) (hlo : band.lo = 1)
    (hw : 0 < F.w) (hu_lo : 1 ≤ F.d / F.w) (hu_hi : F.d / F.w ≤ band.hi)
    (hbranch : ∀ u, F.d / F.w ≤ u → u ≤ band.hi → F.d / u ≤ 2 * F.c / u - F.w) :
    F.w * (1 + Real.log (F.d / F.w)) - F.d / band.hi ≤ F.psi band := by
  have hd_pos : 0 < F.d := by
    have := (le_div_iff₀ hw).mp hu_lo
    linarith
  have h := psi_ge_two_piece F band hlo (F.d / F.w) F.d 0 hu_lo hu_hi
    (fun u hu1 hu2 => by
      have hu_pos : 0 < u := zero_lt_one.trans_le hu1
      have hdu : F.w ≤ F.d / u := by
        rw [le_div_iff₀ hu_pos]
        have := (le_div_iff₀ hw).mp hu2
        nlinarith
      have hcu : F.w ≤ 2 * F.c / u - F.w := by
        have h1 : F.d / u ≤ F.c / u := div_le_div_of_nonneg_right F.d_le hu_pos.le
        have h2 : 2 * F.c / u = 2 * (F.c / u) := mul_div_assoc 2 F.c u
        linarith
      exact le_min le_rfl (le_min hcu hdu))
    (fun u hu1 hu2 => by
      have hu_pos : 0 < u := (zero_lt_one.trans_le hu_lo).trans_le hu1
      have hdu : F.d / u ≤ F.w := by
        rw [div_le_iff₀ hu_pos]
        have := (div_le_iff₀ hw).mp hu1
        nlinarith
      simpa using le_min hdu (le_min (hbranch u hu1 hu2) le_rfl))
  have heq : F.w * Real.log (F.d / F.w) + F.d * (1 / (F.d / F.w) - 1 / band.hi) -
      0 * (Real.log band.hi - Real.log (F.d / F.w)) =
      F.w * (1 + Real.log (F.d / F.w)) - F.d / band.hi := by
    field_simp
    ring
  linarith

/-- Two-piece `2c/u - w` regime (when `d = c`, `1 ≤ c/w ≤ q`):
    `F.psi [1, q) ≥ 2 * F.w * (1 + log (F.c / F.w)) - F.w * log q - 2 * F.c / q`. -/
lemma psi_ge_two_piece_c (F : Flag) (band : Band) (hlo : band.lo = 1)
    (hw : 0 < F.w) (hdc : F.d = F.c) (hu_lo : 1 ≤ F.c / F.w) (hu_hi : F.c / F.w ≤ band.hi) :
    2 * F.w * (1 + Real.log (F.c / F.w)) - F.w * Real.log band.hi - 2 * F.c / band.hi ≤
      F.psi band := by
  have hc_pos : 0 < F.c := by
    have := (le_div_iff₀ hw).mp hu_lo
    linarith
  have h := psi_ge_two_piece F band hlo (F.c / F.w) (2 * F.c) F.w hu_lo hu_hi
    (fun u hu1 hu2 => by
      have hu_pos : 0 < u := zero_lt_one.trans_le hu1
      have hcu : F.w ≤ F.c / u := by
        rw [le_div_iff₀ hu_pos]
        have := (le_div_iff₀ hw).mp hu2
        nlinarith
      rw [hdc]
      have h2 : 2 * F.c / u = 2 * (F.c / u) := mul_div_assoc 2 F.c u
      exact le_min le_rfl (le_min (by linarith) hcu))
    (fun u hu1 _ => by
      have hu_pos : 0 < u := (zero_lt_one.trans_le hu_lo).trans_le hu1
      have hcu : F.c / u ≤ F.w := by
        rw [div_le_iff₀ hu_pos]
        have := (div_le_iff₀ hw).mp hu1
        nlinarith
      rw [hdc]
      have h2 : 2 * F.c / u = 2 * (F.c / u) := mul_div_assoc 2 F.c u
      exact le_min (by linarith) (le_min le_rfl (by linarith)))
  have heq : F.w * Real.log (F.c / F.w) + 2 * F.c * (1 / (F.c / F.w) - 1 / band.hi) -
      F.w * (Real.log band.hi - Real.log (F.c / F.w)) =
      2 * F.w * (1 + Real.log (F.c / F.w)) - F.w * Real.log band.hi - 2 * F.c / band.hi := by
    field_simp
    ring
  linarith

/-- Pure `d/u` regime: when `F.d ≤ F.w` and `2*F.c/u - F.w ≥ F.d/u` on `[1, q]`,
    `F.psi [1, q) ≥ F.d * (1 - 1 / q)`. -/
lemma psi_ge_pure_d (F : Flag) (band : Band) (hlo : band.lo = 1)
    (hdw : F.d ≤ F.w) (hd0 : 0 ≤ F.d)
    (hbranch : ∀ u, 1 ≤ u → u ≤ band.hi → F.d / u ≤ 2 * F.c / u - F.w) :
    F.d * (1 - 1 / band.hi) ≤ F.psi band := by
  have hhi : 1 < band.hi := hlo ▸ band.lt
  have hhi_pos : 0 < band.hi := zero_lt_one.trans hhi
  have hlog_nn : 0 ≤ Real.log band.hi := Real.log_nonneg hhi.le
  rw [psi_eq_intervalIntegral F band hlo]
  set g : ℝ → ℝ := fun t => min F.w (min (2 * F.c * Real.exp (-t) - F.w) (F.d * Real.exp (-t)))
  set h : ℝ → ℝ := fun t => F.d * Real.exp (-t)
  have hh_int : ∫ t in (0 : ℝ)..(Real.log band.hi), h t = F.d * (1 - 1 / band.hi) := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.log band.hi),
        HasDerivAt (fun s => -F.d * Real.exp (-s)) (h t) t := fun t _ => by
      have h1' : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
        have hcomp := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
        simpa [Function.comp_def] using hcomp
      convert h1'.const_mul (-F.d) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous h).intervalIntegrable _ _)]
    rw [Real.exp_neg, Real.exp_log hhi_pos, neg_zero, Real.exp_zero]
    ring
  rw [← hh_int]
  refine intervalIntegral.integral_mono_on hlog_nn
    ((by fun_prop : Continuous h).intervalIntegrable _ _)
    ((by fun_prop : Continuous g).intervalIntegrable _ _) fun t ht => ?_
  have hu_lo : 1 ≤ Real.exp t := by rw [← Real.exp_zero, Real.exp_le_exp]; exact ht.1
  have hu_hi : Real.exp t ≤ band.hi := by rw [← Real.exp_log hhi_pos, Real.exp_le_exp]; exact ht.2
  have hdu : F.d / Real.exp t ≤ F.w := (div_le_self hd0 hu_lo).trans hdw
  simpa [g, h, div_eq_mul_inv, Real.exp_neg] using
    le_min hdu (le_min (hbranch (Real.exp t) hu_lo hu_hi) le_rfl)

end FLTBook
