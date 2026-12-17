import FLTBook.QuadraticSetup
import OAI.NumberTheory.Transcendence.Arith.Place.Product

/-!
# Chapter 3, Sections 3.3–3.4: Flag Assignment, `Fits`, `δ_v` Sum, and `Stable`

Builds the complete `Spectral.Input sol.K` for any hypothetical FLT solution `sol : FLTSol`,
any frequency band `band`, and any nonnegative per-prime weight triple `(wc, wa, wb)`.
Proves `Flag.Fits` at every finite place, finiteness of active places, the exact lower bound
on `∑ v.place.weight * δ_v`, and the general 4-direction semistability (`Stable`) criterion.
-/

noncomputable section

namespace FLTBook

open Real NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

namespace FLTSol

variable (sol : FLTSol)

lemma quadConj_eval :
    Polynomial.aeval (-(alpha sol.D)) (quadPoly sol.D) = 0 := by
  change Polynomial.aeval (-(alpha sol.D)) (Polynomial.X ^ 2 + Polynomial.C (sol.D : ℚ)) = 0
  rw [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, neg_sq, map_natCast,
      alpha_sq, neg_add_cancel]

/-- The canonical Galois conjugation `α ↦ -α` on `QuadField sol.D`. -/
def quadConj : sol.K ≃ₐ[ℚ] sol.K :=
  let f : sol.K →ₐ[ℚ] sol.K :=
    AdjoinRoot.liftAlgHom (quadPoly sol.D) (Algebra.ofId ℚ sol.K) (-(alpha sol.D)) sol.quadConj_eval
  AlgEquiv.ofBijective f ⟨f.toRingHom.injective,
    LinearMap.surjective_of_injective (f := f.toLinearMap) f.toRingHom.injective⟩

@[simp] lemma quadConj_alpha : sol.quadConj (alpha sol.D) = -(alpha sol.D) := by
  exact AdjoinRoot.liftAlgHom_root (quadPoly sol.D) (Algebra.ofId ℚ sol.K) (-(alpha sol.D))
    sol.quadConj_eval

/-- Helper: `v.abv (x 0)` and `v.abv (x 1)` in terms of `z = v.embedding (alpha D) / b^n`. -/
lemma emb_x0_eq (v : FinPlace sol.K) :
    v.embedding ((sol.x 0 : 𝓞 sol.K) : sol.K) =
      v.embedding (alpha sol.D) - ((sol.b ^ sol.n : ℕ) : PadicAlgCl v.resPrime.val) := by
  rw [sol.x_coe_0, map_sub, map_pow, map_natCast]
  simp

lemma emb_x1_eq (v : FinPlace sol.K) :
    v.embedding ((sol.x 1 : 𝓞 sol.K) : sol.K) =
      v.embedding (alpha sol.D) + ((sol.b ^ sol.n : ℕ) : PadicAlgCl v.resPrime.val) := by
  rw [sol.x_coe_1, map_add, map_pow, map_natCast]
  simp

lemma emb_z_sq (v : FinPlace sol.K) :
    (v.embedding (alpha sol.D) / ((sol.b ^ sol.n : ℕ) : PadicAlgCl v.resPrime.val)) ^ 2 =
      -((sol.a ^ sol.n : ℕ) : PadicAlgCl v.resPrime.val) /
        ((sol.b ^ sol.n : ℕ) : PadicAlgCl v.resPrime.val) := by
  have hb_ne : ((sol.b ^ sol.n : ℕ) : PadicAlgCl v.resPrime.val) ≠ 0 := by
    exact_mod_cast (pow_pos sol.hb_pos sol.n).ne'
  have ha_sq : v.embedding (alpha sol.D) ^ 2 =
      -((sol.a ^ sol.n : ℕ) : PadicAlgCl v.resPrime.val) *
        ((sol.b ^ sol.n : ℕ) : PadicAlgCl v.resPrime.val) := by
    rw [← map_pow, alpha_sq, map_neg, map_natCast]
    simp [D, Nat.cast_mul, neg_mul]
  rw [div_pow, ha_sq]
  field_simp

lemma emb_w_sq (v : FinPlace sol.K) :
    (((sol.b ^ sol.n : ℕ) : PadicAlgCl v.resPrime.val) / v.embedding (alpha sol.D)) ^ 2 =
      -((sol.b ^ sol.n : ℕ) : PadicAlgCl v.resPrime.val) /
        ((sol.a ^ sol.n : ℕ) : PadicAlgCl v.resPrime.val) := by
  have ha_ne : ((sol.a ^ sol.n : ℕ) : PadicAlgCl v.resPrime.val) ≠ 0 := by
    exact_mod_cast (pow_pos sol.ha sol.n).ne'
  have hal_ne : v.embedding (alpha sol.D) ≠ 0 := by
    intro h
    exact alpha_ne_zero (v.embedding.injective (by rwa [map_zero]))
  have ha_sq : v.embedding (alpha sol.D) ^ 2 =
      -((sol.a ^ sol.n : ℕ) : PadicAlgCl v.resPrime.val) *
        ((sol.b ^ sol.n : ℕ) : PadicAlgCl v.resPrime.val) := by
    rw [← map_pow, alpha_sq, map_neg, map_natCast]
    simp [D, Nat.cast_mul, neg_mul]
  rw [div_pow, ha_sq]
  field_simp

/-- The per-place flag assignment of Proposition 3.4, parameterized by nonnegative per-prime
    weights `wc, wa, wb : ℕ → ℝ`. -/
def flagOf (wc wa wb : ℕ → ℝ) (hwc : ∀ p, 0 ≤ wc p) (hwa : ∀ p, 0 ≤ wa p) (hwb : ∀ p, 0 ≤ wb p)
    (v : FinPlace sol.K) : Flag :=
  let p := v.resPrime.val
  let lp := Real.log (p : ℝ)
  let e2 : ℝ := if p = 2 then 1 else 0
  if hpc : p ∣ sol.c then
    let m : ℝ := (sol.n * padicValNat p sol.c : ℕ)
    let c_v := (m - 2 * e2) * lp
    let d_v := (m - 2 * e2 - 1) * lp
    have hp : p.Prime := v.resPrime.property
    have hlp : 0 ≤ lp := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    have hvc : 1 ≤ padicValNat p sol.c := one_le_padicValNat_of_dvd sol.hc_pos.ne' hpc
    have hm5 : (5 : ℝ) ≤ m := by
      have h5 : 5 ≤ sol.n * padicValNat p sol.c := by have := sol.hn; nlinarith
      dsimp only [m]; exact_mod_cast h5
    have he2 : e2 ≤ 1 := by simp only [e2]; split <;> norm_num
    have hcv : 0 ≤ c_v := mul_nonneg (by linarith) hlp
    have hdv : d_v ≤ c_v := by
      have : (m - 2 * e2 - 1) * lp ≤ (m - 2 * e2) * lp :=
        mul_le_mul_of_nonneg_right (by linarith) hlp
      exact this
    if v.abv ((sol.x 0 : 𝓞 sol.K) : sol.K) < v.abv ((sol.x 1 : 𝓞 sol.K) : sol.K) then
      mkFlag matSwap matSwap_det (wc p) c_v d_v (hwc p) hcv hdv
    else
      mkFlag matId matId_det (wc p) c_v d_v (hwc p) hcv hdv
  else if hpa : p ∣ sol.a then
    let m : ℝ := (sol.n * padicValNat p sol.a : ℕ)
    let c_v := (m / 2) * lp
    let d_v := (m / 2 - 1) * lp
    have hp : p.Prime := v.resPrime.property
    have hlp : 0 ≤ lp := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    have hcv : 0 ≤ c_v := by positivity
    have hdv : d_v ≤ c_v := mul_le_mul_of_nonneg_right (by linarith) hlp
    mkFlag matA matA_det (wa p) c_v d_v (hwa p) hcv hdv
  else if hpb : p ∣ sol.b then
    let m : ℝ := (sol.n * padicValNat p sol.b : ℕ)
    let c_v := (m / 2) * lp
    let d_v := (m / 2 - 1) * lp
    have hp : p.Prime := v.resPrime.property
    have hlp : 0 ≤ lp := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    have hcv : 0 ≤ c_v := by positivity
    have hdv : d_v ≤ c_v := mul_le_mul_of_nonneg_right (by linarith) hlp
    mkFlag matB matB_det (wb p) c_v d_v (hwb p) hcv hdv
  else
    nullFlag

/-- Proposition 3.4: Every finite place `v` fits `x = (α - b^n, α + b^n)`. -/
lemma fits_flagOf (wc wa wb : ℕ → ℝ) (hwc : ∀ p, 0 ≤ wc p) (hwa : ∀ p, 0 ≤ wa p)
    (hwb : ∀ p, 0 ≤ wb p) (v : FinPlace sol.K) :
    (sol.flagOf wc wa wb hwc hwa hwb v).Fits v (fun i => ((sol.x i : 𝓞 sol.K) : sol.K)) := by
  haveI : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  set p := v.resPrime.val
  have hp_pos : (0 : ℝ) < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast v.resPrime.property.one_lt)
  have hbn_ne : ((sol.b ^ sol.n : ℕ) : PadicAlgCl p) ≠ 0 := by
    exact_mod_cast (pow_pos sol.hb_pos sol.n).ne'
  have hal_ne : v.embedding (alpha sol.D) ≠ 0 := by
    intro h; exact alpha_ne_zero (v.embedding.injective (by rwa [map_zero]))
  set z : PadicAlgCl p := v.embedding (alpha sol.D) / ((sol.b ^ sol.n : ℕ) : PadicAlgCl p)
  have hz2 : z ^ 2 = -((sol.a ^ sol.n : ℕ) : PadicAlgCl p) / ((sol.b ^ sol.n : ℕ) : PadicAlgCl p) :=
    sol.emb_z_sq v
  have hx0_emb : v.embedding ((sol.x 0 : 𝓞 sol.K) : sol.K) =
      ((sol.b ^ sol.n : ℕ) : PadicAlgCl p) * (z - 1) := by
    rw [sol.emb_x0_eq v]; dsimp only [z]; field_simp
  have hx1_emb : v.embedding ((sol.x 1 : 𝓞 sol.K) : sol.K) =
      ((sol.b ^ sol.n : ℕ) : PadicAlgCl p) * (z + 1) := by
    rw [sol.emb_x1_eq v]; dsimp only [z]; field_simp
  unfold flagOf
  dsimp only
  by_cases hpc : p ∣ sol.c
  · rw [dif_pos hpc]
    have hpb' : ¬ p ∣ sol.b := fun h =>
      v.resPrime.property.not_dvd_one (Nat.dvd_gcd h hpc |>.trans (by rw [sol.hcop_bc]))
    have hpeel := jBound_case_c (p := p) sol.hb_pos.ne' sol.hc_pos.ne' sol.hn sol.heq hpc hpb' hz2
    by_cases hlt : v.abv ((sol.x 0 : 𝓞 sol.K) : sol.K) < v.abv ((sol.x 1 : 𝓞 sol.K) : sol.K)
    · simp only [hlt, ↓reduceIte]
      have hzm1_lt : ‖z - 1‖ < ‖z + 1‖ := by
        have h1 : ‖v.embedding ((sol.x 0 : 𝓞 sol.K) : sol.K)‖ <
            ‖v.embedding ((sol.x 1 : 𝓞 sol.K) : sol.K)‖ := by
          simpa [FinPlace.norm_embedding] using hlt
        rw [hx0_emb, hx1_emb, norm_mul, norm_mul] at h1
        exact lt_of_mul_lt_mul_left h1 (norm_nonneg _)
      have hleft : JExact (z - 1) ((sol.n * padicValNat p sol.c : ℕ) - (if p = 2 then 1 else 0))
          ((sol.n * padicValNat p sol.c : ℕ) - (if p = 2 then 1 else 0) - 1) ∧
          JExact (z + 1) (if p = 2 then 1 else 0) ((if p = 2 then 1 else 0) - 1) := by
        rcases hpeel with hl | hr
        · exact hl
        · exfalso
          have hvc : 1 ≤ padicValNat p sol.c := one_le_padicValNat_of_dvd sol.hc_pos.ne' hpc
          have hm5 : (5 : ℝ) ≤ ((sol.n * padicValNat p sol.c : ℕ) : ℝ) := by
            have : 5 ≤ sol.n * padicValNat p sol.c := by have := sol.hn; nlinarith
            exact_mod_cast this
          have he2 : (if p = 2 then (1 : ℝ) else 0) ≤ 1 := by split <;> norm_num
          have hlt2 : ‖z + 1‖ < ‖z - 1‖ := hr.2.val.norm_lt hr.1.val.bound (by linarith)
          linarith
      have hx1_ne : ((sol.x 1 : 𝓞 sol.K) : sol.K) ≠ 0 := by
        intro h0
        have := congrArg v.embedding h0
        rw [map_zero, hx1_emb] at this
        exact mul_ne_zero hbn_ne hleft.2.val.ne this
      refine ⟨?_, ?_⟩
      · simp [Flag.pivot, Flag.β, mkFlag, matSwap, hx1_ne]
      · simp only [Flag.slope, Flag.cross, Flag.pivot, Flag.α, Flag.β, mkFlag, matSwap,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, mul_one, zero_sub,
          mul_zero, mul_neg, sub_neg_eq_add, zero_add, map_div₀, map_neg, hx0_emb, hx1_emb]
        rw [mul_div_cancel_right₀ _ hp_pos.ne', mul_div_cancel_right₀ _ hp_pos.ne']
        have hslope : -(((sol.b ^ sol.n : ℕ) : PadicAlgCl p) * (z - 1)) /
            (((sol.b ^ sol.n : ℕ) : PadicAlgCl p) * (z + 1)) = -(z - 1) / (z + 1) := by
          field_simp [hbn_ne, hleft.2.val.ne]
        rw [hslope]
        have hdiv := hleft.1.neg.div_loss hleft.2
        convert hdiv.bound using 1 <;> ring
    · simp only [hlt, ↓reduceIte]
      have hzp1_le : ‖z + 1‖ ≤ ‖z - 1‖ := by
        have h1 : ‖v.embedding ((sol.x 1 : 𝓞 sol.K) : sol.K)‖ ≤
            ‖v.embedding ((sol.x 0 : 𝓞 sol.K) : sol.K)‖ := by
          simpa [FinPlace.norm_embedding] using not_lt.mp hlt
        rw [hx0_emb, hx1_emb, norm_mul, norm_mul] at h1
        exact le_of_mul_le_mul_left h1 (norm_pos_iff.mpr hbn_ne)
      have hright : JExact (z + 1) ((sol.n * padicValNat p sol.c : ℕ) - (if p = 2 then 1 else 0))
          ((sol.n * padicValNat p sol.c : ℕ) - (if p = 2 then 1 else 0) - 1) ∧
          JExact (z - 1) (if p = 2 then 1 else 0) ((if p = 2 then 1 else 0) - 1) := by
        rcases hpeel with hl | hr
        · exfalso
          have hvc : 1 ≤ padicValNat p sol.c := one_le_padicValNat_of_dvd sol.hc_pos.ne' hpc
          have hm5 : (5 : ℝ) ≤ ((sol.n * padicValNat p sol.c : ℕ) : ℝ) := by
            have : 5 ≤ sol.n * padicValNat p sol.c := by have := sol.hn; nlinarith
            exact_mod_cast this
          have he2 : (if p = 2 then (1 : ℝ) else 0) ≤ 1 := by split <;> norm_num
          have hlt2 : ‖z - 1‖ < ‖z + 1‖ := hl.2.val.norm_lt hl.1.val.bound (by linarith)
          linarith
        · exact hr
      have hx0_ne : ((sol.x 0 : 𝓞 sol.K) : sol.K) ≠ 0 := by
        intro h0
        have := congrArg v.embedding h0
        rw [map_zero, hx0_emb] at this
        exact mul_ne_zero hbn_ne hright.2.val.ne this
      refine ⟨?_, ?_⟩
      · simp [Flag.pivot, Flag.β, mkFlag, matId, hx0_ne]
      · simp only [Flag.slope, Flag.cross, Flag.pivot, Flag.α, Flag.β, mkFlag, matId,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Int.cast_zero, Int.cast_one, zero_mul, one_mul, sub_zero, mul_zero, mul_one,
          map_div₀, hx0_emb, hx1_emb]
        rw [mul_div_cancel_right₀ _ hp_pos.ne', mul_div_cancel_right₀ _ hp_pos.ne']
        have hslope : (((sol.b ^ sol.n : ℕ) : PadicAlgCl p) * (z + 1)) /
            (((sol.b ^ sol.n : ℕ) : PadicAlgCl p) * (z - 1)) = (z + 1) / (z - 1) := by
          field_simp [hbn_ne, hright.2.val.ne]
        rw [hslope]
        have hdiv := hright.1.div_loss hright.2
        convert hdiv.bound using 1 <;> ring
  · rw [dif_neg hpc]
    by_cases hpa : p ∣ sol.a
    · rw [dif_pos hpa]
      have hpb' : ¬ p ∣ sol.b := fun h =>
        v.resPrime.property.not_dvd_one (Nat.dvd_gcd hpa h |>.trans (by rw [sol.hcop_ab]))
      obtain ⟨hzm1_ne, hj⟩ := jBound_case_div_num (p := p) sol.ha.ne' sol.hb_pos.ne' sol.hn hpa hpb' hz2
      have hx0_ne : ((sol.x 0 : 𝓞 sol.K) : sol.K) ≠ 0 := by
        intro h0
        have := congrArg v.embedding h0
        rw [map_zero, hx0_emb] at this
        exact mul_ne_zero hbn_ne hzm1_ne this
      refine ⟨?_, ?_⟩
      · simp [Flag.pivot, Flag.β, mkFlag, matA, hx0_ne]
      · simp only [Flag.slope, Flag.cross, Flag.pivot, Flag.α, Flag.β, mkFlag, matA,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Int.cast_zero, Int.cast_one, Int.cast_neg, neg_mul, one_mul, sub_neg_eq_add,
          mul_one, mul_zero, sub_zero, map_div₀, map_add, hx0_emb, hx1_emb]
        rw [mul_div_cancel_right₀ _ hp_pos.ne', mul_div_cancel_right₀ _ hp_pos.ne']
        have hslope : (((sol.b ^ sol.n : ℕ) : PadicAlgCl p) * (z + 1) +
            ((sol.b ^ sol.n : ℕ) : PadicAlgCl p) * (z - 1)) /
            (((sol.b ^ sol.n : ℕ) : PadicAlgCl p) * (z - 1)) = 2 * z / (z - 1) := by
          field_simp [hbn_ne, hzm1_ne]
          ring
        rw [hslope]
        exact hj
    · rw [dif_neg hpa]
      by_cases hpb : p ∣ sol.b
      · rw [dif_pos hpb]
        set w : PadicAlgCl p := ((sol.b ^ sol.n : ℕ) : PadicAlgCl p) / v.embedding (alpha sol.D)
        have hw2 : w ^ 2 = -((sol.b ^ sol.n : ℕ) : PadicAlgCl p) / ((sol.a ^ sol.n : ℕ) : PadicAlgCl p) :=
          sol.emb_w_sq v
        obtain ⟨hwm1_ne, hj⟩ := jBound_case_div_num (p := p) sol.hb_pos.ne' sol.ha.ne' sol.hn hpb hpa hw2
        have hx0_w : v.embedding ((sol.x 0 : 𝓞 sol.K) : sol.K) =
            v.embedding (alpha sol.D) * (1 - w) := by
          rw [sol.emb_x0_eq v]; dsimp only [w]; field_simp
        have h1mw_ne : (1 : PadicAlgCl p) - w ≠ 0 := by
          intro h; exact hwm1_ne (by linear_combination -h)
        have hx0_ne : ((sol.x 0 : 𝓞 sol.K) : sol.K) ≠ 0 := by
          intro h0
          have := congrArg v.embedding h0
          rw [map_zero, hx0_w] at this
          exact mul_ne_zero hal_ne h1mw_ne this
        refine ⟨?_, ?_⟩
        · simp [Flag.pivot, Flag.β, mkFlag, matB, hx0_ne]
        · simp only [Flag.slope, Flag.cross, Flag.pivot, Flag.α, Flag.β, mkFlag, matB,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Int.cast_zero, Int.cast_one, one_mul, mul_one, mul_zero, sub_zero,
            map_div₀, map_sub, sol.emb_x0_eq v, sol.emb_x1_eq v]
          rw [mul_div_cancel_right₀ _ hp_pos.ne', mul_div_cancel_right₀ _ hp_pos.ne']
          have hx0_emb_ne : v.embedding (alpha sol.D) -
              ((sol.b ^ sol.n : ℕ) : PadicAlgCl p) ≠ 0 := by
            rw [← sol.emb_x0_eq v]
            intro h; exact hx0_ne (v.embedding.injective (by rwa [map_zero]))
          have hx0_emb_ne' : ((sol.b ^ sol.n : ℕ) : PadicAlgCl p) -
              v.embedding (alpha sol.D) ≠ 0 := fun h => hx0_emb_ne (by linear_combination -h)
          have hslope : (v.embedding (alpha sol.D) + ((sol.b ^ sol.n : ℕ) : PadicAlgCl p) -
              (v.embedding (alpha sol.D) - ((sol.b ^ sol.n : ℕ) : PadicAlgCl p))) /
              (v.embedding (alpha sol.D) - ((sol.b ^ sol.n : ℕ) : PadicAlgCl p)) =
              -(2 * w / (w - 1)) := by
            dsimp only [w]
            field_simp [hal_ne, hwm1_ne, hx0_emb_ne, hx0_emb_ne']
            ring
          rw [hslope]
          exact hj.neg
      · rw [dif_neg hpb]
        have hp2 : p ≠ 2 := by
          intro h2
          rcases sol.two_dvd_abc with h | h | h
          · exact hpa (h2 ▸ h)
          · exact hpb (h2 ▸ h)
          · exact hpc (h2 ▸ h)
        obtain ⟨hzm1_ne, _, _, hj⟩ := jBound_case_unselected (p := p)
          sol.ha.ne' sol.hb_pos.ne' sol.hc_pos.ne' sol.heq hp2 hpa hpb hpc hz2
        have hx0_ne : ((sol.x 0 : 𝓞 sol.K) : sol.K) ≠ 0 := by
          intro h0
          have := congrArg v.embedding h0
          rw [map_zero, hx0_emb] at this
          exact mul_ne_zero hbn_ne hzm1_ne this
        refine ⟨?_, ?_⟩
        · simp [Flag.pivot, Flag.β, nullFlag, matId, hx0_ne]
        · have hslope : v.embedding (nullFlag.slope
              (fun i => ((sol.x i : 𝓞 sol.K) : sol.K))) = (z + 1) / (z - 1) := by
            simp only [Flag.slope, Flag.cross, Flag.pivot, Flag.α, Flag.β, nullFlag, matId,
              Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
              Int.cast_zero, Int.cast_one, zero_mul, one_mul, sub_zero, mul_zero, mul_one,
              map_div₀, hx0_emb, hx1_emb]
            field_simp [hbn_ne, hzm1_ne]
          rw [hslope]
          simpa [nullFlag] using hj

/-- Only finitely many places have non-null flags (namely those dividing `a * b * c`). -/
lemma finite_flagOf (wc wa wb : ℕ → ℝ) (hwc : ∀ p, 0 ≤ wc p) (hwa : ∀ p, 0 ≤ wa p)
    (hwb : ∀ p, 0 ≤ wb p) :
    {v : FinPlace sol.K | ¬ (sol.flagOf wc wa wb hwc hwa hwb v).Null}.Finite := by
  have hsub : {v : FinPlace sol.K | ¬ (sol.flagOf wc wa wb hwc hwa hwb v).Null} ⊆
      (((sol.a * sol.b * sol.c).primeFactors.biUnion (fun p => pPlaces sol.K p)) :
        Set (FinPlace sol.K)) := by
    intro v hv
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Nat.mem_primeFactors,
      mem_pPlaces]
    refine ⟨v.resPrime.val, ⟨v.resPrime.property, ?_, ?_⟩, rfl⟩
    · by_contra hndvd
      apply hv
      have hpc : ¬ v.resPrime.val ∣ sol.c := fun h => hndvd (dvd_mul_of_dvd_right h _)
      have hpa : ¬ v.resPrime.val ∣ sol.a := fun h =>
        hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
      have hpb : ¬ v.resPrime.val ∣ sol.b := fun h =>
        hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
      simp [flagOf, hpc, hpa, hpb, nullFlag_null]
    · exact mul_ne_zero (mul_ne_zero sol.ha.ne' sol.hb_pos.ne') sol.hc_pos.ne'
  exact (Finset.finite_toSet _).subset hsub

end FLTSol

end FLTBook
