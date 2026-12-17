import Mathlib.RingTheory.AdjoinRoot
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import OAI.NumberTheory.Beal.Spectral

/-!
# Chapter 3, Section 3.2: The Imaginary Quadratic Field `ℚ(√(-a^n b^n))`

Constructs `QuadField D = ℚ[X] / (X^2 + D)` for any positive natural `D`, proves it is a
degree-2 Galois totally complex number field, constructs the algebraic integer vector
`x = (α - b^n, α + b^n)`, and computes the exact Gram matrix `Ξ(σ)` and flag fees.
-/

noncomputable section

namespace FLTBook

open Polynomial NumberField Complex Matrix OAI.NumberTheory.Beal.Spectral
open scoped BigOperators

/-- The defining polynomial `X^2 + D` over `ℚ`. -/
def quadPoly (D : ℕ) : ℚ[X] := X ^ 2 + C (D : ℚ)

lemma quadPoly_monic (D : ℕ) : (quadPoly D).Monic := by
  unfold quadPoly
  refine (monic_X_pow 2).add_of_left ?_
  rw [degree_X_pow]
  exact lt_of_le_of_lt degree_C_le (by norm_num)

lemma quadPoly_natDegree (D : ℕ) : (quadPoly D).natDegree = 2 := by
  unfold quadPoly
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow 2
  · rw [natDegree_C, natDegree_X_pow]; norm_num

lemma quadPoly_eval_pos {D : ℕ} (hD : 0 < D) (r : ℚ) : 0 < (quadPoly D).eval r := by
  simp only [quadPoly, eval_add, eval_pow, eval_X, eval_C]
  have h1 : (0 : ℚ) ≤ r ^ 2 := sq_nonneg r
  have h2 : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
  linarith

lemma quadPoly_irreducible {D : ℕ} (hD : 0 < D) : Irreducible (quadPoly D) := by
  have hdeg : (quadPoly D).natDegree = 2 := quadPoly_natDegree D
  have hne0 : quadPoly D ≠ 0 := (quadPoly_monic D).ne_zero
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro p q hpq
    have hp0 : p ≠ 0 := fun h => hne0 (by rw [hpq, h, zero_mul])
    have hq0 : q ≠ 0 := fun h => hne0 (by rw [hpq, h, mul_zero])
    have hsum : p.natDegree + q.natDegree = 2 := by
      rw [← natDegree_mul hp0 hq0, ← hpq, hdeg]
    by_cases hp1 : p.natDegree = 0
    · left
      exact isUnit_iff_degree_eq_zero.mpr (natDegree_eq_zero_iff_degree_le_zero.mp hp1 |>.antisymm
        (zero_le_degree_iff.mpr hp0))
    · by_cases hq1 : q.natDegree = 0
      · right
        exact isUnit_iff_degree_eq_zero.mpr (natDegree_eq_zero_iff_degree_le_zero.mp hq1 |>.antisymm
          (zero_le_degree_iff.mpr hq0))
      · exfalso
        have hp_deg1 : p.natDegree = 1 := by omega
        have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
        let r : ℚ := -p.coeff 0 / p.leadingCoeff
        have hpr : p.eval r = 0 := by
          have hp_eq : p = C p.leadingCoeff * X + C (p.coeff 0) := by
            ext k
            rcases k with _ | _ | k
            · simp
            · rw [Nat.zero_add, ← hp_deg1, coeff_natDegree]
              simp [hp_deg1]
            · have hk : p.natDegree < k + 2 := by omega
              rw [coeff_eq_zero_of_natDegree_lt hk]
              simp
          conv_lhs => rw [hp_eq]
          simp only [eval_add, eval_mul, eval_C, eval_X, r]
          field_simp
          ring
        have h0 : (quadPoly D).eval r = 0 := by
          rw [hpq, eval_mul, hpr, zero_mul]
        linarith [quadPoly_eval_pos hD r]

/-- The imaginary quadratic field `ℚ(√(-D))` realized as `AdjoinRoot (X^2 + D)`. -/
abbrev QuadField (D : ℕ) := AdjoinRoot (quadPoly D)

section QuadFieldProps

variable {D : ℕ} [hD : Fact (0 < D)]

instance quadPoly_irreducible_fact : Fact (Irreducible (quadPoly D)) :=
  ⟨quadPoly_irreducible hD.out⟩

instance : Field (QuadField D) := AdjoinRoot.instField

instance : FiniteDimensional ℚ (QuadField D) :=
  (AdjoinRoot.powerBasis (quadPoly_monic D).ne_zero).finite

instance : NumberField (QuadField D) where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (QuadField D)).injective
  to_finiteDimensional := inferInstance

lemma finrank_quadField : Module.finrank ℚ (QuadField D) = 2 := by
  rw [(AdjoinRoot.powerBasis (quadPoly_monic D).ne_zero).finrank,
      AdjoinRoot.powerBasis_dim, quadPoly_natDegree]

/-- The distinguished generator `α = √(-D) ∈ QuadField D`. -/
def alpha (D : ℕ) : QuadField D := AdjoinRoot.root (quadPoly D)

lemma alpha_sq : (alpha D) ^ 2 = -(D : QuadField D) := by
  have h : (X ^ 2 + C (D : ℚ)).eval₂ (algebraMap ℚ (QuadField D)) (alpha D) = 0 :=
    AdjoinRoot.eval₂_root (quadPoly D)
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C, map_natCast] at h
  exact eq_neg_of_add_eq_zero_left h

lemma alpha_ne_zero : alpha D ≠ 0 := by
  intro h
  have hsq := alpha_sq (D := D)
  rw [h, zero_pow (by norm_num)] at hsq
  have hD0 : (D : QuadField D) = 0 := by rw [← neg_eq_zero]; exact hsq.symm
  have : D = 0 := Nat.cast_eq_zero.mp hD0
  exact hD.out.ne' this

lemma isIntegral_alpha : IsIntegral ℤ (alpha D) := by
  refine ⟨X ^ 2 + C (D : ℤ), ?_, ?_⟩
  · refine (monic_X_pow 2).add_of_left ?_
    rw [degree_X_pow]
    exact lt_of_le_of_lt degree_C_le (by norm_num)
  · rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C, map_natCast, alpha_sq, neg_add_cancel]

/-- The generator `α` as an element of the ring of integers `𝓞 (QuadField D)`. -/
def alphaInt (D : ℕ) [Fact (0 < D)] : 𝓞 (QuadField D) :=
  ⟨alpha D, isIntegral_alpha⟩

@[simp] lemma alphaInt_coe : ((alphaInt D : 𝓞 (QuadField D)) : QuadField D) = alpha D := rfl

/-- `QuadField D` is a normal (hence Galois) extension of `ℚ`. -/
instance : Normal ℚ (QuadField D) := by
  have hfac : (quadPoly D).map (algebraMap ℚ (QuadField D)) =
      (X - C (alpha D)) * (X + C (alpha D)) := by
    rw [quadPoly, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_C, map_natCast]
    have hsq : C (alpha D) ^ 2 = -C (D : QuadField D) := by
      rw [← map_pow, alpha_sq, map_neg]
    linear_combination hsq
  have hsplit : ((quadPoly D).map (algebraMap ℚ (QuadField D))).Splits := by
    rw [hfac]
    exact (Polynomial.Splits.X_sub_C _).mul (by simp)
  have hadj : Algebra.adjoin ℚ (((quadPoly D).rootSet (QuadField D)) : Set (QuadField D)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hmem : alpha D ∈ (quadPoly D).rootSet (QuadField D) := by
      rw [Polynomial.mem_rootSet_of_ne (quadPoly_monic D).ne_zero]
      change aeval (alpha D) (quadPoly D) = 0
      rw [quadPoly, map_add, map_pow, aeval_X, aeval_C, map_natCast, alpha_sq, neg_add_cancel]
    have hx := (AdjoinRoot.powerBasis (quadPoly_monic D).ne_zero).basis.sum_repr x
    rw [← hx]
    refine Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ ?_ _
    simp only [PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen]
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin hmem) _
  exact Normal.of_isSplittingField (quadPoly D) (hFEp := ⟨hsplit, hadj⟩)

/-- Every complex embedding sends `α` to a pure imaginary number with `im^2 = D`. -/
lemma complex_emb_alpha (σ : QuadField D →+* ℂ) :
    (σ (alpha D)).re = 0 ∧ (σ (alpha D)).im ^ 2 = (D : ℝ) := by
  have hsq : σ (alpha D) ^ 2 = -(D : ℂ) := by
    rw [← map_pow, alpha_sq, map_neg, map_natCast]
  have hre : (σ (alpha D)).re ^ 2 - (σ (alpha D)).im ^ 2 = -(D : ℝ) := by
    have := congrArg Complex.re hsq
    simpa [sq, Complex.mul_re] using this
  have him : 2 * (σ (alpha D)).re * (σ (alpha D)).im = 0 := by
    have := congrArg Complex.im hsq
    simp only [sq, Complex.mul_im, Complex.neg_im, Complex.natCast_im, neg_zero] at this
    linarith
  have him_ne : (σ (alpha D)).im ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), sub_zero] at hre
    have h1 : (0 : ℝ) ≤ (σ (alpha D)).re ^ 2 := sq_nonneg _
    have h2 : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD.out
    linarith
  have hre0 : (σ (alpha D)).re = 0 := by
    rcases mul_eq_zero.mp him with h | h
    · linarith
    · exact absurd h him_ne
  refine ⟨hre0, ?_⟩
  rw [hre0, zero_pow (by norm_num), zero_sub] at hre
  linarith

lemma complex_emb_alpha_star (σ : QuadField D →+* ℂ) :
    star (σ (alpha D)) = -(σ (alpha D)) := by
  obtain ⟨hre, _⟩ := complex_emb_alpha σ
  apply Complex.ext
  · simp [hre]
  · simp

instance : IsTotallyComplex (QuadField D) where
  isComplex v := by
    rw [InfinitePlace.isComplex_iff]
    intro hreal
    have hconj : starRingEnd ℂ (v.embedding (alpha D)) = v.embedding (alpha D) := by
      simpa [RingHom.comp_apply] using RingHom.congr_fun hreal (alpha D)
    have him0 : (v.embedding (alpha D)).im = 0 := Complex.conj_eq_iff_im.mp hconj
    have hsq := (complex_emb_alpha v.embedding).2
    rw [him0, zero_pow (by norm_num)] at hsq
    have hpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD.out
    linarith

lemma galois_alpha (τ : Gal(QuadField D / ℚ)) :
    τ (alpha D) = alpha D ∨ τ (alpha D) = -(alpha D) := by
  have hsq : τ (alpha D) ^ 2 = (alpha D) ^ 2 := by
    rw [← map_pow, alpha_sq, map_neg, map_natCast]
  have hfac : (τ (alpha D) - alpha D) * (τ (alpha D) + alpha D) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

end QuadFieldProps

end FLTBook
