import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Chapter 4, Step 2 of Theorem 4.1: Finite-Range Elimination for `n = 5`

Proves `flt_five_of_le`: there are no pairwise coprime positive integers `a < b < c ≤ 7414`
satisfying `a^5 + b^5 = c^5`, following Abel's factorization proof from `book/part1_flt.tex`.
-/

namespace FLTBook

/-- The cyclotomic-like cofactor `Φ(x, y) = x^4 + x^3*y + x^2*y^2 + x*y^3 + y^4`. -/
def phi (x y : ℤ) : ℤ :=
  x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4

lemma mul_phi_eq_sub_pow_five (x y : ℤ) :
    (x - y) * phi x y = x ^ 5 - y ^ 5 := by
  unfold phi
  ring

lemma phi_mod_sub (x y : ℤ) :
    phi x y = (x - y) * (x ^ 3 + 2 * x ^ 2 * y + 3 * x * y ^ 2 + 4 * y ^ 3) + 5 * y ^ 4 := by
  unfold phi
  ring

lemma phi_of_sub_eq_five_mul (y m : ℤ) :
    phi (y + 5 * m) y =
      5 * y ^ 4 + 25 * (2 * y ^ 3 * m + 10 * y ^ 2 * m ^ 2 + 25 * y * m ^ 3 + 25 * m ^ 4) := by
  unfold phi
  ring

/-- If `d * q = z ^ 5` with `Nat.Coprime d q`, then `d` is a 5th power. -/
private lemma exists_eq_pow_five_of_mul_eq_pow_five {d q z : ℕ}
    (hd : 0 < d) (hq : 0 < q) (hcop : Nat.Coprime d q) (hmul : d * q = z ^ 5) :
    ∃ u : ℕ, d = u ^ 5 := by
  have hz : 0 < z := by
    by_contra h
    have hz0 : z = 0 := by omega
    rw [hz0] at hmul
    have : 0 < d * q := Nat.mul_pos hd hq
    omega
  have hdvd : ∀ p : ℕ, 5 ∣ d.factorization p := by
    intro p
    have hfac : (d * q).factorization p = (z ^ 5).factorization p := by
      rw [hmul]
    rw [Nat.factorization_mul hd.ne' hq.ne', Nat.factorization_pow] at hfac
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hfac
    by_cases hdp : d.factorization p = 0
    · simp [hdp]
    · have hqp : q.factorization p = 0 := by
        by_contra hqp0
        have hp_d : p ∣ d := Nat.dvd_of_factorization_pos hdp
        have hp_q : p ∣ q := Nat.dvd_of_factorization_pos hqp0
        have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors (by
          rw [Nat.mem_primeFactors]
          exact ⟨Nat.prime_of_mem_primeFactors (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr hdp), hp_d, hd.ne'⟩)
        have h1 : p ∣ Nat.gcd d q := Nat.dvd_gcd hp_d hp_q
        rw [hcop.gcd_eq_one] at h1
        exact hp_prime.not_dvd_one h1
      rw [hqp, add_zero] at hfac
      exact ⟨z.factorization p, hfac⟩
  refine ⟨d.factorization.prod (fun p k => p ^ (k / 5)), ?_⟩
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hd.ne']
  simp only [Finsupp.prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl ?_
  intro p _
  rw [← pow_mul, Nat.div_mul_cancel (hdvd p)]

/-- For coprime `x, y : ℤ`, `gcd(x - y, Φ(x, y))` divides `5`. -/
private lemma gcd_sub_phi_dvd_five {x y : ℤ} {d q : ℕ}
    (hcop : Int.gcd x y = 1) (hd : (d : ℤ) = x - y) (hq : (q : ℤ) = phi x y) :
    Nat.gcd d q ∣ 5 := by
  set g := Nat.gcd d q
  have hgd : (g : ℤ) ∣ x - y := by
    rw [← hd]
    exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_left d q)
  have hgq : (g : ℤ) ∣ phi x y := by
    rw [← hq]
    exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_right d q)
  have hg5y : (g : ℤ) ∣ 5 * y ^ 4 := by
    have hmod := phi_mod_sub x y
    have h1 : (g : ℤ) ∣ (x - y) * (x ^ 3 + 2 * x ^ 2 * y + 3 * x * y ^ 2 + 4 * y ^ 3) :=
      dvd_mul_of_dvd_left hgd _
    have h2 : (g : ℤ) ∣ phi x y - (x - y) * (x ^ 3 + 2 * x ^ 2 * y + 3 * x * y ^ 2 + 4 * y ^ 3) :=
      dvd_sub hgq h1
    rwa [show phi x y - (x - y) * (x ^ 3 + 2 * x ^ 2 * y + 3 * x * y ^ 2 + 4 * y ^ 3) = 5 * y ^ 4 by linarith] at h2
  have hg5y_nat : g ∣ 5 * y.natAbs ^ 4 := by
    have h := Int.natAbs_dvd_natAbs.mpr hg5y
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h
  have hcop_gy : Nat.Coprime g y.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : (Nat.gcd g y.natAbs : ℤ) ∣ y :=
      Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right g y.natAbs)
    have h2 : (Nat.gcd g y.natAbs : ℤ) ∣ x - y :=
      dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left g y.natAbs)) hgd
    have h3 : (Nat.gcd g y.natAbs : ℤ) ∣ x := by
      have := dvd_add h2 h1
      simpa using this
    have h4 : Nat.gcd g y.natAbs ∣ Int.gcd x y := Int.dvd_gcd h3 h1
    rw [hcop] at h4
    exact Nat.dvd_one.mp h4
  exact (hcop_gy.pow_right 4).dvd_of_dvd_mul_right hg5y_nat

/-- Abel's fifth-power dichotomy for `(x - y) * Φ(x, y) = z ^ 5` with `gcd(x, y) = 1`:
    either `5 ∤ d` and `d = u ^ 5` (with `5 ∤ u`), or `5 ∣ d` and `d = 625 * u ^ 5`. -/
private lemma abel_dichotomy {x y : ℤ} {d z : ℕ}
    (hcop : Int.gcd x y = 1) (hd_pos : 0 < d) (hd : (d : ℤ) = x - y)
    (heq : x ^ 5 - y ^ 5 = (z : ℤ) ^ 5) :
    (¬ 5 ∣ d ∧ ∃ u : ℕ, 0 < u ∧ ¬ 5 ∣ u ∧ d = u ^ 5) ∨
    (5 ∣ d ∧ ∃ u : ℕ, 0 < u ∧ d = 625 * u ^ 5) := by
  have hmul_int : (d : ℤ) * phi x y = (z : ℤ) ^ 5 := by
    rw [hd, mul_phi_eq_sub_pow_five, heq]
  have hz_pos : 0 < z := by
    by_contra h
    have hz0 : z = 0 := by omega
    rw [hz0] at heq
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at heq
    have hgt : y < x := by omega
    have hpow : y ^ 5 < x ^ 5 := (Odd.strictMono_pow (by decide : Odd 5)) hgt
    linarith
  have hphi_pos : 0 < phi x y := by
    have h1 : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd_pos
    have h2 : (0 : ℤ) < (z : ℤ) ^ 5 := by positivity
    nlinarith
  set q : ℕ := (phi x y).toNat
  have hq : (q : ℤ) = phi x y := Int.toNat_of_nonneg (le_of_lt hphi_pos)
  have hq_pos : 0 < q := by omega
  have hmul : d * q = z ^ 5 := by
    have : ((d * q : ℕ) : ℤ) = ((z ^ 5 : ℕ) : ℤ) := by
      push_cast
      rw [hq, hmul_int]
    exact Int.ofNat.inj this
  have hgcd : Nat.gcd d q ∣ 5 := gcd_sub_phi_dvd_five hcop hd hq
  by_cases h5d : 5 ∣ d
  · right
    refine ⟨h5d, ?_⟩
    -- Write x = y + 5 * m
    have h5xy : (5 : ℤ) ∣ x - y := by
      rw [← hd]
      exact Int.ofNat_dvd.mpr h5d
    rcases h5xy with ⟨m, hm⟩
    have hx : x = y + 5 * m := by linarith
    have hphi_eq := phi_of_sub_eq_five_mul y m
    rw [← hx, ← hq] at hphi_eq
    have h5q : 5 ∣ q := by
      have h5q_int : (5 : ℤ) ∣ (q : ℤ) := by
        rw [hphi_eq]
        exact ⟨y ^ 4 + 5 * (2 * y ^ 3 * m + 10 * y ^ 2 * m ^ 2 + 25 * y * m ^ 3 + 25 * m ^ 4), by ring⟩
      exact Int.ofNat_dvd.mp h5q_int
    have h25q : ¬ 25 ∣ q := by
      intro h25
      have h25_int : (25 : ℤ) ∣ (q : ℤ) := Int.ofNat_dvd.mpr h25
      have h25_5y4 : (25 : ℤ) ∣ 5 * y ^ 4 := by
        have hsub : (25 : ℤ) ∣ (q : ℤ) - 25 * (2 * y ^ 3 * m + 10 * y ^ 2 * m ^ 2 + 25 * y * m ^ 3 + 25 * m ^ 4) :=
          dvd_sub h25_int (dvd_mul_right 25 _)
        rwa [show (q : ℤ) - 25 * (2 * y ^ 3 * m + 10 * y ^ 2 * m ^ 2 + 25 * y * m ^ 3 + 25 * m ^ 4) = 5 * y ^ 4 by linarith] at hsub
      have h5y4 : (5 : ℤ) ∣ y ^ 4 := by
        rcases h25_5y4 with ⟨k, hk⟩
        exact ⟨k, by linarith⟩
      have h5y_nat : 5 ∣ y.natAbs ^ 4 := by
        have h := Int.natAbs_dvd_natAbs.mpr h5y4
        simpa [Int.natAbs_pow] using h
      have h5y : 5 ∣ y.natAbs := (Nat.prime_five.dvd_of_dvd_pow h5y_nat)
      have h5y_int : (5 : ℤ) ∣ y := Int.ofNat_dvd_left.mpr h5y
      have h5x_int : (5 : ℤ) ∣ x := by
        rw [hx]
        exact dvd_add h5y_int (dvd_mul_right 5 m)
      have h5gcd : 5 ∣ Int.gcd x y := Int.dvd_gcd h5x_int h5y_int
      rw [hcop] at h5gcd
      omega
    rcases h5q with ⟨q', hq'⟩
    have h5q' : ¬ 5 ∣ q' := by
      intro h
      rcases h with ⟨k, hk⟩
      apply h25q
      exact ⟨k, by omega⟩
    have hcop_dq' : Nat.Coprime d q' := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hdvd5 : Nat.gcd d q' ∣ 5 := by
        have h1 : Nat.gcd d q' ∣ Nat.gcd d q := by
          apply Nat.dvd_gcd (Nat.gcd_dvd_left d q')
          exact dvd_trans (Nat.gcd_dvd_right d q') ⟨5, by omega⟩
        exact dvd_trans h1 hgcd
      rcases (Nat.dvd_prime Nat.prime_five).mp hdvd5 with h1 | h5
      · exact h1
      · exfalso
        exact h5q' (h5 ▸ Nat.gcd_dvd_right d q')
    have h5z : 5 ∣ z := by
      have h5z5 : 5 ∣ z ^ 5 := by
        rw [← hmul]
        exact dvd_mul_of_dvd_left h5d q
      exact Nat.prime_five.dvd_of_dvd_pow h5z5
    rcases h5z with ⟨z', hz'⟩
    have hmul' : d * q' = 625 * z' ^ 5 := by
      have h1 : d * (5 * q') = (5 * z') ^ 5 := by rw [← hq', ← hz']; exact hmul
      have h2 : (5 * z') ^ 5 = 5 * (625 * z' ^ 5) := by ring
      have h3 : 5 * (d * q') = 5 * (625 * z' ^ 5) := by linarith
      omega
    have hcop_625_q' : Nat.Coprime 625 q' := by
      have h5_cop : Nat.Coprime 5 q' := (Nat.prime_five.coprime_iff_not_dvd).mpr h5q'
      simpa using h5_cop.pow_left 4
    have h625_d : 625 ∣ d := by
      have h625_dq' : 625 ∣ d * q' := ⟨z' ^ 5, hmul'⟩
      exact hcop_625_q'.dvd_of_dvd_mul_right h625_dq'
    rcases h625_d with ⟨d', hd'⟩
    have hmul'' : d' * q' = z' ^ 5 := by
      rw [hd'] at hmul'
      have : 625 * (d' * q') = 625 * z' ^ 5 := by linarith
      omega
    have hd'_pos : 0 < d' := by omega
    have hq'_pos : 0 < q' := by omega
    have hcop_d'q' : Nat.Coprime d' q' :=
      hcop_dq'.coprime_dvd_left ⟨625, by omega⟩
    rcases exists_eq_pow_five_of_mul_eq_pow_five hd'_pos hq'_pos hcop_d'q' hmul'' with ⟨u, hu⟩
    have hu_pos : 0 < u := by
      by_contra h
      have hu0 : u = 0 := by omega
      rw [hu0] at hu
      omega
    exact ⟨u, hu_pos, by rw [hd', hu]⟩
  · left
    refine ⟨h5d, ?_⟩
    have hcop_dq : Nat.Coprime d q := by
      rw [Nat.coprime_iff_gcd_eq_one]
      rcases (Nat.dvd_prime Nat.prime_five).mp hgcd with h1 | h5
      · exact h1
      · exfalso
        exact h5d (h5 ▸ Nat.gcd_dvd_left d q)
    rcases exists_eq_pow_five_of_mul_eq_pow_five hd_pos hq_pos hcop_dq hmul with ⟨u, hu⟩
    have hu_pos : 0 < u := by
      by_contra h
      have hu0 : u = 0 := by omega
      rw [hu0] at hu
      omega
    have h5u : ¬ 5 ∣ u := by
      intro h5u
      apply h5d
      rw [hu]
      exact dvd_pow h5u (by norm_num)
    exact ⟨u, hu_pos, h5u, hu⟩

/-- Any `d < 7414` satisfying Abel's dichotomy lies in `[1, 32, 243, 625, 1024]`. -/
private lemma mem_small_candidates {d : ℕ} (hlt : d < 7414)
    (h : (¬ 5 ∣ d ∧ ∃ u : ℕ, 0 < u ∧ ¬ 5 ∣ u ∧ d = u ^ 5) ∨
         (5 ∣ d ∧ ∃ u : ℕ, 0 < u ∧ d = 625 * u ^ 5)) :
    d ∈ ([1, 32, 243, 625, 1024] : List ℕ) := by
  rcases h with ⟨_, u, hu_pos, h5u, rfl⟩ | ⟨_, u, hu_pos, rfl⟩
  · have hu_lt : u < 6 := by
      by_contra hge
      have h6 : 6 ≤ u := by omega
      have hpow : 6 ^ 5 ≤ u ^ 5 := Nat.pow_le_pow_left h6 5
      omega
    interval_cases u <;> simp_all
  · have hu_lt : u < 2 := by
      by_contra hge
      have h2 : 2 ≤ u := by omega
      have hpow : 2 ^ 5 ≤ u ^ 5 := Nat.pow_le_pow_left h2 5
      omega
    interval_cases u
    decide

/-- Any `d < 14828` satisfying Abel's dichotomy lies in `[1, 32, 243, 625, 1024, 7776]`. -/
private lemma mem_large_candidates {d : ℕ} (hlt : d < 14828)
    (h : (¬ 5 ∣ d ∧ ∃ u : ℕ, 0 < u ∧ ¬ 5 ∣ u ∧ d = u ^ 5) ∨
         (5 ∣ d ∧ ∃ u : ℕ, 0 < u ∧ d = 625 * u ^ 5)) :
    d ∈ ([1, 32, 243, 625, 1024, 7776] : List ℕ) := by
  rcases h with ⟨_, u, hu_pos, h5u, rfl⟩ | ⟨_, u, hu_pos, rfl⟩
  · have hu_lt : u < 7 := by
      by_contra hge
      have h7 : 7 ≤ u := by omega
      have hpow : 7 ^ 5 ≤ u ^ 5 := Nat.pow_le_pow_left h7 5
      omega
    interval_cases u <;> simp_all
  · have hu_lt : u < 2 := by
      by_contra hge
      have h2 : 2 ≤ u := by omega
      have hpow : 2 ^ 5 ≤ u ^ 5 := Nat.pow_le_pow_left h2 5
      omega
    interval_cases u
    decide

/-- Exhaustive check over the tiny finite candidate set of `(A, B, C)` triples. -/
private lemma no_candidate_triple :
    ∀ A ∈ ([1, 32, 243, 625, 1024] : List ℕ),
    ∀ B ∈ ([1, 32, 243, 625, 1024] : List ℕ),
    ∀ C ∈ ([1, 32, 243, 625, 1024, 7776] : List ℕ),
    ¬ (A < B ∧ B < C ∧ A + B < C ∧ (C + A - B) % 2 = 0 ∧
       ((C + A - B) / 2) ^ 5 + ((C + B - A) / 2) ^ 5 = ((C + A + B) / 2) ^ 5) := by
  decide

/-- Chapter 4, Step 2 of Theorem 4.1 (Finite-range elimination for `n = 5`):
    No pairwise coprime positive integers `a < b < c ≤ 7414` satisfy `a^5 + b^5 = c^5`. -/
theorem flt_five_of_le (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hc : c ≤ 7414) (hcop_ab : Nat.Coprime a b) (hcop_ac : Nat.Coprime a c)
    (hcop_bc : Nat.Coprime b c) : a ^ 5 + b ^ 5 ≠ c ^ 5 := by
  intro heq
  set A : ℕ := c - b
  set B : ℕ := c - a
  set C : ℕ := a + b
  have hA_pos : 0 < A := by omega
  have hB_pos : 0 < B := by omega
  have hC_pos : 0 < C := by omega
  have hA_int : (A : ℤ) = (c : ℤ) - (b : ℤ) := by omega
  have hB_int : (B : ℤ) = (c : ℤ) - (a : ℤ) := by omega
  have hC_int : (C : ℤ) = (a : ℤ) - (-(b : ℤ)) := by omega
  have heq_int : (a : ℤ) ^ 5 + (b : ℤ) ^ 5 = (c : ℤ) ^ 5 := by
    exact_mod_cast heq
  have hA_dich := abel_dichotomy (x := (c : ℤ)) (y := (b : ℤ)) (d := A) (z := a)
    (by simpa [Int.gcd_natCast_natCast] using hcop_bc.symm)
    hA_pos hA_int (by linarith)
  have hB_dich := abel_dichotomy (x := (c : ℤ)) (y := (a : ℤ)) (d := B) (z := b)
    (by simpa [Int.gcd_natCast_natCast] using hcop_ac.symm)
    hB_pos hB_int (by linarith)
  have hC_dich := abel_dichotomy (x := (a : ℤ)) (y := -(b : ℤ)) (d := C) (z := c)
    (by simpa [Int.gcd_neg, Int.gcd_natCast_natCast] using hcop_ab)
    hC_pos hC_int (by ring_nf; linarith)
  have hA_mem : A ∈ ([1, 32, 243, 625, 1024] : List ℕ) :=
    mem_small_candidates (by omega) hA_dich
  have hB_mem : B ∈ ([1, 32, 243, 625, 1024] : List ℕ) :=
    mem_small_candidates (by omega) hB_dich
  have hC_mem : C ∈ ([1, 32, 243, 625, 1024, 7776] : List ℕ) :=
    mem_large_candidates (by omega) hC_dich
  have hb : 0 < b := by omega
  have hcab : c < a + b := by
    have hlt5 : c ^ 5 < (a + b) ^ 5 := by
      have hexp : (a + b) ^ 5 = a ^ 5 + b ^ 5 + 5 * a * b * (a ^ 3 + 2 * a ^ 2 * b + 2 * a * b ^ 2 + b ^ 3) := by
        ring
      have hpos : 0 < 5 * a * b * (a ^ 3 + 2 * a ^ 2 * b + 2 * a * b ^ 2 + b ^ 3) := by positivity
      omega
    by_contra hge
    have hle : a + b ≤ c := by omega
    have := Nat.pow_le_pow_left hle 5
    omega
  have hAB : A < B := by omega
  have hBC : B < C := by omega
  have hABC : A + B < C := by omega
  have ha_eq : a = (C + A - B) / 2 := by omega
  have hb_eq : b = (C + B - A) / 2 := by omega
  have hc_eq : c = (C + A + B) / 2 := by omega
  have hpar : (C + A - B) % 2 = 0 := by omega
  have hcontra := no_candidate_triple A hA_mem B hB_mem C hC_mem
  apply hcontra
  refine ⟨hAB, hBC, hABC, hpar, ?_⟩
  rw [← ha_eq, ← hb_eq, ← hc_eq]
  exact heq

end FLTBook
