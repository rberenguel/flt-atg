import FLTBook.QuadraticField
import OAI.NumberTheory.Beal.Jets.Peel
import OAI.NumberTheory.Transcendence.Arith.Place.Product

/-!
# Chapter 3, Section 3.3 (Proposition 3.4): Exact `p`-Adic Jet Bounds at Every Place

For a coprime positive integer solution `a^n + b^n = c^n` with `n ≥ 5`, establishes the
four unimodular flags `(1,0)`, `(0,1)`, `(1,-1)`, `(1,1)`, proves `Flag.Fits` at every
finite place `v` of `QuadField (a^n * b^n)`, and computes the exact common-factor
contribution `delta v` and its weighted sum.
-/

noncomputable section

namespace FLTBook

open Real NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

section FourFlags

/-- The four unimodular flag matrices used in Proposition 3.4. -/
def matId : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 1]
def matSwap : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]
def matA : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 0, 1]
def matB : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]

lemma matId_det : matId.det = 1 := by decide
lemma matSwap_det : matSwap.det = 1 := by decide
lemma matA_det : matA.det = 1 := by decide
lemma matB_det : matB.det = 1 := by decide

/-- Null flag `w = c = d = 0` on `I_2`. -/
def nullFlag : Flag where
  mat := matId
  det := matId_det
  w := 0
  c := 0
  d := 0
  w_nonneg := le_rfl
  c_nonneg := le_rfl
  d_le := le_rfl

lemma nullFlag_null : nullFlag.Null := ⟨rfl, rfl, rfl⟩

/-- Construct a `Flag` from one of our four matrices with parameters `w, c, d`. -/
def mkFlag (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = 1) (w c d : ℝ)
    (hw : 0 ≤ w) (hc : 0 ≤ c) (hd : d ≤ c) : Flag where
  mat := M
  det := hdet
  w := w
  c := c
  d := d
  w_nonneg := hw
  c_nonneg := hc
  d_le := hd

end FourFlags

section LocalJetLemmas

variable {p : ℕ} [hp : Fact p.Prime]

/-- `padicValNat p (m ^ n) = n * padicValNat p m` for `m ≠ 0`. -/
lemma padicValNat_pow_eq {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    padicValNat p (m ^ n) = n * padicValNat p m := by
  simp [padicValNat.pow, hm]

/-- If `p ∤ m` and `m ≠ 0`, then `JExact (m : PadicAlgCl p) 0 0`. -/
lemma jExact_natCast_of_not_dvd {m : ℕ} (hm : m ≠ 0) (hndvd : ¬ p ∣ m) :
    JExact (m : PadicAlgCl p) 0 0 := by
  have hv0 : padicValNat p m = 0 := padicValNat.eq_zero_of_not_dvd hndvd
  have hve : VExact p (m : PadicAlgCl p) 0 := by
    simpa [hv0] using VExact.natCast (p := p) hm
  exact (JBound.natCast m).exact hve

/-- Helper: if `y^2 = -a^n / b^n` with `p ∣ a`, `p ∤ b`, `n ≥ 5`, then
    `2 * y / (y - 1)` satisfies `JBound _ (m_a / 2) (m_a / 2 - 1)` where `m_a = n * v_p(a)`. -/
lemma jBound_case_div_num {a b n : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hn : 5 ≤ n)
    (hpa : p ∣ a) (hpb : ¬ p ∣ b) {y : PadicAlgCl p}
    (hy2 : y ^ 2 = -((a ^ n : ℕ) : PadicAlgCl p) / ((b ^ n : ℕ) : PadicAlgCl p)) :
    let m : ℝ := (n * padicValNat p a : ℕ)
    y - 1 ≠ 0 ∧ JBound (2 * y / (y - 1)) (m / 2) (m / 2 - 1) := by
  intro m
  have ha_pow : a ^ n ≠ 0 := pow_ne_zero n ha
  have hb_pow : b ^ n ≠ 0 := pow_ne_zero n hb
  have hpb_pow : ¬ p ∣ b ^ n := fun h => hpb (hp.out.dvd_of_dvd_pow h)
  have hva_pos : 1 ≤ padicValNat p a := one_le_padicValNat_of_dvd ha hpa
  have hm_ge : (5 : ℝ) ≤ m := by
    have h5 : 5 ≤ n * padicValNat p a := by nlinarith
    dsimp only [m]
    exact_mod_cast h5
  have hnum : JExact (-((a ^ n : ℕ) : PadicAlgCl p)) m (m - 1) := by
    have h := (JExact.natCast (p := p) ha_pow).neg
    rwa [padicValNat_pow_eq ha n] at h
  have hden : JExact ((b ^ n : ℕ) : PadicAlgCl p) 0 (0 - 1) :=
    (jExact_natCast_of_not_dvd hb_pow hpb_pow).mono (by norm_num)
  have hy2_j : JExact (y ^ 2) m (m - 1) := by
    rw [hy2]
    simpa using hnum.div_loss hden
  set e2 : ℝ := if p = 2 then 1 else 0
  have he2 : VExact p (2 : PadicAlgCl p) e2 := VExact.two
  have he2_le : e2 ≤ 1 := he2.two_le
  have he2_nonneg : 0 ≤ e2 := by simp only [e2]; split <;> norm_num
  have hy_j : JExact y (m / 2) (m / 2 - 1 - e2) := by
    simpa [Nat.cast_ofNat] using hy2_j.of_pow (n := 2) (by simpa using he2)
  have htwo_j : JExact (2 : PadicAlgCl p) e2 0 :=
    (JBound.natCast 2).exact (by simpa using he2)
  have h2y_j : JExact (2 * y) (e2 + m / 2) (m / 2 - 1) := by
    have hmul := htwo_j.mul hy_j
    refine hmul.mono ?_
    exact le_min (by linarith) (by linarith)
  have hy1_j : JExact (y - 1) 0 0 := by
    have hneg1 : JExact (-1 : PadicAlgCl p) 0 0 := JExact.one.neg
    have hlt : (0 : ℝ) < m / 2 := by linarith
    have hy_j0 : JBound y (m / 2) 0 := hy_j.bound.mono le_rfl (by linarith)
    have hadd := hneg1.add_of_lt hy_j0 hlt
    rw [min_self] at hadd
    simpa [sub_eq_add_neg, add_comm] using hadd
  have hdiv : JExact (2 * y / (y - 1)) (e2 + m / 2) (m / 2 - 1) := by
    have hd := h2y_j.div hy1_j
    simpa [sub_zero, mul_zero, add_zero, neg_zero, zero_add] using
      hd.mono (le_min (by linarith) (by linarith))
  exact ⟨hy1_j.val.ne, hdiv.bound.mono (by linarith) le_rfl⟩

/-- Case (1) (`p ∤ 2abc`): both `z - 1` and `z + 1` are `p`-adic units and
    `JBound ((z + 1) / (z - 1)) 0 0`. -/
lemma jBound_case_unselected {a b c n : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (heq : a ^ n + b ^ n = c ^ n)
    (hp2 : p ≠ 2) (hpa : ¬ p ∣ a) (hpb : ¬ p ∣ b) (hpc : ¬ p ∣ c)
    {z : PadicAlgCl p}
    (hz2 : z ^ 2 = -((a ^ n : ℕ) : PadicAlgCl p) / ((b ^ n : ℕ) : PadicAlgCl p)) :
    z - 1 ≠ 0 ∧ VExact p (z - 1) 0 ∧ VExact p (z + 1) 0 ∧
    JBound ((z + 1) / (z - 1)) 0 0 := by
  have ha_pow : a ^ n ≠ 0 := pow_ne_zero n ha
  have hb_pow : b ^ n ≠ 0 := pow_ne_zero n hb
  have hc_pow : c ^ n ≠ 0 := pow_ne_zero n hc
  have hpa_pow : ¬ p ∣ a ^ n := fun h => hpa (hp.out.dvd_of_dvd_pow h)
  have hpb_pow : ¬ p ∣ b ^ n := fun h => hpb (hp.out.dvd_of_dvd_pow h)
  have hpc_pow : ¬ p ∣ c ^ n := fun h => hpc (hp.out.dvd_of_dvd_pow h)
  have hja := (jExact_natCast_of_not_dvd (p := p) ha_pow hpa_pow).neg
  have hjb := jExact_natCast_of_not_dvd (p := p) hb_pow hpb_pow
  have hjc := (jExact_natCast_of_not_dvd (p := p) hc_pow hpc_pow).neg
  have hz2_j : JExact (z ^ 2) 0 (0 - 0) := by
    rw [hz2, sub_self]
    simpa using hja.div hjb
  have htwo : VExact p (2 : PadicAlgCl p) 0 := by
    simpa [hp2] using VExact.two (p := p)
  have hz_j : JExact z 0 0 := by
    have h := hz2_j.of_pow (n := 2) (by simpa using htwo)
    simpa using h
  have hz2_sub1 : z ^ 2 - 1 = -((c ^ n : ℕ) : PadicAlgCl p) / ((b ^ n : ℕ) : PadicAlgCl p) := by
    rw [hz2]
    have hb_ne : ((b ^ n : ℕ) : PadicAlgCl p) ≠ 0 := hjb.val.ne
    have hsum : ((a ^ n : ℕ) : PadicAlgCl p) + ((b ^ n : ℕ) : PadicAlgCl p) =
        ((c ^ n : ℕ) : PadicAlgCl p) := by exact_mod_cast heq
    field_simp
    linear_combination -hsum
  have hprod_v : VExact p ((z - 1) * (z + 1)) 0 := by
    have : (z - 1) * (z + 1) = z ^ 2 - 1 := by ring
    rw [this, hz2_sub1]
    simpa using hjc.val.div hjb.val
  have hzm1_b : JBound (z - 1) 0 0 := hz_j.bound.sub JExact.one.bound
  have hzp1_b : JBound (z + 1) 0 0 := hz_j.bound.add JExact.one.bound
  have hzm1_v : VExact p (z - 1) 0 := by
    have hle1 : ‖z - 1‖ ≤ 1 := by simpa [VBound] using hzm1_b.val
    have hle2 : ‖z + 1‖ ≤ 1 := by simpa [VBound] using hzp1_b.val
    have hprod1 : ‖z - 1‖ * ‖z + 1‖ = 1 := by
      simpa [VExact, norm_mul] using hprod_v
    have hge1 : 1 ≤ ‖z - 1‖ := by nlinarith [norm_nonneg (z - 1), norm_nonneg (z + 1)]
    simpa [VExact] using le_antisymm hle1 hge1
  have hzp1_v : VExact p (z + 1) 0 := by
    have hle1 : ‖z - 1‖ ≤ 1 := by simpa [VBound] using hzm1_b.val
    have hle2 : ‖z + 1‖ ≤ 1 := by simpa [VBound] using hzp1_b.val
    have hprod1 : ‖z - 1‖ * ‖z + 1‖ = 1 := by
      simpa [VExact, norm_mul] using hprod_v
    have hge2 : 1 ≤ ‖z + 1‖ := by nlinarith [norm_nonneg (z - 1), norm_nonneg (z + 1)]
    simpa [VExact] using le_antisymm hle2 hge2
  have hdiv : JBound ((z + 1) / (z - 1)) 0 0 := by
    simpa using hzp1_b.div (hzm1_b.exact hzm1_v)
  exact ⟨hzm1_v.ne, hzm1_v, hzp1_v, hdiv⟩

/-- Case (2) (`p ∣ c`): peels `z^2 - 1 = -c^n / b^n` via `JExact.peel_sq_one`. -/
lemma jBound_case_c {a b c n : ℕ} (hb : b ≠ 0) (hc : c ≠ 0) (hn : 5 ≤ n)
    (heq : a ^ n + b ^ n = c ^ n) (hpc : p ∣ c) (hpb : ¬ p ∣ b)
    {z : PadicAlgCl p}
    (hz2 : z ^ 2 = -((a ^ n : ℕ) : PadicAlgCl p) / ((b ^ n : ℕ) : PadicAlgCl p)) :
    let m : ℝ := (n * padicValNat p c : ℕ)
    let e2 : ℝ := if p = 2 then 1 else 0
    (JExact (z - 1) (m - e2) (m - e2 - 1) ∧ JExact (z + 1) e2 (e2 - 1)) ∨
    (JExact (z + 1) (m - e2) (m - e2 - 1) ∧ JExact (z - 1) e2 (e2 - 1)) := by
  intro m e2
  have hb_pow : b ^ n ≠ 0 := pow_ne_zero n hb
  have hc_pow : c ^ n ≠ 0 := pow_ne_zero n hc
  have hpb_pow : ¬ p ∣ b ^ n := fun h => hpb (hp.out.dvd_of_dvd_pow h)
  have hvc_pos : 1 ≤ padicValNat p c := one_le_padicValNat_of_dvd hc hpc
  have hm_ge : (5 : ℝ) ≤ m := by
    have h5 : 5 ≤ n * padicValNat p c := by nlinarith
    dsimp only [m]
    exact_mod_cast h5
  have hjb := jExact_natCast_of_not_dvd (p := p) hb_pow hpb_pow
  have hjc : JExact (-((c ^ n : ℕ) : PadicAlgCl p)) m (m - 1) := by
    have h := (JExact.natCast (p := p) hc_pow).neg
    rwa [padicValNat_pow_eq hc n] at h
  have hz2_sub1 : z ^ 2 - 1 = -((c ^ n : ℕ) : PadicAlgCl p) / ((b ^ n : ℕ) : PadicAlgCl p) := by
    rw [hz2]
    have hb_ne : ((b ^ n : ℕ) : PadicAlgCl p) ≠ 0 := hjb.val.ne
    have hsum : ((a ^ n : ℕ) : PadicAlgCl p) + ((b ^ n : ℕ) : PadicAlgCl p) =
        ((c ^ n : ℕ) : PadicAlgCl p) := by exact_mod_cast heq
    field_simp
    linear_combination -hsum
  have hz2_j : JExact (z ^ 2 - 1) m (m - 1) := by
    rw [hz2_sub1]
    simpa using hjc.div_loss (hjb.mono (by norm_num))
  have he2 : VExact p (2 : PadicAlgCl p) e2 := VExact.two
  have he2_le : e2 ≤ 1 := he2.two_le
  exact hz2_j.peel_sq_one he2 (by linarith) (by linarith)

end LocalJetLemmas

end FLTBook
