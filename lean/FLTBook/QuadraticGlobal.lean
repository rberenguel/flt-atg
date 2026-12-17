import FLTBook.QuadraticFlags
import OAI.NumberTheory.Beal.SpectralBound.Inequality

/-!
# Chapter 3, Section 3.4: Global Assembly (`delta_sum_ge`, `stable_flagOf`, `spectral_master_bound`)

Completes the global setup for any hypothetical FLT solution `sol : FLTSol`, proving:
1. `delta_sum_ge`: the common-factor lower bound on `∑ᶠ v, v.place.weight * delta v x`.
2. `stable_flagOf`: the 4-direction semistability criterion for `sol.flagOf`.
3. `mkInput` and `spectral_master_bound`: assembly of `Spectral.Input sol.K` and application
   of `OAI.NumberTheory.Beal.Spectral.inequality`.
-/

noncomputable section

namespace FLTBook

open Real NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

namespace FLTSol

variable (sol : FLTSol)

/-! ### Helper lemmas on `pPlaces`, `x`, and `finsum` -/

lemma sum_weight_pPlaces (p : ℕ) [hp : Fact p.Prime] :
    ∑ v ∈ pPlaces sol.K p, v.place.weight = 1 := by
  let b : Option Nat.Primes := some ⟨p, hp.out⟩
  have hbase := Place.sum_weight_base sol.K b
  have hsupp : Function.support (fun v : Place sol.K => if v.base = b then v.weight else 0) ⊆
      ((pPlaces sol.K p).image Place.fin : Set (Place sol.K)) := by
    intro v hv
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hv
    cases v with
    | inf w =>
      simp [b, Place.base] at hv
    | fin w =>
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_pPlaces]
      refine ⟨w, ?_, rfl⟩
      have h1 : w.resPrime = ⟨p, hp.out⟩ := Option.some.inj hv.1
      exact congrArg Subtype.val h1
  rw [finsum_eq_sum_of_support_subset _ hsupp] at hbase
  rw [Finset.sum_image (fun _ _ _ _ h => Place.fin_injective h)] at hbase
  rw [← hbase]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvp : v.resPrime.val = p := mem_pPlaces.mp hv
  have hvb : v.place.base = b := by
    change some v.resPrime = some ⟨p, hp.out⟩
    exact congrArg some (Subtype.ext hvp)
  simp [hvb]

lemma x0_ne_zero : ((sol.x 0 : 𝓞 sol.K) : sol.K) ≠ 0 := by
  intro h
  rw [sol.x_coe_0, sub_eq_zero] at h
  have hsq : (alpha sol.D) ^ 2 = ((sol.b ^ sol.n : sol.K)) ^ 2 := congrArg (· ^ 2) h
  rw [alpha_sq] at hsq
  have hsum : ((sol.D + (sol.b ^ sol.n) ^ 2 : ℕ) : sol.K) = 0 := by
    push_cast
    linear_combination -hsq
  have h0 : sol.D + (sol.b ^ sol.n) ^ 2 = 0 := Nat.cast_eq_zero.mp hsum
  have hD := sol.D_pos
  omega

private lemma finset_sum_le_finsum {α : Type*} {f : α → ℝ} (hf_supp : Function.HasFiniteSupport f)
    (hf_nn : ∀ a, 0 ≤ f a) (S : Finset α) :
    ∑ a ∈ S, f a ≤ ∑ᶠ a, f a := by
  rw [finsum_eq_sum_of_support_subset f (s := S ∪ hf_supp.toFinset)
    (fun a ha => Finset.mem_coe.mpr (Finset.mem_union_right _ (hf_supp.mem_toFinset.mpr ha)))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun a _ _ => hf_nn a)

/-! ### 1. Common-factor lower bound `delta_sum_ge` -/

lemma delta_nonneg (v : FinPlace sol.K) :
    0 ≤ delta v (fun i => ((sol.x i : 𝓞 sol.K) : sol.K)) := by
  unfold delta
  have h0 : v.abv ((sol.x 0 : 𝓞 sol.K) : sol.K) ≤ 1 := v.abv_le_one (sol.x 0)
  have h1 : v.abv ((sol.x 1 : 𝓞 sol.K) : sol.K) ≤ 1 := v.abv_le_one (sol.x 1)
  have hnn : 0 ≤ max (v.abv ((sol.x 0 : 𝓞 sol.K) : sol.K)) (v.abv ((sol.x 1 : 𝓞 sol.K) : sol.K)) :=
    le_max_of_le_left (v.abv.nonneg _)
  have hle : max (v.abv ((sol.x 0 : 𝓞 sol.K) : sol.K)) (v.abv ((sol.x 1 : 𝓞 sol.K) : sol.K)) ≤ 1 :=
    max_le h0 h1
  linarith [Real.log_nonpos hnn hle]

lemma hasFiniteSupport_delta :
    Function.HasFiniteSupport (fun v : FinPlace sol.K =>
      v.place.weight * delta v (fun i => ((sol.x i : 𝓞 sol.K) : sol.K))) := by
  have hev := Place.eventually_iff_fin.mp
    (Place.eventually_one (x := ((sol.x 0 : 𝓞 sol.K) : sol.K)) sol.x0_ne_zero)
  rw [Filter.eventually_cofinite] at hev
  refine hev.subset fun v hv => ?_
  intro habv1
  apply hv
  have h0 : v.abv ((sol.x 0 : 𝓞 sol.K) : sol.K) = 1 := habv1
  have h1 : v.abv ((sol.x 1 : 𝓞 sol.K) : sol.K) ≤ 1 := v.abv_le_one (sol.x 1)
  have hmax : max (v.abv ((sol.x 0 : 𝓞 sol.K) : sol.K)) (v.abv ((sol.x 1 : 𝓞 sol.K) : sol.K)) = 1 := by
    rw [h0]
    exact max_eq_left h1
  simp [delta, hmax]

lemma delta_case_b {p : ℕ} (hp : p.Prime) (hpb : p ∣ sol.b) {v : FinPlace sol.K}
    (hv : v ∈ pPlaces sol.K p) :
    delta v (fun i => ((sol.x i : 𝓞 sol.K) : sol.K)) =
      (sol.n * padicValNat p sol.b : ℕ) / 2 * Real.log (p : ℝ) := by
  have hvp : v.resPrime.val = p := mem_pPlaces.mp hv
  have : Fact p.Prime := ⟨hp⟩
  let u : PPlace sol.K p := ⟨v, hvp⟩
  have hpa : ¬ p ∣ sol.a := fun h =>
    hp.not_dvd_one (Nat.dvd_gcd h hpb |>.trans (by rw [sol.hcop_ab]))
  have ha_pow : sol.a ^ sol.n ≠ 0 := pow_ne_zero sol.n sol.ha.ne'
  have hb_pow : sol.b ^ sol.n ≠ 0 := pow_ne_zero sol.n sol.hb_pos.ne'
  have hpa_pow : ¬ p ∣ sol.a ^ sol.n := fun h => hpa (hp.dvd_of_dvd_pow h)
  have hnorm_a : ‖((sol.a ^ sol.n : ℕ) : PadicAlgCl p)‖ = 1 := by
    have h := (jExact_natCast_of_not_dvd (p := p) ha_pow hpa_pow).val
    simpa [VExact] using h
  set m : ℝ := ((sol.n * padicValNat p sol.b : ℕ) : ℝ)
  have hnorm_b : ‖((sol.b ^ sol.n : ℕ) : PadicAlgCl p)‖ = (p : ℝ) ^ (-m) := by
    have h := VExact.natCast (p := p) hb_pow
    rw [padicValNat_pow_eq sol.hb_pos.ne' sol.n] at h
    simpa [VExact, m] using h
  have hsq : u.embedding (alpha sol.D) ^ 2 =
      -((sol.a ^ sol.n : ℕ) : PadicAlgCl p) * ((sol.b ^ sol.n : ℕ) : PadicAlgCl p) := by
    rw [← map_pow, alpha_sq, map_neg, map_natCast]
    simp [D, Nat.cast_mul, neg_mul]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hnorm_al_sq : ‖u.embedding (alpha sol.D)‖ ^ 2 = ((p : ℝ) ^ (-(m / 2))) ^ 2 := by
    rw [← norm_pow, hsq, norm_mul, norm_neg, hnorm_a, one_mul, hnorm_b, ← Real.rpow_natCast,
        ← Real.rpow_mul hp_pos.le]
    congr 1
    push_cast
    ring
  have hnorm_al : ‖u.embedding (alpha sol.D)‖ = (p : ℝ) ^ (-(m / 2)) := by
    have h1 : 0 ≤ ‖u.embedding (alpha sol.D)‖ := norm_nonneg _
    have h2 : 0 ≤ (p : ℝ) ^ (-(m / 2)) := Real.rpow_nonneg hp_pos.le _
    nlinarith [sq_nonneg (‖u.embedding (alpha sol.D)‖ - (p : ℝ) ^ (-(m / 2)))]
  have hm_pos : 0 < m := by
    have hvb : 1 ≤ padicValNat p sol.b := one_le_padicValNat_of_dvd sol.hb_pos.ne' hpb
    have h5 : 0 < sol.n * padicValNat p sol.b := by have := sol.hn; nlinarith
    dsimp only [m]; exact_mod_cast h5
  have hlt : ‖((sol.b ^ sol.n : ℕ) : PadicAlgCl p)‖ < ‖u.embedding (alpha sol.D)‖ := by
    rw [hnorm_b, hnorm_al]
    exact Real.rpow_lt_rpow_of_exponent_lt hp_gt1 (by linarith)
  have hemb0 : u.embedding ((sol.x 0 : 𝓞 sol.K) : sol.K) =
      u.embedding (alpha sol.D) - ((sol.b ^ sol.n : ℕ) : PadicAlgCl p) := by
    rw [sol.x_coe_0, map_sub, map_pow, map_natCast]; simp
  have hemb1 : u.embedding ((sol.x 1 : 𝓞 sol.K) : sol.K) =
      u.embedding (alpha sol.D) + ((sol.b ^ sol.n : ℕ) : PadicAlgCl p) := by
    rw [sol.x_coe_1, map_add, map_pow, map_natCast]; simp
  have habv0 : v.abv ((sol.x 0 : 𝓞 sol.K) : sol.K) = (p : ℝ) ^ (-(m / 2)) := by
    rw [← u.norm_embedding, hemb0, sub_eq_add_neg]
    have hlt' : ‖-(((sol.b ^ sol.n : ℕ) : PadicAlgCl p))‖ < ‖u.embedding (alpha sol.D)‖ := by
      rwa [norm_neg]
    have hle1 : ‖u.embedding (alpha sol.D) + -((sol.b ^ sol.n : ℕ) : PadicAlgCl p)‖ ≤
        ‖u.embedding (alpha sol.D)‖ :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl hlt'.le)
    have hle2 : ‖u.embedding (alpha sol.D)‖ ≤
        ‖u.embedding (alpha sol.D) + -((sol.b ^ sol.n : ℕ) : PadicAlgCl p)‖ := by
      have h := IsUltrametricDist.norm_add_le_max
        (u.embedding (alpha sol.D) + -((sol.b ^ sol.n : ℕ) : PadicAlgCl p))
        ((sol.b ^ sol.n : ℕ) : PadicAlgCl p)
      rw [neg_add_cancel_right] at h
      rcases le_max_iff.mp h with h1 | h2
      · exact h1
      · linarith
    rw [le_antisymm hle1 hle2, hnorm_al]
  have habv1 : v.abv ((sol.x 1 : 𝓞 sol.K) : sol.K) = (p : ℝ) ^ (-(m / 2)) := by
    rw [← u.norm_embedding, hemb1]
    have hle1 : ‖u.embedding (alpha sol.D) + ((sol.b ^ sol.n : ℕ) : PadicAlgCl p)‖ ≤
        ‖u.embedding (alpha sol.D)‖ :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl hlt.le)
    have hle2 : ‖u.embedding (alpha sol.D)‖ ≤
        ‖u.embedding (alpha sol.D) + ((sol.b ^ sol.n : ℕ) : PadicAlgCl p)‖ := by
      have h := IsUltrametricDist.norm_add_le_max
        (u.embedding (alpha sol.D) + ((sol.b ^ sol.n : ℕ) : PadicAlgCl p))
        (-((sol.b ^ sol.n : ℕ) : PadicAlgCl p))
      rw [add_neg_cancel_right, norm_neg] at h
      rcases le_max_iff.mp h with h1 | h2
      · exact h1
      · linarith
    rw [le_antisymm hle1 hle2, hnorm_al]
  unfold delta
  rw [habv0, habv1, max_self, Real.log_rpow hp_pos]
  dsimp only [m]
  ring

lemma delta_case_two_dvd_c (h2c : 2 ∣ sol.c) {v : FinPlace sol.K}
    (hv : v ∈ pPlaces sol.K 2) :
    delta v (fun i => ((sol.x i : 𝓞 sol.K) : sol.K)) = Real.log 2 := by
  have hv2 : v.resPrime.val = 2 := mem_pPlaces.mp hv
  have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  have h2b : ¬ 2 ∣ sol.b := fun h =>
    Nat.prime_two.not_dvd_one (Nat.dvd_gcd h h2c |>.trans (by rw [sol.hcop_bc]))
  have hpb : ¬ v.resPrime.val ∣ sol.b := by rwa [hv2]
  have hpc : v.resPrime.val ∣ sol.c := by rwa [hv2]
  have hb_pow : sol.b ^ sol.n ≠ 0 := pow_ne_zero sol.n sol.hb_pos.ne'
  have hpb_pow : ¬ v.resPrime.val ∣ sol.b ^ sol.n :=
    fun h => hpb (v.resPrime.property.dvd_of_dvd_pow h)
  have hnorm_bn : ‖((sol.b ^ sol.n : ℕ) : PadicAlgCl v.resPrime.val)‖ = 1 := by
    have h := (jExact_natCast_of_not_dvd (p := v.resPrime.val) hb_pow hpb_pow).val
    simpa [VExact] using h
  have hbn_ne : ((sol.b ^ sol.n : ℕ) : PadicAlgCl v.resPrime.val) ≠ 0 := by
    exact_mod_cast hb_pow
  set z : PadicAlgCl v.resPrime.val :=
    v.embedding (alpha sol.D) / ((sol.b ^ sol.n : ℕ) : PadicAlgCl v.resPrime.val)
  have hz2 := sol.emb_z_sq v
  have hx0_emb : v.embedding ((sol.x 0 : 𝓞 sol.K) : sol.K) =
      ((sol.b ^ sol.n : ℕ) : PadicAlgCl v.resPrime.val) * (z - 1) := by
    rw [sol.emb_x0_eq v]; dsimp only [z]; field_simp
  have hx1_emb : v.embedding ((sol.x 1 : 𝓞 sol.K) : sol.K) =
      ((sol.b ^ sol.n : ℕ) : PadicAlgCl v.resPrime.val) * (z + 1) := by
    rw [sol.emb_x1_eq v]; dsimp only [z]; field_simp
  have habv0 : v.abv ((sol.x 0 : 𝓞 sol.K) : sol.K) = ‖z - 1‖ := by
    rw [← FinPlace.norm_embedding, hx0_emb, norm_mul, hnorm_bn, one_mul]
  have habv1 : v.abv ((sol.x 1 : 𝓞 sol.K) : sol.K) = ‖z + 1‖ := by
    rw [← FinPlace.norm_embedding, hx1_emb, norm_mul, hnorm_bn, one_mul]
  have hpeel := jBound_case_c (p := v.resPrime.val) sol.hb_pos.ne' sol.hc_pos.ne' sol.hn sol.heq
    hpc hpb hz2
  have hvc : 1 ≤ padicValNat 2 sol.c := one_le_padicValNat_of_dvd sol.hc_pos.ne' h2c
  have hm5 : (5 : ℝ) ≤ ((sol.n * padicValNat 2 sol.c : ℕ) : ℝ) := by
    have : 5 ≤ sol.n * padicValNat 2 sol.c := by have := sol.hn; nlinarith
    exact_mod_cast this
  have hmax : max ‖z - 1‖ ‖z + 1‖ = (2 : ℝ) ^ (-(1 : ℝ)) := by
    rcases hpeel with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hv1 : ‖z - 1‖ = (2 : ℝ) ^ (-(((sol.n * padicValNat 2 sol.c : ℕ) : ℝ) - 1)) := by
        simpa only [VExact, hv2, ↓reduceIte, Nat.cast_ofNat] using h1.val
      have hv2' : ‖z + 1‖ = (2 : ℝ) ^ (-(1 : ℝ)) := by
        simpa only [VExact, hv2, ↓reduceIte, Nat.cast_ofNat] using h2.val
      have hlt : ‖z - 1‖ < ‖z + 1‖ := by
        rw [hv1, hv2']
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      rw [max_eq_right hlt.le, hv2']
    · have hv1 : ‖z + 1‖ = (2 : ℝ) ^ (-(((sol.n * padicValNat 2 sol.c : ℕ) : ℝ) - 1)) := by
        simpa only [VExact, hv2, ↓reduceIte, Nat.cast_ofNat] using h1.val
      have hv2' : ‖z - 1‖ = (2 : ℝ) ^ (-(1 : ℝ)) := by
        simpa only [VExact, hv2, ↓reduceIte, Nat.cast_ofNat] using h2.val
      have hlt : ‖z + 1‖ < ‖z - 1‖ := by
        rw [hv1, hv2']
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      rw [max_eq_left hlt.le, hv2']
  unfold delta
  rw [habv0, habv1, hmax, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  ring

lemma log_nat_eq_sum_primeFactors (m : ℕ) (hm : m ≠ 0) :
    Real.log (m : ℝ) = ∑ p ∈ m.primeFactors, (padicValNat p m : ℝ) * Real.log (p : ℝ) := by
  have hprod : ∏ p ∈ m.primeFactors, p ^ padicValNat p m = m := by
    have hfac := Nat.prod_factorization_pow_eq_self hm
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    calc ∏ p ∈ m.primeFactors, p ^ padicValNat p m
        = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
          Finset.prod_congr rfl fun p hp => by
            rw [Nat.factorization_def m (Nat.prime_of_mem_primeFactors hp)]
      _ = m := hfac
  have hprod_real : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ padicValNat p m := by
    conv_lhs => rw [← hprod]
    push_cast
    rfl
  rw [hprod_real, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.log_pow]
  · intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact pow_ne_zero _ (by exact_mod_cast hprime.ne_zero)

lemma delta_sum_ge :
    (sol.n : ℝ) / 2 * Real.log (sol.b : ℝ) + (if 2 ∣ sol.c then Real.log 2 else 0) ≤
      ∑ᶠ v : FinPlace sol.K, v.place.weight * delta v (fun i => ((sol.x i : 𝓞 sol.K) : sol.K)) := by
  let f : FinPlace sol.K → ℝ :=
    fun v => v.place.weight * delta v (fun i => ((sol.x i : 𝓞 sol.K) : sol.K))
  have hf_nn : ∀ v, 0 ≤ f v := fun v => mul_nonneg v.place.weight_pos.le (sol.delta_nonneg v)
  have hf_supp : Function.HasFiniteSupport f := sol.hasFiniteSupport_delta
  let Sb : Finset (FinPlace sol.K) := sol.b.primeFactors.biUnion (fun p => pPlaces sol.K p)
  have hSb_disj : Set.PairwiseDisjoint (sol.b.primeFactors : Set ℕ) (fun p => pPlaces sol.K p) := by
    intro p _ q _ hpq
    change Disjoint (pPlaces sol.K p) (pPlaces sol.K q)
    rw [Finset.disjoint_left]
    intro v hvp hvq
    exact hpq ((mem_pPlaces.mp hvp).symm.trans (mem_pPlaces.mp hvq))
  have hSb_sum : ∑ v ∈ Sb, f v = (sol.n : ℝ) / 2 * Real.log (sol.b : ℝ) := by
    rw [Finset.sum_biUnion hSb_disj]
    rw [log_nat_eq_sum_primeFactors sol.b sol.hb_pos.ne', Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hprime⟩
    have hpb : p ∣ sol.b := Nat.dvd_of_mem_primeFactors hp
    have hcongr : ∑ v ∈ pPlaces sol.K p, f v =
        (∑ v ∈ pPlaces sol.K p, v.place.weight) *
          ((sol.n * padicValNat p sol.b : ℕ) / 2 * Real.log (p : ℝ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv => ?_
      dsimp only [f]
      rw [sol.delta_case_b hprime hpb hv]
    rw [hcongr, sol.sum_weight_pPlaces p, one_mul, Nat.cast_mul]
    ring
  by_cases h2c : 2 ∣ sol.c
  · simp only [h2c, ↓reduceIte]
    have hdisj : Disjoint Sb (pPlaces sol.K 2) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Sb, Finset.mem_biUnion, mem_pPlaces] at hv1 hv2
      obtain ⟨p, hp, hvp⟩ := hv1
      have hp2 : p = 2 := hvp.symm.trans hv2
      subst hp2
      have h2b : 2 ∣ sol.b := Nat.dvd_of_mem_primeFactors hp
      exact Nat.prime_two.not_dvd_one (Nat.dvd_gcd h2b h2c |>.trans (by rw [sol.hcop_bc]))
    have h2_sum : ∑ v ∈ pPlaces sol.K 2, f v = Real.log 2 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hcongr : ∑ v ∈ pPlaces sol.K 2, f v =
          (∑ v ∈ pPlaces sol.K 2, v.place.weight) * Real.log 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v hv => ?_
        dsimp only [f]
        rw [sol.delta_case_two_dvd_c h2c hv]
      rw [hcongr, sol.sum_weight_pPlaces 2, one_mul]
    have hle := finset_sum_le_finsum hf_supp hf_nn (Sb ∪ pPlaces sol.K 2)
    rw [Finset.sum_union hdisj, hSb_sum, h2_sum] at hle
    exact hle
  · simp only [h2c, ↓reduceIte, add_zero]
    rw [← hSb_sum]
    exact finset_sum_le_finsum hf_supp hf_nn Sb

/-! ### 2. 4-direction semistability `stable_flagOf` -/

lemma quadConj_x0 :
    sol.quadConj ((sol.x 0 : 𝓞 sol.K) : sol.K) = -((sol.x 1 : 𝓞 sol.K) : sol.K) := by
  rw [sol.x_coe_0, sol.x_coe_1, map_sub, sol.quadConj_alpha, map_pow, map_natCast]
  ring

lemma quadConj_x1 :
    sol.quadConj ((sol.x 1 : 𝓞 sol.K) : sol.K) = -((sol.x 0 : 𝓞 sol.K) : sol.K) := by
  rw [sol.x_coe_0, sol.x_coe_1, map_add, sol.quadConj_alpha, map_pow, map_natCast]
  ring

lemma abv_x0_ne_abv_x1_of_dvd_c {v : FinPlace sol.K} (hpc : v.resPrime.val ∣ sol.c) :
    v.abv ((sol.x 0 : 𝓞 sol.K) : sol.K) ≠ v.abv ((sol.x 1 : 𝓞 sol.K) : sol.K) := by
  have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  set p := v.resPrime.val
  have hpb : ¬ p ∣ sol.b := fun h =>
    v.resPrime.property.not_dvd_one (Nat.dvd_gcd h hpc |>.trans (by rw [sol.hcop_bc]))
  have hbn_ne : ((sol.b ^ sol.n : ℕ) : PadicAlgCl p) ≠ 0 := by
    exact_mod_cast (pow_pos sol.hb_pos sol.n).ne'
  set z : PadicAlgCl p := v.embedding (alpha sol.D) / ((sol.b ^ sol.n : ℕ) : PadicAlgCl p)
  have hz2 := sol.emb_z_sq v
  have hx0_emb : v.embedding ((sol.x 0 : 𝓞 sol.K) : sol.K) =
      ((sol.b ^ sol.n : ℕ) : PadicAlgCl p) * (z - 1) := by
    rw [sol.emb_x0_eq v]; dsimp only [z]; field_simp
  have hx1_emb : v.embedding ((sol.x 1 : 𝓞 sol.K) : sol.K) =
      ((sol.b ^ sol.n : ℕ) : PadicAlgCl p) * (z + 1) := by
    rw [sol.emb_x1_eq v]; dsimp only [z]; field_simp
  have hpeel := jBound_case_c (p := p) sol.hb_pos.ne' sol.hc_pos.ne' sol.hn sol.heq hpc hpb hz2
  have hvc : 1 ≤ padicValNat p sol.c := one_le_padicValNat_of_dvd sol.hc_pos.ne' hpc
  have hm5 : (5 : ℝ) ≤ ((sol.n * padicValNat p sol.c : ℕ) : ℝ) := by
    have : 5 ≤ sol.n * padicValNat p sol.c := by have := sol.hn; nlinarith
    exact_mod_cast this
  have he2 : (if p = 2 then (1 : ℝ) else 0) ≤ 1 := by split <;> norm_num
  have hbn_pos : 0 < ‖((sol.b ^ sol.n : ℕ) : PadicAlgCl p)‖ := norm_pos_iff.mpr hbn_ne
  rw [← FinPlace.norm_embedding, ← FinPlace.norm_embedding, hx0_emb, hx1_emb, norm_mul, norm_mul]
  rcases hpeel with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hlt : ‖z - 1‖ < ‖z + 1‖ := h2.val.norm_lt h1.val.bound (by linarith)
    exact (mul_lt_mul_of_pos_left hlt hbn_pos).ne
  · have hlt : ‖z + 1‖ < ‖z - 1‖ := h2.val.norm_lt h1.val.bound (by linarith)
    exact (mul_lt_mul_of_pos_left hlt hbn_pos).ne'

lemma pPlaces_eq_pair_of_dvd_c {p : ℕ} (hp : p.Prime) (hpc : p ∣ sol.c) :
    ∃ v₁ v₂ : FinPlace sol.K, v₁ ≠ v₂ ∧
      pPlaces sol.K p = {v₁, v₂} ∧
      v₁.place.weight = 1 / 2 ∧ v₂.place.weight = 1 / 2 ∧
      v₁.abv ((sol.x 0 : 𝓞 sol.K) : sol.K) < v₁.abv ((sol.x 1 : 𝓞 sol.K) : sol.K) ∧
      ¬ (v₂.abv ((sol.x 0 : 𝓞 sol.K) : sol.K) < v₂.abv ((sol.x 1 : 𝓞 sol.K) : sol.K)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, hv⟩ := pPlaces_nonempty sol.K p
  have hvp : v.resPrime.val = p := mem_pPlaces.mp hv
  let v' : FinPlace sol.K := v.comap sol.quadConj.toRingHom
  have hv' : v' ∈ pPlaces sol.K p := by
    rw [mem_pPlaces]
    change (v.comap sol.quadConj.toRingHom).resPrime.val = p
    rw [FinPlace.resPrime_comap]
    exact hvp
  have hv'_abv0 : v'.abv ((sol.x 0 : 𝓞 sol.K) : sol.K) = v.abv ((sol.x 1 : 𝓞 sol.K) : sol.K) := by
    change (v.comap sol.quadConj.toRingHom).abv _ = _
    rw [FinPlace.abv_comap]
    change v.abv (sol.quadConj _) = _
    rw [sol.quadConj_x0, v.abv.map_neg]
  have hv'_abv1 : v'.abv ((sol.x 1 : 𝓞 sol.K) : sol.K) = v.abv ((sol.x 0 : 𝓞 sol.K) : sol.K) := by
    change (v.comap sol.quadConj.toRingHom).abv _ = _
    rw [FinPlace.abv_comap]
    change v.abv (sol.quadConj _) = _
    rw [sol.quadConj_x1, v.abv.map_neg]
  have hne_abv : v.abv ((sol.x 0 : 𝓞 sol.K) : sol.K) ≠ v.abv ((sol.x 1 : 𝓞 sol.K) : sol.K) :=
    sol.abv_x0_ne_abv_x1_of_dvd_c (by rwa [hvp])
  have hne : v ≠ v' := by
    intro h
    apply hne_abv
    rw [← hv'_abv0, ← h]
  have hsub : ({v, v'} : Finset (FinPlace sol.K)) ⊆ pPlaces sol.K p := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hcard_le : (pPlaces sol.K p).card ≤ ({v, v'} : Finset (FinPlace sol.K)).card := by
    rw [Finset.card_pair hne]
    calc (pPlaces sol.K p).card ≤ Module.finrank ℚ sol.K := card_pPlaces_le sol.K p
      _ = 2 := finrank_quadField
  have heq_set : pPlaces sol.K p = {v, v'} := (Finset.eq_of_subset_of_card_le hsub hcard_le).symm
  have hw_v : (1 / 2 : ℝ) ≤ v.place.weight := by
    have h := Place.inv_finrank_le_weight v.place
    rw [finrank_quadField] at h
    norm_num at h ⊢
    exact h
  have hw_v' : (1 / 2 : ℝ) ≤ v'.place.weight := by
    have h := Place.inv_finrank_le_weight v'.place
    rw [finrank_quadField] at h
    norm_num at h ⊢
    exact h
  have hsum_w : v.place.weight + v'.place.weight = 1 := by
    have hs := sol.sum_weight_pPlaces p
    rw [heq_set, Finset.sum_pair hne] at hs
    exact hs
  have hw_v_eq : v.place.weight = 1 / 2 := by linarith
  have hw_v'_eq : v'.place.weight = 1 / 2 := by linarith
  rcases lt_or_gt_of_ne hne_abv with hlt | hgt
  · refine ⟨v, v', hne, heq_set, hw_v_eq, hw_v'_eq, hlt, ?_⟩
    rw [hv'_abv0, hv'_abv1]
    exact not_lt.mpr hlt.le
  · refine ⟨v', v, hne.symm, ?_, hw_v'_eq, hw_v_eq, ?_, not_lt.mpr hgt.le⟩
    · rw [heq_set, Finset.pair_comm]
    · rw [hv'_abv0, hv'_abv1]
      exact hgt

private lemma cross_matId (z : Fin 2 → sol.K) :
    ∀ F : Flag, F.mat = matId → (F.cross z = 0 ↔ z 1 = 0) := by
  intro F hF
  simp [Flag.cross, Flag.α, hF, matId]

private lemma cross_matSwap (z : Fin 2 → sol.K) :
    ∀ F : Flag, F.mat = matSwap → (F.cross z = 0 ↔ z 0 = 0) := by
  intro F hF
  simp [Flag.cross, Flag.α, hF, matSwap]

private lemma cross_matA (z : Fin 2 → sol.K) :
    ∀ F : Flag, F.mat = matA → (F.cross z = 0 ↔ z 1 + z 0 = 0) := by
  intro F hF
  simp [Flag.cross, Flag.α, hF, matA]

private lemma cross_matB (z : Fin 2 → sol.K) :
    ∀ F : Flag, F.mat = matB → (F.cross z = 0 ↔ z 1 - z 0 = 0) := by
  intro F hF
  simp [Flag.cross, Flag.α, hF, matB]

lemma stable_flagOf (band : Band) (wc wa wb : ℕ → ℝ)
    (hwc : ∀ p, 0 ≤ wc p) (hwa : ∀ p, 0 ≤ wa p) (hwb : ∀ p, 0 ≤ wb p)
    (hbal : band.width <
      (∑ p ∈ sol.a.primeFactors, wa p + ∑ p ∈ sol.b.primeFactors, wb p +
        ∑ p ∈ sol.c.primeFactors, wc p) / 2 -
      max (max (∑ p ∈ sol.a.primeFactors, wa p) (∑ p ∈ sol.b.primeFactors, wb p))
          ((∑ p ∈ sol.c.primeFactors, wc p) / 2)) :
    Stable band (sol.flagOf wc wa wb hwc hwa hwb) := by
  set Wa : ℝ := ∑ p ∈ sol.a.primeFactors, wa p
  set Wb : ℝ := ∑ p ∈ sol.b.primeFactors, wb p
  set Wc : ℝ := ∑ p ∈ sol.c.primeFactors, wc p
  have hWa_nn : 0 ≤ Wa := Finset.sum_nonneg fun p _ => hwa p
  have hWb_nn : 0 ≤ Wb := Finset.sum_nonneg fun p _ => hwb p
  have hWc_nn : 0 ≤ Wc := Finset.sum_nonneg fun p _ => hwc p
  refine ⟨(Wa + Wb + Wc) / 2 - max (max Wa Wb) (Wc / 2), hbal, ?_⟩
  intro z hz
  let flag := sol.flagOf wc wa wb hwc hwa hwb
  let g : FinPlace sol.K → ℝ :=
    fun v => v.place.weight * (if (flag v).cross z = 0 then -(flag v).w / 2 else (flag v).w / 2)
  let Sc : Finset (FinPlace sol.K) := sol.c.primeFactors.biUnion (fun p => pPlaces sol.K p)
  let Sa : Finset (FinPlace sol.K) := sol.a.primeFactors.biUnion (fun p => pPlaces sol.K p)
  let Sb : Finset (FinPlace sol.K) := sol.b.primeFactors.biUnion (fun p => pPlaces sol.K p)
  have hsupp : Function.support g ⊆ ((Sc ∪ Sa ∪ Sb : Finset (FinPlace sol.K)) : Set (FinPlace sol.K)) := by
    intro v hv
    simp only [Function.mem_support, ne_eq] at hv
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Sc, Sa, Sb, Finset.mem_biUnion,
      Nat.mem_primeFactors, mem_pPlaces]
    by_cases hpc : v.resPrime.val ∣ sol.c
    · left; left; exact ⟨v.resPrime.val, ⟨v.resPrime.property, hpc, sol.hc_pos.ne'⟩, rfl⟩
    · by_cases hpa : v.resPrime.val ∣ sol.a
      · left; right; exact ⟨v.resPrime.val, ⟨v.resPrime.property, hpa, sol.ha.ne'⟩, rfl⟩
      · by_cases hpb : v.resPrime.val ∣ sol.b
        · right; exact ⟨v.resPrime.val, ⟨v.resPrime.property, hpb, sol.hb_pos.ne'⟩, rfl⟩
        · exfalso
          apply hv
          have hnull : flag v = nullFlag := by
            simp [flag, flagOf, hpc, hpa, hpb]
          simp [g, hnull, nullFlag]
  have hdisj_ca : Disjoint Sc Sa := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Sc, Sa, Finset.mem_biUnion, mem_pPlaces] at h1 h2
    obtain ⟨p, hp, hvp⟩ := h1
    obtain ⟨q, hq, hvq⟩ := h2
    have hpq : p = q := hvp.symm.trans hvq
    subst hpq
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      (Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hp) |>.trans
        (by rw [sol.hcop_ac]))
  have hdisj_cb : Disjoint Sc Sb := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Sc, Sb, Finset.mem_biUnion, mem_pPlaces] at h1 h2
    obtain ⟨p, hp, hvp⟩ := h1
    obtain ⟨q, hq, hvq⟩ := h2
    have hpq : p = q := hvp.symm.trans hvq
    subst hpq
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      (Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hp) |>.trans
        (by rw [sol.hcop_bc]))
  have hdisj_ab : Disjoint Sa Sb := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Sa, Sb, Finset.mem_biUnion, mem_pPlaces] at h1 h2
    obtain ⟨p, hp, hvp⟩ := h1
    obtain ⟨q, hq, hvq⟩ := h2
    have hpq : p = q := hvp.symm.trans hvq
    subst hpq
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      (Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq) |>.trans
        (by rw [sol.hcop_ab]))
  have hpw : ∀ (S : Finset ℕ), Set.PairwiseDisjoint (S : Set ℕ) (fun p => pPlaces sol.K p) := by
    intro S p _ q _ hpq
    change Disjoint (pPlaces sol.K p) (pPlaces sol.K q)
    rw [Finset.disjoint_left]
    intro v hvp hvq
    exact hpq ((mem_pPlaces.mp hvp).symm.trans (mem_pPlaces.mp hvq))
  have hsum_Sa : ∑ v ∈ Sa, g v = if z 1 + z 0 = 0 then -Wa / 2 else Wa / 2 := by
    rw [Finset.sum_biUnion (hpw sol.a.primeFactors)]
    have hterm : ∀ p ∈ sol.a.primeFactors,
        ∑ v ∈ pPlaces sol.K p, g v = if z 1 + z 0 = 0 then -wa p / 2 else wa p / 2 := by
      intro p hp
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have : Fact p.Prime := ⟨hprime⟩
      have hpa : p ∣ sol.a := Nat.dvd_of_mem_primeFactors hp
      have hpc : ¬ p ∣ sol.c := fun h =>
        hprime.not_dvd_one (Nat.dvd_gcd hpa h |>.trans (by rw [sol.hcop_ac]))
      have hcongr : ∑ v ∈ pPlaces sol.K p, g v =
          (∑ v ∈ pPlaces sol.K p, v.place.weight) *
            (if z 1 + z 0 = 0 then -wa p / 2 else wa p / 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvp : v.resPrime.val = p := mem_pPlaces.mp hv
        have hmat : (flag v).mat = matA := by
          simp [flag, flagOf, hvp, hpc, hpa, mkFlag]
        have hw : (flag v).w = wa p := by
          simp [flag, flagOf, hvp, hpc, hpa, mkFlag]
        dsimp only [g]
        simp only [sol.cross_matA z (flag v) hmat, hw]
      rw [hcongr, sol.sum_weight_pPlaces p, one_mul]
    rw [Finset.sum_congr rfl hterm]
    split_ifs <;> simp [Wa, Finset.sum_div, Finset.sum_neg_distrib, neg_div]
  have hsum_Sb : ∑ v ∈ Sb, g v = if z 1 - z 0 = 0 then -Wb / 2 else Wb / 2 := by
    rw [Finset.sum_biUnion (hpw sol.b.primeFactors)]
    have hterm : ∀ p ∈ sol.b.primeFactors,
        ∑ v ∈ pPlaces sol.K p, g v = if z 1 - z 0 = 0 then -wb p / 2 else wb p / 2 := by
      intro p hp
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have : Fact p.Prime := ⟨hprime⟩
      have hpb : p ∣ sol.b := Nat.dvd_of_mem_primeFactors hp
      have hpc : ¬ p ∣ sol.c := fun h =>
        hprime.not_dvd_one (Nat.dvd_gcd hpb h |>.trans (by rw [sol.hcop_bc]))
      have hpa : ¬ p ∣ sol.a := fun h =>
        hprime.not_dvd_one (Nat.dvd_gcd h hpb |>.trans (by rw [sol.hcop_ab]))
      have hcongr : ∑ v ∈ pPlaces sol.K p, g v =
          (∑ v ∈ pPlaces sol.K p, v.place.weight) *
            (if z 1 - z 0 = 0 then -wb p / 2 else wb p / 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvp : v.resPrime.val = p := mem_pPlaces.mp hv
        have hmat : (flag v).mat = matB := by
          simp [flag, flagOf, hvp, hpc, hpa, hpb, mkFlag]
        have hw : (flag v).w = wb p := by
          simp [flag, flagOf, hvp, hpc, hpa, hpb, mkFlag]
        dsimp only [g]
        simp only [sol.cross_matB z (flag v) hmat, hw]
      rw [hcongr, sol.sum_weight_pPlaces p, one_mul]
    rw [Finset.sum_congr rfl hterm]
    split_ifs <;> simp [Wb, Finset.sum_div, Finset.sum_neg_distrib, neg_div]
  have hsum_Sc : ∑ v ∈ Sc, g v =
      (if z 0 = 0 then -Wc / 4 else Wc / 4) + (if z 1 = 0 then -Wc / 4 else Wc / 4) := by
    rw [Finset.sum_biUnion (hpw sol.c.primeFactors)]
    have hterm : ∀ p ∈ sol.c.primeFactors,
        ∑ v ∈ pPlaces sol.K p, g v =
          (if z 0 = 0 then -wc p / 4 else wc p / 4) + (if z 1 = 0 then -wc p / 4 else wc p / 4) := by
      intro p hp
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpc : p ∣ sol.c := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨v₁, v₂, hne, hset, hw₁, hw₂, hlt₁, hlt₂⟩ := sol.pPlaces_eq_pair_of_dvd_c hprime hpc
      have hv₁p : v₁.resPrime.val = p := mem_pPlaces.mp (hset ▸ Finset.mem_insert_self v₁ {v₂})
      have hv₂p : v₂.resPrime.val = p :=
        mem_pPlaces.mp (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂))
      have hmat₁ : (flag v₁).mat = matSwap := by
        simp [flag, flagOf, hv₁p, hpc, hlt₁, mkFlag]
      have hw₁_f : (flag v₁).w = wc p := by
        simp [flag, flagOf, hv₁p, hpc, hlt₁, mkFlag]
      have hmat₂ : (flag v₂).mat = matId := by
        simp [flag, flagOf, hv₂p, hpc, hlt₂, mkFlag]
      have hw₂_f : (flag v₂).w = wc p := by
        simp [flag, flagOf, hv₂p, hpc, hlt₂, mkFlag]
      rw [hset, Finset.sum_pair hne]
      dsimp only [g]
      simp only [hw₁, hw₂, sol.cross_matSwap z (flag v₁) hmat₁, hw₁_f,
          sol.cross_matId z (flag v₂) hmat₂, hw₂_f]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1 <;> (split_ifs <;> simp [Wc, Finset.sum_div, Finset.sum_neg_distrib, neg_div])
  have htotal : ∑ᶠ v, g v =
      (if z 0 = 0 then -Wc / 4 else Wc / 4) +
      (if z 1 = 0 then -Wc / 4 else Wc / 4) +
      (if z 1 + z 0 = 0 then -Wa / 2 else Wa / 2) +
      (if z 1 - z 0 = 0 then -Wb / 2 else Wb / 2) := by
    rw [finsum_eq_sum_of_support_subset g hsupp,
        Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_cb, hdisj_ab⟩),
        Finset.sum_union hdisj_ca, hsum_Sc, hsum_Sa, hsum_Sb]
  change (Wa + Wb + Wc) / 2 - max (max Wa Wb) (Wc / 2) ≤ ∑ᶠ v, g v
  rw [htotal]
  have hz_not_both : ¬ (z 0 = 0 ∧ z 1 = 0) := by
    rintro ⟨h0, h1⟩
    apply hz
    ext i
    fin_cases i <;> assumption
  by_cases h0 : z 0 = 0
  · have h1 : z 1 ≠ 0 := fun h => hz_not_both ⟨h0, h⟩
    have hA : z 1 + z 0 ≠ 0 := by rwa [h0, add_zero]
    have hB : z 1 - z 0 ≠ 0 := by rwa [h0, sub_zero]
    rw [ite_eq_left_iff.mpr (fun h => absurd h0 h), ite_eq_right_iff.mpr (fun h => absurd h h1),
        ite_eq_right_iff.mpr (fun h => absurd h hA), ite_eq_right_iff.mpr (fun h => absurd h hB)]
    have hm : Wc / 2 ≤ max (max Wa Wb) (Wc / 2) := le_max_right _ _
    linarith
  · by_cases h1 : z 1 = 0
    · have hA : z 1 + z 0 ≠ 0 := by rwa [h1, zero_add]
      have hB : z 1 - z 0 ≠ 0 := by rw [h1, zero_sub]; exact neg_ne_zero.mpr h0
      rw [ite_eq_right_iff.mpr (fun h => absurd h h0), ite_eq_left_iff.mpr (fun h => absurd h1 h),
          ite_eq_right_iff.mpr (fun h => absurd h hA), ite_eq_right_iff.mpr (fun h => absurd h hB)]
      have hm : Wc / 2 ≤ max (max Wa Wb) (Wc / 2) := le_max_right _ _
      linarith
    · by_cases hA : z 1 + z 0 = 0
      · have hB : z 1 - z 0 ≠ 0 := by
          intro hB
          have h2 : (2 : sol.K) * z 1 = 0 := by linear_combination hA + hB
          rcases mul_eq_zero.mp h2 with h20 | hz1
          · norm_num at h20
          · exact h1 hz1
        rw [ite_eq_right_iff.mpr (fun h => absurd h h0), ite_eq_right_iff.mpr (fun h => absurd h h1),
            ite_eq_left_iff.mpr (fun h => absurd hA h), ite_eq_right_iff.mpr (fun h => absurd h hB)]
        have hm : Wa ≤ max (max Wa Wb) (Wc / 2) := (le_max_left _ _).trans (le_max_left _ _)
        linarith
      · by_cases hB : z 1 - z 0 = 0
        · rw [ite_eq_right_iff.mpr (fun h => absurd h h0), ite_eq_right_iff.mpr (fun h => absurd h h1),
              ite_eq_right_iff.mpr (fun h => absurd h hA), ite_eq_left_iff.mpr (fun h => absurd hB h)]
          have hm : Wb ≤ max (max Wa Wb) (Wc / 2) := (le_max_right _ _).trans (le_max_left _ _)
          linarith
        · rw [ite_eq_right_iff.mpr (fun h => absurd h h0), ite_eq_right_iff.mpr (fun h => absurd h h1),
              ite_eq_right_iff.mpr (fun h => absurd h hA), ite_eq_right_iff.mpr (fun h => absurd h hB)]
          have hm : 0 ≤ max (max Wa Wb) (Wc / 2) :=
            le_trans hWa_nn ((le_max_left _ _).trans (le_max_left _ _))
          linarith

/-! ### 3. `mkInput` and `spectral_master_bound` -/

/-- Assemble the complete `Spectral.Input sol.K` for `sol`, `band`, and weights `(wc, wa, wb)`. -/
def mkInput (band : Band) (wc wa wb : ℕ → ℝ)
    (hwc : ∀ p, 0 ≤ wc p) (hwa : ∀ p, 0 ≤ wa p) (hwb : ∀ p, 0 ≤ wb p)
    (hbal : band.width <
      (∑ p ∈ sol.a.primeFactors, wa p + ∑ p ∈ sol.b.primeFactors, wb p +
        ∑ p ∈ sol.c.primeFactors, wc p) / 2 -
      max (max (∑ p ∈ sol.a.primeFactors, wa p) (∑ p ∈ sol.b.primeFactors, wb p))
          ((∑ p ∈ sol.c.primeFactors, wc p) / 2)) :
    Spectral.Input sol.K where
  band := band
  x := sol.x
  x_ne_zero := sol.x_ne_zero
  flag := sol.flagOf wc wa wb hwc hwa hwb
  fits := sol.fits_flagOf wc wa wb hwc hwa hwb
  stable := sol.stable_flagOf band wc wa wb hwc hwa hwb hbal
  finite := sol.finite_flagOf wc wa wb hwc hwa hwb
  m := 3
  L := sol.L
  slot := sol.slot
  slot_eq := sol.slot_eq
  Ldummy := fun _ _ => rfl

private lemma nullFlag_psi (band : Band) : nullFlag.psi band = 0 := by
  unfold Flag.psi nullFlag
  simp

private lemma embeddings_nonempty : (Finset.univ : Finset (sol.K →+* ℂ)).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have hc : (Finset.univ : Finset (sol.K →+* ℂ)).card = 2 := by
    rw [Finset.card_univ, NumberField.Embeddings.card, finrank_quadField]
  rw [h, Finset.card_empty] at hc
  omega

theorem spectral_master_bound (band : Band) (wc wa wb : ℕ → ℝ)
    (hwc : ∀ p, 0 ≤ wc p) (hwa : ∀ p, 0 ≤ wa p) (hwb : ∀ p, 0 ≤ wb p)
    (hbal : band.width <
      (∑ p ∈ sol.a.primeFactors, wa p + ∑ p ∈ sol.b.primeFactors, wb p +
        ∑ p ∈ sol.c.primeFactors, wc p) / 2 -
      max (max (∑ p ∈ sol.a.primeFactors, wa p) (∑ p ∈ sol.b.primeFactors, wb p))
          ((∑ p ∈ sol.c.primeFactors, wc p) / 2))
    (scoreC scoreA scoreB : ℕ → ℝ)
    (hC : ∀ p ∈ sol.c.primeFactors, ∀ v ∈ pPlaces sol.K p,
      scoreC p ≤ (sol.flagOf wc wa wb hwc hwa hwb v).psi band -
        wc p * (Real.log (sol.lamP / sol.lamM) / 4))
    (hA : ∀ p ∈ sol.a.primeFactors, ∀ v ∈ pPlaces sol.K p,
      scoreA p ≤ (sol.flagOf wc wa wb hwc hwa hwb v).psi band -
        wa p * (Real.log 2 / 2 + Real.log (sol.lamP / sol.lamM) / 4))
    (hB : ∀ p ∈ sol.b.primeFactors, ∀ v ∈ pPlaces sol.K p,
      scoreB p ≤ (sol.flagOf wc wa wb hwc hwa hwb v).psi band -
        wb p * (Real.log 2 / 2)) :
    ∑ p ∈ sol.c.primeFactors, scoreC p +
    ∑ p ∈ sol.a.primeFactors, scoreA p +
    ∑ p ∈ sol.b.primeFactors, scoreB p +
    2 * band.width * ((sol.n : ℝ) / 2 * Real.log (sol.b : ℝ) +
      (if 2 ∣ sol.c then Real.log 2 else 0)) ≤
    band.width * (Real.log (sol.lamP * sol.lamM) / 2 + 2 * band.len + 4 * theta band) := by
  have : IsGalois ℚ sol.K := {}
  let s := sol.mkInput band wc wa wb hwc hwa hwb hbal
  have hbound : s.Bound := OAI.NumberTheory.Beal.Spectral.inequality s
  unfold Input.Bound at hbound
  have hne_emb := sol.embeddings_nonempty
  -- 1. Evaluate `s.j`
  have hj : s.j = Real.log (sol.lamP * sol.lamM) / 2 := by
    unfold Input.j
    have hconst : ∀ σ : sol.K →+* ℂ,
        Real.log ‖(s.Xi σ).det‖ / 2 = Real.log (sol.lamP * sol.lamM) / 2 := by
      intro σ
      have hdet : (s.Xi σ).det = ((sol.lamP * sol.lamM : ℝ) : ℂ) := sol.Xi_det σ
      rw [hdet, Complex.norm_real, Real.norm_of_nonneg (mul_pos sol.lamP_pos sol.lamM_pos).le]
    simp_rw [hconst]
    exact Finset.expect_const hne_emb _
  -- 2. Split the LHS finsum into (psi - w * S) and (2 * width * δ)
  let f1 : FinPlace sol.K → ℝ := fun v => v.place.weight * ((s.flag v).psi band - (s.flag v).w * s.S v)
  let f2 : FinPlace sol.K → ℝ := fun v => v.place.weight * s.δ v
  let Sc : Finset (FinPlace sol.K) := sol.c.primeFactors.biUnion (fun p => pPlaces sol.K p)
  let Sa : Finset (FinPlace sol.K) := sol.a.primeFactors.biUnion (fun p => pPlaces sol.K p)
  let Sb : Finset (FinPlace sol.K) := sol.b.primeFactors.biUnion (fun p => pPlaces sol.K p)
  have hf1_supp : Function.support f1 ⊆
      ((Sc ∪ Sa ∪ Sb : Finset (FinPlace sol.K)) : Set (FinPlace sol.K)) := by
    intro v hv
    simp only [Function.mem_support, ne_eq] at hv
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Sc, Sa, Sb, Finset.mem_biUnion,
      Nat.mem_primeFactors, mem_pPlaces]
    by_cases hpc : v.resPrime.val ∣ sol.c
    · left; left; exact ⟨v.resPrime.val, ⟨v.resPrime.property, hpc, sol.hc_pos.ne'⟩, rfl⟩
    · by_cases hpa : v.resPrime.val ∣ sol.a
      · left; right; exact ⟨v.resPrime.val, ⟨v.resPrime.property, hpa, sol.ha.ne'⟩, rfl⟩
      · by_cases hpb : v.resPrime.val ∣ sol.b
        · right; exact ⟨v.resPrime.val, ⟨v.resPrime.property, hpb, sol.hb_pos.ne'⟩, rfl⟩
        · exfalso
          apply hv
          have hnull : s.flag v = nullFlag := by
            simp [s, mkInput, flagOf, hpc, hpa, hpb]
          dsimp only [f1]
          rw [hnull, nullFlag_psi]
          simp [nullFlag]
  have hf1_fin : Function.HasFiniteSupport f1 := (Finset.finite_toSet _).subset hf1_supp
  have hf2_fin : Function.HasFiniteSupport (fun v => 2 * band.width * f2 v) :=
    sol.hasFiniteSupport_delta.mul_right (fun _ => 2 * band.width)
  have hlhs_eq :
      (∑ᶠ v, v.place.weight * ((s.flag v).psi s.band + 2 * s.band.width * s.δ v - (s.flag v).w * s.S v)) =
      (∑ᶠ v, f1 v) + 2 * band.width * (∑ᶠ v, f2 v) := by
    have hcongr : ∀ v : FinPlace sol.K,
        v.place.weight * ((s.flag v).psi s.band + 2 * s.band.width * s.δ v - (s.flag v).w * s.S v) =
        f1 v + 2 * band.width * f2 v := by
      intro v
      dsimp only [f1, f2, s, mkInput]
      ring
    simp_rw [hcongr]
    rw [finsum_add_distrib hf1_fin hf2_fin, mul_finsum]
  -- 3. Bound `∑ᶠ v, f1 v` from below
  have hdisj_ca : Disjoint Sc Sa := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Sc, Sa, Finset.mem_biUnion, mem_pPlaces] at h1 h2
    obtain ⟨p, hp, hvp⟩ := h1
    obtain ⟨q, hq, hvq⟩ := h2
    have hpq : p = q := hvp.symm.trans hvq
    subst hpq
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      (Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hp) |>.trans
        (by rw [sol.hcop_ac]))
  have hdisj_cb : Disjoint Sc Sb := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Sc, Sb, Finset.mem_biUnion, mem_pPlaces] at h1 h2
    obtain ⟨p, hp, hvp⟩ := h1
    obtain ⟨q, hq, hvq⟩ := h2
    have hpq : p = q := hvp.symm.trans hvq
    subst hpq
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      (Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hp) |>.trans
        (by rw [sol.hcop_bc]))
  have hdisj_ab : Disjoint Sa Sb := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Sa, Sb, Finset.mem_biUnion, mem_pPlaces] at h1 h2
    obtain ⟨p, hp, hvp⟩ := h1
    obtain ⟨q, hq, hvq⟩ := h2
    have hpq : p = q := hvp.symm.trans hvq
    subst hpq
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      (Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq) |>.trans
        (by rw [sol.hcop_ab]))
  have hpw : ∀ (T : Finset ℕ), Set.PairwiseDisjoint (T : Set ℕ) (fun p => pPlaces sol.K p) := by
    intro T p _ q _ hpq
    change Disjoint (pPlaces sol.K p) (pPlaces sol.K q)
    rw [Finset.disjoint_left]
    intro v hvp hvq
    exact hpq ((mem_pPlaces.mp hvp).symm.trans (mem_pPlaces.mp hvq))
  have hf1_Sc : ∑ p ∈ sol.c.primeFactors, scoreC p ≤ ∑ v ∈ Sc, f1 v := by
    rw [Finset.sum_biUnion (hpw sol.c.primeFactors)]
    refine Finset.sum_le_sum fun p hp => ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hprime⟩
    have hpc : p ∣ sol.c := Nat.dvd_of_mem_primeFactors hp
    calc scoreC p = (∑ v ∈ pPlaces sol.K p, v.place.weight) * scoreC p := by
            rw [sol.sum_weight_pPlaces p, one_mul]
      _ = ∑ v ∈ pPlaces sol.K p, v.place.weight * scoreC p := Finset.sum_mul ..
      _ ≤ ∑ v ∈ pPlaces sol.K p, f1 v := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hvp : v.resPrime.val = p := mem_pPlaces.mp hv
            have hS : s.S v ≤ Real.log (sol.lamP / sol.lamM) / 4 := by
              unfold Input.S
              calc 𝔼 σ : sol.K →+* ℂ, (s.flag v).fee (s.Xi σ)
                  ≤ 𝔼 _ : sol.K →+* ℂ, (Real.log (sol.lamP / sol.lamM) / 4) := by
                    refine Finset.expect_le_expect fun σ _ => ?_
                    by_cases hlt : v.abv ((sol.x 0 : 𝓞 sol.K) : sol.K) <
                        v.abv ((sol.x 1 : 𝓞 sol.K) : sol.K)
                    · exact sol.fee_matSwap σ (s.flag v)
                        (by simp [s, mkInput, flagOf, hvp, hpc, hlt, mkFlag])
                    · exact sol.fee_matId σ (s.flag v)
                        (by simp [s, mkInput, flagOf, hvp, hpc, hlt, mkFlag])
                _ = Real.log (sol.lamP / sol.lamM) / 4 := Finset.expect_const hne_emb _
            have hw : (s.flag v).w = wc p := by
              by_cases hlt : v.abv ((sol.x 0 : 𝓞 sol.K) : sol.K) <
                  v.abv ((sol.x 1 : 𝓞 sol.K) : sol.K)
              · simp [s, mkInput, flagOf, hvp, hpc, hlt, mkFlag]
              · simp [s, mkInput, flagOf, hvp, hpc, hlt, mkFlag]
            have hsc : scoreC p ≤ (s.flag v).psi band - wc p * (Real.log (sol.lamP / sol.lamM) / 4) :=
              hC p hp v hv
            refine mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
            rw [hw]
            have hmul : wc p * s.S v ≤ wc p * (Real.log (sol.lamP / sol.lamM) / 4) :=
              mul_le_mul_of_nonneg_left hS (hwc p)
            linarith
  have hf1_Sa : ∑ p ∈ sol.a.primeFactors, scoreA p ≤ ∑ v ∈ Sa, f1 v := by
    rw [Finset.sum_biUnion (hpw sol.a.primeFactors)]
    refine Finset.sum_le_sum fun p hp => ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hprime⟩
    have hpa : p ∣ sol.a := Nat.dvd_of_mem_primeFactors hp
    have hpc : ¬ p ∣ sol.c := fun h =>
      hprime.not_dvd_one (Nat.dvd_gcd hpa h |>.trans (by rw [sol.hcop_ac]))
    calc scoreA p = (∑ v ∈ pPlaces sol.K p, v.place.weight) * scoreA p := by
            rw [sol.sum_weight_pPlaces p, one_mul]
      _ = ∑ v ∈ pPlaces sol.K p, v.place.weight * scoreA p := Finset.sum_mul ..
      _ ≤ ∑ v ∈ pPlaces sol.K p, f1 v := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hvp : v.resPrime.val = p := mem_pPlaces.mp hv
            have hmat : (s.flag v).mat = matA := by
              simp [s, mkInput, flagOf, hvp, hpc, hpa, mkFlag]
            have hw : (s.flag v).w = wa p := by
              simp [s, mkInput, flagOf, hvp, hpc, hpa, mkFlag]
            have hS : s.S v = Real.log 2 / 2 + Real.log (sol.lamP / sol.lamM) / 4 := by
              unfold Input.S
              have hconst : ∀ σ : sol.K →+* ℂ,
                  (s.flag v).fee (s.Xi σ) = Real.log 2 / 2 + Real.log (sol.lamP / sol.lamM) / 4 :=
                fun σ => sol.fee_matA σ (s.flag v) hmat
              simp_rw [hconst]
              exact Finset.expect_const hne_emb _
            have hsc : scoreA p ≤ (s.flag v).psi band -
                wa p * (Real.log 2 / 2 + Real.log (sol.lamP / sol.lamM) / 4) := hA p hp v hv
            refine mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
            rw [hw, hS]
            exact hsc
  have hf1_Sb : ∑ p ∈ sol.b.primeFactors, scoreB p ≤ ∑ v ∈ Sb, f1 v := by
    rw [Finset.sum_biUnion (hpw sol.b.primeFactors)]
    refine Finset.sum_le_sum fun p hp => ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hprime⟩
    have hpb : p ∣ sol.b := Nat.dvd_of_mem_primeFactors hp
    have hpc : ¬ p ∣ sol.c := fun h =>
      hprime.not_dvd_one (Nat.dvd_gcd hpb h |>.trans (by rw [sol.hcop_bc]))
    have hpa : ¬ p ∣ sol.a := fun h =>
      hprime.not_dvd_one (Nat.dvd_gcd h hpb |>.trans (by rw [sol.hcop_ab]))
    calc scoreB p = (∑ v ∈ pPlaces sol.K p, v.place.weight) * scoreB p := by
            rw [sol.sum_weight_pPlaces p, one_mul]
      _ = ∑ v ∈ pPlaces sol.K p, v.place.weight * scoreB p := Finset.sum_mul ..
      _ ≤ ∑ v ∈ pPlaces sol.K p, f1 v := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hvp : v.resPrime.val = p := mem_pPlaces.mp hv
            have hmat : (s.flag v).mat = matB := by
              simp [s, mkInput, flagOf, hvp, hpc, hpa, hpb, mkFlag]
            have hw : (s.flag v).w = wb p := by
              simp [s, mkInput, flagOf, hvp, hpc, hpa, hpb, mkFlag]
            have hS : s.S v ≤ Real.log 2 / 2 := by
              unfold Input.S
              have hconst : ∀ σ : sol.K →+* ℂ,
                  (s.flag v).fee (s.Xi σ) = Real.log 2 / 2 - Real.log (sol.lamP / sol.lamM) / 4 :=
                fun σ => sol.fee_matB σ (s.flag v) hmat
              simp_rw [hconst]
              rw [Finset.expect_const hne_emb _]
              linarith [sol.log_lamP_div_lamM_bound.1]
            have hsc : scoreB p ≤ (s.flag v).psi band - wb p * (Real.log 2 / 2) := hB p hp v hv
            refine mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
            rw [hw]
            have hmul : wb p * s.S v ≤ wb p * (Real.log 2 / 2) :=
              mul_le_mul_of_nonneg_left hS (hwb p)
            linarith
  have hf1_ge :
      ∑ p ∈ sol.c.primeFactors, scoreC p + ∑ p ∈ sol.a.primeFactors, scoreA p +
        ∑ p ∈ sol.b.primeFactors, scoreB p ≤ ∑ᶠ v, f1 v := by
    rw [finsum_eq_sum_of_support_subset f1 hf1_supp,
        Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_cb, hdisj_ab⟩),
        Finset.sum_union hdisj_ca]
    linarith
  -- 4. Combine with `delta_sum_ge` and `hbound`
  have hdelta : (sol.n : ℝ) / 2 * Real.log (sol.b : ℝ) + (if 2 ∣ sol.c then Real.log 2 else 0) ≤
      ∑ᶠ v, f2 v := sol.delta_sum_ge
  have h2w_nn : 0 ≤ 2 * band.width := by linarith [band.width_pos]
  rw [hlhs_eq, hj] at hbound
  have hbound' : (∑ᶠ v, f1 v) + 2 * band.width * (∑ᶠ v, f2 v) ≤
      band.width * (Real.log (sol.lamP * sol.lamM) / 2 + 2 * band.len + 4 * theta band) := hbound
  have hdelta_mul := mul_le_mul_of_nonneg_left hdelta h2w_nn
  linarith

end FLTSol

end FLTBook
