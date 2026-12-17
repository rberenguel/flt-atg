/-
Chapter 3, Lemma 3.1 (Height Lock) & Splitting at p = 2.
Zero external dependencies; compiles under standard Lean 4 axioms only.
-/

namespace FLTBook

/-- Binomial lower bound: `(b + 1)^n > b^n + n * b^(n - 1)` for `b ≥ 1`, `n ≥ 2`. -/
theorem succ_pow_gt_add_mul {b n : Nat} (hb : 1 ≤ b) (hn : 2 ≤ n) :
    b ^ n + n * b ^ (n - 1) < (b + 1) ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_sub_cancel]
        have h1 : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.one_mul]
          omega
        omega
      | succ m' =>
        have hk : 2 ≤ m' + 2 := by omega
        have hih : b ^ (m' + 2) + (m' + 2) * b ^ (m' + 1) < (b + 1) ^ (m' + 2) := by
          simpa using ih hk
        have hmul : (b ^ (m' + 2) + (m' + 2) * b ^ (m' + 1)) * (b + 1)
            < (b + 1) ^ (m' + 2) * (b + 1) :=
          Nat.mul_lt_mul_of_pos_right hih (by omega)
        have hexpand : (b ^ (m' + 2) + (m' + 2) * b ^ (m' + 1)) * (b + 1) =
            b ^ (m' + 3) + (m' + 3) * b ^ (m' + 2) + (m' + 2) * b ^ (m' + 1) := by
          have hp1 : b ^ (m' + 3) = b ^ (m' + 2) * b := Nat.pow_succ b (m' + 2)
          have hp2 : b ^ (m' + 2) = b ^ (m' + 1) * b := Nat.pow_succ b (m' + 1)
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one,
              Nat.mul_assoc, ← hp2, ← hp1]
          have h3 : (m' + 3) * b ^ (m' + 2) = b ^ (m' + 2) + (m' + 2) * b ^ (m' + 2) := by
            rw [Nat.add_comm m' 3, show 3 + m' = 1 + (m' + 2) by omega, Nat.add_mul, Nat.one_mul]
          omega
        have hstep : (b + 1) ^ (m' + 3) = (b + 1) ^ (m' + 2) * (b + 1) := Nat.pow_succ (b + 1) (m' + 2)
        have hgoal : b ^ (m' + 3) + (m' + 3) * b ^ (m' + 2) < (b + 1) ^ (m' + 3) := by
          rw [hstep]; omega
        simpa using hgoal

/-- Chapter 3, Lemma 3.1 (Height Lock):
    If `0 < a < b < c` and `a^n + b^n = c^n` with `n ≥ 2`, then
    `n * b^(n - 1) < a^n` and `n < b`. -/
theorem height_lock {a b c n : Nat} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hn : 2 ≤ n)
    (heq : a ^ n + b ^ n = c ^ n) :
    n * b ^ (n - 1) < a ^ n ∧ n < b := by
  have hb1 : 1 ≤ b := by omega
  have hcb : b + 1 ≤ c := by omega
  have hpow_le : (b + 1) ^ n ≤ c ^ n := Nat.pow_le_pow_left hcb n
  have hbin : b ^ n + n * b ^ (n - 1) < (b + 1) ^ n := succ_pow_gt_add_mul hb1 hn
  have han : n * b ^ (n - 1) < a ^ n := by omega
  have hab_pow : a ^ n < b ^ n := Nat.pow_lt_pow_left hab (by omega)
  have hbn : n * b ^ (n - 1) < b ^ n := Nat.lt_trans han hab_pow
  have hbn_eq : b ^ n = b * b ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
  rw [hbn_eq] at hbn
  have hnb : n < b := Nat.lt_of_mul_lt_mul_right hbn
  exact ⟨han, hnb⟩

/-- Corollary for Chapter 3: for `n ≥ 7`, `8 ≤ b` and `2097152 ≤ b^n`. -/
theorem b_ge_eight_of_ge_seven {a b c n : Nat} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hn : 7 ≤ n) (heq : a ^ n + b ^ n = c ^ n) :
    8 ≤ b ∧ 2097152 ≤ b ^ n := by
  have hlock := height_lock ha hab hbc (by omega) heq
  have hb8 : 8 ≤ b := by omega
  have hpow : 8 ^ 7 ≤ b ^ n :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) hn) (Nat.pow_le_pow_left hb8 n)
  exact ⟨hb8, hpow⟩

private theorem pow_mod_eight_of_mod_one {x : Nat} (hx : x % 8 = 1) (n : Nat) :
    x ^ n % 8 = 1 := by
  induction n with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, hx]

/-- Chapter 3, Balance Condition at `p = 2`:
    If `2 ∣ c`, `b` is odd, `n ≥ 3`, and `a^n + b^n = c^n`, then
    `8 ∣ (a^n * b^n + 1)` — i.e. `-a^n b^n ≡ 1 (mod 8)`, so `2` splits in `ℚ(√(-a^n b^n))`. -/
theorem neg_ab_pow_mod_eight {a b c n : Nat} (h2c : 2 ∣ c) (hb_odd : b % 2 = 1)
    (hn : 3 ≤ n) (heq : a ^ n + b ^ n = c ^ n) :
    (a ^ n * b ^ n + 1) % 8 = 0 := by
  obtain ⟨k, rfl⟩ := h2c
  have h8c : 8 ∣ (2 * k) ^ n := by
    rw [Nat.mul_pow]
    have h2n : 8 ∣ 2 ^ n := by
      have : 2 ^ 3 ∣ 2 ^ n := Nat.pow_dvd_pow 2 hn
      simpa using this
    exact Nat.dvd_trans h2n (Nat.dvd_mul_right _ _)
  obtain ⟨m, hm⟩ := h8c
  have hb2_mod : (b * b) % 8 = 1 := by
    have hmod : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
    rcases hmod with h | h | h | h <;> rw [Nat.mul_mod, h] <;> decide
  have hb2n_mod : (b ^ n * b ^ n) % 8 = 1 := by
    rw [← Nat.mul_pow]
    exact pow_mod_eight_of_mod_one hb2_mod n
  have hsum : a ^ n * b ^ n + b ^ n * b ^ n = 8 * (m * b ^ n) := by
    rw [← Nat.add_mul, heq, hm, Nat.mul_assoc]
  have h1 : (a ^ n * b ^ n + b ^ n * b ^ n) % 8 = 0 := by
    rw [hsum, Nat.mul_mod_right]
  omega

end FLTBook
