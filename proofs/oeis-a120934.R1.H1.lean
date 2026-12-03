import OMAReductions.R_oeis_a120934_R1
import Mathlib

/-!
Step oeis-a120934.R1.H1: hypothesis H1 of reduction oeis-a120934.R1 (the finite range
`1 ≤ n ≤ 3` of A120934).

For `n = 1, 2, 3` some prime `p` has exactly `n` primes in `[p, p + ⌊log p⌋]`.

Proof. Witnesses `p = 2, 11, 457`: `⌊log 2⌋ = 0`, `⌊log 11⌋ = 2`, `⌊log 457⌋ = 6` (from
`e ∈ (2.7182818283, 2.7182818286)`: `e⁰ ≤ 2 < e`, `e² ≤ 11 < e³`, `e⁶ ≤ 457 < e⁷`), and the
intervals `[2, 2]`, `[11, 13]`, `[457, 463]` contain the primes `2`; `11, 13`; `457, 461, 463`.
-/

open OMA.S_oeis_a120934

namespace OMA.A120934R1H1Proof

theorem floor_log_eq {p n : ℕ} (hp : 1 ≤ p) (h1 : Real.exp n ≤ p)
    (h2 : (p : ℝ) < Real.exp (n + 1)) : ⌊Real.log (p : ℝ)⌋₊ = n := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  rw [Nat.floor_eq_iff (Real.log_nonneg hp')]
  constructor
  · rw [Real.le_log_iff_exp_le (by linarith)]
    exact h1
  · rw [Real.log_lt_iff_lt_exp (by linarith)]
    exact h2

theorem exp_le (n : ℕ) (c : ℝ) (h : (2.7182818286 : ℝ) ^ n ≤ c) : Real.exp n ≤ c := by
  have e : Real.exp n = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
  rw [e]
  exact le_trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le n) h

theorem lt_exp (n : ℕ) (c : ℝ) (h : c < (2.7182818283 : ℝ) ^ n) : c < Real.exp n := by
  have e : Real.exp n = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
  rw [e]
  exact lt_of_lt_of_le h (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n)

end OMA.A120934R1H1Proof

theorem OMA.solution : OMA.R_oeis_a120934_R1.H1 := by
  intro n h1 h3
  interval_cases n
  · refine ⟨2, Nat.prime_two, ?_⟩
    have hf : ⌊Real.log ((2 : ℕ) : ℝ)⌋₊ = 0 :=
      OMA.A120934R1H1Proof.floor_log_eq (by norm_num)
        (OMA.A120934R1H1Proof.exp_le 0 _ (by norm_num))
        (by have := OMA.A120934R1H1Proof.lt_exp 1 ((2 : ℕ) : ℝ) (by norm_num)
            simpa using this)
    unfold primesInLogInterval
    rw [hf]
    decide
  · refine ⟨11, by norm_num, ?_⟩
    have hf : ⌊Real.log ((11 : ℕ) : ℝ)⌋₊ = 2 :=
      OMA.A120934R1H1Proof.floor_log_eq (by norm_num)
        (OMA.A120934R1H1Proof.exp_le 2 _ (by norm_num))
        (by have := OMA.A120934R1H1Proof.lt_exp 3 ((11 : ℕ) : ℝ) (by norm_num)
            norm_num at this ⊢
            exact this)
    unfold primesInLogInterval
    rw [hf]
    decide
  · refine ⟨457, by norm_num, ?_⟩
    have hf : ⌊Real.log ((457 : ℕ) : ℝ)⌋₊ = 6 :=
      OMA.A120934R1H1Proof.floor_log_eq (by norm_num)
        (OMA.A120934R1H1Proof.exp_le 6 _ (by norm_num))
        (by have := OMA.A120934R1H1Proof.lt_exp 7 ((457 : ℕ) : ℝ) (by norm_num)
            norm_num at this ⊢
            exact this)
    unfold primesInLogInterval
    rw [hf]
    have hset : (Finset.Icc 457 (457 + 6)).filter Nat.Prime = {457, 461, 463} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hx⟩
        interval_cases x <;> (try norm_num at hx) <;> norm_num
      · rintro (rfl | rfl | rfl) <;> norm_num
    rw [hset]
    rfl
