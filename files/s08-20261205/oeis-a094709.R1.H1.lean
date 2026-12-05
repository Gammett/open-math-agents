import OMAReductions.R_oeis_a094709_R1
import Mathlib

/-!
Step oeis-a094709.R1.H1: the finite range `1 ≤ n ≤ 3`. The primorials are `2`, `6` and `30`
(from `Nat.nth_prime_zero_eq_two`, `Nat.nth_prime_one_eq_three`, `Nat.nth_prime_two_eq_five`), and
the witnesses are `k = 0` (`2 ± 0 = 2`), `k = 1` (`5`, `7`) and `k = 1` (`29`, `31`).
-/

theorem OMA.solution : OMA.R_oeis_a094709_R1.H1 := by
  intro n hn1 hn3
  have h0 := Nat.nth_prime_zero_eq_two
  have h1 := Nat.nth_prime_one_eq_three
  have h2 := Nat.nth_prime_two_eq_five
  interval_cases n
  · refine ⟨0, ?_, ?_, ?_⟩ <;>
      simp only [OMA.S_oeis_a094709.primorial, Finset.prod_range_succ, Finset.prod_range_zero,
        h0] <;> norm_num
  · refine ⟨1, ?_, ?_, ?_⟩ <;>
      simp only [OMA.S_oeis_a094709.primorial, Finset.prod_range_succ, Finset.prod_range_zero,
        h0, h1] <;> norm_num
  · refine ⟨1, ?_, ?_, ?_⟩ <;>
      simp only [OMA.S_oeis_a094709.primorial, Finset.prod_range_succ, Finset.prod_range_zero,
        h0, h1, h2] <;> norm_num
