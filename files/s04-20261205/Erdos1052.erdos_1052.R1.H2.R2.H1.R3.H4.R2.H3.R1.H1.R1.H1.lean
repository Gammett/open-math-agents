import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R2_H3_R1_H1_R1
import Mathlib

/-!
Step Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H4.R2.H3.R1.H1.R1.H1: `n` is unitary perfect exactly when
`0 < n` and `∏ p ∈ n.primeFactors, (1 + p ^ v_p(n)) = 2 n`.

The ancestor reduction `Erdos1052.erdos_1052.R1` (imported through the parent chain) proves the
product formula for the sum of all unitary divisors (`sum_udiv_eq_prod`) and that this sum is the
sum of the proper ones plus `n` (`sum_udiv_eq_sum_proper_add`); both directions follow.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R2_H3_R1_H1_R1.H1 := by
  intro n
  constructor
  · intro h
    exact ⟨h.2, OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h⟩
  · rintro ⟨hpos, hprod⟩
    refine ⟨?_, hpos⟩
    have h1 := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_sum_proper_add hpos.ne'
    rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne', hprod] at h1
    omega
