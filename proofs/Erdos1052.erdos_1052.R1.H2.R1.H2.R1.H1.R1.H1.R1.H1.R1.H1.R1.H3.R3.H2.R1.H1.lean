import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1
import Mathlib

/-!
Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H1: for a unitary perfect
`n`, a prime `z ∣ n` and `v_z(n) % (2 d) = d`, the number `z ^ d + 1` divides `2 n`.

The balance equation `∏ p ∈ n.primeFactors, (1 + p ^ v_p(n)) = 2 n` (`prod_eq_two_mul` in the ancestor
reduction `Erdos1052.erdos_1052.R1`) gives `z ^ e + 1 ∣ 2 n` for `e = v_z(n)`. If `d = 0` the claim is
`2 ∣ 2 n`. Otherwise `e = d (2 q + 1)` is an odd multiple of `d`, so `z ^ d + 1 ∣ (z ^ d) ^ (2 q + 1) + 1`.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1.H1 := by
  intro n z d hn hz hzn hmod
  have hpos : 0 < n := hn.2
  have hmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hpos.ne'⟩
  have hdvd : 1 + z ^ n.factorization z ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact ⟨n, by ring⟩
  · obtain ⟨q, hq⟩ : ∃ q, n.factorization z = d * (2 * q + 1) := by
      refine ⟨n.factorization z / (2 * d), ?_⟩
      have h := Nat.div_add_mod (n.factorization z) (2 * d)
      rw [hmod] at h
      linarith
    have h1 : z ^ d + 1 ∣ z ^ n.factorization z + 1 := by
      rw [hq, pow_mul]
      have h2 := Odd.nat_add_dvd_pow_add_pow (z ^ d) 1 (odd_two_mul_add_one q)
      simpa using h2
    rw [add_comm] at hdvd
    exact h1.trans hdvd
