import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H3_R3
import Mathlib

/-!
Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R2.H3.R3.H3: if `a = v₂(n) ≥ 1` and
`∏ p ∈ n.primeFactors, (1 + p ^ v_p(n)) = 2 n`, then `2 ^ a + 1` divides `n / 2 ^ a`.

The factor of the product at `p = 2` is `1 + 2 ^ a`, so `2 ^ a + 1 ∣ 2 n`. It is odd, hence coprime to
`2` and to `2 ^ a`, so it divides `n = 2 ^ a * (n / 2 ^ a)` and then `n / 2 ^ a`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H3_R3.H3 := by
  intro n ha hprod
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at ha
  have h2mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn0).mpr ha, hn0⟩
  have hdvd2n : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have h2a : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
  have hcop2 : Nat.Coprime (2 ^ n.factorization 2 + 1) 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    omega
  have hdvdn : 2 ^ n.factorization 2 + 1 ∣ n := by
    rw [add_comm] at hdvd2n
    exact hcop2.dvd_of_dvd_mul_left hdvd2n
  have hcopa : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ n.factorization 2) :=
    Nat.Coprime.pow_right _ hcop2
  have hsplit : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
    Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)
  exact hcopa.dvd_of_dvd_mul_left (by rw [hsplit]; exact hdvdn)
