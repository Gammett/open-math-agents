import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3_H2_R2_H2_R1
import Mathlib

/-!
Step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1.R3.H2.R2.H2.R1.H1: if `u * ∏ s ∈ S, (1 + s) = 2 * (2 ^ a * c) * ∏ s ∈ S, s` with `a > 0`, `c` odd and every
`s ∈ S` a prime not dividing `2 ^ a * c`, then `S.card ≤ a + 1`.

Every `s ∈ S` is an odd prime (`2` divides `2 ^ a * c`), so `2 ^ S.card` divides `∏ (1 + s)` and hence
the right side `2 ^ (a + 1) * (c * ∏ s)`, whose factor `c * ∏ s` is odd. So `S.card ≤ a + 1`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3_H2_R2_H2_R1.H1 := by
  intro a c S ha hc hS u hu
  have hodd : ∀ s ∈ S, ¬ 2 ∣ s := by
    intro s hs h2
    obtain ⟨hp, hnd⟩ := hS s hs
    have hs2 : s = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2).symm
    apply hnd
    rw [hs2]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 ha.ne') c
  have h2dvd : 2 ^ S.card ∣ ∏ s ∈ S, (1 + s) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro s hs
    have := hodd s hs
    omega
  have hcop : Nat.Coprime 2 (c * ∏ s ∈ S, s) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two, ← even_iff_two_dvd]
      exact Nat.not_even_iff_odd.mpr hc
    · apply Nat.Coprime.prod_right
      intro s hs
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (hodd s hs)
  have hdvd : 2 ^ S.card ∣ 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by
    have h := Dvd.dvd.mul_left h2dvd u
    rw [hu] at h
    have e : 2 * (2 ^ a * c) * ∏ s ∈ S, s = 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by ring
    rwa [e] at h
  by_contra hlt
  push Not at hlt
  have h1 : 2 ^ (a + 1) * 2 ∣ 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by
    have h3 : 2 ^ (a + 2) ∣ 2 ^ S.card := pow_dvd_pow 2 (by omega)
    rw [show 2 ^ (a + 1) * 2 = 2 ^ (a + 2) by ring]
    exact h3.trans hdvd
  have h2 : 2 ∣ c * ∏ s ∈ S, s := Nat.dvd_of_mul_dvd_mul_left (by positivity) h1
  exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop) h2
