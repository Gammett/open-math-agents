import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1_H4_R2
import Mathlib

/-!
Step Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H4.R1.H4.R2.H1: four consequences of the balance equation
`∏ p ∈ n.primeFactors, (1 + p ^ v_p(n)) = 2 n` for a unitary perfect `n`, with `a = v₂(n)`:
`1 ≤ a`; `2 ^ a + 1 ∣ n / 2 ^ a`; `∑ p ≠ 2, v₂(1 + p ^ v_p(n)) = a + 1`; and `z ^ v_z(n)` divides the
product of the other factors for every odd prime `z` with `z² ∣ n`.

The balance equation (`prod_eq_two_mul`) is in the ancestor reduction `Erdos1052.erdos_1052.R1`, and
`1 ≤ a` with `2 ^ a + 1 ∣ 2 n` are in the ancestor `Erdos1052.erdos_1052.R1.H2.R2`; both are imported
through the parent chain. The factor at `2` is the odd number `1 + 2 ^ a`, so taking `v₂` of both sides
gives the sum. For the last part, `z ^ v_z(n) ∣ 2 n = (1 + z ^ v_z(n)) * (rest)` and `z ^ v_z(n)` is
coprime to `1 + z ^ v_z(n)`.
-/

namespace OMA.E1052R2H1

theorem padicValNat_two_prod (g : ℕ → ℕ) :
    ∀ S : Finset ℕ, (∀ p ∈ S, g p ≠ 0) →
      padicValNat 2 (∏ p ∈ S, g p) = ∑ p ∈ S, padicValNat 2 (g p) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert x S hx ih =>
    intro hg
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hS : ∀ p ∈ S, g p ≠ 0 := fun p hp => hg p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hx, Finset.sum_insert hx,
      padicValNat.mul (hg x (Finset.mem_insert_self x S)) (Finset.prod_ne_zero_iff.mpr hS), ih hS]

end OMA.E1052R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1_H4_R2.H1 := by
  intro n hn
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < n := hn.2
  have ha : 1 ≤ padicValNat 2 n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_dvd_of_isUnitaryPerfect hn
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2n : 2 ∣ n := by
    have h := (padicValNat_dvd_iff_le (p := 2) hpos.ne').mpr ha
    simpa using h
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hpos.ne'⟩
  have h2a : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
  have hodd2 : ¬ 2 ∣ 2 ^ padicValNat 2 n + 1 := by omega
  refine ⟨ha, ?_, ?_, ?_⟩
  · have hd := OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_pow_add_one_dvd_two_mul hn
    have hcop2 : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      exact hodd2
    have hdn : 2 ^ padicValNat 2 n + 1 ∣ n := hcop2.dvd_of_dvd_mul_left hd
    have hcopa : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ padicValNat 2 n) :=
      Nat.Coprime.pow_right _ hcop2
    have hsplit : 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) = n :=
      Nat.mul_div_cancel' pow_padicValNat_dvd
    exact hcopa.dvd_of_dvd_mul_left (by rw [hsplit]; exact hdn)
  · have hsplitP :=
      Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem
    rw [hbal, hfac2] at hsplitP
    have hne : ∀ p ∈ n.primeFactors.erase 2, 1 + p ^ n.factorization p ≠ 0 :=
      fun _ _ => by positivity
    have hPne : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hne
    have hv := congrArg (padicValNat 2) hsplitP
    rw [padicValNat.mul (by positivity) hPne, padicValNat.mul (by norm_num) hpos.ne',
      padicValNat.self (by norm_num)] at hv
    have hodd0 : padicValNat 2 (1 + 2 ^ padicValNat 2 n) = 0 :=
      padicValNat.eq_zero_of_not_dvd (by rwa [add_comm])
    rw [hodd0, zero_add, OMA.E1052R2H1.padicValNat_two_prod _ _ hne] at hv
    omega
  · intro z hz hz2 hzz
    have hzn : z ∣ n := (dvd_pow_self z two_ne_zero).trans hzz
    have hzmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hpos.ne'⟩
    have hk : 1 ≤ n.factorization z :=
      (Nat.Prime.dvd_iff_one_le_factorization hz hpos.ne').mp hzn
    have hsplitZ :=
      Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hzmem
    rw [hbal] at hsplitZ
    have hzk : z ^ n.factorization z ∣ (1 + z ^ n.factorization z) *
        ∏ p ∈ n.primeFactors.erase z, (1 + p ^ n.factorization p) := by
      rw [hsplitZ]
      exact (Nat.ordProj_dvd n z).trans (dvd_mul_left n 2)
    have hcz : Nat.Coprime z (1 + z ^ n.factorization z) := by
      rw [Nat.Prime.coprime_iff_not_dvd hz]
      intro h
      have h1 : z ∣ z ^ n.factorization z := dvd_pow_self z (by omega)
      rw [add_comm] at h
      have h3 := (Nat.dvd_add_right h1).mp h
      exact hz.one_lt.ne' (Nat.dvd_one.mp h3)
    exact (Nat.Coprime.pow_left _ hcz).dvd_of_dvd_mul_left hzk
