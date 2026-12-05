import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H3_R2_H2_R1
import Mathlib

/-!
Step Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R2.H3.R2.H2.R1.H2: three consequences of the balance equation
`∏ p ∈ n.primeFactors, (1 + p ^ v_p(n)) = 2 n` for a unitary perfect `n` with `a = v₂(n) ≥ 10`:
`1 + 2 ^ a ∣ n / 2 ^ a`; `∑ p ≠ 2, v₂(1 + p ^ v_p(n)) = a + 1`; and every odd prime `r` dividing
`1 + q ^ v_q(n)` (for an odd prime `q ∣ n`) is an odd prime factor of `n` other than `q`.

The balance equation (`prod_eq_two_mul`) is in the ancestor reduction `Erdos1052.erdos_1052.R1`,
imported through the parent chain. The factor at `2` is the odd number `1 + 2 ^ a`, so it divides
`n`, and being coprime to `2 ^ a` it divides `n / 2 ^ a`; taking `v₂` of both sides gives the sum.
Each factor `1 + q ^ v_q(n)` divides `2 n`, so an odd prime `r` dividing it divides `n`, and
`r ≠ q` because `q` divides `q ^ v_q(n)` but not `1`.
-/

namespace OMA.E1052H3R2H2R1H2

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

end OMA.E1052H3R2H2R1H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H3_R2_H2_R1.H2 := by
  intro n hn _ _ _ _ _ ha
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < n := hn.2
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2n : 2 ∣ n := by
    have h := (padicValNat_dvd_iff_le (p := 2) hpos.ne').mpr (by omega : 1 ≤ padicValNat 2 n)
    simpa using h
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hpos.ne'⟩
  have hodd2 : ¬ 2 ∣ 1 + 2 ^ padicValNat 2 n := by
    have h2a : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    omega
  have hsplitP :=
    Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem
  rw [hbal, hfac2] at hsplitP
  have hne : ∀ p ∈ n.primeFactors.erase 2, 1 + p ^ n.factorization p ≠ 0 :=
    fun _ _ => by positivity
  have hPne : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hne
  refine ⟨?_, ?_, ?_⟩
  · have hd : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := Dvd.intro _ hsplitP
    have hcop2 : Nat.Coprime (1 + 2 ^ padicValNat 2 n) 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      exact hodd2
    have hdn : 1 + 2 ^ padicValNat 2 n ∣ n := hcop2.dvd_of_dvd_mul_left hd
    have hcopa : Nat.Coprime (1 + 2 ^ padicValNat 2 n) (2 ^ padicValNat 2 n) :=
      Nat.Coprime.pow_right _ hcop2
    have hsplit : 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) = n :=
      Nat.mul_div_cancel' pow_padicValNat_dvd
    exact hcopa.dvd_of_dvd_mul_left (by rw [hsplit]; exact hdn)
  · have hv := congrArg (padicValNat 2) hsplitP
    rw [padicValNat.mul (by positivity) hPne, padicValNat.mul (by norm_num) hpos.ne',
      padicValNat.self (by norm_num)] at hv
    have hodd0 : padicValNat 2 (1 + 2 ^ padicValNat 2 n) = 0 :=
      padicValNat.eq_zero_of_not_dvd hodd2
    rw [hodd0, zero_add, OMA.E1052H3R2H2R1H2.padicValNat_two_prod _ _ hne] at hv
    omega
  · intro q hq r hr hr2 hrd
    have hqmem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hqmem
    have hk : 1 ≤ n.factorization q :=
      (Nat.Prime.dvd_iff_one_le_factorization hqp hpos.ne').mp hqn
    have hsplitQ :=
      Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hqmem
    rw [hbal] at hsplitQ
    have hq2n : 1 + q ^ n.factorization q ∣ 2 * n := Dvd.intro _ hsplitQ
    have hr2n : r ∣ 2 * n := hrd.trans hq2n
    have hrn : r ∣ n := by
      rcases (Nat.Prime.dvd_mul hr).mp hr2n with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h) hr2
      · exact h
    refine ⟨Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hrn, hpos.ne'⟩⟩, ?_⟩
    intro hrq
    rw [hrq] at hrd
    have h1 : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
    rw [add_comm] at hrd
    have h3 := (Nat.dvd_add_right h1).mp hrd
    exact hqp.one_lt.ne' (Nat.dvd_one.mp h3)
