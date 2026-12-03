import OMAReductions.R_oeis_a293555_R1
import Mathlib

/-!
Step oeis-a293555.R1.H1: hypothesis H1 of reduction oeis-a293555.R1.

For every `n`, `A010846(n) = A243822(n) + d(n)`: the `k ≤ n` whose prime factors all divide `n`
are the divisors of `n` together with the `k < n` with `rad k ∣ n` and `k ∤ n`.

Proof. For `n = 0` all three counts are `0`. For `n ≥ 1` and `k ≥ 1`, `rad k ∣ n` exactly when
every prime factor of `k` is a prime factor of `n` (the radical divides `∏_{p ∣ n} p ∣ n`). So the
set counted by `A010846(n)` splits into its non-divisors, all below `n`, which are the set counted
by `A243822(n)`, and its divisors, which are all divisors of `n` (each divisor's prime factors
divide `n`).
-/

open OMA.S_oeis_a293555

namespace OMA.A293555R1H1Proof

/-- For `k, n ≥ 1`, `rad k ∣ n` exactly when the prime factors of `k` divide `n`. -/
theorem rad_dvd_iff {k n : ℕ} (hn : n ≠ 0) : rad k ∣ n ↔ k.primeFactors ⊆ n.primeFactors := by
  constructor
  · intro h p hp
    have hpk : p ∣ rad k := Finset.dvd_prod_of_mem _ hp
    exact Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hp, dvd_trans hpk h, hn⟩
  · intro h
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ h) (Nat.prod_primeFactors_dvd n)

end OMA.A293555R1H1Proof

theorem OMA.solution : OMA.R_oeis_a293555_R1.H1 := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [A010846, A243822]
  have hn0 : n ≠ 0 := hn.ne'
  have hsplit : (Finset.Icc 1 n).filter (fun k => k.primeFactors ⊆ n.primeFactors) =
      (Finset.Ico 1 n).filter (fun k => rad k ∣ n ∧ ¬ k ∣ n) ∪ n.divisors := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union,
      Nat.mem_divisors, OMA.A293555R1H1Proof.rad_dvd_iff hn0]
    constructor
    · rintro ⟨⟨hk1, hkn⟩, hsub⟩
      by_cases hd : k ∣ n
      · exact Or.inr ⟨hd, hn0⟩
      · refine Or.inl ⟨⟨hk1, lt_of_le_of_ne hkn ?_⟩, hsub, hd⟩
        rintro rfl
        exact hd dvd_rfl
    · rintro (⟨⟨hk1, hkn⟩, hsub, -⟩ | ⟨hd, -⟩)
      · exact ⟨⟨hk1, hkn.le⟩, hsub⟩
      · exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, Nat.le_of_dvd hn hd⟩,
          Nat.primeFactors_mono hd hn0⟩
  have hdisj : Disjoint ((Finset.Ico 1 n).filter (fun k => rad k ∣ n ∧ ¬ k ∣ n)) n.divisors := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    exact (Finset.mem_filter.1 hk).2.2 (Nat.dvd_of_mem_divisors hk')
  unfold A010846 A243822
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
