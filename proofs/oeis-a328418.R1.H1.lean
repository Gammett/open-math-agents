import OMAReductions.R_oeis_a328418_R1
import Mathlib

/-!
Step oeis-a328418.R1.H1: for every `g > 0` some `x > 0` makes `2 * (g * x) - 1` prime.

This is the residue `-1` case of Dirichlet's theorem on primes in arithmetic progressions,
with modulus `2 * g`: Mathlib's `Nat.forall_exists_prime_gt_and_modEq` gives a prime
`p ≡ 2 * g - 1 (mod 2 * g)`, and then `p + 1 = 2 * g * x` with `x > 0`.
-/

theorem OMA.solution : OMA.R_oeis_a328418_R1.H1 := by
  intro g hg
  have hq : 2 * g ≠ 0 := by omega
  have hcop : (2 * g - 1).Coprime (2 * g) := by
    obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
    have e1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have e2 : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
    rw [e1, e2, Nat.Coprime, Nat.gcd_self_add_right, Nat.gcd_one_right]
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 hq hcop
  have hr : p % (2 * g) = 2 * g - 1 := by
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  have hdvd : 2 * g ∣ p + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hr]
    have h2 : 2 * g - 1 + 1 % (2 * g) = 2 * g := by
      rcases Nat.lt_or_ge 1 (2 * g) with h | h
      · rw [Nat.mod_eq_of_lt h]; omega
      · omega
    rw [h2, Nat.mod_self]
  obtain ⟨x, hx⟩ := hdvd
  refine ⟨x, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos x with h | h
    · rw [h, Nat.mul_zero] at hx; omega
    · exact h
  · have : 2 * (g * x) - 1 = p := by rw [← Nat.mul_assoc, ← hx]; omega
    rw [this]; exact hp
