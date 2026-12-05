import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R4
import Mathlib

/-!
Step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1.R1.H3.R4.H2: a prime `q` with `32 ∣ 1 + q` has
`q % 32 = 31`, `5 ≤ v₂(1 + q)`, and divides no `2 ^ a + 1`.

The first two parts are arithmetic. For the third, suppose `q ∣ 2 ^ a + 1`, so `2 ^ a = -1` in
`ZMod q`. If `a = b + b`, then `-1 = (2 ^ b) ^ 2` is a square, impossible as `q % 4 = 3`
(`ZMod.exists_sq_eq_neg_one_iff`). If `a = 2 b + 1`, then `-2 = (2 ^ (b + 1)) ^ 2` is a square,
impossible as `q % 8 = 7` (the supplementary law `ZMod.exists_sq_eq_neg_two_iff`).
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R4.H2 := by
  intro q a hq h32
  have hmod : q % 32 = 31 := by omega
  refine ⟨hmod, ?_, ?_⟩
  · have h : 2 ^ 5 ∣ 1 + q := by simpa using h32
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).1 h
  · intro hdvd
    have : Fact q.Prime := ⟨hq⟩
    have hq2 : q ≠ 2 := by omega
    have hz : (2 : ZMod q) ^ a + 1 = 0 := by
      have h0 := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) q).mpr hdvd
      push_cast at h0
      exact h0
    have hneg : (2 : ZMod q) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
    rcases Nat.even_or_odd a with ⟨b, hb⟩ | ⟨b, hb⟩
    · have hsq : IsSquare (-1 : ZMod q) := ⟨2 ^ b, by rw [← pow_add, ← hb, hneg]⟩
      have := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp hsq
      omega
    · have hsq : IsSquare (-2 : ZMod q) := ⟨2 ^ (b + 1), by
        have e : (2 : ZMod q) ^ (b + 1) * 2 ^ (b + 1) = 2 * 2 ^ a := by
          rw [hb]; ring
        rw [e, hneg]; ring⟩
      have := (ZMod.exists_sq_eq_neg_two_iff hq2).mp hsq
      omega
