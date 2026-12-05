import OMAReductions.R_oeis_a139003_R1
import Mathlib

/-!
Step oeis-a139003.R1.H2: for `n ≥ 2` and every large `s`, some `m ∈ [s, 2s]` has
`n ^ (2 ^ j) ≤ m! < (n + 1) ^ (2 ^ j)` for some `j`.

Take `s ≥ 2c + 2` with `c = n ^ (4n)`. Then `s! ≥ c ^ (s - c + 1) ≥ n ^ (2sn)`
(`Nat.factorial_mul_pow_le_factorial`). Let `J` be least with `s! < n ^ (2 ^ J)`; then `J ≥ 1`,
`n ^ (2 ^ (J-1)) ≤ s!`, and `K = 2 ^ J ≥ 2sn` (else `n ^ K ≤ n ^ (2sn) ≤ s!`). Since
`(2s)! ≥ s! * s! ≥ n ^ K`, the least `m` with `n ^ K ≤ m!` lies in `(s, 2s]`, and
`m! = m (m-1)! < m n ^ K ≤ 2s n ^ K < (1 + 2s) n ^ K ≤ (n+1) ^ K`, the last step by Bernoulli's
inequality `n ^ K (n + K) ≤ n (n+1) ^ K` and `K ≥ 2sn`.
-/

namespace OMA.Sol_oeis_a139003

/-- Bernoulli's inequality in `ℕ`: `n ^ K * (n + K) ≤ n * (n + 1) ^ K`. -/
theorem bern (n : ℕ) : ∀ K : ℕ, n ^ K * (n + K) ≤ n * (n + 1) ^ K
  | 0 => by simp
  | K + 1 => by
    have ih := bern n K
    have hpow : n ^ K ≤ (n + 1) ^ K := Nat.pow_le_pow_left (Nat.le_succ n) K
    calc n ^ (K + 1) * (n + (K + 1)) = n ^ K * (n + K) * n + n ^ K * n := by ring
      _ ≤ n * (n + 1) ^ K * n + (n + 1) ^ K * n :=
          Nat.add_le_add (Nat.mul_le_mul_right n ih) (Nat.mul_le_mul_right n hpow)
      _ = n * (n + 1) ^ (K + 1) := by ring

end OMA.Sol_oeis_a139003

open OMA.Sol_oeis_a139003 in
theorem OMA.solution : OMA.R_oeis_a139003_R1.H2 := by
  intro n hn
  obtain ⟨c, hc⟩ : ∃ c, c = n ^ (4 * n) := ⟨_, rfl⟩
  refine ⟨2 * c + 2, fun s hs => ?_⟩
  have hn0 : 0 < n := by omega
  have hnc : n ≤ c := by
    rw [hc]
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ (4 * n) := Nat.pow_le_pow_right hn0 (by omega)
  -- `s!` beats `n ^ (2 s n)`
  have hfact : n ^ (2 * s * n) ≤ s.factorial := by
    have h1 : (c - 1).factorial * c ^ (s - c + 1) ≤ s.factorial := by
      have h := @Nat.factorial_mul_pow_le_factorial (c - 1) (s - c + 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ c), show c - 1 + (s - c + 1) = s by omega] at h
    have h2 : c ^ (s - c + 1) ≤ s.factorial :=
      le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)) h1
    have hsub : s ≤ 2 * (s - c + 1) := by omega
    have h3 : n ^ (2 * s * n) ≤ c ^ (s - c + 1) := by
      calc n ^ (2 * s * n) ≤ n ^ (4 * n * (s - c + 1)) := by
            apply Nat.pow_le_pow_right hn0
            calc 2 * s * n = 2 * n * s := by ring
              _ ≤ 2 * n * (2 * (s - c + 1)) := Nat.mul_le_mul_left _ hsub
              _ = 4 * n * (s - c + 1) := by ring
        _ = (n ^ (4 * n)) ^ (s - c + 1) := pow_mul _ _ _
        _ = c ^ (s - c + 1) := by rw [← hc]
    exact h3.trans h2
  have hns : n ≤ s.factorial := le_trans (by omega : n ≤ s) (Nat.self_le_factorial s)
  have hex : ∃ j, s.factorial < n ^ (2 ^ j) := by
    refine ⟨s.factorial, ?_⟩
    calc s.factorial < 2 ^ s.factorial := Nat.lt_two_pow_self
      _ ≤ n ^ s.factorial := Nat.pow_le_pow_left hn _
      _ ≤ n ^ (2 ^ s.factorial) := Nat.pow_le_pow_right hn0 Nat.lt_two_pow_self.le
  classical
  obtain ⟨J, hJdef⟩ : ∃ J, J = Nat.find hex := ⟨_, rfl⟩
  have hJ : s.factorial < n ^ (2 ^ J) := by rw [hJdef]; exact Nat.find_spec hex
  have hJ0 : J ≠ 0 := by
    intro h0
    rw [h0, pow_zero, pow_one] at hJ
    omega
  have hJm : n ^ (2 ^ (J - 1)) ≤ s.factorial :=
    not_lt.mp (Nat.find_min hex (by omega : J - 1 < Nat.find hex))
  obtain ⟨K, hK⟩ : ∃ K, K = 2 ^ J := ⟨_, rfl⟩
  rw [← hK] at hJ
  have hK2 : K = 2 ^ (J - 1) * 2 := by
    rw [hK, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hJ0)]
  -- `K ≥ 2 s n`
  have hKbig : 2 * s * n ≤ K := by
    by_contra hlt
    rw [not_le] at hlt
    have : n ^ K ≤ n ^ (2 * s * n) := Nat.pow_le_pow_right hn0 hlt.le
    exact absurd (hJ.trans_le (this.trans hfact)) (lt_irrefl _)
  -- `(2 s)! ≥ n ^ K`
  have h2s : n ^ K ≤ (2 * s).factorial := by
    have hdvd := Nat.factorial_mul_factorial_dvd_factorial_add s s
    have hle : s.factorial * s.factorial ≤ (2 * s).factorial := by
      rw [two_mul]; exact Nat.le_of_dvd (Nat.factorial_pos _) hdvd
    calc n ^ K = n ^ (2 ^ (J - 1)) * n ^ (2 ^ (J - 1)) := by rw [hK2, pow_mul, sq]
      _ ≤ s.factorial * s.factorial := Nat.mul_le_mul hJm hJm
      _ ≤ (2 * s).factorial := hle
  have hexm : ∃ m : ℕ, n ^ K ≤ m.factorial := ⟨2 * s, h2s⟩
  obtain ⟨m, hmdef⟩ : ∃ m, m = Nat.find hexm := ⟨_, rfl⟩
  have hm : n ^ K ≤ m.factorial := by rw [hmdef]; exact Nat.find_spec hexm
  have hm2 : m ≤ 2 * s := by rw [hmdef]; exact Nat.find_min' hexm h2s
  have hms : s < m := by
    by_contra hle
    rw [not_lt] at hle
    exact absurd (hm.trans (Nat.factorial_le hle)) (not_le.mpr hJ)
  have hm1 : (m - 1).factorial < n ^ K :=
    not_le.mp (Nat.find_min hexm (by omega : m - 1 < Nat.find hexm))
  have hmf : m.factorial = m * (m - 1).factorial := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [Nat.factorial_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have hb := bern n K
  have hup : n ^ K * (1 + 2 * s) ≤ (n + 1) ^ K := by
    have h1 : n ^ K * (n + 2 * s * n) ≤ n * (n + 1) ^ K :=
      le_trans (Nat.mul_le_mul_left _ (by omega)) hb
    have h2 : n * (n ^ K * (1 + 2 * s)) ≤ n * (n + 1) ^ K := by
      calc n * (n ^ K * (1 + 2 * s)) = n ^ K * (n + 2 * s * n) := by ring
        _ ≤ n * (n + 1) ^ K := h1
    exact Nat.le_of_mul_le_mul_left h2 hn0
  refine ⟨m, J, hms.le, hm2, by rw [← hK]; exact hm, ?_⟩
  rw [← hK]
  calc m.factorial = m * (m - 1).factorial := hmf
    _ < m * n ^ K := (Nat.mul_lt_mul_left (by omega)).mpr hm1
    _ ≤ 2 * s * n ^ K := Nat.mul_le_mul_right _ hm2
    _ = n ^ K * (2 * s) := by ring
    _ ≤ n ^ K * (1 + 2 * s) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ (n + 1) ^ K := hup
