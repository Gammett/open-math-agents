import OMAReductions.R_mo_374173_R1
import Mathlib

/-!
Step mo-374173.R1.H2: missing residues modulo `p²` for the eight remaining indices.

For each `k` a prime `p ≤ k` and a residue `r < p²` are given:
`(k, p, r) = (7, 3, 2), (13, 5, 2), (25, 3, 2), (59, 3, 4), (61, 3, 4), (71, 3, 2), (191, 3, 2),
(193, 19, 2)`. For `n < k`, `C(n, k) = 0 ≢ r`. For `k ≤ n < p ^ (2 + log_p k)` the kernel walks `n`
upwards, carrying the exact value `C(n, k)` through `C(n + 1, k) = C(n, k) (n + 1) / (n + 1 - k)`
(`Nat.choose_mul_succ_eq`) and checking `C(n, k) mod p² ≠ r`; `chk_sound` turns the `Bool` result
into the statement.
-/

namespace OMA.MO374173R1H2

/-- Walk `n, n + 1, …` (fuel `f`) carrying `c = C(n, k)` and check `c % m ≠ r`. -/
def chk (k m r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, n, c => (c % m != r) && chk k m r f (n + 1) (c * (n + 1) / (n + 1 - k))

theorem chk_sound (k m r : ℕ) : ∀ f n, k ≤ n → chk k m r f n (n.choose k) = true →
    ∀ j, n ≤ j → j < n + f → (j.choose k) % m ≠ r := by
  intro f
  induction f with
  | zero =>
    intro n _ _ j h1 h2
    omega
  | succ f ih =>
    intro n hkn h j hj1 hj2
    simp only [chk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨h1, h2⟩ := h
    have hnext : n.choose k * (n + 1) / (n + 1 - k) = (n + 1).choose k := by
      rw [Nat.choose_mul_succ_eq n k]
      exact Nat.mul_div_cancel _ (by omega)
    rw [hnext] at h2
    rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
    · exact h1
    · exact ih (n + 1) (by omega) h2 j (by omega) (by omega)

theorem one (k p r N : ℕ) (hp : p.Prime) (hpk : p ≤ k) (hr : r < p ^ 2) (hr0 : r ≠ 0)
    (hN : p ^ (2 + Nat.log p k) = N) (hkN : k ≤ N)
    (hchk : chk k (p ^ 2) r (N - k) k 1 = true) :
    ∃ p r : ℕ, p.Prime ∧ p ≤ k ∧ r < p ^ 2 ∧
      ∀ n < p ^ (2 + Nat.log p k), ¬ Nat.ModEq (p ^ 2) (n.choose k) r := by
  refine ⟨p, r, hp, hpk, hr, fun n hn hmod => ?_⟩
  rw [hN] at hn
  unfold Nat.ModEq at hmod
  rw [Nat.mod_eq_of_lt hr] at hmod
  rcases lt_or_ge n k with hnk | hnk
  · rw [Nat.choose_eq_zero_of_lt hnk, Nat.zero_mod] at hmod
    exact hr0 hmod.symm
  · have h1 : chk k (p ^ 2) r (N - k) k (k.choose k) = true := by
      rw [Nat.choose_self]
      exact hchk
    exact chk_sound k (p ^ 2) r (N - k) k le_rfl h1 n hnk (by omega) hmod

theorem log_val (b n m : ℕ) (hm : m ≠ 0) (h1 : b ^ m ≤ n) (h2 : n < b ^ (m + 1)) :
    Nat.log b n = m :=
  (Nat.log_eq_iff (Or.inl hm)).mpr ⟨h1, h2⟩

end OMA.MO374173R1H2

open OMA.MO374173R1H2 in
theorem OMA.solution : OMA.R_mo_374173_R1.H2 := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one 7 3 2 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [log_val 3 7 1 (by norm_num) (by norm_num) (by norm_num)]; norm_num) (by norm_num)
      (by decide +kernel)
  · exact one 13 5 2 125 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [log_val 5 13 1 (by norm_num) (by norm_num) (by norm_num)]; norm_num) (by norm_num)
      (by decide +kernel)
  · exact one 25 3 2 81 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [log_val 3 25 2 (by norm_num) (by norm_num) (by norm_num)]; norm_num) (by norm_num)
      (by decide +kernel)
  · exact one 59 3 4 243 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [log_val 3 59 3 (by norm_num) (by norm_num) (by norm_num)]; norm_num) (by norm_num)
      (by decide +kernel)
  · exact one 61 3 4 243 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [log_val 3 61 3 (by norm_num) (by norm_num) (by norm_num)]; norm_num) (by norm_num)
      (by decide +kernel)
  · exact one 71 3 2 243 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [log_val 3 71 3 (by norm_num) (by norm_num) (by norm_num)]; norm_num) (by norm_num)
      (by decide +kernel)
  · exact one 191 3 2 729 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [log_val 3 191 4 (by norm_num) (by norm_num) (by norm_num)]; norm_num) (by norm_num)
      (by decide +kernel)
  · exact one 193 19 2 6859 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [log_val 19 193 1 (by norm_num) (by norm_num) (by norm_num)]; norm_num) (by norm_num)
      (by decide +kernel)
