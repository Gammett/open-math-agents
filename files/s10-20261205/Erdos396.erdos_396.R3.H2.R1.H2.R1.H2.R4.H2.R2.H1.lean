import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4_H2_R2
import Mathlib

/-!
Step Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R4.H2.R2.H1: factorial-square stability.

Let `v = v_p((k + 1)!)`. As `p ≤ k + 1`, `p ∣ (k + 1)!`, so `v ≥ 1`, and `p ^ (2 v) ∣ ((k + 1)!) ^ 2 ∣ n + 1`;
since `v + 1 ≤ 2 v` this gives `p ^ (v + 1) ∣ n + 1`.
For `i ≤ k`, `v_p(i + 1) ≤ v` (because `i + 1 ∣ (k + 1)!`), and `v_p(n - i) ≤ v_p(i + 1)`: otherwise
`p ^ (v_p(i + 1) + 1)` divides both `n - i` and `n + 1` (as `v_p(i + 1) + 1 ≤ v + 1 ≤ 2 v`), hence divides
their difference `i + 1`. Summing, `∑ i ≤ k, v_p(n - i) ≤ ∑ i ≤ k, v_p(i + 1) = v_p((k + 1)!) = v ≤ v + 1`.
-/

namespace OMA.E396R4H2R2H1

theorem sum_padicValNat_succ (p : ℕ) [Fact p.Prime] :
    ∀ m : ℕ, ∑ i ∈ Finset.range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m), add_comm]

end OMA.E396R4H2R2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4_H2_R2.H1 := by
  intro k n p hkn hfac hp hpk
  have : Fact p.Prime := ⟨hp⟩
  have hF0 : (k + 1).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hpF : p ∣ (k + 1).factorial := Nat.dvd_factorial hp.pos hpk
  have hv1 : 1 ≤ padicValNat p (k + 1).factorial := one_le_padicValNat_of_dvd hF0 hpF
  have hpvF : p ^ padicValNat p (k + 1).factorial ∣ (k + 1).factorial := pow_padicValNat_dvd
  have h2v : p ^ (2 * padicValNat p (k + 1).factorial) ∣ n + 1 := by
    have h := pow_dvd_pow_of_dvd hpvF 2
    rw [← pow_mul, mul_comm] at h
    exact h.trans hfac
  refine ⟨(pow_dvd_pow p (by omega)).trans h2v, ?_⟩
  have hterm : ∀ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hni : n - i ≠ 0 := by omega
    have hi1 : i + 1 ≠ 0 := Nat.succ_ne_zero i
    have hiv : padicValNat p (i + 1) ≤ padicValNat p (k + 1).factorial := by
      have hd : i + 1 ∣ (k + 1).factorial := Nat.dvd_factorial (Nat.succ_pos i) (by omega)
      exact (padicValNat_dvd_iff_le hF0).mp (pow_padicValNat_dvd.trans hd)
    by_contra hlt
    rw [not_le] at hlt
    have h1 : p ^ (padicValNat p (i + 1) + 1) ∣ n - i :=
      (padicValNat_dvd_iff_le hni).mpr (by omega)
    have h2 : p ^ (padicValNat p (i + 1) + 1) ∣ n + 1 :=
      (pow_dvd_pow p (by omega)).trans h2v
    have h3 : p ^ (padicValNat p (i + 1) + 1) ∣ (n + 1) - (n - i) := Nat.dvd_sub h2 h1
    have e : (n + 1) - (n - i) = i + 1 := by omega
    rw [e] at h3
    have h4 := (padicValNat_dvd_iff_le hi1).mp h3
    omega
  calc ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)
      ≤ ∑ i ∈ Finset.range (k + 1), padicValNat p (i + 1) := Finset.sum_le_sum hterm
    _ = padicValNat p (k + 1).factorial := OMA.E396R4H2R2H1.sum_padicValNat_succ p (k + 1)
    _ ≤ padicValNat p (k + 1).factorial + 1 := Nat.le_succ _
