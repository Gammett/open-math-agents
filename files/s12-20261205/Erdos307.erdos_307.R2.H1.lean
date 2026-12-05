import OMAReductions.R_Erdos307_erdos_307_R2
import Mathlib

/-!
Step Erdos307.erdos_307.R2.H1: a single opposite-side congruence kills the defect.

From `b c + a d = a² + b²` we get `b (c - b) = a (a - d)` in `ℤ`; as `gcd(a, b) = 1`, `c - b = a t` and
`a - d = b t` for some integer `t`. In either case of the congruence, `l ∣ t`: if `l ∣ a` and `l ∣ d`
then `l ∣ b t` with `gcd(l, b) = 1`; if `l ∣ b` and `l ∣ c` then `l ∣ a t` with `gcd(l, a) = 1`.
Write `t = l s`. If `s ≥ 1` then `t ≥ l`, and `d ≥ 0` gives `a ≥ b t ≥ b l`, so `a² ≥ l a b`,
contradicting `a² + b² < l a b`. If `s ≤ -1` then `t ≤ -l`, and `c ≥ 0` gives `b ≥ a l ≥ 2 a ≥ 2 b`,
contradicting `b > 0`. Hence `t = 0`, that is `c = b` and `d = a`.
-/

theorem OMA.solution : OMA.R_Erdos307_erdos_307_R2.H1 := by
  intro a b c d l hab hb hba hl hlt heq hdiv
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hcop : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  have hlt' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 < (l : ℤ) * ((a : ℤ) * b) := by exact_mod_cast hlt
  have heq' : (b : ℤ) * c + (a : ℤ) * d = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by exact_mod_cast heq
  have key : (b : ℤ) * ((c : ℤ) - b) = (a : ℤ) * ((a : ℤ) - d) := by linear_combination heq'
  obtain ⟨t, ht⟩ : (a : ℤ) ∣ (c : ℤ) - b := hcop.dvd_of_dvd_mul_left ⟨_, key⟩
  have hd : (a : ℤ) - d = b * t := by
    have h1 : (a : ℤ) * ((a : ℤ) - d) = (a : ℤ) * (b * t) := by
      rw [← key, ht]
      ring
    exact mul_left_cancel₀ (by exact_mod_cast ha.ne') h1
  -- in both cases `l ∣ t`
  have hlt0 : (l : ℤ) ∣ t := by
    rcases hdiv with ⟨hla, hld⟩ | ⟨hlb, hlc⟩
    · have hlbt : (l : ℤ) ∣ (b : ℤ) * t := by
        rw [← hd]
        exact dvd_sub (Int.natCast_dvd_natCast.mpr hla) (Int.natCast_dvd_natCast.mpr hld)
      have hcl : IsCoprime (l : ℤ) (b : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.coprime_dvd_left hla hab)
      exact hcl.dvd_of_dvd_mul_left hlbt
    · have hlat : (l : ℤ) ∣ (a : ℤ) * t := by
        rw [← ht]
        exact dvd_sub (Int.natCast_dvd_natCast.mpr hlc) (Int.natCast_dvd_natCast.mpr hlb)
      have hcl : IsCoprime (l : ℤ) (a : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.coprime_dvd_left hlb hab.symm)
      exact hcl.dvd_of_dvd_mul_left hlat
  obtain ⟨s, hs⟩ := hlt0
  have hl2 : (2 : ℤ) ≤ l := by exact_mod_cast hl
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have hba' : (b : ℤ) ≤ a := by exact_mod_cast hba
  have hc0 : (0 : ℤ) ≤ c := Int.natCast_nonneg c
  have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg d
  have hs0 : s = 0 := by
    by_contra hsne
    rcases lt_or_gt_of_ne hsne with hneg | hpos
    · -- `t ≤ -l`, and `c ≥ 0` forces `b ≥ a l ≥ 2 b`
      have htl : t ≤ -(l : ℤ) := by
        rw [hs]
        nlinarith
      have hat : (a : ℤ) * t ≤ (a : ℤ) * (-(l : ℤ)) := mul_le_mul_of_nonneg_left htl ha'.le
      have hal : (a : ℤ) * 2 ≤ (a : ℤ) * l := mul_le_mul_of_nonneg_left hl2 ha'.le
      linarith
    · -- `t ≥ l`, and `d ≥ 0` forces `a ≥ b l`, so `a² ≥ l a b`
      have htl : (l : ℤ) ≤ t := by
        rw [hs]
        nlinarith
      have hbt : (b : ℤ) * l ≤ (b : ℤ) * t := mul_le_mul_of_nonneg_left htl hb'.le
      have habl : (b : ℤ) * l ≤ a := by linarith
      have haa : (a : ℤ) * ((b : ℤ) * l) ≤ (a : ℤ) * a := mul_le_mul_of_nonneg_left habl ha'.le
      nlinarith
  rw [hs0, mul_zero] at hs
  rw [hs, mul_zero] at hd ht
  constructor
  · have : (c : ℤ) = b := by linarith
    exact_mod_cast this
  · have : (d : ℤ) = a := by linarith
    exact_mod_cast this
