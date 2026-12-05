import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
Step ERH.extended_riemann_hypothesis.R1.H2.R2.H2.R1.H2.R1.H1: the closed-disk inclusion.

Write `X = j`, `Y = k` and `ρ = D * ‖v‖`, so `ρ ^ 2 = X ^ 2 + Y ^ 2`, `-ρ ≤ X` (as `|Re v| ≤ ‖v‖`) and
`(2 q - 1) ρ ≤ (q + 1) D` (the hypothesis on `‖v‖`). The quantity to bound is
`S = (q + 1) D ^ 2 + (q - 2) D X - (2 q - 1) (X ^ 2 + Y ^ 2)`, and
`S = ((q + 1) D - (2 q - 1) ρ) (D + ρ) + (q - 2) D (X + ρ)`, a sum of two products of
nonnegative factors (using `q ≥ 2`).
-/

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro q D j k hq hD v hv
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : (0 : ℝ) < 2 * q - 1 := by linarith
  have hre : v.re = (j : ℝ) / D := rfl
  have him : v.im = (k : ℝ) / D := rfl
  have hr0 : 0 ≤ ‖v‖ := norm_nonneg v
  have hsq : ‖v‖ ^ 2 = ((j : ℝ) / D) ^ 2 + ((k : ℝ) / D) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  have hx : -‖v‖ ≤ (j : ℝ) / D := by
    have h1 := Complex.abs_re_le_norm v
    rw [hre] at h1
    linarith [neg_abs_le ((j : ℝ) / D)]
  have hrR : (2 * (q : ℝ) - 1) * ‖v‖ ≤ q + 1 := by
    have h1 := (le_div_iff₀ hden).mp hv
    linarith
  have hρ0 : 0 ≤ (D : ℝ) * ‖v‖ := mul_nonneg hDpos.le hr0
  have hρsq : ((D : ℝ) * ‖v‖) ^ 2 = (j : ℝ) ^ 2 + (k : ℝ) ^ 2 := by
    rw [mul_pow, hsq]
    field_simp
  have hX : -((D : ℝ) * ‖v‖) ≤ (j : ℝ) := by
    have e : (j : ℝ) = D * ((j : ℝ) / D) := by field_simp
    have h1 := mul_le_mul_of_nonneg_left hx hDpos.le
    rw [e]
    linarith
  have hρD : (2 * (q : ℝ) - 1) * ((D : ℝ) * ‖v‖) ≤ (q + 1) * D := by
    have h1 := mul_le_mul_of_nonneg_left hrR hDpos.le
    linarith
  have h1 : 0 ≤ (((q : ℝ) + 1) * D - (2 * q - 1) * ((D : ℝ) * ‖v‖)) * (D + (D : ℝ) * ‖v‖) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ ((q : ℝ) - 2) * D * (j + (D : ℝ) * ‖v‖) :=
    mul_nonneg (mul_nonneg (by linarith) hDpos.le) (by linarith)
  have h3 : (2 * (q : ℝ) - 1) * ((D : ℝ) * ‖v‖) ^ 2 =
      (2 * (q : ℝ) - 1) * ((j : ℝ) ^ 2 + (k : ℝ) ^ 2) := by
    rw [hρsq]
  have key : (0 : ℝ) ≤ (q : ℝ) * ((D : ℝ) ^ 2 + (D : ℝ) * (j : ℝ) - 2 * ((j : ℝ) ^ 2 + (k : ℝ) ^ 2)) +
      ((D : ℝ) - (j : ℝ)) ^ 2 + (k : ℝ) ^ 2 := by
    nlinarith [h1, h2, h3]
  exact_mod_cast key
