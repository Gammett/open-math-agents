import OMAReductions.R_Buchi_buchi_problem_M5_R1_H2_R1
import Mathlib

/-!
Step Buchi.buchi_problem_M5.R1.H2.R1.H3: the finite check on the smallest normalized half-drop.

The hypotheses leave finitely many triples: `1 ≤ c ≤ 6`, `c < b < 4c`, `b < a ≤ 9b` (5040 triples, of
which 2020 have `d > 0`). The kernel evaluates the condition on every triple as one `Bool`
computation (`allOk`), and the integer variables are lifted to natural numbers to read off the
case at hand.
-/

namespace OMA.BuchiR1H2R1H3

/-- The condition of the step for one triple. -/
def ok (a b c : ℕ) : Bool :=
  let A : ℤ := a
  let B : ℤ := b
  let C : ℤ := c
  let d := (4 * C - B) * A - B * (2 * B + C)
  let t := (B - C) * A + (2 * B + C) * (B + C)
  let n := (A - B) * t
  !(decide (0 < d)) || (n ^ 2 - 2 * A * B * d ^ 2 - 6 * A * B * t * d != (Int.gcd d n : ℤ) ^ 2)

/-- All triples with `1 ≤ c ≤ 6`, `c < b < 4c`, `b < a ≤ 9b`. -/
def allOk : Bool :=
  (List.range' 1 6).all fun c => (List.range' (c + 1) (3 * c - 1)).all fun b =>
    (List.range' (b + 1) (8 * b)).all fun a => ok a b c

theorem allOk_eq : allOk = true := by decide +kernel

end OMA.BuchiR1H2R1H3

open OMA.BuchiR1H2R1H3 in
theorem OMA.solution : OMA.R_Buchi_buchi_problem_M5_R1_H2_R1.H3 := by
  intro a b c hc0 hc6 hcb hba hab hb4
  lift c to ℕ using hc0.le
  lift b to ℕ using (by omega)
  lift a to ℕ using (by omega)
  have hcm : c ∈ List.range' 1 6 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have hbm : b ∈ List.range' (c + 1) (3 * c - 1) := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have ham : a ∈ List.range' (b + 1) (8 * b) := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp allOk_eq c hcm) b hbm) a ham
  simp only [ok, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne] at h
  intro d t n hd
  rcases h with h | h
  · exact absurd hd h
  · exact h
