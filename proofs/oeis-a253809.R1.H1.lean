import OMAReductions.R_oeis_a253809_R1
import Mathlib

/-!
Step oeis-a253809.R1.H1: hypothesis H1 of reduction oeis-a253809.R1 (Markoff uniqueness for
`z ≤ 25`).

An ordered Markoff triple `x ≤ y ≤ z` with `z ≤ 25` is determined by `z`.

Proof. A finite check (`decide`, kernel evaluation) shows that the only ordered Markoff triples with
all entries below `26` are `(1, 1, 1)`, `(1, 1, 2)`, `(1, 2, 5)` and `(1, 5, 13)`, whose largest
entries are distinct.
-/

open OMA.S_oeis_a253809

namespace OMA.A253809R1H1Proof

theorem small_cases : ∀ z ∈ Finset.range 26, ∀ y ∈ Finset.range 26, ∀ x ∈ Finset.range 26,
    (0 < x ∧ x ≤ y ∧ y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z) →
    (x = 1 ∧ y = 1 ∧ z = 1) ∨ (x = 1 ∧ y = 1 ∧ z = 2) ∨ (x = 1 ∧ y = 2 ∧ z = 5) ∨
      (x = 1 ∧ y = 5 ∧ z = 13) := by
  decide +kernel

theorem classify {x y z : ℕ} (h : IsOrderedMarkoff x y z) (hz : z ≤ 25) :
    (x = 1 ∧ y = 1 ∧ z = 1) ∨ (x = 1 ∧ y = 1 ∧ z = 2) ∨ (x = 1 ∧ y = 2 ∧ z = 5) ∨
      (x = 1 ∧ y = 5 ∧ z = 13) := by
  obtain ⟨h0, hxy, hyz, heq⟩ := h
  exact small_cases z (Finset.mem_range.2 (by omega)) y (Finset.mem_range.2 (by omega)) x
    (Finset.mem_range.2 (by omega)) ⟨h0, hxy, hyz, heq⟩

end OMA.A253809R1H1Proof

theorem OMA.solution : OMA.R_oeis_a253809_R1.H1 := by
  intro x y x' y' z hz h h'
  rcases OMA.A253809R1H1Proof.classify h hz with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
  rcases OMA.A253809R1H1Proof.classify h' hz with ⟨a', b', c'⟩ | ⟨a', b', c'⟩ | ⟨a', b', c'⟩ |
    ⟨a', b', c'⟩ <;> omega
