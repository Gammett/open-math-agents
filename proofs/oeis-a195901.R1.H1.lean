import OMAReductions.R_oeis_a195901_R1
import Mathlib

/-!
Step oeis-a195901.R1.H1: hypothesis H1 of reduction oeis-a195901.R1 (Zaremba's bound `5` on the
finite range `2 ≤ n ≤ 150`).

For every `2 ≤ n ≤ 150` some `1 ≤ k < n` coprime to `n` has all partial quotients of `k / n` at
most `5`.

Proof. A finite check, evaluated by the kernel (`decide +kernel`): the partial quotients are the
fuelled Euclidean algorithm `quots`, defined by structural recursion, and `Nat.gcd` is evaluated
natively, so the search over `k < n` for each `n ≤ 150` is a direct computation.
-/

open OMA.S_oeis_a195901

namespace OMA.A195901R1H1Proof

theorem check : ∀ n ∈ Finset.Icc 2 150, ∃ k ∈ Finset.range n,
    1 ≤ k ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  decide +kernel

end OMA.A195901R1H1Proof

theorem OMA.solution : OMA.R_oeis_a195901_R1.H1 := by
  intro n h2 h150
  obtain ⟨k, hk, h1, hc, hq⟩ := OMA.A195901R1H1Proof.check n (Finset.mem_Icc.2 ⟨h2, h150⟩)
  exact ⟨k, h1, Finset.mem_range.1 hk, hc, hq⟩
