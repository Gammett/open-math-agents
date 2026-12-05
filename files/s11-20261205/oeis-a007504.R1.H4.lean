import OMAReductions.R_oeis_a007504_R1
import Mathlib

/-!
Step oeis-a007504.R1.H4: sufficiency of the subset-sum criterion (J. L. Brown Jr., 1961).

For a finite set `S` of naturals in which every element `d` is at most `1 +` the sum of the smaller
elements, every `m ≤ ∑ S` is the sum of a subset of `S`. Induct on `S` by its largest element `a`:
with `s = S \ {a}`, the criterion holds for `s` and gives `a ≤ 1 + ∑ s`; an `m ≤ ∑ s` is a subset sum
of `s`, and otherwise `a ≤ m` and `m - a ≤ ∑ s` is a subset sum of `s`, to which `a` is added.
Apply this to the divisors of `q`, whose sum is at least `q`.
-/

namespace OMA.A007504R1H4

theorem subset_sums (S : Finset ℕ) :
    (∀ d ∈ S, d ≤ 1 + ∑ e ∈ S.filter (fun e => e < d), e) →
    ∀ m : ℕ, m ≤ ∑ e ∈ S, e → ∃ D : Finset ℕ, D ⊆ S ∧ m = ∑ d ∈ D, d := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro _ m hm
    simp only [Finset.sum_empty, Nat.le_zero] at hm
    exact ⟨∅, Finset.empty_subset _, by simp [hm]⟩
  | insert a s hlt ih =>
    intro hS m hm
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hs : ∀ d ∈ s, d ≤ 1 + ∑ e ∈ s.filter (fun e => e < d), e := by
      intro d hd
      have h := hS d (Finset.mem_insert_of_mem hd)
      have hda := hlt d hd
      have hf : (insert a s).filter (fun e => e < d) = s.filter (fun e => e < d) := by
        rw [Finset.filter_insert, if_neg (by omega)]
      rwa [hf] at h
    have haS : a ≤ 1 + ∑ e ∈ s, e := by
      have h := hS a (Finset.mem_insert_self a s)
      have hf : (insert a s).filter (fun e => e < a) = s := by
        rw [Finset.filter_insert, if_neg (lt_irrefl a), Finset.filter_true_of_mem hlt]
      rwa [hf] at h
    rw [Finset.sum_insert ha] at hm
    by_cases hms : m ≤ ∑ e ∈ s, e
    · obtain ⟨D, hD, hDm⟩ := ih hs m hms
      exact ⟨D, hD.trans (Finset.subset_insert a s), hDm⟩
    · obtain ⟨D, hD, hDm⟩ := ih hs (m - a) (by omega)
      have haD : a ∉ D := fun h => ha (hD h)
      refine ⟨insert a D, Finset.insert_subset_insert a hD, ?_⟩
      rw [Finset.sum_insert haD, ← hDm]
      omega

end OMA.A007504R1H4

theorem OMA.solution : OMA.R_oeis_a007504_R1.H4 := by
  intro q hq hcond
  refine ⟨hq, fun m _ hmq => ?_⟩
  have hqd : q ≤ ∑ e ∈ q.divisors, e :=
    Finset.single_le_sum (f := fun e : ℕ => e) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self q hq.ne')
  exact OMA.A007504R1H4.subset_sums q.divisors hcond m (hmq.trans hqd)
