import OMAReductions.R_oeis_a367711_R1_H2_R2_H1_R1
import Mathlib

/-!
Step oeis-a367711.R1.H2.R2.H1.R1.H1: the first seven terms of A367711 exceed their indices.

The first eight terms are `2, 4, 6, 5, 10, 7, 14, 3`. Each `next` is the infimum of a set of
naturals, and it equals the stated value because the value lies in the set while every smaller
number is `0`, already used, or coprime to `sopfr` of the previous term. `sopfr` is evaluated by
Mathlib's `Nat.primeFactorsList` simproc. Then `a 1, …, a 7 = 2, 4, 6, 5, 10, 7, 14`.
-/

open OMA.S_oeis_a367711

namespace OMA.A367711H1

theorem sInf_eq_of {S : Set ℕ} {v : ℕ} (hv : v ∈ S) (hlt : ∀ m < v, m ∉ S) : sInf S = v := by
  apply le_antisymm (Nat.sInf_le hv)
  apply le_csInf ⟨v, hv⟩
  intro m hm
  by_contra h
  exact hlt m (by omega) hm

theorem n1 : next [2] = 4 := by
  apply sInf_eq_of
  · simp [sopfr]
  · intro m hm hS
    interval_cases m <;> simp [sopfr] at hS

theorem n2 : next [4, 2] = 6 := by
  apply sInf_eq_of
  · simp [sopfr]
  · intro m hm hS
    interval_cases m <;> simp [sopfr] at hS

theorem n3 : next [6, 4, 2] = 5 := by
  apply sInf_eq_of
  · simp [sopfr]
  · intro m hm hS
    interval_cases m <;> simp [sopfr] at hS

theorem n4 : next [5, 6, 4, 2] = 10 := by
  apply sInf_eq_of
  · simp [sopfr]
  · intro m hm hS
    interval_cases m <;> simp [sopfr] at hS

theorem n5 : next [10, 5, 6, 4, 2] = 7 := by
  apply sInf_eq_of
  · simp [sopfr]
  · intro m hm hS
    interval_cases m <;> simp [sopfr] at hS

theorem n6 : next [7, 10, 5, 6, 4, 2] = 14 := by
  apply sInf_eq_of
  · simp [sopfr]
  · intro m hm hS
    interval_cases m <;> simp [sopfr] at hS

theorem n7 : next [14, 7, 10, 5, 6, 4, 2] = 3 := by
  apply sInf_eq_of
  · simp [sopfr]
  · intro m hm hS
    interval_cases m <;> simp [sopfr] at hS

theorem t1 : terms 1 = [4, 2] := by
  rw [show terms 1 = next (terms 0) :: terms 0 from rfl, show terms 0 = [2] from rfl, n1]

theorem t2 : terms 2 = [6, 4, 2] := by
  rw [show terms 2 = next (terms 1) :: terms 1 from rfl, t1, n2]

theorem t3 : terms 3 = [5, 6, 4, 2] := by
  rw [show terms 3 = next (terms 2) :: terms 2 from rfl, t2, n3]

theorem t4 : terms 4 = [10, 5, 6, 4, 2] := by
  rw [show terms 4 = next (terms 3) :: terms 3 from rfl, t3, n4]

theorem t5 : terms 5 = [7, 10, 5, 6, 4, 2] := by
  rw [show terms 5 = next (terms 4) :: terms 4 from rfl, t4, n5]

theorem t6 : terms 6 = [14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 6 = next (terms 5) :: terms 5 from rfl, t5, n6]

theorem t7 : terms 7 = [3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 7 = next (terms 6) :: terms 6 from rfl, t6, n7]

end OMA.A367711H1

open OMA.A367711H1 in
theorem OMA.solution : OMA.R_oeis_a367711_R1_H2_R2_H1_R1.H1 := by
  intro n h1 h8
  interval_cases n
  · rw [show a 1 = (terms 1).reverse.getD 0 0 from rfl, t1]; decide
  · rw [show a 2 = (terms 2).reverse.getD 1 0 from rfl, t2]; decide
  · rw [show a 3 = (terms 3).reverse.getD 2 0 from rfl, t3]; decide
  · rw [show a 4 = (terms 4).reverse.getD 3 0 from rfl, t4]; decide
  · rw [show a 5 = (terms 5).reverse.getD 4 0 from rfl, t5]; decide
  · rw [show a 6 = (terms 6).reverse.getD 5 0 from rfl, t6]; decide
  · rw [show a 7 = (terms 7).reverse.getD 6 0 from rfl, t7]; decide
