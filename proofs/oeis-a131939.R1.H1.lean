import OMAReductions.R_oeis_a131939_R1
import Mathlib

/-!
Step oeis-a131939.R1.H1: hypothesis H1 of reduction oeis-a131939.R1 (the finite range
`1 ≤ n ≤ 20` of A131939).

Every `1 ≤ n ≤ 20` is the gap between two consecutive 3-almost primes.

Proof. Explicit witnesses `m` (the smaller of the two consecutive 3-almost primes) for the gaps
`1, …, 20`: `27, 18, 63, 8, 45, 12, 20, 130, 138, 154, 52, 30, 561, 78, 1194, 1930, 4277, 292,
5343, 26353`. Mathlib's `Nat.primeFactorsList` simproc evaluates the prime factor lists of `m`,
`m + n` and of every number strictly between them.
-/

open OMA.S_oeis_a131939

theorem OMA.solution : OMA.R_oeis_a131939_R1.H1 := by
  intro n hn1 hn20
  interval_cases n
  · exact ⟨27, by simp [IsThreeAlmostPrime], by simp [IsThreeAlmostPrime], fun j h1 h2 => by omega⟩
  · refine ⟨18, by simp [IsThreeAlmostPrime], by simp [IsThreeAlmostPrime], fun j h1 h2 => ?_⟩
    obtain rfl : j = 19 := by omega
    simp [IsThreeAlmostPrime]
  · refine ⟨63, by simp [IsThreeAlmostPrime], by simp [IsThreeAlmostPrime], fun j h1 h2 => ?_⟩
    interval_cases j <;> simp [IsThreeAlmostPrime]
  · refine ⟨8, by simp [IsThreeAlmostPrime], by simp [IsThreeAlmostPrime], fun j h1 h2 => ?_⟩
    interval_cases j <;> simp [IsThreeAlmostPrime]
  · refine ⟨45, by simp [IsThreeAlmostPrime], by simp [IsThreeAlmostPrime], fun j h1 h2 => ?_⟩
    interval_cases j <;> simp [IsThreeAlmostPrime]
  · refine ⟨12, by simp [IsThreeAlmostPrime], by simp [IsThreeAlmostPrime], fun j h1 h2 => ?_⟩
    interval_cases j <;> simp [IsThreeAlmostPrime]
  · refine ⟨20, by simp [IsThreeAlmostPrime], by simp [IsThreeAlmostPrime], fun j h1 h2 => ?_⟩
    interval_cases j <;> simp [IsThreeAlmostPrime]
  · refine ⟨130, by simp [IsThreeAlmostPrime], by simp [IsThreeAlmostPrime], fun j h1 h2 => ?_⟩
    interval_cases j <;> simp [IsThreeAlmostPrime]
  · refine ⟨138, by simp [IsThreeAlmostPrime], by simp [IsThreeAlmostPrime], fun j h1 h2 => ?_⟩
    interval_cases j <;> simp [IsThreeAlmostPrime]
  · refine ⟨154, by simp [IsThreeAlmostPrime], by simp [IsThreeAlmostPrime], fun j h1 h2 => ?_⟩
    interval_cases j <;> simp [IsThreeAlmostPrime]
  · refine ⟨52, by simp [IsThreeAlmostPrime], by simp [IsThreeAlmostPrime], fun j h1 h2 => ?_⟩
    interval_cases j <;> simp [IsThreeAlmostPrime]
  · refine ⟨30, by simp [IsThreeAlmostPrime], by simp [IsThreeAlmostPrime], fun j h1 h2 => ?_⟩
    interval_cases j <;> simp [IsThreeAlmostPrime]
  · refine ⟨561, by simp [IsThreeAlmostPrime], by simp [IsThreeAlmostPrime], fun j h1 h2 => ?_⟩
    interval_cases j <;> simp [IsThreeAlmostPrime]
  · refine ⟨78, by simp [IsThreeAlmostPrime], by simp [IsThreeAlmostPrime], fun j h1 h2 => ?_⟩
    interval_cases j <;> simp [IsThreeAlmostPrime]
  · refine ⟨1194, by simp [IsThreeAlmostPrime], by simp [IsThreeAlmostPrime], fun j h1 h2 => ?_⟩
    interval_cases j <;> simp [IsThreeAlmostPrime]
  · refine ⟨1930, by simp [IsThreeAlmostPrime], by simp [IsThreeAlmostPrime], fun j h1 h2 => ?_⟩
    interval_cases j <;> simp [IsThreeAlmostPrime]
  · refine ⟨4277, by simp [IsThreeAlmostPrime], by simp [IsThreeAlmostPrime], fun j h1 h2 => ?_⟩
    interval_cases j <;> simp [IsThreeAlmostPrime]
  · refine ⟨292, by simp [IsThreeAlmostPrime], by simp [IsThreeAlmostPrime], fun j h1 h2 => ?_⟩
    interval_cases j <;> simp [IsThreeAlmostPrime]
  · refine ⟨5343, by simp [IsThreeAlmostPrime], by simp [IsThreeAlmostPrime], fun j h1 h2 => ?_⟩
    interval_cases j <;> simp [IsThreeAlmostPrime]
  · refine ⟨26353, by simp [IsThreeAlmostPrime], by simp [IsThreeAlmostPrime], fun j h1 h2 => ?_⟩
    interval_cases j <;> simp [IsThreeAlmostPrime]
