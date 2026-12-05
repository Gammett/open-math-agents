import OMAReductions.R_oeis_a108068_R1_H2_R1
import Mathlib

/-!
Step oeis-a108068.R1.H2.R1.H1: `a n ≤ 2 · #{(i, j) : 2 ≤ i ≤ j, i! j! = n} + (4 if n is a factorial)`.

Split the ordered solutions `(i, j)` of `i! j! = n` by whether both entries are at least `2`.
Those with both `≥ 2` lie in `U ∪ swap(U)`, where `U` is the set of solutions with `2 ≤ i ≤ j`, so
there are at most `2 |U|` of them. A solution with an entry `≤ 1` has that factorial equal to `1`,
so the other entry `m` has `m! = n`: there are none unless `n` is a factorial; if `n = 1` they all
lie in `{0, 1}²`; otherwise `m` is the unique `m` with `m! = n` (`Nat.factorial_inj`), and they lie in
`{(0, m), (1, m), (m, 0), (m, 1)}`. Either way there are at most `4`.
-/

namespace OMA.Sol_oeis_a108068

open Finset

open Classical in
theorem key (n : ℕ) :
    ((range (n + 1) ×ˢ range (n + 1)).filter
        (fun p : ℕ × ℕ => p.1.factorial * p.2.factorial = n)).card ≤
      2 * ((range (n + 1) ×ˢ range (n + 1)).filter
        (fun p : ℕ × ℕ => 2 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1.factorial * p.2.factorial = n)).card +
      (if ∃ k : ℕ, k.factorial = n then 4 else 0) := by
  classical
  set S := range (n + 1) ×ˢ range (n + 1) with hS
  set T := S.filter (fun p : ℕ × ℕ => p.1.factorial * p.2.factorial = n) with hT
  set U := S.filter (fun p : ℕ × ℕ => 2 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1.factorial * p.2.factorial = n)
    with hU
  have hsplit := Finset.card_filter_add_card_filter_not (s := T)
    (fun p : ℕ × ℕ => 2 ≤ p.1 ∧ 2 ≤ p.2)
  -- solutions with both entries at least 2
  have h1 : (T.filter (fun p : ℕ × ℕ => 2 ≤ p.1 ∧ 2 ≤ p.2)).card ≤ 2 * U.card := by
    have hsub : T.filter (fun p : ℕ × ℕ => 2 ≤ p.1 ∧ 2 ≤ p.2) ⊆ U ∪ U.image Prod.swap := by
      intro p hp
      rw [hT, mem_filter, mem_filter, hS, mem_product, mem_range, mem_range] at hp
      obtain ⟨⟨⟨hp1, hp2⟩, hprod⟩, h21, h22⟩ := hp
      rw [mem_union]
      by_cases hle : p.1 ≤ p.2
      · left
        rw [hU, mem_filter, hS, mem_product, mem_range, mem_range]
        exact ⟨⟨hp1, hp2⟩, h21, hle, hprod⟩
      · right
        rw [mem_image]
        refine ⟨p.swap, ?_, Prod.swap_swap p⟩
        rw [hU, mem_filter, hS, mem_product, mem_range, mem_range]
        refine ⟨⟨hp2, hp1⟩, h22, ?_, ?_⟩
        · simp only [Prod.fst_swap, Prod.snd_swap]; omega
        · simp only [Prod.fst_swap, Prod.snd_swap]; rw [mul_comm]; exact hprod
    calc (T.filter (fun p : ℕ × ℕ => 2 ≤ p.1 ∧ 2 ≤ p.2)).card
        ≤ (U ∪ U.image Prod.swap).card := card_le_card hsub
      _ ≤ U.card + (U.image Prod.swap).card := card_union_le _ _
      _ ≤ U.card + U.card := Nat.add_le_add_left card_image_le _
      _ = 2 * U.card := by ring
  -- solutions with an entry at most 1
  have h2 : (T.filter (fun p : ℕ × ℕ => ¬ (2 ≤ p.1 ∧ 2 ≤ p.2))).card ≤
      if ∃ k : ℕ, k.factorial = n then 4 else 0 := by
    split_ifs with hk
    · obtain ⟨m, hm⟩ := hk
      by_cases hn1 : n = 1
      · have hsub : T.filter (fun p : ℕ × ℕ => ¬ (2 ≤ p.1 ∧ 2 ≤ p.2)) ⊆ range 2 ×ˢ range 2 := by
          intro p hp
          rw [hT, mem_filter, mem_filter] at hp
          obtain ⟨⟨_, hprod⟩, _⟩ := hp
          rw [hn1] at hprod
          have ha := Nat.factorial_eq_one.mp (Nat.eq_one_of_mul_eq_one_right hprod)
          have hb := Nat.factorial_eq_one.mp (Nat.eq_one_of_mul_eq_one_left hprod)
          rw [mem_product, mem_range, mem_range]
          omega
        calc (T.filter (fun p : ℕ × ℕ => ¬ (2 ≤ p.1 ∧ 2 ≤ p.2))).card
            ≤ (range 2 ×ˢ range 2).card := card_le_card hsub
          _ = 4 := by simp
      · have hn2 : 1 < n := by
          have := Nat.factorial_pos m
          omega
        have hsub : T.filter (fun p : ℕ × ℕ => ¬ (2 ≤ p.1 ∧ 2 ≤ p.2)) ⊆
            {(0, m), (1, m), (m, 0), (m, 1)} := by
          intro p hp
          rw [hT, mem_filter, mem_filter] at hp
          obtain ⟨⟨_, hprod⟩, hnot⟩ := hp
          simp only [mem_insert, mem_singleton]
          rcases Nat.lt_or_ge p.1 2 with h | h
          · have ha : p.1.factorial = 1 := Nat.factorial_eq_one.mpr (by omega)
            rw [ha, one_mul] at hprod
            have hq2 : 1 < p.2 := by
              by_contra hc
              have : p.2.factorial = 1 := Nat.factorial_eq_one.mpr (by omega)
              omega
            have hq : p.2 = m := (Nat.factorial_inj hq2).mp (hprod.trans hm.symm)
            rcases (show p.1 = 0 ∨ p.1 = 1 by omega) with h0 | h0
            · left; exact Prod.ext h0 hq
            · right; left; exact Prod.ext h0 hq
          · have h' : p.2 < 2 := by omega
            have hb : p.2.factorial = 1 := Nat.factorial_eq_one.mpr (by omega)
            rw [hb, mul_one] at hprod
            have hq1 : 1 < p.1 := by
              by_contra hc
              have : p.1.factorial = 1 := Nat.factorial_eq_one.mpr (by omega)
              omega
            have hq : p.1 = m := (Nat.factorial_inj hq1).mp (hprod.trans hm.symm)
            rcases (show p.2 = 0 ∨ p.2 = 1 by omega) with h0 | h0
            · right; right; left; exact Prod.ext hq h0
            · right; right; right; exact Prod.ext hq h0
        exact (card_le_card hsub).trans card_le_four
    · apply le_of_eq
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp hnot
      rw [hT, mem_filter] at hp
      obtain ⟨_, hprod⟩ := hp
      apply hk
      rcases Nat.lt_or_ge p.1 2 with h | h
      · have ha : p.1.factorial = 1 := Nat.factorial_eq_one.mpr (by omega)
        rw [ha, one_mul] at hprod
        exact ⟨p.2, hprod⟩
      · have hb : p.2.factorial = 1 := Nat.factorial_eq_one.mpr (by omega)
        rw [hb, mul_one] at hprod
        exact ⟨p.1, hprod⟩
  generalize (if ∃ k : ℕ, k.factorial = n then 4 else 0) = c at h2 ⊢
  omega

end OMA.Sol_oeis_a108068

theorem OMA.solution : OMA.R_oeis_a108068_R1_H2_R1.H1 := by
  classical
  intro n
  have h := OMA.Sol_oeis_a108068.key n
  unfold OMA.S_oeis_a108068.a
  convert h using 3
