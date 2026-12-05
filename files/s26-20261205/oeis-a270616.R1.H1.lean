import OMAReductions.R_oeis_a270616_R1
import Mathlib

/-!
Step oeis-a270616.R1.H1: the 23 inputs left out of the residual search.

For each listed `n` the representations `n = x² + (k(k+1)/2)² + z(3z − 1)/2` below are checked by
`norm_num`: one for the six values `1, 8, 29, 34, 5949, 10913` and two distinct ones for each other
value. The set of representations of `n` is finite (every summand is at most `n`), so one
representation gives `0 < a n` (`Set.ncard_pos`) and two give `1 < a n` (`Set.one_lt_ncard`).
-/

namespace OMA.Sol_oeis_a270616

open OMA.S_oeis_a270616

theorem fin (n : ℕ) : {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2}.Finite := by
  apply ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n))).subset
  rintro ⟨s, t, g⟩ ⟨-, -, -, hsum⟩
  dsimp only at hsum
  simp only [Set.mem_prod, Set.mem_Iic]
  omega

end OMA.Sol_oeis_a270616

open OMA.S_oeis_a270616 OMA.Sol_oeis_a270616 in
theorem OMA.solution : OMA.R_oeis_a270616_R1.H1 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(Set.ncard_pos (fin 1)).mpr ⟨(1, 0, 0), (show P 1 1 0 0 from ⟨⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩)⟩,
      fun h => absurd (by simp) h⟩
  · refine ⟨(Set.ncard_pos (fin 2)).mpr ⟨(1, 0, 1), (show P 2 1 0 1 from ⟨⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩)⟩, fun _ => ?_⟩
    exact (Set.one_lt_ncard (fin 2)).mpr
      ⟨(1, 0, 1), (show P 2 1 0 1 from ⟨⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩),
       (1, 1, 0), (show P 2 1 1 0 from ⟨⟨1, by norm_num, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩), by decide⟩
  · refine ⟨(Set.ncard_pos (fin 3)).mpr ⟨(1, 0, 2), (show P 3 1 0 2 from ⟨⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨-1, by norm_num⟩, by norm_num⟩)⟩, fun _ => ?_⟩
    exact (Set.one_lt_ncard (fin 3)).mpr
      ⟨(1, 0, 2), (show P 3 1 0 2 from ⟨⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨-1, by norm_num⟩, by norm_num⟩),
       (1, 1, 1), (show P 3 1 1 1 from ⟨⟨1, by norm_num, by norm_num⟩, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩), by decide⟩
  · refine ⟨(Set.ncard_pos (fin 5)).mpr ⟨(4, 0, 1), (show P 5 4 0 1 from ⟨⟨2, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩)⟩, fun _ => ?_⟩
    exact (Set.one_lt_ncard (fin 5)).mpr
      ⟨(4, 0, 1), (show P 5 4 0 1 from ⟨⟨2, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩),
       (4, 1, 0), (show P 5 4 1 0 from ⟨⟨2, by norm_num, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩), by decide⟩
  · refine ⟨(Set.ncard_pos (fin 6)).mpr ⟨(1, 0, 5), (show P 6 1 0 5 from ⟨⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩)⟩, fun _ => ?_⟩
    exact (Set.one_lt_ncard (fin 6)).mpr
      ⟨(1, 0, 5), (show P 6 1 0 5 from ⟨⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩),
       (4, 0, 2), (show P 6 4 0 2 from ⟨⟨2, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨-1, by norm_num⟩, by norm_num⟩), by decide⟩
  · refine ⟨(Set.ncard_pos (fin 7)).mpr ⟨(1, 1, 5), (show P 7 1 1 5 from ⟨⟨1, by norm_num, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩)⟩, fun _ => ?_⟩
    exact (Set.one_lt_ncard (fin 7)).mpr
      ⟨(1, 1, 5), (show P 7 1 1 5 from ⟨⟨1, by norm_num, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩),
       (4, 1, 2), (show P 7 4 1 2 from ⟨⟨2, by norm_num, by norm_num⟩, ⟨1, by norm_num⟩, ⟨-1, by norm_num⟩, by norm_num⟩), by decide⟩
  · exact ⟨(Set.ncard_pos (fin 8)).mpr ⟨(1, 0, 7), (show P 8 1 0 7 from ⟨⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨-2, by norm_num⟩, by norm_num⟩)⟩,
      fun h => absurd (by simp) h⟩
  · refine ⟨(Set.ncard_pos (fin 16)).mpr ⟨(1, 0, 15), (show P 16 1 0 15 from ⟨⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨-3, by norm_num⟩, by norm_num⟩)⟩, fun _ => ?_⟩
    exact (Set.one_lt_ncard (fin 16)).mpr
      ⟨(1, 0, 15), (show P 16 1 0 15 from ⟨⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨-3, by norm_num⟩, by norm_num⟩),
       (4, 0, 12), (show P 16 4 0 12 from ⟨⟨2, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩), by decide⟩
  · refine ⟨(Set.ncard_pos (fin 21)).mpr ⟨(9, 0, 12), (show P 21 9 0 12 from ⟨⟨3, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩)⟩, fun _ => ?_⟩
    exact (Set.one_lt_ncard (fin 21)).mpr
      ⟨(9, 0, 12), (show P 21 9 0 12 from ⟨⟨3, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩),
       (16, 0, 5), (show P 21 16 0 5 from ⟨⟨4, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩), by decide⟩
  · exact ⟨(Set.ncard_pos (fin 29)).mpr ⟨(16, 1, 12), (show P 29 16 1 12 from ⟨⟨4, by norm_num, by norm_num⟩, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩)⟩,
      fun h => absurd (by simp) h⟩
  · exact ⟨(Set.ncard_pos (fin 34)).mpr ⟨(25, 9, 0), (show P 34 25 9 0 from ⟨⟨5, by norm_num, by norm_num⟩, ⟨2, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩)⟩,
      fun h => absurd (by simp) h⟩
  · refine ⟨(Set.ncard_pos (fin 35)).mpr ⟨(4, 9, 22), (show P 35 4 9 22 from ⟨⟨2, by norm_num, by norm_num⟩, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩)⟩, fun _ => ?_⟩
    exact (Set.one_lt_ncard (fin 35)).mpr
      ⟨(4, 9, 22), (show P 35 4 9 22 from ⟨⟨2, by norm_num, by norm_num⟩, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩),
       (9, 0, 26), (show P 35 9 0 26 from ⟨⟨3, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨-4, by norm_num⟩, by norm_num⟩), by decide⟩
  · refine ⟨(Set.ncard_pos (fin 81)).mpr ⟨(4, 0, 77), (show P 81 4 0 77 from ⟨⟨2, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨-7, by norm_num⟩, by norm_num⟩)⟩, fun _ => ?_⟩
    exact (Set.one_lt_ncard (fin 81)).mpr
      ⟨(4, 0, 77), (show P 81 4 0 77 from ⟨⟨2, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨-7, by norm_num⟩, by norm_num⟩),
       (81, 0, 0), (show P 81 81 0 0 from ⟨⟨9, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩), by decide⟩
  · refine ⟨(Set.ncard_pos (fin 146)).mpr ⟨(1, 0, 145), (show P 146 1 0 145 from ⟨⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨10, by norm_num⟩, by norm_num⟩)⟩, fun _ => ?_⟩
    exact (Set.one_lt_ncard (fin 146)).mpr
      ⟨(1, 0, 145), (show P 146 1 0 145 from ⟨⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨10, by norm_num⟩, by norm_num⟩),
       (144, 0, 2), (show P 146 144 0 2 from ⟨⟨12, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨-1, by norm_num⟩, by norm_num⟩), by decide⟩
  · refine ⟨(Set.ncard_pos (fin 293)).mpr ⟨(81, 36, 176), (show P 293 81 36 176 from ⟨⟨9, by norm_num, by norm_num⟩, ⟨3, by norm_num⟩, ⟨11, by norm_num⟩, by norm_num⟩)⟩, fun _ => ?_⟩
    exact (Set.one_lt_ncard (fin 293)).mpr
      ⟨(81, 36, 176), (show P 293 81 36 176 from ⟨⟨9, by norm_num, by norm_num⟩, ⟨3, by norm_num⟩, ⟨11, by norm_num⟩, by norm_num⟩),
       (256, 36, 1), (show P 293 256 36 1 from ⟨⟨16, by norm_num, by norm_num⟩, ⟨3, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩), by decide⟩
  · refine ⟨(Set.ncard_pos (fin 354)).mpr ⟨(9, 0, 345), (show P 354 9 0 345 from ⟨⟨3, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨-15, by norm_num⟩, by norm_num⟩)⟩, fun _ => ?_⟩
    exact (Set.one_lt_ncard (fin 354)).mpr
      ⟨(9, 0, 345), (show P 354 9 0 345 from ⟨⟨3, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨-15, by norm_num⟩, by norm_num⟩),
       (144, 0, 210), (show P 354 144 0 210 from ⟨⟨12, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩, by norm_num⟩), by decide⟩
  · refine ⟨(Set.ncard_pos (fin 393)).mpr ⟨(1, 0, 392), (show P 393 1 0 392 from ⟨⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨-16, by norm_num⟩, by norm_num⟩)⟩, fun _ => ?_⟩
    exact (Set.one_lt_ncard (fin 393)).mpr
      ⟨(1, 0, 392), (show P 393 1 0 392 from ⟨⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨-16, by norm_num⟩, by norm_num⟩),
       (16, 1, 376), (show P 393 16 1 376 from ⟨⟨4, by norm_num, by norm_num⟩, ⟨1, by norm_num⟩, ⟨16, by norm_num⟩, by norm_num⟩), by decide⟩
  · refine ⟨(Set.ncard_pos (fin 973)).mpr ⟨(121, 0, 852), (show P 973 121 0 852 from ⟨⟨11, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨24, by norm_num⟩, by norm_num⟩)⟩, fun _ => ?_⟩
    exact (Set.one_lt_ncard (fin 973)).mpr
      ⟨(121, 0, 852), (show P 973 121 0 852 from ⟨⟨11, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨24, by norm_num⟩, by norm_num⟩),
       (441, 0, 532), (show P 973 441 0 532 from ⟨⟨21, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ⟨19, by norm_num⟩, by norm_num⟩), by decide⟩
  · refine ⟨(Set.ncard_pos (fin 1238)).mpr ⟨(361, 1, 876), (show P 1238 361 1 876 from ⟨⟨19, by norm_num, by norm_num⟩, ⟨1, by norm_num⟩, ⟨-24, by norm_num⟩, by norm_num⟩)⟩, fun _ => ?_⟩
    exact (Set.one_lt_ncard (fin 1238)).mpr
      ⟨(361, 1, 876), (show P 1238 361 1 876 from ⟨⟨19, by norm_num, by norm_num⟩, ⟨1, by norm_num⟩, ⟨-24, by norm_num⟩, by norm_num⟩),
       (1225, 1, 12), (show P 1238 1225 1 12 from ⟨⟨35, by norm_num, by norm_num⟩, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩), by decide⟩
  · refine ⟨(Set.ncard_pos (fin 4128)).mpr ⟨(1936, 441, 1751), (show P 4128 1936 441 1751 from ⟨⟨44, by norm_num, by norm_num⟩, ⟨6, by norm_num⟩, ⟨-34, by norm_num⟩, by norm_num⟩)⟩, fun _ => ?_⟩
    exact (Set.one_lt_ncard (fin 4128)).mpr
      ⟨(1936, 441, 1751), (show P 4128 1936 441 1751 from ⟨⟨44, by norm_num, by norm_num⟩, ⟨6, by norm_num⟩, ⟨-34, by norm_num⟩, by norm_num⟩),
       (3136, 441, 551), (show P 4128 3136 441 551 from ⟨⟨56, by norm_num, by norm_num⟩, ⟨6, by norm_num⟩, ⟨-19, by norm_num⟩, by norm_num⟩), by decide⟩
  · refine ⟨(Set.ncard_pos (fin 5606)).mpr ⟨(4, 2025, 3577), (show P 5606 4 2025 3577 from ⟨⟨2, by norm_num, by norm_num⟩, ⟨9, by norm_num⟩, ⟨49, by norm_num⟩, by norm_num⟩)⟩, fun _ => ?_⟩
    exact (Set.one_lt_ncard (fin 5606)).mpr
      ⟨(4, 2025, 3577), (show P 5606 4 2025 3577 from ⟨⟨2, by norm_num, by norm_num⟩, ⟨9, by norm_num⟩, ⟨49, by norm_num⟩, by norm_num⟩),
       (3481, 2025, 100), (show P 5606 3481 2025 100 from ⟨⟨59, by norm_num, by norm_num⟩, ⟨9, by norm_num⟩, ⟨-8, by norm_num⟩, by norm_num⟩), by decide⟩
  · exact ⟨(Set.ncard_pos (fin 5949)).mpr ⟨(2209, 3025, 715), (show P 5949 2209 3025 715 from ⟨⟨47, by norm_num, by norm_num⟩, ⟨10, by norm_num⟩, ⟨22, by norm_num⟩, by norm_num⟩)⟩,
      fun h => absurd (by simp) h⟩
  · exact ⟨(Set.ncard_pos (fin 10913)).mpr ⟨(529, 9, 10375), (show P 10913 529 9 10375 from ⟨⟨23, by norm_num, by norm_num⟩, ⟨2, by norm_num⟩, ⟨-83, by norm_num⟩, by norm_num⟩)⟩,
      fun h => absurd (by simp) h⟩
