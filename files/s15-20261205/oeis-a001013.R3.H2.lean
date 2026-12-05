import OMAReductions.R_oeis_a001013_R3
import Mathlib

/-!
Step oeis-a001013.R3.H2: the Jordan–Pólya filter on the 33 listed products.

`jp f n m` searches for a way to write `n` as a product of factorials `j!` with `2 ≤ j ≤ m`, taking the
largest factor first (fuel `f` bounds the number of factors). It is complete: if `n = ∏ j!` over a
multiset of `j ∈ [2, m]` with at most `f` elements, then `jp f n m = true` (take the largest `j`, divide
it out, and recurse with bound `j`). For a listed `n ≤ 401392571580`, every factor satisfies
`j! ≤ n < 15!`, so `j ≤ 14`, and there are at most 40 factors since each is at least `2` and
`n < 2^39`. The kernel evaluates `jp 40 n 14` for the listed numbers: it is `false` for all but
72, 240 and 720.
-/

namespace OMA.A001013R3H2

/-- Search for `n` as a product of factorials `j!` with `2 ≤ j ≤ m`, largest factor first. -/
def jp : ℕ → ℕ → ℕ → Bool
  | 0, n, _ => n == 1
  | f + 1, n, m => n == 1 ||
      (List.range' 2 (m - 1)).any (fun j => n % j.factorial == 0 && jp f (n / j.factorial) j)

theorem jp_complete : ∀ (f m : ℕ) (s : Multiset ℕ), (∀ j ∈ s, 2 ≤ j ∧ j ≤ m) → s.card ≤ f →
    jp f (s.map Nat.factorial).prod m = true := by
  intro f
  induction f with
  | zero =>
    intro m s _ hc
    have hs0 : s = 0 := Multiset.card_eq_zero.mp (Nat.le_zero.mp hc)
    subst hs0
    simp [jp]
  | succ f ih =>
    intro m s hs hc
    rcases eq_or_ne s 0 with rfl | hne
    · simp [jp]
    · obtain ⟨j, hj, hmax⟩ := Multiset.exists_max_image id hne
      have hsj : s = j ::ₘ s.erase j := (Multiset.cons_erase hj).symm
      have hprod : (s.map Nat.factorial).prod =
          j.factorial * ((s.erase j).map Nat.factorial).prod := by
        conv_lhs => rw [hsj]
        rw [Multiset.map_cons, Multiset.prod_cons]
      have hfpos : 0 < j.factorial := Nat.factorial_pos j
      have hrest : jp f ((s.erase j).map Nat.factorial).prod j = true := by
        apply ih j (s.erase j)
        · intro i hi
          exact ⟨(hs i (Multiset.mem_of_mem_erase hi)).1, hmax i (Multiset.mem_of_mem_erase hi)⟩
        · have h1 := Multiset.card_erase_of_mem hj
          rw [Nat.pred_eq_sub_one] at h1
          omega
      have hjm := hs j hj
      simp only [jp, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      right
      refine ⟨j, ?_, ?_, ?_⟩
      · rw [List.mem_range'_1]
        omega
      · rw [hprod]
        exact Nat.mul_mod_right _ _
      · rw [hprod, Nat.mul_div_cancel_left _ hfpos]
        exact hrest

end OMA.A001013R3H2

theorem OMA.solution : OMA.R_oeis_a001013_R3.H2 := by
  intro n hn hjp
  obtain ⟨s, hs2, hsn⟩ := hjp
  have hbound : ∀ m ∈ ([72, 90, 210, 240, 420, 600, 720, 1260, 3360, 6480, 9240, 15750,
      50400, 117600, 147840, 166320, 194040, 291060, 510510, 970200,
      2942940, 4324320, 5762400, 9147600, 17297280, 19136250, 43243200,
      85765680, 96049800, 153153000, 15178363200, 37822664880,
      401392571580] : List ℕ), 0 < m ∧ m ≤ 401392571580 := by
    decide
  obtain ⟨hn0, hle⟩ := hbound n hn
  have hs14 : ∀ j ∈ s, 2 ≤ j ∧ j ≤ 14 := by
    intro j hj
    refine ⟨hs2 j hj, ?_⟩
    have hdvd : j.factorial ∣ n := by
      rw [← hsn]
      exact Multiset.dvd_prod (Multiset.mem_map_of_mem _ hj)
    have hjn := Nat.le_of_dvd hn0 hdvd
    by_contra hlt
    rw [not_le] at hlt
    have h15 : Nat.factorial 15 ≤ j.factorial := Nat.factorial_le hlt
    have hf15 : Nat.factorial 15 = 1307674368000 := by decide
    omega
  have hcard : s.card ≤ 40 := by
    have h2 : 2 ^ (s.map Nat.factorial).card ≤ (s.map Nat.factorial).prod := by
      apply Multiset.pow_card_le_prod
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hx
      exact Nat.factorial_le (hs2 j hj)
    rw [Multiset.card_map, hsn] at h2
    by_contra hc
    rw [not_le] at hc
    have h3 : 2 ^ 41 ≤ 2 ^ s.card := Nat.pow_le_pow_right (by norm_num) hc
    omega
  have htrue := OMA.A001013R3H2.jp_complete 40 14 s hs14 hcard
  rw [hsn] at htrue
  have key : ∀ m ∈ ([72, 90, 210, 240, 420, 600, 720, 1260, 3360, 6480, 9240, 15750,
      50400, 117600, 147840, 166320, 194040, 291060, 510510, 970200,
      2942940, 4324320, 5762400, 9147600, 17297280, 19136250, 43243200,
      85765680, 96049800, 153153000, 15178363200, 37822664880,
      401392571580] : List ℕ), m ≠ 72 → m ≠ 240 → m ≠ 720 →
      OMA.A001013R3H2.jp 40 m 14 = false := by
    decide +kernel
  by_contra hne
  have h72 : n ≠ 72 := fun h => hne (Or.inl h)
  have h240 : n ≠ 240 := fun h => hne (Or.inr (Or.inl h))
  have h720 : n ≠ 720 := fun h => hne (Or.inr (Or.inr h))
  rw [key n hn h72 h240 h720] at htrue
  exact Bool.false_ne_true htrue
