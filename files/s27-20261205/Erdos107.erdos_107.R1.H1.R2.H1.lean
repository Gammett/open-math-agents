import OMAReductions.R_Erdos107_erdos_107_R1_H1_R2
import Mathlib

/-!
Step Erdos107.erdos_107.R1.H1.R2.H1: the Erdős–Szekeres cups-caps theorem. Among
`C(r + s, r) + 1` points with distinct x-coordinates and no three collinear there is an
`(r + 2)`-cup or an `(s + 2)`-cap.

Write `ori a b c = (b.1 - a.1)(c.2 - b.2) - (b.2 - a.2)(c.1 - b.1)`. For x-ordered `a, b, c, e`,
`ori a c e · (c.1 - b.1) = (e.1 - c.1) ori a b c + (c.1 - a.1) ori b c e` and
`ori a b e · (c.1 - b.1) = (e.1 - b.1) ori a b c + (b.1 - a.1) ori b c e`, so two positive (negative)
consecutive orientations give positive (negative) `ori a c e` and `ori a b e` (`trans_pos`,
`trans_neg`). Hence a cup with last two points `q, p` extends by any `d` right of `p` with
`ori q p d > 0`, and a cap with first two points `p, d` extends by any `q` left of `p` with
`ori q p d < 0`.

Induction on `r + s` (the classical argument): if `r = 0` or `s = 0` any two points do. Otherwise let
`T` be the points that end an `(r + 1)`-cup. The points outside `T` contain no `(r + 1)`-cup, so by
induction they number at most `C(r + s - 1, r - 1)` unless they contain an `(s + 2)`-cap; hence
`|T| ≥ C(r + s - 1, r) + 1`, and by induction `T` contains an `(r + 2)`-cup or an `(s + 1)`-cap `D`.
The first point `p` of `D` ends an `(r + 1)`-cup `C`; with `q` the point of `C` before `p` and `d` the
point of `D` after `p`, `ori q p d ≠ 0` extends `C` by `d` to an `(r + 2)`-cup or `D` by `q` to an
`(s + 2)`-cap.
-/

namespace OMA.Sol_Erdos107

open Finset

/-- The orientation used in the statement. -/
def ori (a b c : ℝ × ℝ) : ℝ := (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)

/-- Every x-ordered triple turns left. -/
def IsCup (C : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a.1 < b.1 → b.1 < c.1 → 0 < ori a b c

/-- Every x-ordered triple turns right. -/
def IsCap (C : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a.1 < b.1 → b.1 < c.1 → ori a b c < 0

theorem key_pos (X Y Z k l m : ℝ) (h : X * k = l * Y + m * Z) (hk : 0 < k) (hl : 0 < l)
    (hm : 0 < m) (hY : 0 < Y) (hZ : 0 < Z) : 0 < X := by
  nlinarith [mul_pos hl hY, mul_pos hm hZ]

theorem key_neg (X Y Z k l m : ℝ) (h : X * k = l * Y + m * Z) (hk : 0 < k) (hl : 0 < l)
    (hm : 0 < m) (hY : Y < 0) (hZ : Z < 0) : X < 0 := by
  nlinarith [mul_neg_of_pos_of_neg hl hY, mul_neg_of_pos_of_neg hm hZ]

theorem I1 (a b c e : ℝ × ℝ) :
    ori a c e * (c.1 - b.1) = (e.1 - c.1) * ori a b c + (c.1 - a.1) * ori b c e := by
  unfold ori; ring

theorem I2 (a b c e : ℝ × ℝ) :
    ori a b e * (c.1 - b.1) = (e.1 - b.1) * ori a b c + (b.1 - a.1) * ori b c e := by
  unfold ori; ring

theorem trans_pos {a b c e : ℝ × ℝ} (hab : a.1 < b.1) (hbc : b.1 < c.1) (hce : c.1 < e.1)
    (h1 : 0 < ori a b c) (h2 : 0 < ori b c e) : 0 < ori a c e ∧ 0 < ori a b e :=
  ⟨key_pos _ _ _ _ _ _ (I1 a b c e) (by linarith) (by linarith) (by linarith) h1 h2,
   key_pos _ _ _ _ _ _ (I2 a b c e) (by linarith) (by linarith) (by linarith) h1 h2⟩

theorem trans_neg {a b c e : ℝ × ℝ} (hab : a.1 < b.1) (hbc : b.1 < c.1) (hce : c.1 < e.1)
    (h1 : ori a b c < 0) (h2 : ori b c e < 0) : ori a c e < 0 ∧ ori a b e < 0 :=
  ⟨key_neg _ _ _ _ _ _ (I1 a b c e) (by linarith) (by linarith) (by linarith) h1 h2,
   key_neg _ _ _ _ _ _ (I2 a b c e) (by linarith) (by linarith) (by linarith) h1 h2⟩

/-- Extending a cup to the right. -/
theorem cup_extend {C : Finset (ℝ × ℝ)} (hC : IsCup C) (hinj : Set.InjOn Prod.fst (C : Set (ℝ × ℝ)))
    {p q d : ℝ × ℝ} (hp : p ∈ C) (hpmax : ∀ c ∈ C, c.1 ≤ p.1) (hq : q ∈ C) (hqp : q ≠ p)
    (hqmax : ∀ c ∈ C, c ≠ p → c.1 ≤ q.1) (hpd : p.1 < d.1) (hori : 0 < ori q p d) :
    IsCup (insert d C) := by
  intro a ha b hb c hc hab hbc
  have hq1 : q.1 < p.1 := lt_of_le_of_ne (hpmax q hq) (fun h => hqp (hinj hq hp h))
  have hc1 : c.1 ≤ d.1 := by
    rcases mem_insert.mp hc with h | h
    · rw [h]
    · linarith [hpmax c h]
  have haC : a ∈ C := by
    rcases mem_insert.mp ha with h | h
    · rw [h] at hab; linarith
    · exact h
  have hbC : b ∈ C := by
    rcases mem_insert.mp hb with h | h
    · rw [h] at hbc; linarith
    · exact h
  rcases mem_insert.mp hc with hcd | hcC
  · rw [hcd]
    by_cases hbp : b = p
    · rw [hbp]
      rw [hbp] at hab
      by_cases haq : a = q
      · rw [haq]; exact hori
      · have ha1 : a.1 < q.1 := lt_of_le_of_ne (hqmax a haC (by rintro rfl; linarith))
          (fun h => haq (hinj haC hq h))
        exact (trans_pos ha1 hq1 hpd (hC a haC q hq p hp ha1 hq1) hori).1
    · have hb1 : b.1 ≤ q.1 := hqmax b hbC hbp
      by_cases hbq : b = q
      · rw [hbq]
        rw [hbq] at hab
        exact (trans_pos hab hq1 hpd (hC a haC q hq p hp hab hq1) hori).2
      · have hb2 : b.1 < q.1 := lt_of_le_of_ne hb1 (fun h => hbq (hinj hbC hq h))
        have h1 := (trans_pos hb2 hq1 hpd (hC b hbC q hq p hp hb2 hq1) hori).1
        have hbp1 : b.1 < p.1 := lt_trans hb2 hq1
        exact (trans_pos hab hbp1 hpd (hC a haC b hbC p hp hab hbp1) h1).2
  · exact hC a haC b hbC c hcC hab hbc

/-- Extending a cap to the left. -/
theorem cap_extend {D : Finset (ℝ × ℝ)} (hD : IsCap D) (hinj : Set.InjOn Prod.fst (D : Set (ℝ × ℝ)))
    {p d q : ℝ × ℝ} (hp : p ∈ D) (hpmin : ∀ x ∈ D, p.1 ≤ x.1) (hd : d ∈ D) (hdp : d ≠ p)
    (hdmin : ∀ x ∈ D, x ≠ p → d.1 ≤ x.1) (hqp : q.1 < p.1) (hori : ori q p d < 0) :
    IsCap (insert q D) := by
  intro a ha b hb c hc hab hbc
  have hd1 : p.1 < d.1 := lt_of_le_of_ne (hpmin d hd) (fun h => hdp (hinj hd hp h.symm))
  have ha1 : q.1 ≤ a.1 := by
    rcases mem_insert.mp ha with h | h
    · rw [h]
    · linarith [hpmin a h]
  have hbD : b ∈ D := by
    rcases mem_insert.mp hb with h | h
    · rw [h] at hab; linarith
    · exact h
  have hcD : c ∈ D := by
    rcases mem_insert.mp hc with h | h
    · rw [h] at hbc; linarith
    · exact h
  rcases mem_insert.mp ha with haq | haD
  · rw [haq]
    by_cases hbp : b = p
    · rw [hbp]
      rw [hbp] at hbc
      by_cases hcd : c = d
      · rw [hcd]; exact hori
      · have hc1 : d.1 < c.1 := lt_of_le_of_ne (hdmin c hcD (by rintro rfl; linarith))
          (fun h => hcd (hinj hcD hd h.symm))
        exact (trans_neg hqp hd1 hc1 hori (hD p hp d hd c hcD hd1 hc1)).2
    · have hb1 : d.1 ≤ b.1 := hdmin b hbD hbp
      by_cases hbd : b = d
      · rw [hbd]
        rw [hbd] at hbc
        exact (trans_neg hqp hd1 hbc hori (hD p hp d hd c hcD hd1 hbc)).1
      · have hb2 : d.1 < b.1 := lt_of_le_of_ne hb1 (fun h => hbd (hinj hbD hd h.symm))
        have h1 := (trans_neg hqp hd1 hb2 hori (hD p hp d hd b hbD hd1 hb2)).1
        have hqd : q.1 < d.1 := lt_trans hqp hd1
        exact (trans_neg hqd hb2 hbc h1 (hD d hd b hbD c hcD hb2 hbc)).1
  · exact hD a haD b hbD c hcD hab hbc

/-- Two points form a cup and a cap. -/
theorem two_points {C : Finset (ℝ × ℝ)} (hC : C.card = 2) : IsCup C ∧ IsCap C := by
  have key : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a.1 < b.1 → b.1 < c.1 → False := by
    intro a ha b hb c hc hab hbc
    have : 2 < C.card := Finset.two_lt_card.mpr ⟨a, ha, b, hb, c, hc,
      fun h => by rw [h] at hab; exact lt_irrefl _ hab,
      fun h => by rw [h] at hab; linarith,
      fun h => by rw [h] at hbc; exact lt_irrefl _ hbc⟩
    omega
  exact ⟨fun a ha b hb c hc hab hbc => (key a ha b hb c hc hab hbc).elim,
    fun a ha b hb c hc hab hbc => (key a ha b hb c hc hab hbc).elim⟩

open Classical in
theorem es : ∀ n r s : ℕ, r + s = n → ∀ Q : Finset (ℝ × ℝ),
    Set.InjOn Prod.fst (Q : Set (ℝ × ℝ)) →
    (∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, a.1 < b.1 → b.1 < c.1 → ori a b c ≠ 0) →
    (r + s).choose r + 1 ≤ Q.card →
    (∃ C ⊆ Q, C.card = r + 2 ∧ IsCup C) ∨ (∃ D ⊆ Q, D.card = s + 2 ∧ IsCap D) := by
  intro n
  induction n with
  | zero =>
    intro r s hrs Q _ _ hcard
    have hr : r = 0 := by omega
    have hs : s = 0 := by omega
    subst hr hs
    obtain ⟨C, hCQ, hC⟩ := Finset.exists_subset_card_eq (s := Q) (n := 2) (by simpa using hcard)
    exact Or.inl ⟨C, hCQ, hC, (two_points hC).1⟩
  | succ n ih =>
    intro r s hrs Q hinj hgen hcard
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      obtain ⟨C, hCQ, hC⟩ := Finset.exists_subset_card_eq (s := Q) (n := 2) (by simpa using hcard)
      exact Or.inl ⟨C, hCQ, hC, (two_points hC).1⟩
    rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs
      obtain ⟨D, hDQ, hD⟩ := Finset.exists_subset_card_eq (s := Q) (n := 2) (by simpa using hcard)
      exact Or.inr ⟨D, hDQ, hD, (two_points hD).2⟩
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    -- the points ending an (r + 1)-cup
    set T := Q.filter (fun p => ∃ C ⊆ Q, C.card = r' + 2 ∧ IsCup C ∧ p ∈ C ∧ ∀ c ∈ C, c.1 ≤ p.1)
      with hT
    have hTQ : T ⊆ Q := filter_subset _ _
    have hpascal : (r' + 1 + (s' + 1)).choose (r' + 1) =
        (r' + 1 + s').choose r' + (r' + 1 + s').choose (r' + 1) := by
      rw [show r' + 1 + (s' + 1) = (r' + 1 + s') + 1 by ring]
      exact Nat.choose_succ_succ' _ _
    by_cases hbig : (r' + (s' + 1)).choose r' + 1 ≤ (Q \ T).card
    · -- the points outside `T`
      rcases ih r' (s' + 1) (by omega) (Q \ T) (hinj.mono (by simp))
          (fun a ha b hb c hc => hgen a (sdiff_subset ha) b (sdiff_subset hb) c (sdiff_subset hc))
          hbig with ⟨C, hCsub, hCcard, hCcup⟩ | ⟨D, hDsub, hDcard, hDcap⟩
      · exfalso
        have hne : C.Nonempty := by rw [← Finset.card_pos]; omega
        obtain ⟨p, hpC, hpmax⟩ := Finset.exists_max_image C Prod.fst hne
        have hpQT := hCsub hpC
        rw [mem_sdiff] at hpQT
        apply hpQT.2
        rw [hT, mem_filter]
        exact ⟨hpQT.1, C, hCsub.trans sdiff_subset, hCcard, hCcup, hpC, hpmax⟩
      · exact Or.inr ⟨D, hDsub.trans sdiff_subset, hDcard, hDcap⟩
    · rw [not_le] at hbig
      have hsplit := Finset.card_sdiff_add_card_eq_card hTQ
      have hTcard : (r' + 1 + s').choose (r' + 1) + 1 ≤ T.card := by
        have e : r' + (s' + 1) = r' + 1 + s' := by ring
        rw [e] at hbig
        omega
      rcases ih (r' + 1) s' (by omega) T (hinj.mono (by simpa using hTQ))
          (fun a ha b hb c hc => hgen a (hTQ ha) b (hTQ hb) c (hTQ hc))
          hTcard with ⟨C, hCsub, hCcard, hCcup⟩ | ⟨D, hDsub, hDcard, hDcap⟩
      · exact Or.inl ⟨C, hCsub.trans hTQ, hCcard, hCcup⟩
      · -- extend a cup ending at the first point of `D`, or the cap `D`
        have hDQ : D ⊆ Q := hDsub.trans hTQ
        have hDinj : Set.InjOn Prod.fst (D : Set (ℝ × ℝ)) := hinj.mono (by simpa using hDQ)
        have hDne : D.Nonempty := by rw [← Finset.card_pos]; omega
        obtain ⟨p, hpD, hpmin⟩ := Finset.exists_min_image D Prod.fst hDne
        have hpT := hDsub hpD
        rw [hT, mem_filter] at hpT
        obtain ⟨hpQ, C, hCQ, hCcard, hCcup, hpC, hpmax⟩ := hpT
        have hCinj : Set.InjOn Prod.fst (C : Set (ℝ × ℝ)) := hinj.mono (by simpa using hCQ)
        have hDe : (D.erase p).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hpD]; omega
        have hCe : (C.erase p).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hpC]; omega
        obtain ⟨d, hdDe, hdmin⟩ := Finset.exists_min_image (D.erase p) Prod.fst hDe
        obtain ⟨q, hqCe, hqmax⟩ := Finset.exists_max_image (C.erase p) Prod.fst hCe
        have hdp : d ≠ p := ne_of_mem_erase hdDe
        have hdD : d ∈ D := mem_of_mem_erase hdDe
        have hqp : q ≠ p := ne_of_mem_erase hqCe
        have hqC : q ∈ C := mem_of_mem_erase hqCe
        have hdmin' : ∀ x ∈ D, x ≠ p → d.1 ≤ x.1 := fun x hx hxp => hdmin x (mem_erase.mpr ⟨hxp, hx⟩)
        have hqmax' : ∀ x ∈ C, x ≠ p → x.1 ≤ q.1 := fun x hx hxp => hqmax x (mem_erase.mpr ⟨hxp, hx⟩)
        have hq1 : q.1 < p.1 := lt_of_le_of_ne (hpmax q hqC) (fun h => hqp (hCinj hqC hpC h))
        have hd1 : p.1 < d.1 := lt_of_le_of_ne (hpmin d hdD) (fun h => hdp (hDinj hdD hpD h.symm))
        rcases lt_or_gt_of_ne (hgen q (hCQ hqC) p hpQ d (hDQ hdD) hq1 hd1) with hneg | hpos
        · -- extend the cap by `q`
          have hqD : q ∉ D := fun h => by linarith [hpmin q h]
          refine Or.inr ⟨insert q D, insert_subset (hCQ hqC) hDQ, ?_,
            cap_extend hDcap hDinj hpD hpmin hdD hdp hdmin' hq1 hneg⟩
          rw [card_insert_of_notMem hqD, hDcard]
        · -- extend the cup by `d`
          have hdC : d ∉ C := fun h => by linarith [hpmax d h]
          refine Or.inl ⟨insert d C, insert_subset (hDQ hdD) hCQ, ?_,
            cup_extend hCcup hCinj hpC hpmax hqC hqp hqmax' hd1 hpos⟩
          rw [card_insert_of_notMem hdC, hCcard]

end OMA.Sol_Erdos107

open OMA.Sol_Erdos107 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R2.H1 := by
  intro r s Q hcard hinj hgen
  rcases es (r + s) r s rfl Q hinj hgen (le_of_eq hcard.symm) with
    ⟨C, hCQ, hCcard, hC⟩ | ⟨D, hDQ, hDcard, hD⟩
  · exact Or.inl ⟨C, hCQ, hCcard, hC⟩
  · exact Or.inr ⟨D, hDQ, hDcard, hD⟩
