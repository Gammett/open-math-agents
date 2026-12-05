import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2
import Mathlib

/-!
Erdős 396, step `R2.H2.R2.H2.R2.H2.R1.H2.R3.H2.R2.H2` (Lucas cofactor lifting).

Statement: for a prime `p` with `2 i < p`, `i ≤ n` and `p ∣ n - i`, if `p` divides
`centralBinom ((n - i) / p)` then `p` divides `centralBinom n`.

Write `m = (n - i) / p`, so `n = p * m + i`. Since `2 i < p`, the last base-`p` digits of `2 n`
and `n` are `2 i` and `i`, and the remaining parts are `2 m` and `m`. Lucas's theorem
(`Choose.choose_modEq_choose_mod_mul_choose_div_nat`) gives
`C(2 n, n) ≡ C(2 i, i) * C(2 m, m) (mod p)`, and `p ∣ C(2 m, m)` by hypothesis.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2.H2 := by
  intro p n i hp hip hin hdvd hcof
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := hdvd
  have hn : n = p * m + i := by omega
  have hpos : 0 < p := hp.pos
  have hdiv : (n - i) / p = m := by rw [hm, Nat.mul_div_cancel_left m hpos]
  rw [hdiv] at hcof
  have e2 : 2 * n = 2 * i + p * (2 * m) := by rw [hn]; ring
  have e1 : n = i + p * m := by rw [hn]; ring
  have h1 : (2 * n) % p = 2 * i := by
    rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]
  have h2 : n % p = i := by
    rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h3 : (2 * n) / p = 2 * m := by
    rw [e2, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hip, Nat.zero_add]
  have h4 : n / p = m := by
    rw [e1, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * n) (k := n) (p := p)
  rw [h1, h2, h3, h4] at hl
  rw [Nat.centralBinom_eq_two_mul_choose] at hcof ⊢
  rw [Nat.dvd_iff_mod_eq_zero, hl, ← Nat.dvd_iff_mod_eq_zero]
  exact Dvd.dvd.mul_left hcof _
