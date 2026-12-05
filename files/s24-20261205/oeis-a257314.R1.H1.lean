import OMAReductions.R_oeis_a257314_R1
import Mathlib

/-!
Step oeis-a257314.R1.H1: every `a(n) - 16` (`n ≥ 1`) is prime, and `n ↦ a(n) - 16` is injective.

The greedy choice never fails. If every used term `x` has `x - 16` prime, the latest term `h` has an
odd prime factor `q`: `h = 18` gives `q = 3`, and otherwise `h - 16` is an odd prime, so `h` is odd
and `q = minFac h` works. `-16` is a unit modulo `q`, so Dirichlet's theorem
(`Nat.forall_exists_prime_gt_and_zmodEq`) gives a prime `p` larger than the sum of the used terms
with `q ∣ p + 16`. Then `p + 16` is a candidate: `(p + 16) - 16` is prime, it is not used yet, and
`q ∣ gcd (p + 16) h`. So each new term is the least element of a nonempty set: its offset is prime
and it is not among the earlier terms, which all lie in the state list. Hence `a` takes distinct
values with prime offsets.
-/

namespace OMA.Sol_oeis_a257314

open OMA.S_oeis_a257314

theorem f_succ (k : ℕ) : f (k + 1) =
    sInf {m : ℕ | Nat.Prime (m - 16) ∧ m ∉ f k ∧ 1 < Nat.gcd m ((f k).headD 0)} :: f k := rfl

theorem f_zero : f 0 = [19, 18] := rfl

theorem f_ne_nil (k : ℕ) : f k ≠ [] := by
  cases k with
  | zero => rw [f_zero]; simp
  | succ k => rw [f_succ]; simp

theorem head_mem (k : ℕ) : (f k).headD 0 ∈ f k := by
  have h := f_ne_nil k
  revert h
  cases f k with
  | nil => intro h; exact absurd rfl h
  | cons x l => intro _; simp

theorem mono (k : ℕ) : ∀ j, ∀ x ∈ f k, x ∈ f (k + j)
  | 0 => fun x hx => hx
  | j + 1 => fun x hx => by
    rw [← Nat.add_assoc, f_succ]
    exact List.mem_cons_of_mem _ (mono k j x hx)

/-- The candidate set of the greedy step is nonempty as soon as every used term has prime offset. -/
theorem cand_nonempty (L : List ℕ) (hL : ∀ x ∈ L, (x - 16).Prime) (hmem : L.headD 0 ∈ L) :
    {m : ℕ | Nat.Prime (m - 16) ∧ m ∉ L ∧ 1 < Nat.gcd m (L.headD 0)}.Nonempty := by
  have hh : (L.headD 0 - 16).Prime := hL _ hmem
  have h18 : 18 ≤ L.headD 0 := by have := hh.two_le; omega
  obtain ⟨q, hqp, hq2, hqh⟩ : ∃ q, q.Prime ∧ q ≠ 2 ∧ q ∣ L.headD 0 := by
    rcases hh.eq_two_or_odd' with h2 | hodd
    · refine ⟨3, Nat.prime_three, by norm_num, ?_⟩
      have e : L.headD 0 = 18 := by omega
      rw [e]; norm_num
    · have hodd' : Odd (L.headD 0) := by
        obtain ⟨t, ht⟩ := hodd
        exact ⟨t + 8, by omega⟩
      refine ⟨(L.headD 0).minFac, Nat.minFac_prime (by omega), ?_, Nat.minFac_dvd _⟩
      intro h2
      have h2d : 2 ∣ L.headD 0 := by
        have := Nat.minFac_dvd (L.headD 0)
        rwa [h2] at this
      exact (Nat.not_even_iff_odd.mpr hodd') (even_iff_two_dvd.mpr h2d)
  have hq0 : q ≠ 0 := hqp.ne_zero
  have hcop : IsCoprime (-16 : ℤ) (q : ℤ) := by
    have h1 : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hqp).mpr (Ne.symm hq2)
    have h2 : Nat.Coprime 16 q := Nat.Coprime.pow_left 4 h1
    have h3 : IsCoprime ((16 : ℕ) : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr h2
    have h4 : IsCoprime (16 : ℤ) (q : ℤ) := by exact_mod_cast h3
    exact h4.neg_left
  obtain ⟨p, hpN, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq L.sum hq0 hcop
  refine ⟨p + 16, ?_⟩
  simp only [Set.mem_ofPred_eq]
  refine ⟨by simpa using hp, ?_, ?_⟩
  · intro hin
    have := List.le_sum_of_mem hin
    omega
  · have hdvd : q ∣ p + 16 := by
      have h1 : (q : ℤ) ∣ (-16 : ℤ) - p := hmod.dvd
      have h2 : (q : ℤ) ∣ ((p + 16 : ℕ) : ℤ) := by
        have e : ((p + 16 : ℕ) : ℤ) = -((-16 : ℤ) - p) := by push_cast; ring
        rw [e]; exact dvd_neg.mpr h1
      exact Int.natCast_dvd_natCast.mp h2
    have hg : q ∣ Nat.gcd (p + 16) (L.headD 0) := Nat.dvd_gcd hdvd hqh
    have hpos : 0 < Nat.gcd (p + 16) (L.headD 0) := Nat.gcd_pos_of_pos_left _ (by omega)
    have h5 := Nat.le_of_dvd hpos hg
    have h6 := hqp.two_le
    omega

theorem primes : ∀ k, ∀ x ∈ f k, (x - 16).Prime
  | 0 => by
    intro x hx
    rw [f_zero] at hx
    simp at hx
    rcases hx with rfl | rfl <;> norm_num
  | k + 1 => by
    intro x hx
    rw [f_succ] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (Nat.sInf_mem (cand_nonempty (f k) (primes k) (head_mem k))).1
    · exact primes k x hx

theorem a_one : a 1 = 18 := by simp [a]

theorem a_two : a 2 = 19 := by simp [a, f_zero]

theorem a_ge2 (n : ℕ) (hn : 2 ≤ n) : a n = (f (n - 2)).headD 0 := by
  simp [a, show n ≠ 1 by omega]

theorem a_add3 (k : ℕ) : a (k + 3) =
    sInf {m : ℕ | Nat.Prime (m - 16) ∧ m ∉ f k ∧ 1 < Nat.gcd m ((f k).headD 0)} := by
  rw [a_ge2 (k + 3) (by omega), show k + 3 - 2 = k + 1 by omega, f_succ, List.headD_cons]

theorem mem_f (k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k + 2) : a i ∈ f k := by
  rcases Nat.lt_or_ge i 2 with h | h
  · have e : i = 1 := by omega
    subst e
    rw [a_one]
    have h0 : (18 : ℕ) ∈ f 0 := by rw [f_zero]; simp
    have := mono 0 k 18 h0
    simpa using this
  · rw [a_ge2 i h]
    have := mono (i - 2) (k - (i - 2)) _ (head_mem (i - 2))
    rwa [show i - 2 + (k - (i - 2)) = k by omega] at this

theorem not_mem (k : ℕ) : a (k + 3) ∉ f k := by
  rw [a_add3]
  exact (Nat.sInf_mem (cand_nonempty (f k) (primes k) (head_mem k))).2.1

end OMA.Sol_oeis_a257314

open OMA.S_oeis_a257314 OMA.Sol_oeis_a257314 in
theorem OMA.solution : OMA.R_oeis_a257314_R1.H1 := by
  have hprime : ∀ n ≥ 1, Nat.Prime (a n - 16) := by
    intro n hn
    rcases Nat.lt_or_ge n 2 with h | h
    · have e : n = 1 := by omega
      subst e; rw [a_one]; norm_num
    · rw [a_ge2 n h]; exact primes (n - 2) _ (head_mem (n - 2))
  refine ⟨hprime, ?_⟩
  have hinj : ∀ i j, 1 ≤ i → i < j → a i ≠ a j := by
    intro i j hi hij
    rcases Nat.lt_or_ge j 3 with hj | hj
    · have hi1 : i = 1 := by omega
      have hj2 : j = 2 := by omega
      subst hi1; subst hj2
      rw [a_one, a_two]; norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
      intro heq
      exact not_mem k (heq ▸ mem_f k i hi (by omega))
  intro i hi j hj hij
  have hi' : 1 ≤ i := hi
  have hj' : 1 ≤ j := hj
  have hij2 : a i - 16 = a j - 16 := hij
  have h1 := (hprime i hi').two_le
  have h2 := (hprime j hj').two_le
  have hij' : a i = a j := by omega
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij' (hinj i j hi' h)
  · exact h
  · exact absurd hij'.symm (hinj j i hj' h)
