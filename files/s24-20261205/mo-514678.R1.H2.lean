import OMAReductions.R_mo_514678_R1
import Mathlib

/-!
Step mo-514678.R1.H2: the signs allowed by the separate triples can be chosen all at once.

The test at the triple `(i, i + 1, i + 2)` only sees the product of the signs at `i` and `i + 2`
(the middle term is squared). So the constraints link `i` with `i + 2` only: two chains, one on the
even and one on the odd indices, with no cycles, and the signs can be fixed one step at a time.
Put `r i = 1` when `b (i+1)^2 - 4 b i b (i+2)` is a square and `r i = -1` otherwise (then
`b (i+1)^2 + 4 b i b (i+2)` is a square), and `ε 0 = ε 1 = 1`, `ε (i + 2) = ε i * r i`,
`s i = ε i * b i`. Since `ε i ^ 2 = 1`,
`s (i+1)^2 - 4 s i s (i+2) = b (i+1)^2 - 4 r i b i b (i+2)`, which is a square either way.
-/

namespace OMA.Sol_mo_514678

open Classical in
/-- The sign the triple at `i` asks for between the indices `i` and `i + 2`. -/
noncomputable def r (b : ℕ → ℤ) (i : ℕ) : ℤ :=
  if IsSquare (b (i+1)^2 - 4*b i*b (i+2)) then 1 else -1

/-- Signs along the two chains `0, 2, 4, …` and `1, 3, 5, …`. -/
noncomputable def eps (b : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | (i+2) => eps b i * r b i

theorem r_sq (b : ℕ → ℤ) (i : ℕ) : r b i * r b i = 1 := by
  unfold r; split_ifs <;> norm_num

theorem eps_sq (b : ℕ → ℤ) : ∀ i, eps b i * eps b i = 1
  | 0 => by simp [eps]
  | 1 => by simp [eps]
  | (i+2) => by
    have h := eps_sq b i
    have hr := r_sq b i
    show eps b i * r b i * (eps b i * r b i) = 1
    calc eps b i * r b i * (eps b i * r b i) = (eps b i * eps b i) * (r b i * r b i) := by ring
      _ = 1 := by rw [h, hr]; norm_num

end OMA.Sol_mo_514678

open OMA.Sol_mo_514678 in
theorem OMA.solution : OMA.R_mo_514678_R1.H2 := by
  intro n b hb
  refine ⟨fun i => eps b i * b i, ?_, ?_⟩
  · intro i
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (eps_sq b i) with h1 | h1 <;> simp [h1]
  · intro i hi
    have h0 := eps_sq b i
    have h1 := eps_sq b (i+1)
    show IsSquare ((eps b (i+1) * b (i+1))^2 - 4*(eps b i * b i)*(eps b (i+2) * b (i+2)))
    have hstep : eps b (i+2) = eps b i * r b i := rfl
    rw [hstep]
    by_cases hsq : IsSquare (b (i+1)^2 - 4*b i*b (i+2))
    · have hr : r b i = 1 := by simp [r, hsq]
      have e : (eps b (i+1) * b (i+1))^2 - 4*(eps b i * b i)*(eps b i * r b i * b (i+2))
          = b (i+1)^2 - 4*b i*b (i+2) := by
        rw [hr]; linear_combination (b (i+1))^2 * h1 - 4 * b i * b (i+2) * h0
      rw [e]; exact hsq
    · have hr : r b i = -1 := by simp [r, hsq]
      have hplus : IsSquare (b (i+1)^2 + 4*b i*b (i+2)) := (hb i hi).resolve_left hsq
      have e : (eps b (i+1) * b (i+1))^2 - 4*(eps b i * b i)*(eps b i * r b i * b (i+2))
          = b (i+1)^2 + 4*b i*b (i+2) := by
        rw [hr]; linear_combination (b (i+1))^2 * h1 + 4 * b i * b (i+2) * h0
      rw [e]; exact hplus
