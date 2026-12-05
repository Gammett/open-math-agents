import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R2
import Mathlib

/-!
Step WeighingMatrix.weighing_matrix_conjecture.R1.H2.R2.H1: skew weighing matrices `W(24, k)`, `k < 24`.

The parent reduction proves `evenLift` and `oddLift`: a skew `W(n, j)` gives skew `W(2n, 2j)` and
`W(2n, 2j + 1)`. So it suffices to have skew `W(12, j)` for `j < 12`, except that `W(12, 7)` does
not exist (for order `12 ≡ 4 (mod 8)` an odd weight must be a sum of three squares); the weights 14
and 15 are built directly at order 24.

* `W(12, 0)` is the zero matrix; `W(12, j)` for `j = 1, …, 6, 8, 9, 10` were found by a row-by-row
  backtracking search, and `W(12, 11)` is the Paley skew conference matrix for `q = 11`.
* `W(24, 14)` comes from the Goethals–Seidel array with circulant blocks of order 6 whose first rows
  are `A = (0,-1,-1,0,1,1)` (skew), `B = (-1,-1,0,-1,-1,1)`, `C = (-1,0,-1,0,0,0)`,
  `D = (-1,0,0,0,-1,1)` (periodic autocorrelations cancel, weights 4 + 5 + 2 + 3 = 14).
* `W(24, 15)` is `S ⊗ C₆`, with `S` the skew `W(4, 3)` and `C₆` the symmetric Paley conference
  matrix of order 6.

Each matrix is checked entrywise by the kernel (entries in `{-1, 0, 1}`, skew, `A Aᵀ = k I`).
-/

namespace OMA.WMR1H2R2H1

open WeighingMatrix

def M1 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
    0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0;
    0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]

theorem M1_ent : ∀ p : Fin 12 × Fin 12,
    M1 p.1 p.2 = -1 ∨ M1 p.1 p.2 = 0 ∨ M1 p.1 p.2 = 1 := by
  decide +kernel

theorem M1_skew : M1.transpose = -M1 := by decide +kernel

theorem M1_gram : M1 * M1.transpose = ((1 : ℕ) : ℤ) • 1 := by decide +kernel

theorem M1_ok : ∃ A : Matrix (Fin 12) (Fin 12) ℤ, IsWeighingMatrix 1 A ∧ A.transpose = -A :=
  ⟨M1, ⟨fun i j => M1_ent (i, j), M1_gram⟩, M1_skew⟩

def M2 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0;
    -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0;
    0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
    0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0]

theorem M2_ent : ∀ p : Fin 12 × Fin 12,
    M2 p.1 p.2 = -1 ∨ M2 p.1 p.2 = 0 ∨ M2 p.1 p.2 = 1 := by
  decide +kernel

theorem M2_skew : M2.transpose = -M2 := by decide +kernel

theorem M2_gram : M2 * M2.transpose = ((2 : ℕ) : ℤ) • 1 := by decide +kernel

theorem M2_ok : ∃ A : Matrix (Fin 12) (Fin 12) ℤ, IsWeighingMatrix 2 A ∧ A.transpose = -A :=
  ⟨M2, ⟨fun i j => M2_ent (i, j), M2_gram⟩, M2_skew⟩

def M3 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 1;
    0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 1, -1, 0, 0, -1, 0, 0, 0;
    0, 0, 1, -1, 0, 0, 0, 0, 0, -1, 0, 0;
    -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1;
    0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1;
    1, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0;
    -1, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, -1, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0]

theorem M3_ent : ∀ p : Fin 12 × Fin 12,
    M3 p.1 p.2 = -1 ∨ M3 p.1 p.2 = 0 ∨ M3 p.1 p.2 = 1 := by
  decide +kernel

theorem M3_skew : M3.transpose = -M3 := by decide +kernel

theorem M3_gram : M3 * M3.transpose = ((3 : ℕ) : ℤ) • 1 := by decide +kernel

theorem M3_ok : ∃ A : Matrix (Fin 12) (Fin 12) ℤ, IsWeighingMatrix 3 A ∧ A.transpose = -A :=
  ⟨M3, ⟨fun i j => M3_ent (i, j), M3_gram⟩, M3_skew⟩

def M4 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, -1, -1, 0, 0, 0, 0, 1, 0, 1, 0, 0;
    1, 0, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0;
    1, 0, 0, 1, 0, 0, 0, -1, 0, 1, 0, 0;
    0, -1, -1, 0, 0, 0, 0, -1, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 1, -1, 0, 1, 0, 0, -1;
    0, 0, 0, 0, -1, 0, -1, 0, -1, 0, 1, 0;
    0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1;
    -1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -1, 1, 0, 0, 0, 0, -1, 1;
    -1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, -1, -1, 0, 1, 0, 0, 1;
    0, 0, 0, 0, 1, 0, -1, 0, -1, 0, -1, 0]

theorem M4_ent : ∀ p : Fin 12 × Fin 12,
    M4 p.1 p.2 = -1 ∨ M4 p.1 p.2 = 0 ∨ M4 p.1 p.2 = 1 := by
  decide +kernel

theorem M4_skew : M4.transpose = -M4 := by decide +kernel

theorem M4_gram : M4 * M4.transpose = ((4 : ℕ) : ℤ) • 1 := by decide +kernel

theorem M4_ok : ∃ A : Matrix (Fin 12) (Fin 12) ℤ, IsWeighingMatrix 4 A ∧ A.transpose = -A :=
  ⟨M4, ⟨fun i j => M4_ent (i, j), M4_gram⟩, M4_skew⟩

def M5 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, 0, -1, -1, 1, 1, 0, 0, 0, -1, 0;
    0, 0, -1, 1, 0, 1, 0, 0, 0, -1, 0, 1;
    0, 1, 0, 1, 0, 0, 1, -1, 0, 0, 0, -1;
    1, -1, -1, 0, 0, 0, 0, -1, 0, 1, 0, 0;
    1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0;
    -1, -1, 0, 0, 0, 0, 1, 0, -1, 0, 1, 0;
    -1, 0, -1, 0, -1, -1, 0, 0, 1, 0, 0, 0;
    0, 0, 1, 1, -1, 0, 0, 0, 0, 1, 0, 1;
    0, 0, 0, 0, -1, 1, -1, 0, 0, 0, 1, -1;
    0, 1, 0, -1, 0, 0, 0, -1, 0, 0, 1, 1;
    1, 0, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0;
    0, -1, 1, 0, 0, 0, 0, -1, 1, -1, 0, 0]

theorem M5_ent : ∀ p : Fin 12 × Fin 12,
    M5 p.1 p.2 = -1 ∨ M5 p.1 p.2 = 0 ∨ M5 p.1 p.2 = 1 := by
  decide +kernel

theorem M5_skew : M5.transpose = -M5 := by decide +kernel

theorem M5_gram : M5 * M5.transpose = ((5 : ℕ) : ℤ) • 1 := by decide +kernel

theorem M5_ok : ∃ A : Matrix (Fin 12) (Fin 12) ℤ, IsWeighingMatrix 5 A ∧ A.transpose = -A :=
  ⟨M5, ⟨fun i j => M5_ent (i, j), M5_gram⟩, M5_skew⟩

def M6 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, -1, 0, 1, -1, 0, 0, 1, 1, 0, 1;
    0, 0, 0, 1, -1, -1, -1, 0, 1, -1, 0, 0;
    1, 0, 0, 0, 0, 0, 1, -1, 1, 0, -1, -1;
    0, -1, 0, 0, -1, 1, 0, 0, 1, 1, 1, 0;
    -1, 1, 0, 1, 0, 0, 1, -1, 0, 0, 1, 0;
    1, 1, 0, -1, 0, 0, -1, -1, 0, 0, 1, 0;
    0, 1, -1, 0, -1, 1, 0, 0, 0, 0, -1, 1;
    0, 0, 1, 0, 1, 1, 0, 0, 1, -1, 0, 1;
    -1, -1, -1, -1, 0, 0, 0, -1, 0, -1, 0, 0;
    -1, 1, 0, -1, 0, 0, 0, 1, 1, 0, 0, -1;
    0, 0, 1, -1, -1, -1, 1, 0, 0, 0, 0, 1;
    -1, 0, 1, 0, 0, 0, -1, -1, 0, 1, -1, 0]

theorem M6_ent : ∀ p : Fin 12 × Fin 12,
    M6 p.1 p.2 = -1 ∨ M6 p.1 p.2 = 0 ∨ M6 p.1 p.2 = 1 := by
  decide +kernel

theorem M6_skew : M6.transpose = -M6 := by decide +kernel

theorem M6_gram : M6 * M6.transpose = ((6 : ℕ) : ℤ) • 1 := by decide +kernel

theorem M6_ok : ∃ A : Matrix (Fin 12) (Fin 12) ℤ, IsWeighingMatrix 6 A ∧ A.transpose = -A :=
  ⟨M6, ⟨fun i j => M6_ent (i, j), M6_gram⟩, M6_skew⟩

def M8 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, -1, 1, -1, 0, 0, -1, 1, -1, 1, 1;
    0, 0, -1, 0, 1, 1, 1, 1, 1, 0, -1, 1;
    1, 1, 0, 0, 1, 1, -1, 0, -1, 0, 1, 1;
    -1, 0, 0, 0, -1, 0, 1, 1, -1, 1, 1, 1;
    1, -1, -1, 1, 0, -1, -1, 1, 0, 1, 0, 0;
    0, -1, -1, 0, 1, 0, 1, 0, -1, -1, 1, -1;
    0, -1, 1, -1, 1, -1, 0, 0, 1, 0, 1, 1;
    1, -1, 0, -1, -1, 0, 0, 0, -1, -1, -1, 1;
    -1, -1, 1, 1, 0, 1, -1, 1, 0, -1, 0, 0;
    1, 0, 0, -1, -1, 1, 0, 1, 1, 0, 1, -1;
    -1, 1, -1, -1, 0, -1, -1, 1, 0, -1, 0, 0;
    -1, -1, -1, -1, 0, 1, -1, -1, 0, 1, 0, 0]

theorem M8_ent : ∀ p : Fin 12 × Fin 12,
    M8 p.1 p.2 = -1 ∨ M8 p.1 p.2 = 0 ∨ M8 p.1 p.2 = 1 := by
  decide +kernel

theorem M8_skew : M8.transpose = -M8 := by decide +kernel

theorem M8_gram : M8 * M8.transpose = ((8 : ℕ) : ℤ) • 1 := by decide +kernel

theorem M8_ok : ∃ A : Matrix (Fin 12) (Fin 12) ℤ, IsWeighingMatrix 8 A ∧ A.transpose = -A :=
  ⟨M8, ⟨fun i j => M8_ent (i, j), M8_gram⟩, M8_skew⟩

def M9 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, -1, -1, 0, -1, 1, 1, -1, -1, 1, 0, -1;
    1, 0, 0, -1, -1, 0, -1, 1, -1, -1, -1, -1;
    1, 0, 0, -1, 0, -1, 1, -1, -1, -1, 1, 1;
    0, 1, 1, 0, 1, 1, -1, -1, -1, 0, 1, -1;
    1, 1, 0, -1, 0, 0, 1, 1, 1, 1, 1, -1;
    -1, 0, 1, -1, 0, 0, 1, -1, 1, -1, -1, -1;
    -1, 1, -1, 1, -1, -1, 0, 0, 0, -1, 1, -1;
    1, -1, 1, 1, -1, 1, 0, 0, 1, -1, 1, 0;
    1, 1, 1, 1, -1, -1, 0, -1, 0, 1, -1, 0;
    -1, 1, 1, 0, -1, 1, 1, 1, -1, 0, 0, 1;
    0, 1, -1, -1, -1, 1, -1, -1, 1, 0, 0, 1;
    1, 1, -1, 1, 1, 1, 1, 0, 0, -1, -1, 0]

theorem M9_ent : ∀ p : Fin 12 × Fin 12,
    M9 p.1 p.2 = -1 ∨ M9 p.1 p.2 = 0 ∨ M9 p.1 p.2 = 1 := by
  decide +kernel

theorem M9_skew : M9.transpose = -M9 := by decide +kernel

theorem M9_gram : M9 * M9.transpose = ((9 : ℕ) : ℤ) • 1 := by decide +kernel

theorem M9_ok : ∃ A : Matrix (Fin 12) (Fin 12) ℤ, IsWeighingMatrix 9 A ∧ A.transpose = -A :=
  ⟨M9, ⟨fun i j => M9_ent (i, j), M9_gram⟩, M9_skew⟩

def M10 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, -1, -1, 0, 1, 1, 1, -1, -1, 1, -1, 1;
    1, 0, -1, -1, -1, 1, 1, 1, 1, 1, 0, -1;
    1, 1, 0, -1, 1, 1, -1, -1, -1, 0, 1, -1;
    0, 1, 1, 0, -1, -1, 1, -1, -1, 1, -1, -1;
    -1, 1, -1, 1, 0, 1, 0, 1, -1, -1, -1, -1;
    -1, -1, -1, 1, -1, 0, -1, -1, 0, 1, 1, -1;
    -1, -1, 1, -1, 0, 1, 0, -1, 1, -1, -1, -1;
    1, -1, 1, 1, -1, 1, 1, 0, -1, -1, 1, 0;
    1, -1, 1, 1, 1, 0, -1, 1, 0, 1, -1, -1;
    -1, -1, 0, -1, 1, -1, 1, 1, -1, 0, 1, -1;
    1, 0, -1, 1, 1, -1, 1, -1, 1, -1, 0, -1;
    -1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0]

theorem M10_ent : ∀ p : Fin 12 × Fin 12,
    M10 p.1 p.2 = -1 ∨ M10 p.1 p.2 = 0 ∨ M10 p.1 p.2 = 1 := by
  decide +kernel

theorem M10_skew : M10.transpose = -M10 := by decide +kernel

theorem M10_gram : M10 * M10.transpose = ((10 : ℕ) : ℤ) • 1 := by decide +kernel

theorem M10_ok : ∃ A : Matrix (Fin 12) (Fin 12) ℤ, IsWeighingMatrix 10 A ∧ A.transpose = -A :=
  ⟨M10, ⟨fun i j => M10_ent (i, j), M10_gram⟩, M10_skew⟩

def M11 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
    -1, 0, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1;
    -1, -1, 0, 1, -1, 1, 1, 1, -1, -1, -1, 1;
    -1, 1, -1, 0, 1, -1, 1, 1, 1, -1, -1, -1;
    -1, -1, 1, -1, 0, 1, -1, 1, 1, 1, -1, -1;
    -1, -1, -1, 1, -1, 0, 1, -1, 1, 1, 1, -1;
    -1, -1, -1, -1, 1, -1, 0, 1, -1, 1, 1, 1;
    -1, 1, -1, -1, -1, 1, -1, 0, 1, -1, 1, 1;
    -1, 1, 1, -1, -1, -1, 1, -1, 0, 1, -1, 1;
    -1, 1, 1, 1, -1, -1, -1, 1, -1, 0, 1, -1;
    -1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 0, 1;
    -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 0]

theorem M11_ent : ∀ p : Fin 12 × Fin 12,
    M11 p.1 p.2 = -1 ∨ M11 p.1 p.2 = 0 ∨ M11 p.1 p.2 = 1 := by
  decide +kernel

theorem M11_skew : M11.transpose = -M11 := by decide +kernel

theorem M11_gram : M11 * M11.transpose = ((11 : ℕ) : ℤ) • 1 := by decide +kernel

theorem M11_ok : ∃ A : Matrix (Fin 12) (Fin 12) ℤ, IsWeighingMatrix 11 A ∧ A.transpose = -A :=
  ⟨M11, ⟨fun i j => M11_ent (i, j), M11_gram⟩, M11_skew⟩

def W14 : Matrix (Fin 24) (Fin 24) ℤ :=
  !![0, -1, -1, 0, 1, 1, 1, -1, -1, 0, -1, -1, 0, 0, 0, -1, 0, -1, 1, -1, 0, 0, 0, -1;
    1, 0, -1, -1, 0, 1, -1, -1, 0, -1, -1, 1, 0, 0, -1, 0, -1, 0, -1, 0, 0, 0, -1, 1;
    1, 1, 0, -1, -1, 0, -1, 0, -1, -1, 1, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, -1, 1, -1;
    0, 1, 1, 0, -1, -1, 0, -1, -1, 1, -1, -1, -1, 0, -1, 0, 0, 0, 0, 0, -1, 1, -1, 0;
    -1, 0, 1, 1, 0, -1, -1, -1, 1, -1, -1, 0, 0, -1, 0, 0, 0, -1, 0, -1, 1, -1, 0, 0;
    -1, -1, 0, 1, 1, 0, -1, 1, -1, -1, 0, -1, -1, 0, 0, 0, -1, 0, -1, 1, -1, 0, 0, 0;
    -1, 1, 1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, 0, 0, -1, 1, -1, 0, 1, 0, 0, 0, 1;
    1, 1, 0, 1, 1, -1, 1, 0, -1, -1, 0, 1, 0, 0, -1, 1, -1, 0, 1, 0, 0, 0, 1, 0;
    1, 0, 1, 1, -1, 1, 1, 1, 0, -1, -1, 0, 0, -1, 1, -1, 0, 0, 0, 0, 0, 1, 0, 1;
    0, 1, 1, -1, 1, 1, 0, 1, 1, 0, -1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 1, 0, 1, 0;
    1, 1, -1, 1, 1, 0, -1, 0, 1, 1, 0, -1, 1, -1, 0, 0, 0, -1, 0, 1, 0, 1, 0, 0;
    1, -1, 1, 1, 0, 1, -1, -1, 0, 1, 1, 0, -1, 0, 0, 0, -1, 1, 1, 0, 1, 0, 0, 0;
    0, 0, 0, 1, 0, 1, 0, 0, 0, 1, -1, 1, 0, -1, -1, 0, 1, 1, -1, 0, -1, -1, 1, -1;
    0, 0, 1, 0, 1, 0, 0, 0, 1, -1, 1, 0, 1, 0, -1, -1, 0, 1, 0, -1, -1, 1, -1, -1;
    0, 1, 0, 1, 0, 0, 0, 1, -1, 1, 0, 0, 1, 1, 0, -1, -1, 0, -1, -1, 1, -1, -1, 0;
    1, 0, 1, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 1, 1, 0, -1, -1, -1, 1, -1, -1, 0, -1;
    0, 1, 0, 0, 0, 1, -1, 1, 0, 0, 0, 1, -1, 0, 1, 1, 0, -1, 1, -1, -1, 0, -1, -1;
    1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, -1, -1, -1, 0, 1, 1, 0, -1, -1, 0, -1, -1, 1;
    -1, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0, -1, 1, 0, 1, 1, -1, 1, 0, -1, -1, 0, 1, 1;
    1, 0, 0, 0, 1, -1, -1, 0, 0, 0, -1, 0, 0, 1, 1, -1, 1, 1, 1, 0, -1, -1, 0, 1;
    0, 0, 0, 1, -1, 1, 0, 0, 0, -1, 0, -1, 1, 1, -1, 1, 1, 0, 1, 1, 0, -1, -1, 0;
    0, 0, 1, -1, 1, 0, 0, 0, -1, 0, -1, 0, 1, -1, 1, 1, 0, 1, 0, 1, 1, 0, -1, -1;
    0, 1, -1, 1, 0, 0, 0, -1, 0, -1, 0, 0, -1, 1, 1, 0, 1, 1, -1, 0, 1, 1, 0, -1;
    1, -1, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 1, 0, 1, 1, -1, -1, -1, 0, 1, 1, 0]

theorem W14_ent : ∀ p : Fin 24 × Fin 24,
    W14 p.1 p.2 = -1 ∨ W14 p.1 p.2 = 0 ∨ W14 p.1 p.2 = 1 := by
  decide +kernel

theorem W14_skew : W14.transpose = -W14 := by decide +kernel

theorem W14_gram : W14 * W14.transpose = ((14 : ℕ) : ℤ) • 1 := by decide +kernel

theorem W14_ok : ∃ A : Matrix (Fin 24) (Fin 24) ℤ, IsWeighingMatrix 14 A ∧ A.transpose = -A :=
  ⟨W14, ⟨fun i j => W14_ent (i, j), W14_gram⟩, W14_skew⟩

def W15 : Matrix (Fin 24) (Fin 24) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1;
    0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 1, 1, 0, 1, -1, -1, 1, 1, 0, 1, -1, -1, 1;
    0, 0, 0, 0, 0, 0, 1, 1, 0, 1, -1, -1, 1, 1, 0, 1, -1, -1, 1, 1, 0, 1, -1, -1;
    0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 1, -1, 1, -1, 1, 0, 1, -1, 1, -1, 1, 0, 1, -1;
    0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 0, 1, 1, -1, -1, 1, 0, 1, 1, -1, -1, 1, 0, 1;
    0, 0, 0, 0, 0, 0, 1, 1, -1, -1, 1, 0, 1, 1, -1, -1, 1, 0, 1, 1, -1, -1, 1, 0;
    0, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1, -1;
    -1, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 1, -1, 0, -1, 1, 1, -1;
    -1, -1, 0, -1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, -1, -1, -1, -1, 0, -1, 1, 1;
    -1, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 1, -1, -1, 1, -1, 0, -1, 1;
    -1, 1, 1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 0, 1, -1, 1, 1, -1, 0, -1;
    -1, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, 1, 0, -1, -1, 1, 1, -1, 0;
    0, -1, -1, -1, -1, -1, 0, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1;
    -1, 0, -1, 1, 1, -1, -1, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 1;
    -1, -1, 0, -1, 1, 1, -1, -1, 0, -1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, -1, -1;
    -1, 1, -1, 0, -1, 1, -1, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 1, -1;
    -1, 1, 1, -1, 0, -1, -1, 1, 1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 0, 1;
    -1, -1, 1, 1, -1, 0, -1, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, 1, 0;
    0, -1, -1, -1, -1, -1, 0, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0;
    -1, 0, -1, 1, 1, -1, 1, 0, 1, -1, -1, 1, -1, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0;
    -1, -1, 0, -1, 1, 1, 1, 1, 0, 1, -1, -1, -1, -1, 0, -1, 1, 1, 0, 0, 0, 0, 0, 0;
    -1, 1, -1, 0, -1, 1, 1, -1, 1, 0, 1, -1, -1, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0;
    -1, 1, 1, -1, 0, -1, 1, -1, -1, 1, 0, 1, -1, 1, 1, -1, 0, -1, 0, 0, 0, 0, 0, 0;
    -1, -1, 1, 1, -1, 0, 1, 1, -1, -1, 1, 0, -1, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0]

theorem W15_ent : ∀ p : Fin 24 × Fin 24,
    W15 p.1 p.2 = -1 ∨ W15 p.1 p.2 = 0 ∨ W15 p.1 p.2 = 1 := by
  decide +kernel

theorem W15_skew : W15.transpose = -W15 := by decide +kernel

theorem W15_gram : W15 * W15.transpose = ((15 : ℕ) : ℤ) • 1 := by decide +kernel

theorem W15_ok : ∃ A : Matrix (Fin 24) (Fin 24) ℤ, IsWeighingMatrix 15 A ∧ A.transpose = -A :=
  ⟨W15, ⟨fun i j => W15_ent (i, j), W15_gram⟩, W15_skew⟩

end OMA.WMR1H2R2H1

theorem OMA.solution : OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R2.H1 := by
  intro k hk
  have h12 : ∀ j < 12, j ≠ 7 → ∃ A : Matrix (Fin 12) (Fin 12) ℤ,
      WeighingMatrix.IsWeighingMatrix j A ∧ A.transpose = -A := by
    intro j hj h7
    interval_cases j
    · exact ⟨0, WeighingMatrix.isWeighingMatrix_zero 12, by simp⟩
    · exact OMA.WMR1H2R2H1.M1_ok
    · exact OMA.WMR1H2R2H1.M2_ok
    · exact OMA.WMR1H2R2H1.M3_ok
    · exact OMA.WMR1H2R2H1.M4_ok
    · exact OMA.WMR1H2R2H1.M5_ok
    · exact OMA.WMR1H2R2H1.M6_ok
    · exact absurd rfl h7
    · exact OMA.WMR1H2R2H1.M8_ok
    · exact OMA.WMR1H2R2H1.M9_ok
    · exact OMA.WMR1H2R2H1.M10_ok
    · exact OMA.WMR1H2R2H1.M11_ok
  by_cases h14 : k = 14
  · subst h14
    exact OMA.WMR1H2R2H1.W14_ok
  by_cases h15 : k = 15
  · subst h15
    exact OMA.WMR1H2R2H1.W15_ok
  obtain ⟨j, hj, h7, hk'⟩ : ∃ j, j < 12 ∧ j ≠ 7 ∧ (k = j + j ∨ k = j + j + 1) :=
    ⟨k / 2, by omega, by omega, by omega⟩
  rcases hk' with rfl | rfl
  · exact OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R2.evenLift (h12 j hj h7)
  · exact OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R2.oddLift (h12 j hj h7)
