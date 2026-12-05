module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaun Fallat, Himanshu Gupta, Jephian C.-H.
   Lin, "Inverse Eigenvalue Problem for Laplacian Matrices of a Graph", arXiv:2411.00292,
   https://arxiv.org/abs/2411.00292, DOI: https://doi.org/10.1137/24m1714472. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Path $M_2$ Tridiagonal Matrix, Determinants, and Inverse Row Sums

This module formalizes the $k \times k$ real symmetric tridiagonal matrix $A_k$ with main
diagonal `4` and superdiagonal and subdiagonal entries `1` (the matrix $M_2 = A_m$ of the path
graph $P_{m+1}$), its determinant sequence $d_k = \det A_k$, and the explicit cofactor, row-sum,
and total-sum identities for $A_m^{-1}$.

## Main declarations

- `pathM2Matrix`, `pathM2Matrix_eq_tridiagonalMatrix`, `pathM2Matrix_def`, `pathM2Matrix_apply`:
  the `k × k` real symmetric tridiagonal matrix with diagonal `4` and off-diagonal adjacent
  entries `1`.
- `isSymm_pathM2Matrix`, `posDef_pathM2Matrix`, `isUnit_pathM2Matrix`: symmetry, positive
  definiteness, and invertibility of `pathM2Matrix k`.
- `pathM2Det`, `pathM2Det_def`, `pathM2Det_zero`, `pathM2Det_one`, `pathM2Det_add_two`:
  determinant sequence `d_k` and its three-term recurrence.
- `pathM2Det_eq_closed`, `pathM2Det_pos`, `mul_pathM2Det_le_succ`, `three_mul_pathM2Det_lt_succ`,
  `tendsto_pathM2Det_succ_div`: closed form, positivity, exponential growth inequalities, and
  asymptotic ratio limit `2 + √3`.
- `det_pathM2Matrix_submatrix_succAbove`: cofactor minor formula for deleting row `i` and column
  `j` of `pathM2Matrix (m + 1)`.
- `sum_inv_pathM2Matrix_row`, `sum_inv_pathM2Matrix_row_pos`, `sum_inv_pathM2Matrix_entries`:
  closed-form row sums, strict row-sum positivity, and total entry sum of `(pathM2Matrix m)⁻¹`.

## Source correspondence

Corresponds to `IEPL.tex` (`arXiv:2411.00292`):
- `\label{eq:am}`: `pathM2Matrix`, `isSymm_pathM2Matrix`, `posDef_pathM2Matrix`,
  `isUnit_pathM2Matrix`.
- `\label{lem:amdet}`: `pathM2Det`, `pathM2Det_zero`, `pathM2Det_one`, `pathM2Det_add_two`,
  `pathM2Det_eq_closed`, `pathM2Det_pos`, `mul_pathM2Det_le_succ`, `three_mul_pathM2Det_lt_succ`,
  `tendsto_pathM2Det_succ_div`.
- `\label{lem:pathm2inv}`: `det_pathM2Matrix_submatrix_succAbove`, `sum_inv_pathM2Matrix_row`,
  `sum_inv_pathM2Matrix_row_pos`, `sum_inv_pathM2Matrix_entries`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2411_00292

open Filter Finset Matrix
open scoped Topology

/-! ### The tridiagonal matrix `pathM2Matrix` and its definiteness -/

/-- The `k × k` real symmetric tridiagonal matrix `A_k` with diagonal entries `4`, superdiagonal
and subdiagonal entries `1` (`|i - j| = 1`), and `0` elsewhere. -/
def pathM2Matrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.tridiagonalMatrix (fun _ ↦ 1) (fun _ ↦ 4) (fun _ ↦ 1) k

/-- `pathM2Matrix k` is `Matrix.tridiagonalMatrix (fun _ ↦ 1) (fun _ ↦ 4) (fun _ ↦ 1) k`. -/
theorem pathM2Matrix_eq_tridiagonalMatrix (k : ℕ) :
    pathM2Matrix k = Matrix.tridiagonalMatrix (fun _ ↦ 1) (fun _ ↦ 4) (fun _ ↦ 1) k := by
  rfl

/-- Entrywise evaluation of `pathM2Matrix`. -/
@[simp, grind =]
theorem pathM2Matrix_apply {k : ℕ} (i j : Fin k) :
    pathM2Matrix k i j =
      if i = j then 4 else if (i : ℤ) - (j : ℤ) = 1 ∨ (j : ℤ) - (i : ℤ) = 1 then 1 else 0 := by
  rw [pathM2Matrix_eq_tridiagonalMatrix, Matrix.tridiagonalMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (i : ℕ) ≠ j := Fin.val_ne_of_ne hij
    simp only [hij, hne, ↓reduceIte]
    by_cases h1 : (i : ℕ) + 1 = j
    · simp [h1, (by omega : (j : ℤ) - (i : ℤ) = 1)]
    · by_cases h2 : (i : ℕ) = (j : ℕ) + 1
      · simp [h2]
      · have h3 : ¬((i : ℤ) - (j : ℤ) = 1 ∨ (j : ℤ) - (i : ℤ) = 1) := by omega
        simp [h1, h2, h3]

/-- Definitional equation for `pathM2Matrix`. -/
theorem pathM2Matrix_def (k : ℕ) :
    pathM2Matrix k = of fun i j : Fin k ↦
      if i = j then 4 else if (i : ℤ) - (j : ℤ) = 1 ∨ (j : ℤ) - (i : ℤ) = 1 then 1 else 0 := by
  rw [pathM2Matrix_eq_tridiagonalMatrix, Matrix.tridiagonalMatrix_def]
  ext i j
  have h := pathM2Matrix_apply i j
  rwa [pathM2Matrix_eq_tridiagonalMatrix, Matrix.tridiagonalMatrix_apply] at h

private lemma pathM2Matrix_apply_eq_add {k : ℕ} (i j : Fin k) :
    pathM2Matrix k i j =
      (if i = j then (4 : ℝ) else 0) + (if (i : ℕ) + 1 = j then (1 : ℝ) else 0) +
        (if (j : ℕ) + 1 = i then (1 : ℝ) else 0) := by
  rw [pathM2Matrix_apply]
  by_cases h1 : i = j <;> by_cases h2 : (i : ℕ) + 1 = j <;> by_cases h3 : (j : ℕ) + 1 = i
  · exfalso; rw [h1] at h2; omega
  · exfalso; rw [h1] at h2; omega
  · exfalso; rw [h1] at h3; omega
  · simp [h1]
  · exfalso; omega
  · have h4 : (i : ℤ) - (j : ℤ) = 1 ∨ (j : ℤ) - (i : ℤ) = 1 := Or.inr (by omega)
    simp [h1, h2, h3, h4]
  · have h4 : (i : ℤ) - (j : ℤ) = 1 ∨ (j : ℤ) - (i : ℤ) = 1 := Or.inl (by omega)
    simp [h1, h2, h3, h4]
  · have h4 : ¬((i : ℤ) - (j : ℤ) = 1 ∨ (j : ℤ) - (i : ℤ) = 1) := by omega
    simp [h1, h2, h3, h4]

private lemma pathM2Matrix_apply_eq_zero {k : ℕ} {i j : Fin k}
    (hne : (i : ℕ) ≠ j) (h1 : (i : ℕ) + 1 ≠ j) (h2 : (j : ℕ) + 1 ≠ i) :
    pathM2Matrix k i j = 0 := by
  rw [pathM2Matrix_apply, ite_eq_right (by simpa [Fin.ext_iff]), ite_eq_right (by omega)]

private lemma pathM2Matrix_apply_eq_one {k : ℕ} {i j : Fin k}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    pathM2Matrix k i j = 1 := by
  rw [pathM2Matrix_apply, ite_eq_right (by simp [Fin.ext_iff]; omega), ite_eq_left (by omega)]

/-- The matrix `pathM2Matrix k` is symmetric (`A_kᵀ = A_k`). -/
theorem isSymm_pathM2Matrix (k : ℕ) : (pathM2Matrix k).IsSymm := by
  rw [IsSymm, pathM2Matrix_eq_tridiagonalMatrix, Matrix.tridiagonalMatrix_transpose]

private lemma pathM2Matrix_dotProduct_mulVec {m : ℕ} (x : Fin (m + 1) → ℝ) :
    x ⬝ᵥ (pathM2Matrix (m + 1) *ᵥ x) =
      2 * ∑ i : Fin (m + 1), x i ^ 2 + x 0 ^ 2 + x (Fin.last m) ^ 2 +
        ∑ i : Fin m, (x i.castSucc + x i.succ) ^ 2 := by
  have hsplit : x ⬝ᵥ (pathM2Matrix (m + 1) *ᵥ x) =
      (∑ i : Fin (m + 1), 4 * x i ^ 2) +
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if (i : ℕ) + 1 = j then x i * x j else 0) +
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if (j : ℕ) + 1 = i then x i * x j else 0) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiag : 4 * x i ^ 2 = ∑ j : Fin (m + 1), if i = j then x i * (4 * x j) else 0 := by
      rw [Finset.sum_ite_eq Finset.univ i (fun j ↦ x i * (4 * x j))]
      simp [sq]; ring
    rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pathM2Matrix_apply_eq_add]
    split_ifs <;> ring
  have hsup : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if (i : ℕ) + 1 = j then x i * x j else 0) =
      ∑ i : Fin m, x i.castSucc * x i.succ := by
    rw [Fin.sum_univ_castSucc]
    have hlast : (∑ j : Fin (m + 1),
        if (Fin.last m : ℕ) + 1 = j then x (Fin.last m) * x j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [ite_eq_right]; intro h; exact absurd h (Nat.ne_of_gt (by simp [j.isLt]))
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i.succ]
    · simp [Fin.val_castSucc, Fin.val_succ]
    · intro j _ hj
      rw [ite_eq_right]; intro heq; apply hj; ext; simp [Fin.val_castSucc, Fin.val_succ] at *; omega
    · intro hmem; exact absurd (Finset.mem_univ i.succ) hmem
  have hsub : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if (j : ℕ) + 1 = i then x i * x j else 0) =
      ∑ i : Fin m, x i.castSucc * x i.succ := by
    rw [Finset.sum_comm]
    refine Eq.trans ?_ hsup
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [mul_comm]
  have hsq : ∑ i : Fin m, (x i.castSucc + x i.succ) ^ 2 =
      (∑ i : Fin m, x i.castSucc ^ 2) + (∑ i : Fin m, x i.succ ^ 2) +
        2 * ∑ i : Fin m, x i.castSucc * x i.succ := by
    have hstep : ∑ i : Fin m, (x i.castSucc + x i.succ) ^ 2 =
        ∑ i : Fin m, (x i.castSucc ^ 2 + x i.succ ^ 2 + 2 * (x i.castSucc * x i.succ)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hstep, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcast : (∑ i : Fin m, x i.castSucc ^ 2) + x (Fin.last m) ^ 2 =
      ∑ i : Fin (m + 1), x i ^ 2 := by
    rw [Fin.sum_univ_castSucc]
  have hsucc : x 0 ^ 2 + ∑ i : Fin m, x i.succ ^ 2 = ∑ i : Fin (m + 1), x i ^ 2 := by
    rw [Fin.sum_univ_succ]
  have h4sum : (∑ i : Fin (m + 1), 4 * x i ^ 2) = 4 * ∑ i : Fin (m + 1), x i ^ 2 := by
    rw [Finset.mul_sum]
  rw [hsplit, h4sum, hsup, hsub]
  linarith [hsq, hcast, hsucc]

/-- The matrix `pathM2Matrix k` is positive definite for every `k : ℕ`. -/
theorem posDef_pathM2Matrix (k : ℕ) : (pathM2Matrix k).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (isSymm_pathM2Matrix k)) ?_
  intro x hx
  cases k with
  | zero => exact absurd (Subsingleton.elim x 0) hx
  | succ m =>
    rw [star_trivial, pathM2Matrix_dotProduct_mulVec]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    have hsum_pos : 0 < ∑ i : Fin (m + 1), x i ^ 2 := by
      refine Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i)) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      exact sq_pos_of_ne_zero hi₀
    have hpair : 0 ≤ ∑ i : Fin m, (x i.castSucc + x i.succ) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    nlinarith [sq_nonneg (x 0), sq_nonneg (x (Fin.last m))]

/-- The matrix `pathM2Matrix k` is invertible (a unit in `Matrix (Fin k) (Fin k) ℝ`). -/
theorem isUnit_pathM2Matrix (k : ℕ) : IsUnit (pathM2Matrix k) :=
  (posDef_pathM2Matrix k).isUnit

/-! ### Determinant sequence `pathM2Det` and recurrence (`lem:amdet`) -/

/-- The determinant `d_k = det (pathM2Matrix k)`. -/
noncomputable def pathM2Det (k : ℕ) : ℝ :=
  (pathM2Matrix k).det

/-- Definitional equation for `pathM2Det`. -/
theorem pathM2Det_def (k : ℕ) : pathM2Det k = (pathM2Matrix k).det := by rfl

/-- Base case `d_0 = 1`. -/
@[simp]
theorem pathM2Det_zero : pathM2Det 0 = 1 := by
  rw [pathM2Det_def, pathM2Matrix_eq_tridiagonalMatrix, Matrix.det_tridiagonalMatrix_zero]

/-- Base case `d_1 = 4`. -/
@[simp]
theorem pathM2Det_one : pathM2Det 1 = 4 := by
  rw [pathM2Det_def, pathM2Matrix_eq_tridiagonalMatrix, Matrix.det_tridiagonalMatrix_one]

/-- Three-term recurrence `d_{k+2} = 4 d_{k+1} - d_k` for `pathM2Det`. -/
theorem pathM2Det_add_two (k : ℕ) :
    pathM2Det (k + 2) = 4 * pathM2Det (k + 1) - pathM2Det k := by
  simp only [pathM2Det_def, pathM2Matrix_eq_tridiagonalMatrix,
    Matrix.det_tridiagonalMatrix_add_two, one_mul]

/-- Closed-form Binet formula for `pathM2Det`:
`d_k = ((3 + 2√3)/6) (2 + √3)^k + ((3 - 2√3)/6) (2 - √3)^k`. -/
theorem pathM2Det_eq_closed (k : ℕ) :
    pathM2Det k =
      ((3 + 2 * Real.sqrt 3) / 6) * (2 + Real.sqrt 3) ^ k +
        ((3 - 2 * Real.sqrt 3) / 6) * (2 - Real.sqrt 3) ^ k := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hα : (2 + Real.sqrt 3) ^ 2 = 4 * (2 + Real.sqrt 3) - 1 := by
    calc
      (2 + Real.sqrt 3) ^ 2 = 4 + 4 * Real.sqrt 3 + Real.sqrt 3 ^ 2 := by ring
      _ = 4 * (2 + Real.sqrt 3) - 1 := by rw [hsq]; ring
  have hβ : (2 - Real.sqrt 3) ^ 2 = 4 * (2 - Real.sqrt 3) - 1 := by
    calc
      (2 - Real.sqrt 3) ^ 2 = 4 - 4 * Real.sqrt 3 + Real.sqrt 3 ^ 2 := by ring
      _ = 4 * (2 - Real.sqrt 3) - 1 := by rw [hsq]; ring
  induction k using Nat.twoStepInduction with
  | zero => simp; ring
  | one =>
    rw [pathM2Det_one]
    calc
      (4 : ℝ) = ((3 + 2 * Real.sqrt 3) / 6) * (2 + Real.sqrt 3) ^ 1 +
          ((3 - 2 * Real.sqrt 3) / 6) * (2 - Real.sqrt 3) ^ 1 := by
        have h : ((3 + 2 * Real.sqrt 3) / 6) * (2 + Real.sqrt 3) +
            ((3 - 2 * Real.sqrt 3) / 6) * (2 - Real.sqrt 3) =
            (12 + 4 * Real.sqrt 3 ^ 2) / 6 := by ring
        rw [pow_one, pow_one, h, hsq]; norm_num
  | more n ih0 ih1 =>
    rw [pathM2Det_add_two, ih0, ih1]
    calc
      4 * (((3 + 2 * Real.sqrt 3) / 6) * (2 + Real.sqrt 3) ^ (n + 1) +
            ((3 - 2 * Real.sqrt 3) / 6) * (2 - Real.sqrt 3) ^ (n + 1)) -
          (((3 + 2 * Real.sqrt 3) / 6) * (2 + Real.sqrt 3) ^ n +
            ((3 - 2 * Real.sqrt 3) / 6) * (2 - Real.sqrt 3) ^ n)
        = ((3 + 2 * Real.sqrt 3) / 6) * (2 + Real.sqrt 3) ^ n * (4 * (2 + Real.sqrt 3) - 1) +
            ((3 - 2 * Real.sqrt 3) / 6) * (2 - Real.sqrt 3) ^ n * (4 * (2 - Real.sqrt 3) - 1) := by
          ring
      _ = ((3 + 2 * Real.sqrt 3) / 6) * (2 + Real.sqrt 3) ^ (n + 2) +
            ((3 - 2 * Real.sqrt 3) / 6) * (2 - Real.sqrt 3) ^ (n + 2) := by
          rw [← hα, ← hβ, pow_add, pow_add]; ring

private lemma one_lt_sqrt_three : (1 : ℝ) < Real.sqrt 3 := by
  nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private lemma sqrt_three_lt_two : Real.sqrt 3 < 2 := by
  nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private lemma pathM2Det_succ_sub_mul (k : ℕ) :
    pathM2Det (k + 1) - (2 + Real.sqrt 3) * pathM2Det k = (2 - Real.sqrt 3) ^ (k + 1) := by
  rw [pathM2Det_eq_closed (k + 1), pathM2Det_eq_closed k]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcoeff : ((3 - 2 * Real.sqrt 3) / 6) * ((2 - Real.sqrt 3) - (2 + Real.sqrt 3)) =
      2 - Real.sqrt 3 := by
    have h1 : ((3 - 2 * Real.sqrt 3) / 6) * ((2 - Real.sqrt 3) - (2 + Real.sqrt 3)) =
        (4 * Real.sqrt 3 ^ 2 - 6 * Real.sqrt 3) / 6 := by ring
    rw [h1, hsq]; ring
  calc
    ((3 + 2 * Real.sqrt 3) / 6) * (2 + Real.sqrt 3) ^ (k + 1) +
        ((3 - 2 * Real.sqrt 3) / 6) * (2 - Real.sqrt 3) ^ (k + 1) -
      (2 + Real.sqrt 3) * (((3 + 2 * Real.sqrt 3) / 6) * (2 + Real.sqrt 3) ^ k +
        ((3 - 2 * Real.sqrt 3) / 6) * (2 - Real.sqrt 3) ^ k)
      = (((3 - 2 * Real.sqrt 3) / 6) * ((2 - Real.sqrt 3) - (2 + Real.sqrt 3))) *
          (2 - Real.sqrt 3) ^ k := by ring
    _ = (2 - Real.sqrt 3) * (2 - Real.sqrt 3) ^ k := by rw [hcoeff]
    _ = (2 - Real.sqrt 3) ^ (k + 1) := by rw [pow_succ']

/-- Strict positivity `0 < pathM2Det k` for every `k : ℕ`. -/
theorem pathM2Det_pos (k : ℕ) : 0 < pathM2Det k :=
  (posDef_pathM2Matrix k).det_pos

/-- Exponential growth lower bound `(2 + √3) * d_k ≤ d_{k+1}` for all `k : ℕ`. -/
theorem mul_pathM2Det_le_succ (k : ℕ) :
    (2 + Real.sqrt 3) * pathM2Det k ≤ pathM2Det (k + 1) := by
  have hpos : 0 < (2 - Real.sqrt 3) ^ (k + 1) := pow_pos (by linarith [sqrt_three_lt_two]) _
  linarith [pathM2Det_succ_sub_mul k]

/-- Strict factor-3 growth bound `3 * d_k < d_{k+1}` for all `k : ℕ`. -/
theorem three_mul_pathM2Det_lt_succ (k : ℕ) :
    3 * pathM2Det k < pathM2Det (k + 1) := by
  have h1 : 3 * pathM2Det k < (2 + Real.sqrt 3) * pathM2Det k := by
    nlinarith [one_lt_sqrt_three, pathM2Det_pos k]
  exact h1.trans_le (mul_pathM2Det_le_succ k)

private lemma one_le_pathM2Det (k : ℕ) : 1 ≤ pathM2Det k := by
  induction k with
  | zero => simp
  | succ k ih => linarith [three_mul_pathM2Det_lt_succ k]

private lemma pathM2Det_mono {a b : ℕ} (h : a ≤ b) : pathM2Det a ≤ pathM2Det b := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · have h1 := ih (Nat.lt_succ_iff.mp hlt)
      have h2 := three_mul_pathM2Det_lt_succ b
      linarith [pathM2Det_pos b]

/-- Asymptotic ratio limit `d_{k+1} / d_k → 2 + √3` as `k → ∞`. -/
theorem tendsto_pathM2Det_succ_div :
    Tendsto (fun k ↦ pathM2Det (k + 1) / pathM2Det k) atTop (𝓝 (2 + Real.sqrt 3)) := by
  have hpow : Tendsto (fun k ↦ (2 - Real.sqrt 3) ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [sqrt_three_lt_two])
      (by linarith [one_lt_sqrt_three])).comp (tendsto_add_atTop_nat 1)
  have herr : Tendsto (fun k ↦ (2 - Real.sqrt 3) ^ (k + 1) / pathM2Det k) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow ?_ ?_
    · intro k
      exact div_nonneg (pow_nonneg (by linarith [sqrt_three_lt_two]) _) (pathM2Det_pos k).le
    · intro k
      exact div_le_self (pow_nonneg (by linarith [sqrt_three_lt_two]) _) (one_le_pathM2Det k)
  have heq : (fun k ↦ pathM2Det (k + 1) / pathM2Det k) =
      fun k ↦ (2 + Real.sqrt 3) + (2 - Real.sqrt 3) ^ (k + 1) / pathM2Det k := by
    ext k
    have hne : pathM2Det k ≠ 0 := (pathM2Det_pos k).ne'
    have hsub := pathM2Det_succ_sub_mul k
    field_simp
    linarith
  rw [heq]
  simpa using tendsto_const_nhds.add herr

/-! ### Cofactor minor formula, inverse row sums, and total entry sum (`lem:pathm2inv`) -/

private lemma det_pathM2Matrix_submatrix_succAbove_of_le {m : ℕ} {i j : Fin (m + 1)}
    (hij : i ≤ j) :
    ((pathM2Matrix (m + 1)).submatrix i.succAbove j.succAbove).det =
      pathM2Det i * pathM2Det (m - j) := by
  let B : Matrix (Fin m) (Fin m) ℝ := (pathM2Matrix (m + 1)).submatrix i.succAbove j.succAbove
  let b : Fin m → Fin 3 := fun r ↦ if (r : ℕ) < i then 0 else if (r : ℕ) < j then 1 else 2
  have hb : B.BlockTriangular b := by
    intro r s hrs
    have hrs' :
        ((r : ℕ) ≥ i ∧ (s : ℕ) < i) ∨ ((r : ℕ) ≥ j ∧ (s : ℕ) < j) := by
      dsimp [b] at hrs
      by_cases hr1 : (r : ℕ) < i <;> by_cases hr2 : (r : ℕ) < j <;>
        by_cases hs1 : (s : ℕ) < i <;> by_cases hs2 : (s : ℕ) < j <;>
        simp [hr1, hr2, hs1, hs2] at hrs <;> omega
    have hi_le_j : (i : ℕ) ≤ j := hij
    rcases hrs' with ⟨hri, hsi⟩ | ⟨hrj, hsj⟩
    · have hr_eq : i.succAbove r = r.succ :=
        Fin.succAbove_of_le_castSucc i r (by simpa [Fin.le_def] using hri)
      have hs_eq : j.succAbove s = s.castSucc :=
        Fin.succAbove_of_castSucc_lt j s (by simpa [Fin.lt_def] using (by omega : (s : ℕ) < j))
      simp only [B, submatrix_apply, hr_eq, hs_eq]
      exact pathM2Matrix_apply_eq_zero (by simp [Fin.val_succ]; omega)
        (by simp [Fin.val_succ]; omega) (by simp [Fin.val_succ]; omega)
    · have hr_eq : i.succAbove r = r.succ :=
        Fin.succAbove_of_le_castSucc i r (by simpa [Fin.le_def] using (by omega : (i : ℕ) ≤ r))
      have hs_eq : j.succAbove s = s.castSucc :=
        Fin.succAbove_of_castSucc_lt j s (by simpa [Fin.lt_def] using hsj)
      simp only [B, submatrix_apply, hr_eq, hs_eq]
      exact pathM2Matrix_apply_eq_zero (by simp [Fin.val_succ]; omega)
        (by simp [Fin.val_succ]; omega) (by simp [Fin.val_succ]; omega)
  rw [show ((pathM2Matrix (m + 1)).submatrix i.succAbove j.succAbove).det = B.det from rfl,
    hb.det_fintype, Fin.prod_univ_three]
  have hb0_iff : ∀ r : Fin m, b r = 0 ↔ (r : ℕ) < i := fun r ↦ by
    dsimp [b]; by_cases h1 : (r : ℕ) < i <;> by_cases h2 : (r : ℕ) < j <;> simp [h1, h2]
  have hb1_iff : ∀ r : Fin m, b r = 1 ↔ (i : ℕ) ≤ r ∧ (r : ℕ) < j := fun r ↦ by
    dsimp [b]; by_cases h1 : (r : ℕ) < i <;> by_cases h2 : (r : ℕ) < j <;> simp [h1, h2]
    omega
  have hb2_iff : ∀ r : Fin m, b r = 2 ↔ (j : ℕ) ≤ r := fun r ↦ by
    dsimp [b]; by_cases h1 : (r : ℕ) < i <;> by_cases h2 : (r : ℕ) < j <;> simp [h1, h2]
    all_goals omega
  have hdet0 : (B.toSquareBlock b 0).det = pathM2Det i := by
    let e0 : {r : Fin m // b r = 0} ≃ Fin (i : ℕ) :=
      { toFun := fun r ↦ ⟨r.1, (hb0_iff r.1).mp r.2⟩
        invFun := fun t ↦ ⟨⟨t, by omega⟩, (hb0_iff _).mpr t.isLt⟩
        left_inv := fun r ↦ by ext; rfl
        right_inv := fun t ↦ by ext; rfl }
    rw [← det_reindex_self e0, pathM2Det_def]
    congr 1
    ext r s
    have hri : ((e0.symm r).1 : ℕ) < i := r.isLt
    have hsi : ((e0.symm s).1 : ℕ) < i := s.isLt
    have hr_eq : i.succAbove (e0.symm r).1 = ⟨r, by omega⟩ := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using hri)]
      rfl
    have hs_eq : j.succAbove (e0.symm s).1 = ⟨s, by omega⟩ := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using (lt_of_lt_of_le hsi hij))]
      rfl
    simp only [reindex_apply, submatrix_apply, toSquareBlock_def, of_apply, B, hr_eq, hs_eq,
      pathM2Matrix_apply, Fin.ext_iff]
  have hdet1 : (B.toSquareBlock b 1).det = 1 := by
    have hup : (B.toSquareBlock b 1).IsUpperTriangular := by
      intro r s hsr
      have hr := (hb1_iff r.1).mp r.2
      have hs := (hb1_iff s.1).mp s.2
      have hlt : (s.1 : ℕ) < r.1 := hsr
      have hr_eq : i.succAbove r.1 = r.1.succ :=
        Fin.succAbove_of_le_castSucc i r.1 (by simpa [Fin.le_def] using hr.1)
      have hs_eq : j.succAbove s.1 = s.1.castSucc :=
        Fin.succAbove_of_castSucc_lt j s.1 (by simpa [Fin.lt_def] using hs.2)
      simp only [toSquareBlock_def, of_apply, B, submatrix_apply, hr_eq, hs_eq]
      exact pathM2Matrix_apply_eq_zero (by simp [Fin.val_succ]; omega)
        (by simp [Fin.val_succ]; omega) (by simp [Fin.val_succ]; omega)
    rw [det_of_isUpperTriangular hup]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    have hr := (hb1_iff r.1).mp r.2
    have hr_eq : i.succAbove r.1 = r.1.succ :=
      Fin.succAbove_of_le_castSucc i r.1 (by simpa [Fin.le_def] using hr.1)
    have hs_eq : j.succAbove r.1 = r.1.castSucc :=
      Fin.succAbove_of_castSucc_lt j r.1 (by simpa [Fin.lt_def] using hr.2)
    simp only [toSquareBlock_def, of_apply, B, submatrix_apply, hr_eq, hs_eq]
    exact pathM2Matrix_apply_eq_one (Or.inr (by simp [Fin.val_succ]))
  have hdet2 : (B.toSquareBlock b 2).det = pathM2Det (m - j) := by
    let e2 : {r : Fin m // b r = 2} ≃ Fin (m - (j : ℕ)) :=
      { toFun := fun r ↦ ⟨r.1 - j, by have := (hb2_iff r.1).mp r.2; omega⟩
        invFun := fun t ↦ ⟨⟨t + j, by omega⟩, (hb2_iff _).mpr (by simp)⟩
        left_inv := fun r ↦ by
          ext; have := (hb2_iff r.1).mp r.2; dsimp; omega
        right_inv := fun t ↦ by ext; dsimp; omega }
    rw [← det_reindex_self e2, pathM2Det_def]
    congr 1
    ext r s
    have hrj : (j : ℕ) ≤ (e2.symm r).1 := (hb2_iff _).mp (e2.symm r).2
    have hsj : (j : ℕ) ≤ (e2.symm s).1 := (hb2_iff _).mp (e2.symm s).2
    have hi_le_j : (i : ℕ) ≤ j := hij
    have hr_eq : i.succAbove (e2.symm r).1 = ⟨r + j + 1, by omega⟩ := by
      have hle : i ≤ (e2.symm r).1.castSucc :=
        Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega)
      rw [Fin.succAbove_of_le_castSucc i _ hle]
      ext; simp [e2]
    have hs_eq : j.succAbove (e2.symm s).1 = ⟨s + j + 1, by omega⟩ := by
      rw [Fin.succAbove_of_le_castSucc j _ (by simpa [Fin.le_def] using hsj)]
      ext; simp [e2]
    have hsub_eq : ((⟨r + j + 1, by omega⟩ : Fin (m + 1)) = ⟨s + j + 1, by omega⟩) ↔ r = s := by
      simp [Fin.ext_iff]
    have hdiff_eq :
        ((((⟨r + j + 1, by omega⟩ : Fin (m + 1)) : ℤ) -
          (⟨s + j + 1, by omega⟩ : Fin (m + 1)) = 1 ∨
          ((⟨s + j + 1, by omega⟩ : Fin (m + 1)) : ℤ) -
          (⟨r + j + 1, by omega⟩ : Fin (m + 1)) = 1)) ↔
          ((r : ℤ) - s = 1 ∨ (s : ℤ) - r = 1) := by
      simp only; omega
    simp only [reindex_apply, submatrix_apply, toSquareBlock_def, of_apply, B, hr_eq, hs_eq,
      pathM2Matrix_apply]
    simp only [hsub_eq, hdiff_eq]
  rw [hdet0, hdet1, hdet2, mul_one]

/-- Minor determinant formula for deleting row `i` and column `j` of `pathM2Matrix (m + 1)`.
-/
theorem det_pathM2Matrix_submatrix_succAbove {m : ℕ} (i j : Fin (m + 1)) :
    ((pathM2Matrix (m + 1)).submatrix i.succAbove j.succAbove).det =
      if i ≤ j then pathM2Det i * pathM2Det (m - j) else pathM2Det j * pathM2Det (m - i) := by
  by_cases hij : i ≤ j
  · rw [ite_eq_left hij, det_pathM2Matrix_submatrix_succAbove_of_le hij]
  · have hji : j ≤ i := le_of_not_ge hij
    have htr : ((pathM2Matrix (m + 1)).submatrix i.succAbove j.succAbove)ᵀ =
        (pathM2Matrix (m + 1)).submatrix j.succAbove i.succAbove := by
      rw [transpose_submatrix, (isSymm_pathM2Matrix (m + 1)).eq]
    rw [← det_transpose, htr, det_pathM2Matrix_submatrix_succAbove_of_le hji, ite_eq_right]
    exact fun h ↦ absurd h hij

private noncomputable def rowSumTarget (m : ℕ) (i : Fin m) : ℝ :=
  (1 / 6 : ℝ) *
    (1 + (-1 : ℝ) ^ ((i : ℕ) + 2) * (pathM2Det (m - 1 - i) / pathM2Det m) +
      (-1 : ℝ) ^ (m - 1 - (i : ℕ)) * (pathM2Det i / pathM2Det m))

private lemma pathM2Matrix_mulVec_rowSumTarget (m : ℕ) :
    pathM2Matrix m *ᵥ rowSumTarget m = fun _ ↦ 1 := by
  ext r
  have hsplit : (pathM2Matrix m *ᵥ rowSumTarget m) r =
      4 * rowSumTarget m r +
        (∑ s : Fin m, if (r : ℕ) + 1 = s then rowSumTarget m s else 0) +
        (∑ s : Fin m, if (s : ℕ) + 1 = r then rowSumTarget m s else 0) := by
    simp only [mulVec, dotProduct]
    have h4 : 4 * rowSumTarget m r =
        ∑ s : Fin m, if r = s then 4 * rowSumTarget m s else 0 := by
      simp
    rw [h4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [pathM2Matrix_apply_eq_add]
    split_ifs <;> ring
  have hnext : (∑ s : Fin m, if (r : ℕ) + 1 = s then rowSumTarget m s else 0) =
      if hr : (r : ℕ) + 1 < m then rowSumTarget m ⟨r + 1, hr⟩ else 0 := by
    by_cases hr : (r : ℕ) + 1 < m
    · rw [dite_eq_left hr, Finset.sum_eq_single ⟨r + 1, hr⟩]
      · simp
      · intro s _ hs; rw [ite_eq_right]; intro h; apply hs; ext; exact h.symm
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [dite_eq_right hr]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [ite_eq_right]; intro h; exact hr (h ▸ s.isLt)
  have hprev : (∑ s : Fin m, if (s : ℕ) + 1 = r then rowSumTarget m s else 0) =
      if hr : 0 < (r : ℕ) then rowSumTarget m ⟨r - 1, by omega⟩ else 0 := by
    by_cases hr : 0 < (r : ℕ)
    · rw [dite_eq_left hr, Finset.sum_eq_single ⟨r - 1, by omega⟩]
      · simp [Nat.sub_add_cancel hr]
      · intro s _ hs; rw [ite_eq_right]; intro h; apply hs; ext; dsimp; omega
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [dite_eq_right hr]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [ite_eq_right]; omega
  rw [hsplit, hnext, hprev]
  have hd : pathM2Det m ≠ 0 := (pathM2Det_pos m).ne'
  by_cases hr0 : 0 < (r : ℕ) <;> by_cases hrm : (r : ℕ) + 1 < m
  · rw [dite_eq_left hrm, dite_eq_left hr0]
    set a := (r : ℕ) - 1
    set b := m - 1 - ((r : ℕ) + 1)
    have hrec_a := pathM2Det_add_two a
    have hrec_b := pathM2Det_add_two b
    simp only [rowSumTarget]
    rw [show (r : ℕ) - 1 = a from rfl, show (r : ℕ) = a + 1 by omega,
      show a + 1 + 1 = a + 2 by omega, show m - 1 - (a + 2) = b by omega,
      show m - 1 - (a + 1) = b + 1 by omega, show m - 1 - a = b + 2 by omega]
    have ha3 : (-1 : ℝ) ^ (a + 1 + 2) = -(-1 : ℝ) ^ (a + 2) := by
      rw [show a + 1 + 2 = (a + 2) + 1 by omega, pow_succ]; ring
    have ha4 : (-1 : ℝ) ^ (a + 2 + 2) = (-1 : ℝ) ^ (a + 2) := by
      rw [show a + 2 + 2 = (a + 2) + 2 by omega, pow_add, neg_one_sq, mul_one]
    have hb1p : (-1 : ℝ) ^ (b + 1) = -(-1 : ℝ) ^ b := by rw [pow_succ]; ring
    have hb2p : (-1 : ℝ) ^ (b + 2) = (-1 : ℝ) ^ b := by
      rw [pow_add, neg_one_sq, mul_one]
    rw [ha3, ha4, hb1p, hb2p]
    field_simp
    rw [hrec_a, hrec_b]
    ring
  · rw [dite_eq_right hrm, dite_eq_left hr0]
    have hm2 : 2 ≤ m := by omega
    set k := m - 2
    have hmk : m = k + 2 := by omega
    have hrec := pathM2Det_add_two k
    simp only [rowSumTarget]
    rw [show (r : ℕ) - 1 = k by omega, show (r : ℕ) = k + 1 by omega,
      show m - 1 - (k + 1) = 0 by omega, show m - 1 - k = 1 by omega,
      pathM2Det_zero, pathM2Det_one]
    have hp1 : (-1 : ℝ) ^ (k + 1 + 2) = -(-1 : ℝ) ^ (k + 2) := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]; ring
    rw [hp1, ← hmk] at *
    field_simp
    rw [hrec]
    ring
  · rw [dite_eq_left hrm, dite_eq_right hr0]
    have hm2 : 2 ≤ m := by omega
    set k := m - 2
    have hmk : m = k + 2 := by omega
    have hrec := pathM2Det_add_two k
    simp only [rowSumTarget]
    rw [show (r : ℕ) = 0 by omega, show (0 : ℕ) + 1 = 1 by rfl,
      show m - 1 - 0 = k + 1 by omega, show m - 1 - 1 = k by omega,
      pathM2Det_zero, pathM2Det_one]
    have hp1 : (-1 : ℝ) ^ (k + 1) = -(-1 : ℝ) ^ k := by rw [pow_succ]; ring
    rw [hp1]
    field_simp
    rw [← hmk] at hrec
    rw [hrec]
    ring
  · rw [dite_eq_right hrm, dite_eq_right hr0]
    have hm1 : m = 1 := by omega
    have hr0' : (r : ℕ) = 0 := by omega
    simp only [rowSumTarget, hr0', hm1]
    norm_num [pathM2Det_zero, pathM2Det_one]

/-- Closed-form `i`-th row sum of `(pathM2Matrix m)⁻¹`. -/
theorem sum_inv_pathM2Matrix_row {m : ℕ} (i : Fin m) :
    ∑ j : Fin m, (pathM2Matrix m)⁻¹ i j =
      (1 / 6 : ℝ) *
        (1 + (-1 : ℝ) ^ ((i : ℕ) + 2) * (pathM2Det (m - 1 - i) / pathM2Det m) +
          (-1 : ℝ) ^ (m - 1 - (i : ℕ)) * (pathM2Det i / pathM2Det m)) := by
  have hunit : IsUnit (pathM2Matrix m).det := (isUnit_iff_isUnit_det _).mp (isUnit_pathM2Matrix m)
  have hvec : (pathM2Matrix m)⁻¹ *ᵥ (fun _ ↦ 1) = rowSumTarget m := by
    calc
      (pathM2Matrix m)⁻¹ *ᵥ (fun _ ↦ 1) =
          (pathM2Matrix m)⁻¹ *ᵥ (pathM2Matrix m *ᵥ rowSumTarget m) := by
        rw [pathM2Matrix_mulVec_rowSumTarget]
      _ = ((pathM2Matrix m)⁻¹ * pathM2Matrix m) *ᵥ rowSumTarget m := by rw [mulVec_mulVec]
      _ = rowSumTarget m := by rw [nonsing_inv_mul _ hunit, one_mulVec]
  have hi := congrFun hvec i
  simpa [mulVec, dotProduct, rowSumTarget] using hi

private lemma pathM2Det_lt_div_three {k m : ℕ} (h : k < m) :
    pathM2Det k / pathM2Det m < 1 / 3 := by
  have hm1 : k ≤ m - 1 := by omega
  have hle : pathM2Det k ≤ pathM2Det (m - 1) := pathM2Det_mono hm1
  have hlt : 3 * pathM2Det (m - 1) < pathM2Det m := by
    have hsucc := three_mul_pathM2Det_lt_succ (m - 1)
    rwa [Nat.sub_add_cancel (by omega)] at hsucc
  rw [div_lt_div_iff₀ (pathM2Det_pos m) (by norm_num)]
  linarith

/-- Every row sum of `(pathM2Matrix m)⁻¹` is strictly positive. -/
theorem sum_inv_pathM2Matrix_row_pos {m : ℕ} (i : Fin m) :
    0 < ∑ j : Fin m, (pathM2Matrix m)⁻¹ i j := by
  rw [sum_inv_pathM2Matrix_row]
  have h1 : pathM2Det (m - 1 - i) / pathM2Det m < 1 / 3 := pathM2Det_lt_div_three (by omega)
  have h2 : pathM2Det i / pathM2Det m < 1 / 3 := pathM2Det_lt_div_three i.isLt
  have hn1 : (-1 : ℝ) ≤ (-1 : ℝ) ^ ((i : ℕ) + 2) := by
    rcases neg_one_pow_eq_or ℝ ((i : ℕ) + 2) with h | h <;> linarith
  have hn2 : (-1 : ℝ) ≤ (-1 : ℝ) ^ (m - 1 - (i : ℕ)) := by
    rcases neg_one_pow_eq_or ℝ (m - 1 - (i : ℕ)) with h | h <;> linarith
  have hd1 : 0 ≤ pathM2Det (m - 1 - i) / pathM2Det m :=
    div_nonneg (pathM2Det_pos _).le (pathM2Det_pos _).le
  have hd2 : 0 ≤ pathM2Det i / pathM2Det m :=
    div_nonneg (pathM2Det_pos _).le (pathM2Det_pos _).le
  nlinarith

private lemma six_mul_sum_alt_pathM2Det (k : ℕ) :
    6 * ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - i) * pathM2Det i =
      pathM2Det (k + 1) + pathM2Det k + (-1 : ℝ) ^ k := by
  induction k with
  | zero => simp; norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hshift : (∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k + 1 - i) * pathM2Det i) =
        - ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - i) * pathM2Det i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < k + 1 := Finset.mem_range.mp hi
      rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ]
      ring
    rw [hshift]
    have hrec := pathM2Det_add_two k
    rw [pow_succ]
    linarith

/-- Total sum `1ᵀ A_m⁻¹ 1` of all entries of `(pathM2Matrix m)⁻¹` for `1 ≤ m`. -/
theorem sum_inv_pathM2Matrix_entries {m : ℕ} (hm : 1 ≤ m) :
    ∑ i : Fin m, ∑ j : Fin m, (pathM2Matrix m)⁻¹ i j =
      (1 / 6 : ℝ) * (m : ℝ) + 1 / 18 + pathM2Det (m - 1) / (18 * pathM2Det m) +
        (-1 : ℝ) ^ (m - 1) / (18 * pathM2Det m) := by
  simp_rw [sum_inv_pathM2Matrix_row]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hconst : (∑ _i : Fin m, (1 : ℝ)) = (m : ℝ) := by simp
  have hrev : (∑ i : Fin m, (-1 : ℝ) ^ ((i : ℕ) + 2) * (pathM2Det (m - 1 - i) / pathM2Det m)) =
      ∑ i : Fin m, (-1 : ℝ) ^ (m - 1 - (i : ℕ)) * (pathM2Det i / pathM2Det m) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hval : (Fin.revPerm i : ℕ) = m - 1 - i := by
      simp [Fin.revPerm_apply, Fin.val_rev]; omega
    rw [hval, show m - 1 - (m - 1 - (i : ℕ)) = (i : ℕ) by omega,
      show m - 1 - (i : ℕ) + 2 = (m - 1 - (i : ℕ)) + 2 from rfl, pow_add, neg_one_sq, mul_one]
  have halt : (∑ i : Fin m, (-1 : ℝ) ^ (m - 1 - (i : ℕ)) * (pathM2Det i / pathM2Det m)) =
      (∑ i ∈ Finset.range m, (-1 : ℝ) ^ (m - 1 - i) * pathM2Det i) / pathM2Det m := by
    simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (-1 : ℝ) ^ (m - 1 - i) * pathM2Det i) m]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h6 := six_mul_sum_alt_pathM2Det k
  have hd : pathM2Det (k + 1) ≠ 0 := (pathM2Det_pos (k + 1)).ne'
  rw [hconst, hrev, halt]
  simp only [Nat.add_sub_cancel] at h6 ⊢
  field_simp
  linarith

end Papers.arxiv_2411_00292
