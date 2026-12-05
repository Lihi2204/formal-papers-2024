module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenli Wang, Duo Liu, Gangrong Qu, "Greedy
   randomized block Kaczmarz method for matrix equation AXB=C and its applications in color
   image restoration", arXiv:2408.05444v2, https://arxiv.org/abs/2408.05444. Original paper
   copyright (c) 2024-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05444.MatrixPreliminaries

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# RGB Color Image Restoration Forward Model

This module formalizes the three-channel RGB color image blurring model from Section 6 of
`arXiv:2408.05444v2`:
- Channel stacking `X = [vec(X_r), vec(X_g), vec(X_b)] ∈ ℝ^{(n × m) × 3}` for red, green, and
  blue channel matrices `X_r, X_g, X_b ∈ ℝ^{m × n}` (column-major vectorization `Matrix.vec`).
- Noiseless forward blur model `B = A X A_cᵀ`, where `A ∈ ℝ^{(n × m) × (n × m)}` models
  within-channel spatial blurring and `A_c ∈ ℝ^{3 × 3}` models cross-channel color mixing.
- Cross-channel blurring matrix `A_c` used in Section 6, its invertibility (`det A_c = 0.6775 ≠ 0`),
  and minimum-norm restoration `X_* = A⁺ B_obs (A_cᵀ)⁺`.

## Main declarations

* `Papers.«arxiv-2408.05444».colorImageMatrix`: three-channel RGB column stacking
  `[vec(X_r), vec(X_g), vec(X_b)]`.
* `Papers.«arxiv-2408.05444».colorImageBlurForward`: noiseless color image blur `A X A_cᵀ`.
* `Papers.«arxiv-2408.05444».colorImageCrossChannelMatrix`,
  `Papers.«arxiv-2408.05444».colorImageCrossChannelMatrix_det`: Section 6 cross-channel mixing
  matrix `A_c` and its determinant.
* `Papers.«arxiv-2408.05444».colorImageDeblur_leastNormSol_eq`: minimum-norm color image
  restoration solution `A⁺ B_obs (A_cᵀ)⁺`.

## Source correspondence

Corresponds to `Greedy_randomized_block_Kaczmarz.tex`,
Section 6 (RGB forward model `B = A X A_cᵀ` and cross-channel blurring matrix `A_c`).
-/

public section

namespace Papers.arxiv_2408_05444

open scoped Matrix Matrix.Norms.Frobenius

noncomputable section

section ColorImageRestoration

variable {m n : Type*}

/-- Channel-stacked RGB image matrix `X = [vec(X_r), vec(X_g), vec(X_b)] ∈ ℝ^{(n × m) × 3}`
(Section 6), using column-major vectorization `Matrix.vec`. -/
def colorImageMatrix
    (X_r X_g X_b : Matrix m n ℝ) : Matrix (n × m) (Fin 3) ℝ :=
  Matrix.of fun ij c ↦
    match c with
    | 0 => X_r.vec ij
    | 1 => X_g.vec ij
    | 2 => X_b.vec ij

/-- Channel extraction from `colorImageMatrix`: column `0` is `X_r.vec`, column `1` is `X_g.vec`,
and column `2` is `X_b.vec`. -/
@[simp]
theorem colorImageMatrix_apply
    (X_r X_g X_b : Matrix m n ℝ) (ij : n × m) (c : Fin 3) :
    colorImageMatrix X_r X_g X_b ij c =
      match c with
      | 0 => X_r.vec ij
      | 1 => X_g.vec ij
      | 2 => X_b.vec ij := by
  unfold colorImageMatrix
  rfl

/-- Noiseless RGB color image blur forward model `B = A * X * A_cᵀ` (Section 6), where `A`
represents within-channel spatial blurring and `A_c` represents cross-channel blurring. -/
def colorImageBlurForward [Fintype m] [Fintype n]
    (A : Matrix (n × m) (n × m) ℝ) (A_c : Matrix (Fin 3) (Fin 3) ℝ)
    (X_r X_g X_b : Matrix m n ℝ) : Matrix (n × m) (Fin 3) ℝ :=
  A * colorImageMatrix X_r X_g X_b * A_cᵀ

/-- Definitional expansion of `colorImageBlurForward`. -/
theorem colorImageBlurForward_def [Fintype m] [Fintype n]
    (A : Matrix (n × m) (n × m) ℝ) (A_c : Matrix (Fin 3) (Fin 3) ℝ)
    (X_r X_g X_b : Matrix m n ℝ) :
    colorImageBlurForward A A_c X_r X_g X_b = A * colorImageMatrix X_r X_g X_b * A_cᵀ := by
  unfold colorImageBlurForward
  rfl

/-- Cross-channel blurring matrix `A_c` specified in Section 6 of `arXiv:2408.05444v2`. -/
def colorImageCrossChannelMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0.9, 0.05, 0.05; 0, 0.9, 0.1; 0.05, 0.1, 0.85]

/-- Determinant of the Section 6 cross-channel blurring matrix `A_c`: `det(A_c) = 0.6775 ≠ 0`. -/
theorem colorImageCrossChannelMatrix_det :
    colorImageCrossChannelMatrix.det = 0.6775 := by
  simp [colorImageCrossChannelMatrix, Matrix.det_fin_three]
  norm_num

/-- `colorImageCrossChannelMatrix` is invertible (`IsUnit det`), hence nonsingular. -/
theorem colorImageCrossChannelMatrix_isUnit :
    IsUnit colorImageCrossChannelMatrix := by
  rw [Matrix.isUnit_iff_isUnit_det, colorImageCrossChannelMatrix_det]
  norm_num

/-- Consistency and minimum-norm restoration formula `X_* = A⁺ B_obs (A_cᵀ)⁺` for a noiseless
blurred RGB image `B_obs = A X A_cᵀ` (Section 6). -/
theorem colorImageDeblur_leastNormSol_eq [Fintype m] [Fintype n]
    (A : Matrix (n × m) (n × m) ℝ) (A_c : Matrix (Fin 3) (Fin 3) ℝ)
    (X_r X_g X_b : Matrix m n ℝ) :
    let B_obs := colorImageBlurForward A A_c X_r X_g X_b
    IsConsistent A A_cᵀ B_obs ∧
      A * leastNormSol A A_cᵀ B_obs * A_cᵀ = B_obs := by
  intro B_obs
  have hcons : IsConsistent A A_cᵀ B_obs := by
    rw [isConsistent_def]
    exact ⟨colorImageMatrix X_r X_g X_b, rfl⟩
  exact ⟨hcons, leastNormSol_mul_eq_of_isConsistent hcons⟩

end ColorImageRestoration

end

end Papers.arxiv_2408_05444
