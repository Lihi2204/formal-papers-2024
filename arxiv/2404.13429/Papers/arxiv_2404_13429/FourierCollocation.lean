module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaid Ahsan, Harry Dankowicz, Christian Kuehn, "Adjoint-Based Projections for Uncertainty
Quantification near Stochastically Perturbed Limit Cycles and Tori", arXiv:2404.13429 (v1),
https://arxiv.org/abs/2404.13429. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2404.13429/README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Truncated Fourier Collocation Matrices and Quadrature Identities

This module develops the real truncated Fourier collocation algebra on `2N + 1` equidistant nodes
`φ_{1, j} = j / (2N + 1)` (`j ∈ Fin (2 * N + 1)`), formalizing the trigonometric interpolation,
phase-shift rotation, spectral differentiation, and exact quadrature identities from Appendix A of
Ahsan, Dankowicz, and Kuehn (`arXiv:2404.13429v1`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2404.13429».collocationNode`: equidistant nodes `j / (2N + 1)` on `[0, 1)`.
- `Papers.«arxiv-2404.13429».cosModeIdx`, `Papers.«arxiv-2404.13429».sinModeIdx`: odd cosine mode
  indices `2k + 1` and nonzero even sine mode indices `2k + 2` in `Fin (2 * N + 1)`.
- `Papers.«arxiv-2404.13429».fourierBasisRow`: real Fourier row vector
  `B(φ) = (1, cos 2πφ, sin 2πφ, …, cos 2πNφ, sin 2πNφ)`.
- `Papers.«arxiv-2404.13429».fourierWeightMat`: diagonal L²-Gram weight matrix
  `diag(1, 1/2, …, 1/2)`.
- `Papers.«arxiv-2404.13429».fourierInvMat`, `Papers.«arxiv-2404.13429».fourierMat`: inverse and
  forward `(2N + 1) × (2N + 1)` collocation matrices `𝓕⁻¹` and `𝓕`.
- `Papers.«arxiv-2404.13429».fourierRotMat`, `Papers.«arxiv-2404.13429».fourierDiffMat`:
  block-diagonal phase-rotation matrix `𝓡(ρ)` and spectral differentiation matrix `𝓓`.
- `Papers.«arxiv-2404.13429».IsTrigPoly`, `Papers.«arxiv-2404.13429».collocationVec`:
  degree-`≤ N` vector-valued trigonometric polynomials and their stacked collocation vectors.
- `Papers.«arxiv-2404.13429».fourierMat_mul_fourierInvMat`,
  `Papers.«arxiv-2404.13429».fourierInvMat_mul_fourierMat`,
  `Papers.«arxiv-2404.13429».fourierMat_transpose_mul_weight_mul_fourierMat`,
  `Papers.«arxiv-2404.13429».trigPoly_eq_sum_collocationNode`,
  `Papers.«arxiv-2404.13429».trigPoly_kronecker_collocationVec_eq`: discrete orthogonality,
  invertibility, weighted orthogonality `𝓕ᵀ W 𝓕 = (2N + 1)⁻¹ I`, and exact collocation
  interpolation.
- `Papers.«arxiv-2404.13429».hasDerivAt_fourierBasisRow`,
  `Papers.«arxiv-2404.13429».hasDerivAt_fourierRotMat`,
  `Papers.«arxiv-2404.13429».fourierBasisRow_add`,
  `Papers.«arxiv-2404.13429».trigPoly_add_eq_sum_collocationNode`,
  `Papers.«arxiv-2404.13429».trigPoly_add_kronecker_collocationVec_eq`: spectral derivative and
  phase-shift identities `B' = B 𝓓`, `𝓡' = 𝓡 𝓓`, `B(φ + ρ) = B(φ) 𝓡(ρ)`, and shifted collocation
  interpolation.
- `Papers.«arxiv-2404.13429».fourierRotMat_conj_fourierMat_mul_transpose`,
  `Papers.«arxiv-2404.13429».intervalIntegral_inner_trigPoly_eq`,
  `Papers.«arxiv-2404.13429».intervalIntegral_inner_trigPoly_deriv_eq`,
  `Papers.«arxiv-2404.13429».fourierMat_transpose_mul_diff_transpose_mul_weight_mul_fourierMat`:
  rotation conjugation invariance of `𝓕 𝓕ᵀ` and exact integral-to-discrete quadrature identities
  for the discretized adjoint boundary-value problem.

## Source correspondence

- Appendix A (`app: Adjoint Conditions and Problem Discretization`, lines 1218–1325 of
  `AhsanDankowiczKuehn.tex` in `arXiv:2404.13429v1`): truncated Fourier expansion (`eq:Four1`),
  collocation lemma and weighted orthogonality (lines 1224–1252), rotation and differentiation
  corollary (lines 1253–1274), and the matrix/quadrature identities underlying `prop:discrete`
  (lines 1275–1324).

-/

public section

open scoped Matrix Kronecker RealInnerProductSpace

namespace Papers.arxiv_2404_13429

/-! ### Mode indices, collocation nodes, and real Fourier basis -/

/-- Odd index `2k + 1` in `Fin (2 * N + 1)` corresponding to the `(k + 1)`-th cosine harmonic. -/
@[expose] def cosModeIdx {N : ℕ} (k : Fin N) : Fin (2 * N + 1) := ⟨2 * k.val + 1, by omega⟩

/-- Nonzero even index `2k + 2` in `Fin (2 * N + 1)` corresponding to the `(k + 1)`-th sine
harmonic. -/
@[expose] def sinModeIdx {N : ℕ} (k : Fin N) : Fin (2 * N + 1) := ⟨2 * k.val + 2, by omega⟩

@[simp] theorem cosModeIdx_val {N : ℕ} (k : Fin N) : (cosModeIdx k).val = 2 * k.val + 1 := rfl
@[simp] theorem sinModeIdx_val {N : ℕ} (k : Fin N) : (sinModeIdx k).val = 2 * k.val + 2 := rfl

@[simp] private lemma cosMode_div (k : ℕ) : (2 * k + 1 + 1) / 2 = k + 1 := by omega
@[simp] private lemma sinMode_div (k : ℕ) : (2 * k + 2 + 1) / 2 = k + 1 := by omega
@[simp] private lemma cosMode_mod (k : ℕ) : (2 * k + 1) % 2 = 1 := by omega
@[simp] private lemma sinMode_mod (k : ℕ) : (2 * k + 2) % 2 = 0 := by omega
private lemma odd_ne_even (a b : ℕ) : 2 * a + 1 ≠ 2 * b + 2 := by omega
private lemma even_ne_odd (a b : ℕ) : 2 * a + 2 ≠ 2 * b + 1 := by omega

@[simp] theorem cosModeIdx_ne_zero {N : ℕ} (k : Fin N) : cosModeIdx k ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp at this

@[simp] theorem sinModeIdx_ne_zero {N : ℕ} (k : Fin N) : sinModeIdx k ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp at this

@[simp] theorem zero_ne_cosModeIdx {N : ℕ} (k : Fin N) : (0 : Fin (2 * N + 1)) ≠ cosModeIdx k :=
  (cosModeIdx_ne_zero k).symm

@[simp] theorem zero_ne_sinModeIdx {N : ℕ} (k : Fin N) : (0 : Fin (2 * N + 1)) ≠ sinModeIdx k :=
  (sinModeIdx_ne_zero k).symm

@[simp] theorem cosModeIdx_ne_sinModeIdx {N : ℕ} (k₁ k₂ : Fin N) : cosModeIdx k₁ ≠ sinModeIdx k₂ :=
  fun h ↦ odd_ne_even k₁.val k₂.val (congrArg Fin.val h)

@[simp] theorem sinModeIdx_ne_cosModeIdx {N : ℕ} (k₁ k₂ : Fin N) : sinModeIdx k₁ ≠ cosModeIdx k₂ :=
  (cosModeIdx_ne_sinModeIdx k₂ k₁).symm

@[simp] theorem cosModeIdx_inj {N : ℕ} {k₁ k₂ : Fin N} : cosModeIdx k₁ = cosModeIdx k₂ ↔ k₁ = k₂ :=
  ⟨fun h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega), fun h ↦ h ▸ rfl⟩

@[simp] theorem sinModeIdx_inj {N : ℕ} {k₁ k₂ : Fin N} : sinModeIdx k₁ = sinModeIdx k₂ ↔ k₁ = k₂ :=
  ⟨fun h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega), fun h ↦ h ▸ rfl⟩

private def modeEquiv (N : ℕ) : Option (Fin N ⊕ Fin N) ≃ Fin (2 * N + 1) where
  toFun
    | none => 0
    | some (Sum.inl k) => cosModeIdx k
    | some (Sum.inr k) => sinModeIdx k
  invFun i :=
    if h0 : i.val = 0 then none
    else if h1 : i.val % 2 = 1 then some (Sum.inl ⟨(i.val - 1) / 2, by have := i.isLt; omega⟩)
    else some (Sum.inr ⟨(i.val - 2) / 2, by have := i.isLt; omega⟩)
  left_inv x := by
    rcases x with _ | (k | k) <;> simp
  right_inv i := by
    have := i.isLt
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]; exact Fin.ext h0.symm
    · by_cases h1 : i.val % 2 = 1 <;> simp only [h0, h1, ↓reduceDIte] <;> ext <;> dsimp <;> omega

/-- Case analysis on `Fin (2 * N + 1)` into the constant mode `0`, odd cosine modes
`cosModeIdx k`, and nonzero even sine modes `sinModeIdx k`. -/
@[elab_as_elim]
theorem fin_fourierModes_cases {N : ℕ} {P : Fin (2 * N + 1) → Prop} (h0 : P 0)
    (hcos : ∀ k : Fin N, P (cosModeIdx k)) (hsin : ∀ k : Fin N, P (sinModeIdx k))
    (i : Fin (2 * N + 1)) : P i := by
  rw [← (modeEquiv N).apply_symm_apply i]
  rcases (modeEquiv N).symm i with _ | (k | k)
  · simpa [modeEquiv] using h0
  · simpa [modeEquiv] using hcos k
  · simpa [modeEquiv] using hsin k

/-- Decomposition of a finite sum over `Fin (2 * N + 1)` into the constant mode `0` plus paired
cosine and sine harmonic contributions over `Fin N`. -/
theorem sum_fourierModes {M : Type*} [AddCommMonoid M] (N : ℕ) (f : Fin (2 * N + 1) → M) :
    ∑ i : Fin (2 * N + 1), f i =
      f 0 + ∑ k : Fin N, (f (cosModeIdx k) + f (sinModeIdx k)) := by
  rw [← (modeEquiv N).sum_comp]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Finset.sum_add_distrib, modeEquiv,
    Equiv.coe_fn_mk]

/-- Equidistant Fourier collocation node `j / (2N + 1) ∈ [0, 1)` for `j : Fin (2 * N + 1)`. -/
noncomputable def collocationNode (N : ℕ) (j : Fin (2 * N + 1)) : ℝ :=
  (j.val : ℝ) / (2 * N + 1 : ℝ)

theorem collocationNode_def (N : ℕ) (j : Fin (2 * N + 1)) :
    collocationNode N j = (j.val : ℝ) / (2 * N + 1 : ℝ) := by rfl

@[simp] theorem collocationNode_zero (N : ℕ) : collocationNode N 0 = 0 := by simp [collocationNode]

theorem collocationNode_nonneg (N : ℕ) (j : Fin (2 * N + 1)) : 0 ≤ collocationNode N j := by
  unfold collocationNode; positivity

theorem collocationNode_lt_one (N : ℕ) (j : Fin (2 * N + 1)) : collocationNode N j < 1 := by
  rw [collocationNode, div_lt_one (by positivity)]
  have hj : (j.val : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr j.isLt
  push_cast at hj; exact hj

/-- Real truncated Fourier basis row vector
`B(φ) = (1, cos 2πφ, sin 2πφ, …, cos 2πNφ, sin 2πNφ)` indexed by `Fin (2 * N + 1)`. -/
noncomputable def fourierBasisRow (N : ℕ) (φ : ℝ) (i : Fin (2 * N + 1)) : ℝ :=
  if i.val = 0 then 1
  else if i.val % 2 = 1 then Real.cos (2 * Real.pi * (((i.val + 1) / 2 : ℕ) : ℝ) * φ)
  else Real.sin (2 * Real.pi * (((i.val + 1) / 2 : ℕ) : ℝ) * φ)

theorem fourierBasisRow_def (N : ℕ) (φ : ℝ) (i : Fin (2 * N + 1)) :
    fourierBasisRow N φ i =
      if i.val = 0 then 1
      else if i.val % 2 = 1 then Real.cos (2 * Real.pi * (((i.val + 1) / 2 : ℕ) : ℝ) * φ)
      else Real.sin (2 * Real.pi * (((i.val + 1) / 2 : ℕ) : ℝ) * φ) := by rfl

@[simp] theorem fourierBasisRow_zero_mode (N : ℕ) (φ : ℝ) : fourierBasisRow N φ 0 = 1 := by
  simp [fourierBasisRow]

@[simp] theorem fourierBasisRow_cosModeIdx {N : ℕ} (φ : ℝ) (k : Fin N) :
    fourierBasisRow N φ (cosModeIdx k) = Real.cos (2 * Real.pi * (k.val + 1 : ℝ) * φ) := by
  simp [fourierBasisRow]

@[simp] theorem fourierBasisRow_sinModeIdx {N : ℕ} (φ : ℝ) (k : Fin N) :
    fourierBasisRow N φ (sinModeIdx k) = Real.sin (2 * Real.pi * (k.val + 1 : ℝ) * φ) := by
  simp [fourierBasisRow]

/-! ### Collocation, weight, rotation, and differentiation matrices -/

/-- Diagonal L²-Gram weight matrix `diag(1, 1/2, …, 1/2)` on `Fin (2 * N + 1)`. -/
noncomputable def fourierWeightMat (N : ℕ) : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ :=
  Matrix.diagonal fun i ↦ if i.val = 0 then (1 : ℝ) else 1 / 2

theorem fourierWeightMat_def (N : ℕ) :
    fourierWeightMat N = Matrix.diagonal fun i ↦ if i.val = 0 then (1 : ℝ) else 1 / 2 := by rfl

@[simp] theorem fourierWeightMat_transpose (N : ℕ) : (fourierWeightMat N)ᵀ = fourierWeightMat N :=
  by rw [fourierWeightMat_def, Matrix.diagonal_transpose]

/-- Inverse Fourier collocation matrix `𝓕⁻¹` whose `j`-th row is `B(φ_{1, j})`. -/
noncomputable def fourierInvMat (N : ℕ) : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ :=
  Matrix.of fun j i ↦ fourierBasisRow N (collocationNode N j) i

@[simp] theorem fourierInvMat_apply (N : ℕ) (j i : Fin (2 * N + 1)) :
    fourierInvMat N j i = fourierBasisRow N (collocationNode N j) i := by rfl

/-- Forward Fourier collocation matrix `𝓕 = (2N + 1)⁻¹ diag(1, 2, …, 2) (𝓕⁻¹)ᵀ` mapping nodal
values to real Fourier coefficients. -/
noncomputable def fourierMat (N : ℕ) : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ :=
  (1 / (2 * N + 1 : ℝ)) •
    (Matrix.diagonal (fun i ↦ if i.val = 0 then (1 : ℝ) else 2) * (fourierInvMat N)ᵀ)

theorem fourierMat_def (N : ℕ) :
    fourierMat N =
      (1 / (2 * N + 1 : ℝ)) •
        (Matrix.diagonal (fun i ↦ if i.val = 0 then (1 : ℝ) else 2) * (fourierInvMat N)ᵀ) := by
  rfl

/-- Block-diagonal Fourier phase-rotation matrix `𝓡(ρ)` with `1` at `(0, 0)` and `2 × 2` blocks
`[[cos 2π(k+1)ρ, sin 2π(k+1)ρ], [-sin 2π(k+1)ρ, cos 2π(k+1)ρ]]` on each harmonic pair. -/
noncomputable def fourierRotMat (N : ℕ) (ρ : ℝ) :
    Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val = 0 then 1
    else if i.val ≠ 0 ∧ j.val ≠ 0 ∧ (i.val + 1) / 2 = (j.val + 1) / 2 then
      if i.val = j.val then Real.cos (2 * Real.pi * (((i.val + 1) / 2 : ℕ) : ℝ) * ρ)
      else if i.val % 2 = 1 then Real.sin (2 * Real.pi * (((i.val + 1) / 2 : ℕ) : ℝ) * ρ)
      else -Real.sin (2 * Real.pi * (((i.val + 1) / 2 : ℕ) : ℝ) * ρ)
    else 0

theorem fourierRotMat_def (N : ℕ) (ρ : ℝ) :
    fourierRotMat N ρ = Matrix.of fun i j ↦
      if i.val = 0 ∧ j.val = 0 then 1
      else if i.val ≠ 0 ∧ j.val ≠ 0 ∧ (i.val + 1) / 2 = (j.val + 1) / 2 then
        if i.val = j.val then Real.cos (2 * Real.pi * (((i.val + 1) / 2 : ℕ) : ℝ) * ρ)
        else if i.val % 2 = 1 then Real.sin (2 * Real.pi * (((i.val + 1) / 2 : ℕ) : ℝ) * ρ)
        else -Real.sin (2 * Real.pi * (((i.val + 1) / 2 : ℕ) : ℝ) * ρ)
      else 0 := by rfl

@[simp] theorem fourierRotMat_zero_zero (N : ℕ) (ρ : ℝ) : fourierRotMat N ρ 0 0 = 1 := by
  simp [fourierRotMat]

@[simp] theorem fourierRotMat_zero_left_of_ne {N : ℕ} (ρ : ℝ) {j : Fin (2 * N + 1)} (hj : j ≠ 0) :
    fourierRotMat N ρ 0 j = 0 := by simp [fourierRotMat, hj]

@[simp] theorem fourierRotMat_zero_right_of_ne {N : ℕ} (ρ : ℝ) {i : Fin (2 * N + 1)} (hi : i ≠ 0) :
    fourierRotMat N ρ i 0 = 0 := by simp [fourierRotMat, hi]

@[simp] theorem fourierRotMat_cos_cos {N : ℕ} (ρ : ℝ) (k₁ k₂ : Fin N) :
    fourierRotMat N ρ (cosModeIdx k₁) (cosModeIdx k₂) =
      if k₁ = k₂ then Real.cos (2 * Real.pi * (k₁.val + 1 : ℝ) * ρ) else 0 := by
  by_cases hk : k₁ = k₂ <;> simp [fourierRotMat, hk, Fin.val_inj]

@[simp] theorem fourierRotMat_cos_sin {N : ℕ} (ρ : ℝ) (k₁ k₂ : Fin N) :
    fourierRotMat N ρ (cosModeIdx k₁) (sinModeIdx k₂) =
      if k₁ = k₂ then Real.sin (2 * Real.pi * (k₁.val + 1 : ℝ) * ρ) else 0 := by
  by_cases hk : k₁ = k₂ <;> simp [fourierRotMat, hk, Fin.val_inj]

@[simp] theorem fourierRotMat_sin_cos {N : ℕ} (ρ : ℝ) (k₁ k₂ : Fin N) :
    fourierRotMat N ρ (sinModeIdx k₁) (cosModeIdx k₂) =
      if k₁ = k₂ then -Real.sin (2 * Real.pi * (k₁.val + 1 : ℝ) * ρ) else 0 := by
  by_cases hk : k₁ = k₂ <;> simp [fourierRotMat, hk, Fin.val_inj]

@[simp] theorem fourierRotMat_sin_sin {N : ℕ} (ρ : ℝ) (k₁ k₂ : Fin N) :
    fourierRotMat N ρ (sinModeIdx k₁) (sinModeIdx k₂) =
      if k₁ = k₂ then Real.cos (2 * Real.pi * (k₁.val + 1 : ℝ) * ρ) else 0 := by
  by_cases hk : k₁ = k₂ <;> simp [fourierRotMat, hk, Fin.val_inj]

/-- Block-diagonal Fourier spectral differentiation matrix `𝓓` with `0` at `(0, 0)` and `2 × 2`
blocks `2π(k + 1) [[0, 1], [-1, 0]]` on each harmonic pair. -/
noncomputable def fourierDiffMat (N : ℕ) : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.val ≠ 0 ∧ j.val ≠ 0 ∧ (i.val + 1) / 2 = (j.val + 1) / 2 ∧ i.val ≠ j.val then
      if i.val % 2 = 1 then 2 * Real.pi * (((i.val + 1) / 2 : ℕ) : ℝ)
      else -(2 * Real.pi * (((i.val + 1) / 2 : ℕ) : ℝ))
    else 0

theorem fourierDiffMat_def (N : ℕ) :
    fourierDiffMat N = Matrix.of fun i j ↦
      if i.val ≠ 0 ∧ j.val ≠ 0 ∧ (i.val + 1) / 2 = (j.val + 1) / 2 ∧ i.val ≠ j.val then
        if i.val % 2 = 1 then 2 * Real.pi * (((i.val + 1) / 2 : ℕ) : ℝ)
        else -(2 * Real.pi * (((i.val + 1) / 2 : ℕ) : ℝ))
      else 0 := by rfl

@[simp] theorem fourierDiffMat_zero_left (N : ℕ) (j : Fin (2 * N + 1)) : fourierDiffMat N 0 j = 0 :=
  by simp [fourierDiffMat]

@[simp] theorem fourierDiffMat_zero_right (N : ℕ) (i : Fin (2 * N + 1)) :
    fourierDiffMat N i 0 = 0 := by simp [fourierDiffMat]

@[simp] theorem fourierDiffMat_cos_cos {N : ℕ} (k₁ k₂ : Fin N) :
    fourierDiffMat N (cosModeIdx k₁) (cosModeIdx k₂) = 0 := by
  simp [fourierDiffMat, Fin.val_inj]

@[simp] theorem fourierDiffMat_sin_sin {N : ℕ} (k₁ k₂ : Fin N) :
    fourierDiffMat N (sinModeIdx k₁) (sinModeIdx k₂) = 0 := by
  simp [fourierDiffMat, Fin.val_inj]

@[simp] theorem fourierDiffMat_cos_sin {N : ℕ} (k₁ k₂ : Fin N) :
    fourierDiffMat N (cosModeIdx k₁) (sinModeIdx k₂) =
      if k₁ = k₂ then 2 * Real.pi * (k₁.val + 1 : ℝ) else 0 := by
  by_cases hk : k₁ = k₂ <;> simp [fourierDiffMat, hk, Fin.val_inj]

@[simp] theorem fourierDiffMat_sin_cos {N : ℕ} (k₁ k₂ : Fin N) :
    fourierDiffMat N (sinModeIdx k₁) (cosModeIdx k₂) =
      if k₁ = k₂ then -(2 * Real.pi * (k₁.val + 1 : ℝ)) else 0 := by
  by_cases hk : k₁ = k₂ <;> simp [fourierDiffMat, hk, Fin.val_inj]

/-! ### Trigonometric polynomials and stacked collocation vectors -/

/-- A curve `γ : ℝ → E` is a `1`-periodic trigonometric polynomial of degree at most `N` if it
admits a finite Fourier expansion
`γ φ = a₀ + ∑ k : Fin N, (cos (2π(k+1)φ) • a k + sin (2π(k+1)φ) • b k)`. -/
def IsTrigPoly {E : Type*} [AddCommMonoid E] [Module ℝ E] (N : ℕ) (γ : ℝ → E) : Prop :=
  ∃ (a₀ : E) (a b : Fin N → E), ∀ φ : ℝ,
    γ φ = a₀ + ∑ k : Fin N,
      (Real.cos (2 * Real.pi * (k.val + 1 : ℝ) * φ) • a k +
        Real.sin (2 * Real.pi * (k.val + 1 : ℝ) * φ) • b k)

theorem isTrigPoly_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (N : ℕ) (γ : ℝ → E) :
    IsTrigPoly N γ ↔
      ∃ (a₀ : E) (a b : Fin N → E), ∀ φ : ℝ,
        γ φ = a₀ + ∑ k : Fin N,
          (Real.cos (2 * Real.pi * (k.val + 1 : ℝ) * φ) • a k +
            Real.sin (2 * Real.pi * (k.val + 1 : ℝ) * φ) • b k) := by rfl

/-- Stacked collocation vector `G` of a curve `γ : ℝ → EuclideanSpace ℝ (Fin n)` evaluated at the
`2N + 1` collocation nodes, indexed by `(j, r) : Fin (2 * N + 1) × Fin n`. -/
noncomputable def collocationVec {n : ℕ} (N : ℕ) (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (p : Fin (2 * N + 1) × Fin n) : ℝ :=
  (γ (collocationNode N p.1)).ofLp p.2

@[simp] theorem collocationVec_apply {n : ℕ} (N : ℕ) (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (j : Fin (2 * N + 1)) (r : Fin n) :
    collocationVec N γ (j, r) = (γ (collocationNode N j)).ofLp r := by rfl

/-! ### Discrete trigonometric orthogonality and exact interpolation -/

private lemma sum_exp_collocationNode {N m : ℕ} (hm0 : 0 < m) (hmN : m < 2 * N + 1) :
    ∑ j : Fin (2 * N + 1),
      Complex.exp (↑(2 * Real.pi * (m : ℝ) * collocationNode N j) * Complex.I) = 0 := by
  have hM : (0 : ℝ) < (2 * N + 1 : ℝ) := by positivity
  let θ : ℝ := 2 * Real.pi * (m : ℝ) / (2 * N + 1 : ℝ)
  let z : ℂ := Complex.exp (↑θ * Complex.I)
  have hθ_pos : 0 < θ := div_pos (mul_pos (by positivity) (Nat.cast_pos.mpr hm0)) hM
  have hθ_lt : θ < 2 * Real.pi := by
    rw [div_lt_iff₀ hM]
    have hm_lt : (m : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hmN
    push_cast at hm_lt; nlinarith [Real.pi_pos]
  have hz_ne : z ≠ 1 := by
    intro hz
    rcases Complex.exp_eq_one_iff.mp hz with ⟨k, hk⟩
    have hk' : Complex.ofReal θ * Complex.I =
        Complex.ofReal ((k : ℝ) * (2 * Real.pi)) * Complex.I := by
      push_cast; linear_combination hk
    have hθ_eq : θ = (k : ℝ) * (2 * Real.pi) :=
      Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hk')
    have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith
    have hk_int : (1 : ℤ) ≤ k := Int.lt_iff_add_one_le.mp (Int.cast_pos.mp hk_pos)
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by simpa using Int.cast_mono (R := ℝ) hk_int
    nlinarith
  have hz_pow : z ^ (2 * N + 1) = 1 := by
    dsimp [z]; rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨(m : ℤ), ?_⟩
    have hreal : (2 * N + 1 : ℝ) * θ = (m : ℝ) * (2 * Real.pi) := by
      dsimp [θ]; field_simp [hM.ne']
    calc
      ((2 * N + 1 : ℕ) : ℂ) * (↑θ * Complex.I) =
          Complex.ofReal ((2 * N + 1 : ℝ) * θ) * Complex.I := by push_cast; ring
      _ = ((m : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by rw [hreal]; push_cast; ring
  have hterm : ∀ j : Fin (2 * N + 1),
      Complex.exp (↑(2 * Real.pi * (m : ℝ) * collocationNode N j) * Complex.I) = z ^ j.val := by
    intro j; dsimp [z, θ]; rw [← Complex.exp_nat_mul]; congr 1
    rw [collocationNode]; push_cast; ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hz_ne, hz_pow, sub_self, zero_div]

private lemma sum_cos_int_collocationNode {N : ℕ} {z : ℤ} (hz : z.natAbs < 2 * N + 1) :
    ∑ j : Fin (2 * N + 1), Real.cos (2 * Real.pi * (z : ℝ) * collocationNode N j) =
      if z = 0 then (2 * N + 1 : ℝ) else 0 := by
  by_cases hz0 : z = 0
  · subst hz0; simp [Nat.cast_add, Nat.cast_mul]
  · simp only [hz0, ↓reduceIte]
    have hcongr : ∀ j : Fin (2 * N + 1),
        Real.cos (2 * Real.pi * (z : ℝ) * collocationNode N j) =
          Real.cos (2 * Real.pi * (z.natAbs : ℝ) * collocationNode N j) := fun j ↦ by
      rcases Int.natAbs_eq z with h | h
      · have hc : (z : ℝ) = (z.natAbs : ℝ) := by simpa using congrArg (Int.cast (R := ℝ)) h
        rw [hc]
      · have hc : (z : ℝ) = -(z.natAbs : ℝ) := by simpa using congrArg (Int.cast (R := ℝ)) h
        rw [hc, ← Real.cos_neg]; congr 1; ring
    simp_rw [hcongr]
    have h := congrArg Complex.re (sum_exp_collocationNode (Int.natAbs_pos.mpr hz0) hz)
    rw [Complex.re_sum] at h
    simpa only [Complex.exp_ofReal_mul_I_re, Complex.zero_re] using h

private lemma sum_sin_int_collocationNode {N : ℕ} {z : ℤ} (hz : z.natAbs < 2 * N + 1) :
    ∑ j : Fin (2 * N + 1), Real.sin (2 * Real.pi * (z : ℝ) * collocationNode N j) = 0 := by
  have hnat : ∀ {m : ℕ}, m < 2 * N + 1 →
      ∑ j : Fin (2 * N + 1), Real.sin (2 * Real.pi * (m : ℝ) * collocationNode N j) = 0 := by
    intro m hmN
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    · have h := congrArg Complex.im (sum_exp_collocationNode hm0 hmN)
      rw [Complex.im_sum] at h
      simpa only [Complex.exp_ofReal_mul_I_im, Complex.zero_im] using h
  rcases Int.natAbs_eq z with h | h
  · have hc : (z : ℝ) = (z.natAbs : ℝ) := by simpa using congrArg (Int.cast (R := ℝ)) h
    simp_rw [hc]; exact hnat hz
  · have hc : (z : ℝ) = -(z.natAbs : ℝ) := by simpa using congrArg (Int.cast (R := ℝ)) h
    have hneg : ∀ j : Fin (2 * N + 1),
        Real.sin (2 * Real.pi * (z : ℝ) * collocationNode N j) =
          -Real.sin (2 * Real.pi * (z.natAbs : ℝ) * collocationNode N j) := fun j ↦ by
      rw [hc, ← Real.sin_neg]; congr 1; ring
    simp_rw [hneg, Finset.sum_neg_distrib, hnat hz, neg_zero]

private lemma cos_mul_cos (x y : ℝ) :
    Real.cos x * Real.cos y = (Real.cos (x - y) + Real.cos (x + y)) / 2 := by
  linarith [Real.cos_sub x y, Real.cos_add x y]

private lemma sin_mul_sin (x y : ℝ) :
    Real.sin x * Real.sin y = (Real.cos (x - y) - Real.cos (x + y)) / 2 := by
  linarith [Real.cos_sub x y, Real.cos_add x y]

private lemma cos_mul_sin (x y : ℝ) :
    Real.cos x * Real.sin y = (Real.sin (x + y) - Real.sin (x - y)) / 2 := by
  linarith [Real.sin_sub x y, Real.sin_add x y]

private lemma sum_fourierBasisRow_mul_collocationNode (N : ℕ) (i i' : Fin (2 * N + 1)) :
    ∑ j : Fin (2 * N + 1),
      fourierBasisRow N (collocationNode N j) i *
        fourierBasisRow N (collocationNode N j) i' =
      (2 * N + 1 : ℝ) * fourierWeightMat N i i' := by
  have h0c : ∀ k : Fin N,
      ∑ j : Fin (2 * N + 1), Real.cos (2 * Real.pi * (k.val + 1 : ℝ) * collocationNode N j) = 0 :=
    fun k ↦ by
      have hs := sum_cos_int_collocationNode (N := N) (z := (k.val + 1 : ℤ)) (by omega)
      have hz : ((k.val + 1 : ℤ)) ≠ 0 := by omega
      simpa [hz] using hs
  have h0s : ∀ k : Fin N,
      ∑ j : Fin (2 * N + 1), Real.sin (2 * Real.pi * (k.val + 1 : ℝ) * collocationNode N j) = 0 :=
    fun k ↦ by
      simpa using sum_sin_int_collocationNode (N := N) (z := (k.val + 1 : ℤ)) (by omega)
  have hcs : ∀ k₁ k₂ : Fin N,
      ∑ j : Fin (2 * N + 1),
        Real.cos (2 * Real.pi * (k₁.val + 1 : ℝ) * collocationNode N j) *
          Real.sin (2 * Real.pi * (k₂.val + 1 : ℝ) * collocationNode N j) = 0 := fun k₁ k₂ ↦ by
    let z₁ : ℤ := (k₁.val : ℤ) + k₂.val + 2
    let z₂ : ℤ := (k₁.val : ℤ) - k₂.val
    have ht : ∀ j : Fin (2 * N + 1),
        Real.cos (2 * Real.pi * (k₁.val + 1 : ℝ) * collocationNode N j) *
          Real.sin (2 * Real.pi * (k₂.val + 1 : ℝ) * collocationNode N j) =
        (Real.sin (2 * Real.pi * (z₁ : ℝ) * collocationNode N j) -
          Real.sin (2 * Real.pi * (z₂ : ℝ) * collocationNode N j)) / 2 :=
      fun j ↦ by rw [cos_mul_sin]; congr 2 <;> (congr 1; dsimp [z₁, z₂]; push_cast; ring)
    simp_rw [ht, sub_div, Finset.sum_sub_distrib, ← Finset.sum_div]
    rw [sum_sin_int_collocationNode (by dsimp [z₁]; omega),
      sum_sin_int_collocationNode (by dsimp [z₂]; omega)]
    ring
  rw [fourierWeightMat_def]
  refine fin_fourierModes_cases ?_ ?_ ?_ i
  · refine fin_fourierModes_cases ?_ ?_ ?_ i'
    · simp [Nat.cast_add, Nat.cast_mul]
    · intro k; simp [h0c k]
    · intro k; simp [h0s k]
  · intro k₁; refine fin_fourierModes_cases ?_ ?_ ?_ i'
    · simp [h0c k₁]
    · intro k₂
      let z₁ : ℤ := (k₁.val : ℤ) - k₂.val
      let z₂ : ℤ := (k₁.val : ℤ) + k₂.val + 2
      have ht : ∀ j : Fin (2 * N + 1),
          fourierBasisRow N (collocationNode N j) (cosModeIdx k₁) *
            fourierBasisRow N (collocationNode N j) (cosModeIdx k₂) =
          (Real.cos (2 * Real.pi * (z₁ : ℝ) * collocationNode N j) +
            Real.cos (2 * Real.pi * (z₂ : ℝ) * collocationNode N j)) / 2 := fun j ↦ by
        simp only [fourierBasisRow_cosModeIdx, cos_mul_cos]
        congr 2 <;> (congr 1; dsimp [z₁, z₂]; push_cast; ring)
      simp_rw [ht, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [sum_cos_int_collocationNode (by dsimp [z₁]; omega),
        sum_cos_int_collocationNode (by dsimp [z₂]; omega), Matrix.diagonal_apply]
      have hs : z₂ ≠ 0 := by dsimp [z₂]; omega
      by_cases hk : k₁ = k₂
      · subst hk; have hd : z₁ = 0 := by dsimp [z₁]; omega
        simp [hd, hs]; ring
      · have hd : z₁ ≠ 0 := by
          have : k₁.val ≠ k₂.val := fun h ↦ hk (Fin.ext h); dsimp [z₁]; omega
        simp [hk, hd, hs]
    · intro k₂; simp [hcs k₁ k₂]
  · intro k₁; refine fin_fourierModes_cases ?_ ?_ ?_ i'
    · simp [h0s k₁]
    · intro k₂; simp_rw [mul_comm (fourierBasisRow N _ (sinModeIdx k₁))]; simp [hcs k₂ k₁]
    · intro k₂
      let z₁ : ℤ := (k₁.val : ℤ) - k₂.val
      let z₂ : ℤ := (k₁.val : ℤ) + k₂.val + 2
      have ht : ∀ j : Fin (2 * N + 1),
          fourierBasisRow N (collocationNode N j) (sinModeIdx k₁) *
            fourierBasisRow N (collocationNode N j) (sinModeIdx k₂) =
          (Real.cos (2 * Real.pi * (z₁ : ℝ) * collocationNode N j) -
            Real.cos (2 * Real.pi * (z₂ : ℝ) * collocationNode N j)) / 2 := fun j ↦ by
        simp only [fourierBasisRow_sinModeIdx, sin_mul_sin]
        congr 2 <;> (congr 1; dsimp [z₁, z₂]; push_cast; ring)
      simp_rw [ht, sub_div, Finset.sum_sub_distrib, ← Finset.sum_div]
      rw [sum_cos_int_collocationNode (by dsimp [z₁]; omega),
        sum_cos_int_collocationNode (by dsimp [z₂]; omega), Matrix.diagonal_apply]
      have hs : z₂ ≠ 0 := by dsimp [z₂]; omega
      by_cases hk : k₁ = k₂
      · subst hk; have hd : z₁ = 0 := by dsimp [z₁]; omega
        simp [hd, hs]; ring
      · have hd : z₁ ≠ 0 := by
          have : k₁.val ≠ k₂.val := fun h ↦ hk (Fin.ext h); dsimp [z₁]; omega
        simp [hk, hd, hs]

private lemma diag_two_mul_weight (N : ℕ) :
    Matrix.diagonal (fun i : Fin (2 * N + 1) ↦ if i.val = 0 then (1 : ℝ) else 2) *
      fourierWeightMat N = 1 := by
  rw [fourierWeightMat_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 1
  congr 1; ext i; by_cases hi : i.val = 0 <;> simp [hi]

private lemma weight_mul_diag_two (N : ℕ) :
    fourierWeightMat N *
      Matrix.diagonal (fun i : Fin (2 * N + 1) ↦ if i.val = 0 then (1 : ℝ) else 2) = 1 := by
  rw [fourierWeightMat_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 1
  congr 1; ext i; by_cases hi : i.val = 0 <;> simp [hi]

/-- The forward Fourier collocation matrix `𝓕` is a left inverse of `𝓕⁻¹`. -/
@[simp]
theorem fourierMat_mul_fourierInvMat (N : ℕ) : fourierMat N * fourierInvMat N = 1 := by
  have hM : (2 * N + 1 : ℝ) ≠ 0 := by positivity
  have hgram : (fourierInvMat N)ᵀ * fourierInvMat N = (2 * N + 1 : ℝ) • fourierWeightMat N := by
    ext i i'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, fourierInvMat_apply, Matrix.smul_apply,
      smul_eq_mul, sum_fourierBasisRow_mul_collocationNode]
  rw [fourierMat_def, Matrix.smul_mul, Matrix.mul_assoc, hgram, Matrix.mul_smul,
    diag_two_mul_weight, smul_smul, one_div_mul_cancel hM, one_smul]

/-- The inverse and forward Fourier collocation matrices satisfy `𝓕⁻¹ 𝓕 = I`. -/
@[simp]
theorem fourierInvMat_mul_fourierMat (N : ℕ) : fourierInvMat N * fourierMat N = 1 :=
  mul_eq_one_comm.mp (fourierMat_mul_fourierInvMat N)

/-- The forward Fourier collocation matrix `𝓕` is an invertible `(2N + 1) × (2N + 1)` matrix. -/
theorem isUnit_fourierMat (N : ℕ) : IsUnit (fourierMat N) :=
  isUnit_iff_exists_inv.mpr ⟨fourierInvMat N, fourierMat_mul_fourierInvMat N⟩

/-- The inverse Fourier collocation matrix `𝓕⁻¹` is an invertible `(2N + 1) × (2N + 1)` matrix. -/
theorem isUnit_fourierInvMat (N : ℕ) : IsUnit (fourierInvMat N) :=
  isUnit_iff_exists_inv.mpr ⟨fourierMat N, fourierInvMat_mul_fourierMat N⟩

/-- The nonsingular inverse of `fourierMat N` equals `fourierInvMat N`. -/
@[simp]
theorem fourierMat_inv_eq (N : ℕ) : (fourierMat N)⁻¹ = fourierInvMat N := by
  have hdet : IsUnit (fourierMat N).det :=
    Matrix.isUnit_det_of_right_inverse (fourierMat_mul_fourierInvMat N)
  calc
    (fourierMat N)⁻¹ = (fourierMat N)⁻¹ * (fourierMat N * fourierInvMat N) := by
      rw [fourierMat_mul_fourierInvMat, Matrix.mul_one]
    _ = ((fourierMat N)⁻¹ * fourierMat N) * fourierInvMat N := (Matrix.mul_assoc _ _ _).symm
    _ = fourierInvMat N := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Weighted discrete orthogonality identity `𝓕ᵀ W 𝓕 = (2N + 1)⁻¹ I`. -/
theorem fourierMat_transpose_mul_weight_mul_fourierMat (N : ℕ) :
    (fourierMat N)ᵀ * fourierWeightMat N * fourierMat N = (1 / (2 * N + 1 : ℝ)) • 1 := by
  have hw : fourierWeightMat N * fourierMat N = (1 / (2 * N + 1 : ℝ)) • (fourierInvMat N)ᵀ := by
    rw [fourierMat_def, Matrix.mul_smul, ← Matrix.mul_assoc, weight_mul_diag_two, Matrix.one_mul]
  rw [Matrix.mul_assoc, hw, Matrix.mul_smul, ← Matrix.transpose_mul, fourierInvMat_mul_fourierMat,
    Matrix.transpose_one]

/-- Explicit diagonal form of `𝓕 𝓕ᵀ = (2N + 1)⁻¹ diag(1, 2, …, 2)`. -/
theorem fourierMat_mul_transpose_eq (N : ℕ) :
    fourierMat N * (fourierMat N)ᵀ =
      (1 / (2 * N + 1 : ℝ)) •
        Matrix.diagonal (fun i : Fin (2 * N + 1) ↦ if i.val = 0 then (1 : ℝ) else 2) := by
  have htr : (fourierInvMat N)ᵀ * (fourierMat N)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, fourierMat_mul_fourierInvMat, Matrix.transpose_one]
  nth_rw 1 [fourierMat_def]
  rw [Matrix.smul_mul, Matrix.mul_assoc, htr, Matrix.mul_one]

private def coeffVec {E : Type*} (N : ℕ) (a₀ : E) (a b : Fin N → E) (i : Fin (2 * N + 1)) : E :=
  match (modeEquiv N).symm i with
  | none => a₀
  | some (Sum.inl k) => a k
  | some (Sum.inr k) => b k

private lemma exists_fourierBasis_expansion {E : Type*} [AddCommMonoid E] [Module ℝ E] {N : ℕ}
    {γ : ℝ → E} (hγ : IsTrigPoly N γ) :
    ∃ c : Fin (2 * N + 1) → E, ∀ φ : ℝ,
      γ φ = ∑ i : Fin (2 * N + 1), fourierBasisRow N φ i • c i := by
  rcases hγ with ⟨a₀, a, b, hγ⟩
  refine ⟨coeffVec N a₀ a b, fun φ ↦ ?_⟩
  have h0 : (modeEquiv N).symm 0 = none := (modeEquiv N).symm_apply_eq.mpr rfl
  rw [sum_fourierModes, fourierBasisRow_zero_mode, one_smul, hγ φ]
  simp only [coeffVec, h0]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : (modeEquiv N).symm (cosModeIdx k) = some (Sum.inl k) :=
    (modeEquiv N).symm_apply_eq.mpr rfl
  have hs : (modeEquiv N).symm (sinModeIdx k) = some (Sum.inr k) :=
    (modeEquiv N).symm_apply_eq.mpr rfl
  simp [hc, hs]

/-- Exact trigonometric collocation interpolation on any real vector space: if `γ` is a
trigonometric polynomial of degree at most `N`, then `γ φ` is recovered for all `φ : ℝ` from its
values at the `2N + 1` collocation nodes via `fourierBasisRow N φ ᵥ* fourierMat N`. -/
theorem IsTrigPoly.eq_sum_collocationNode {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    {γ : ℝ → E} (hγ : IsTrigPoly N γ) (φ : ℝ) :
    γ φ = ∑ j : Fin (2 * N + 1),
      ((fourierBasisRow N φ ᵥ* fourierMat N) j) • γ (collocationNode N j) := by
  rcases exists_fourierBasis_expansion hγ with ⟨c, hc⟩
  have hinv : (fourierBasisRow N φ ᵥ* fourierMat N) ᵥ* fourierInvMat N = fourierBasisRow N φ := by
    rw [Matrix.vecMul_vecMul, fourierMat_mul_fourierInvMat, Matrix.vecMul_one]
  calc
    γ φ = ∑ i : Fin (2 * N + 1),
          (((fourierBasisRow N φ ᵥ* fourierMat N) ᵥ* fourierInvMat N) i) • c i := by
      rw [hinv, ← hc φ]
    _ = ∑ i : Fin (2 * N + 1), ∑ j : Fin (2 * N + 1),
          ((fourierBasisRow N φ ᵥ* fourierMat N) j * fourierInvMat N j i) • c i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.vecMul, dotProduct, Finset.sum_smul]
    _ = ∑ j : Fin (2 * N + 1),
          ((fourierBasisRow N φ ᵥ* fourierMat N) j) • γ (collocationNode N j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [mul_smul, ← Finset.smul_sum, hc (collocationNode N j)]; rfl

/-- Exact trigonometric collocation interpolation in `EuclideanSpace ℝ (Fin n)`. -/
theorem trigPoly_eq_sum_collocationNode {n N : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsTrigPoly N γ) (φ : ℝ) :
    γ φ = ∑ j : Fin (2 * N + 1),
      ((fourierBasisRow N φ ᵥ* fourierMat N) j) • γ (collocationNode N j) :=
  hγ.eq_sum_collocationNode φ

private lemma replicateRow_kronecker_one_mulVec_collocationVec {n N : ℕ}
    (v : Fin (2 * N + 1) → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) (r : Fin n) :
    (((Matrix.replicateRow (Fin 1) v) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
        collocationVec N γ) (0, r) =
      (∑ j : Fin (2 * N + 1), v j • γ (collocationNode N j)).ofLp r := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.replicateRow_apply, Matrix.one_apply, collocationVec_apply, WithLp.ofLp_sum,
    Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hs; simp [hs.symm]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma replicateRow_mul_eq {l m : Type*} [Fintype l] (v : l → ℝ) (A : Matrix l m ℝ) :
    Matrix.replicateRow (Fin 1) v * A = Matrix.replicateRow (Fin 1) (v ᵥ* A) := by
  ext _ j; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

/-- Exact collocation interpolation in Kronecker-product form:
`((B(φ) 𝓕 ⊗ I_n) G)_{(0, r)} = γ_r(φ)`. -/
theorem trigPoly_kronecker_collocationVec_eq {n N : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsTrigPoly N γ) (φ : ℝ) (r : Fin n) :
    (((Matrix.replicateRow (Fin 1) (fourierBasisRow N φ) * fourierMat N) ⊗ₖ
        (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ collocationVec N γ) (0, r) =
      (γ φ).ofLp r := by
  rw [replicateRow_mul_eq, replicateRow_kronecker_one_mulVec_collocationVec,
    ← trigPoly_eq_sum_collocationNode hγ φ]

/-! ### Phase-rotation, spectral differentiation, and group/orthogonality identities -/

/-- Addition law `B(φ + ρ) = B(φ) 𝓡(ρ)` expressing phase translation of the Fourier basis row via
right-multiplication by the rotation matrix `fourierRotMat N ρ`. -/
theorem fourierBasisRow_add (N : ℕ) (φ ρ : ℝ) :
    fourierBasisRow N (φ + ρ) = fourierBasisRow N φ ᵥ* fourierRotMat N ρ := by
  ext j; rw [Matrix.vecMul, dotProduct, sum_fourierModes]
  refine fin_fourierModes_cases ?_ ?_ ?_ j
  · simp [fourierRotMat_zero_right_of_ne]
  · intro k
    rw [fourierRotMat_zero_left_of_ne ρ (cosModeIdx_ne_zero k), mul_zero, zero_add,
      Finset.sum_eq_single k]
    · simp only [fourierBasisRow_cosModeIdx, fourierBasisRow_sinModeIdx, fourierRotMat_cos_cos,
        fourierRotMat_sin_cos, ↓reduceIte]
      have harg : 2 * Real.pi * (k.val + 1 : ℝ) * (φ + ρ) =
          2 * Real.pi * (k.val + 1 : ℝ) * φ + 2 * Real.pi * (k.val + 1 : ℝ) * ρ := by ring
      rw [harg, Real.cos_add]; ring
    · intro k' _ hk'; simp [hk']
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · intro k
    rw [fourierRotMat_zero_left_of_ne ρ (sinModeIdx_ne_zero k), mul_zero, zero_add,
      Finset.sum_eq_single k]
    · simp only [fourierBasisRow_cosModeIdx, fourierBasisRow_sinModeIdx, fourierRotMat_cos_sin,
        fourierRotMat_sin_sin, ↓reduceIte]
      have harg : 2 * Real.pi * (k.val + 1 : ℝ) * (φ + ρ) =
          2 * Real.pi * (k.val + 1 : ℝ) * φ + 2 * Real.pi * (k.val + 1 : ℝ) * ρ := by ring
      rw [harg, Real.sin_add]; ring
    · intro k' _ hk'; simp [hk']
    · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Phase-shifted trigonometric collocation interpolation:
`γ(φ + ρ) = ∑ j, (B(φ) 𝓡(ρ) 𝓕)_j • γ(φ_{1, j})`. -/
theorem trigPoly_add_eq_sum_collocationNode {n N : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsTrigPoly N γ) (φ ρ : ℝ) :
    γ (φ + ρ) = ∑ j : Fin (2 * N + 1),
      ((fourierBasisRow N φ ᵥ* fourierRotMat N ρ ᵥ* fourierMat N) j) •
        γ (collocationNode N j) := by
  rw [← fourierBasisRow_add, trigPoly_eq_sum_collocationNode hγ (φ + ρ)]

/-- Phase-shifted collocation interpolation in Kronecker-product form:
`((B(φ) 𝓡(ρ) 𝓕 ⊗ I_n) G)_{(0, r)} = γ_r(φ + ρ)`. -/
theorem trigPoly_add_kronecker_collocationVec_eq {n N : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsTrigPoly N γ) (φ ρ : ℝ) (r : Fin n) :
    (((Matrix.replicateRow (Fin 1) (fourierBasisRow N φ) * fourierRotMat N ρ * fourierMat N) ⊗ₖ
        (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ collocationVec N γ) (0, r) =
      (γ (φ + ρ)).ofLp r := by
  rw [replicateRow_mul_eq, replicateRow_mul_eq, replicateRow_kronecker_one_mulVec_collocationVec,
    ← trigPoly_add_eq_sum_collocationNode hγ φ ρ]

/-- Entrywise derivative of `fourierBasisRow N` with respect to `φ`. -/
theorem hasDerivAt_fourierBasisRow_apply (N : ℕ) (φ : ℝ) (j : Fin (2 * N + 1)) :
    HasDerivAt (fun x ↦ fourierBasisRow N x j) ((fourierBasisRow N φ ᵥ* fourierDiffMat N) j) φ := by
  rw [Matrix.vecMul, dotProduct, sum_fourierModes]
  refine fin_fourierModes_cases ?_ ?_ ?_ j
  · simp only [fourierBasisRow_zero_mode, fourierDiffMat_zero_right, mul_zero, add_zero,
      Finset.sum_const_zero]
    exact hasDerivAt_const φ 1
  · intro k
    simp only [fourierBasisRow_cosModeIdx, fourierDiffMat_zero_left, mul_zero, zero_add]
    rw [Finset.sum_eq_single k]
    · simp only [fourierBasisRow_sinModeIdx, fourierDiffMat_cos_cos, fourierDiffMat_sin_cos,
        ↓reduceIte, mul_zero, zero_add]
      have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * (k.val + 1 : ℝ) * x)
          (2 * Real.pi * (k.val + 1 : ℝ)) φ := by
        simpa using (hasDerivAt_id φ).const_mul (2 * Real.pi * (k.val + 1 : ℝ))
      exact hlin.cos.congr_deriv (by ring)
    · intro k' _ hk'; simp [hk']
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · intro k
    simp only [fourierBasisRow_sinModeIdx, fourierDiffMat_zero_left, mul_zero, zero_add]
    rw [Finset.sum_eq_single k]
    · simp only [fourierBasisRow_cosModeIdx, fourierDiffMat_cos_sin, fourierDiffMat_sin_sin,
        ↓reduceIte, mul_zero, add_zero]
      have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * (k.val + 1 : ℝ) * x)
          (2 * Real.pi * (k.val + 1 : ℝ)) φ := by
        simpa using (hasDerivAt_id φ).const_mul (2 * Real.pi * (k.val + 1 : ℝ))
      exact hlin.sin.congr_deriv (by ring)
    · intro k' _ hk'; simp [hk']
    · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Derivative identity `B'(φ) = B(φ) 𝓓` for the real Fourier basis row vector. -/
theorem hasDerivAt_fourierBasisRow (N : ℕ) (φ : ℝ) :
    HasDerivAt (fourierBasisRow N) (fourierBasisRow N φ ᵥ* fourierDiffMat N) φ :=
  hasDerivAt_pi.mpr (hasDerivAt_fourierBasisRow_apply N φ)

/-- Entrywise derivative of `fourierRotMat N` with respect to the phase shift `ρ`. -/
theorem hasDerivAt_fourierRotMat_apply (N : ℕ) (ρ : ℝ) (i j : Fin (2 * N + 1)) :
    HasDerivAt (fun r ↦ fourierRotMat N r i j)
      ((fourierRotMat N ρ * fourierDiffMat N) i j) ρ := by
  have hrep : ∀ r : ℝ,
      ∑ l : Fin (2 * N + 1),
        fourierMat N i l * fourierBasisRow N (collocationNode N l + r) j =
      fourierRotMat N r i j := fun r ↦ by
    have hinv : ∀ l : Fin (2 * N + 1),
        fourierBasisRow N (collocationNode N l + r) j =
          (fourierInvMat N * fourierRotMat N r) l j := fun l ↦ by
      rw [fourierBasisRow_add]; rfl
    simp_rw [hinv]
    change (fourierMat N * (fourierInvMat N * fourierRotMat N r)) i j = _
    rw [← Matrix.mul_assoc, fourierMat_mul_fourierInvMat, Matrix.one_mul]
  have hsum : HasDerivAt
      (fun r ↦ ∑ l : Fin (2 * N + 1),
        fourierMat N i l * fourierBasisRow N (collocationNode N l + r) j)
      (∑ l : Fin (2 * N + 1),
        fourierMat N i l *
          ((fourierBasisRow N (collocationNode N l + ρ) ᵥ* fourierDiffMat N) j * 1)) ρ := by
    refine HasDerivAt.fun_sum fun l _ ↦ ?_
    have hsh : HasDerivAt (fun r ↦ collocationNode N l + r) 1 ρ := by
      simpa using (hasDerivAt_id ρ).const_add (collocationNode N l)
    exact ((hasDerivAt_fourierBasisRow_apply N (collocationNode N l + ρ) j).comp ρ hsh).const_mul
      (fourierMat N i l)
  rw [show (fun r ↦ ∑ l : Fin (2 * N + 1),
      fourierMat N i l * fourierBasisRow N (collocationNode N l + r) j) =
      fun r ↦ fourierRotMat N r i j from funext hrep] at hsum
  refine hsum.congr_deriv ?_
  have hd : ∀ l : Fin (2 * N + 1),
      (fourierBasisRow N (collocationNode N l + ρ) ᵥ* fourierDiffMat N) j * 1 =
        (fourierInvMat N * (fourierRotMat N ρ * fourierDiffMat N)) l j := fun l ↦ by
    rw [mul_one, fourierBasisRow_add, Matrix.vecMul_vecMul]; rfl
  simp_rw [hd]
  change (fourierMat N * (fourierInvMat N * (fourierRotMat N ρ * fourierDiffMat N))) i j = _
  rw [← Matrix.mul_assoc, fourierMat_mul_fourierInvMat, Matrix.one_mul]

open scoped Matrix.Norms.Elementwise in
/-- Matrix derivative identity `𝓡'(ρ) = 𝓡(ρ) 𝓓` for the Fourier rotation matrix. -/
theorem hasDerivAt_fourierRotMat (N : ℕ) (ρ : ℝ) :
    HasDerivAt (fourierRotMat N) (fourierRotMat N ρ * fourierDiffMat N) ρ :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr (hasDerivAt_fourierRotMat_apply N ρ i)

/-- At zero phase shift, the Fourier rotation matrix is the identity matrix. -/
@[simp]
theorem fourierRotMat_zero (N : ℕ) : fourierRotMat N 0 = 1 := by
  ext i j
  refine fin_fourierModes_cases ?_ ?_ ?_ i <;> refine fin_fourierModes_cases ?_ ?_ ?_ j <;>
    simp [Matrix.one_apply]

/-- One-parameter group law `𝓡(ρ₁ + ρ₂) = 𝓡(ρ₁) 𝓡(ρ₂)` for Fourier rotation matrices. -/
theorem fourierRotMat_add (N : ℕ) (ρ₁ ρ₂ : ℝ) :
    fourierRotMat N (ρ₁ + ρ₂) = fourierRotMat N ρ₁ * fourierRotMat N ρ₂ := by
  have hmat : fourierInvMat N * fourierRotMat N (ρ₁ + ρ₂) =
      fourierInvMat N * (fourierRotMat N ρ₁ * fourierRotMat N ρ₂) := by
    ext l j
    change (fourierBasisRow N (collocationNode N l) ᵥ* fourierRotMat N (ρ₁ + ρ₂)) j =
      (fourierBasisRow N (collocationNode N l) ᵥ*
        (fourierRotMat N ρ₁ * fourierRotMat N ρ₂)) j
    rw [← Matrix.vecMul_vecMul, ← fourierBasisRow_add, ← fourierBasisRow_add,
      ← fourierBasisRow_add, add_assoc]
  calc
    fourierRotMat N (ρ₁ + ρ₂) =
        fourierMat N * (fourierInvMat N * fourierRotMat N (ρ₁ + ρ₂)) := by
      rw [← Matrix.mul_assoc, fourierMat_mul_fourierInvMat, Matrix.one_mul]
    _ = fourierRotMat N ρ₁ * fourierRotMat N ρ₂ := by
      rw [hmat, ← Matrix.mul_assoc, fourierMat_mul_fourierInvMat, Matrix.one_mul]

/-- Transpose of `fourierRotMat N ρ` equals the inverse rotation `fourierRotMat N (-ρ)`. -/
theorem fourierRotMat_transpose (N : ℕ) (ρ : ℝ) :
    (fourierRotMat N ρ)ᵀ = fourierRotMat N (-ρ) := by
  ext i j; rw [Matrix.transpose_apply]
  refine fin_fourierModes_cases ?_ ?_ ?_ i <;> refine fin_fourierModes_cases ?_ ?_ ?_ j
  · simp
  · intro k; simp
  · intro k; simp
  · intro k; simp
  · intro k₁ k₂; by_cases hk : k₁ = k₂
    · subst hk; simp [mul_neg]
    · simp [hk, Ne.symm hk]
  · intro k₁ k₂; by_cases hk : k₁ = k₂
    · subst hk; simp [mul_neg]
    · simp [hk, Ne.symm hk]
  · intro k; simp
  · intro k₁ k₂; by_cases hk : k₁ = k₂
    · subst hk; simp [mul_neg]
    · simp [hk, Ne.symm hk]
  · intro k₁ k₂; by_cases hk : k₁ = k₂
    · subst hk; simp [mul_neg]
    · simp [hk, Ne.symm hk]

/-- Orthogonality `𝓡(ρ)ᵀ 𝓡(ρ) = I` of the Fourier rotation matrix. -/
@[simp]
theorem fourierRotMat_transpose_mul_self (N : ℕ) (ρ : ℝ) :
    (fourierRotMat N ρ)ᵀ * fourierRotMat N ρ = 1 := by
  rw [fourierRotMat_transpose, ← fourierRotMat_add, neg_add_cancel, fourierRotMat_zero]

/-- Orthogonality `𝓡(ρ) 𝓡(ρ)ᵀ = I` of the Fourier rotation matrix. -/
@[simp]
theorem fourierRotMat_mul_transpose (N : ℕ) (ρ : ℝ) :
    fourierRotMat N ρ * (fourierRotMat N ρ)ᵀ = 1 := by
  rw [fourierRotMat_transpose, ← fourierRotMat_add, add_neg_cancel, fourierRotMat_zero]

/-- Skew-symmetry `𝓓ᵀ = -𝓓` of the Fourier spectral differentiation matrix. -/
@[simp]
theorem fourierDiffMat_transpose (N : ℕ) : (fourierDiffMat N)ᵀ = -fourierDiffMat N := by
  ext i j; rw [Matrix.transpose_apply, Matrix.neg_apply]
  refine fin_fourierModes_cases ?_ ?_ ?_ i <;> refine fin_fourierModes_cases ?_ ?_ ?_ j
  · simp
  · intro k; simp
  · intro k; simp
  · intro k; simp
  · intro k₁ k₂; simp
  · intro k₁ k₂; by_cases hk : k₁ = k₂
    · subst hk; simp
    · simp [hk, Ne.symm hk]
  · intro k; simp
  · intro k₁ k₂; by_cases hk : k₁ = k₂
    · subst hk; simp
    · simp [hk, Ne.symm hk]
  · intro k₁ k₂; simp

private lemma mul_mode_diagonal_comm {N : ℕ}
    (M : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ)
    (h0l : ∀ j : Fin (2 * N + 1), j ≠ 0 → M 0 j = 0)
    (h0r : ∀ i : Fin (2 * N + 1), i ≠ 0 → M i 0 = 0) (c₀ c₁ : ℝ) :
    M * Matrix.diagonal (fun i : Fin (2 * N + 1) ↦ if i.val = 0 then c₀ else c₁) =
      Matrix.diagonal (fun i : Fin (2 * N + 1) ↦ if i.val = 0 then c₀ else c₁) * M := by
  ext i j; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj; simp [mul_comm]
    · simp [hj, h0l j hj]
  · by_cases hj : j = 0
    · subst hj
      have hi_val : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [hi_val, h0r i hi]
    · have hi_val : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      have hj_val : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [hi_val, hj_val, mul_comm]

/-- Rotation conjugation invariance `𝓡(ρ) 𝓕 𝓕ᵀ 𝓡(ρ)ᵀ = 𝓕 𝓕ᵀ`. -/
theorem fourierRotMat_conj_fourierMat_mul_transpose (N : ℕ) (ρ : ℝ) :
    fourierRotMat N ρ * (fourierMat N * (fourierMat N)ᵀ) * (fourierRotMat N ρ)ᵀ =
      fourierMat N * (fourierMat N)ᵀ := by
  rw [fourierMat_mul_transpose_eq, Matrix.mul_smul, Matrix.smul_mul,
    mul_mode_diagonal_comm (fourierRotMat N ρ)
      (fun _ hj ↦ fourierRotMat_zero_left_of_ne ρ hj)
      (fun _ hi ↦ fourierRotMat_zero_right_of_ne ρ hi),
    Matrix.mul_assoc, fourierRotMat_mul_transpose, Matrix.mul_one]

/-- Commutation `𝓡(ρ) W = W 𝓡(ρ)` of the Fourier rotation and weight matrices. -/
theorem fourierRotMat_mul_weight (N : ℕ) (ρ : ℝ) :
    fourierRotMat N ρ * fourierWeightMat N = fourierWeightMat N * fourierRotMat N ρ :=
  fourierWeightMat_def N ▸ mul_mode_diagonal_comm (fourierRotMat N ρ)
    (fun _ hj ↦ fourierRotMat_zero_left_of_ne ρ hj)
    (fun _ hi ↦ fourierRotMat_zero_right_of_ne ρ hi) 1 (1 / 2)

/-- Commutation `𝓓 W = W 𝓓` of the Fourier differentiation and weight matrices. -/
theorem fourierDiffMat_mul_weight (N : ℕ) :
    fourierDiffMat N * fourierWeightMat N = fourierWeightMat N * fourierDiffMat N :=
  fourierWeightMat_def N ▸ mul_mode_diagonal_comm (fourierDiffMat N)
    (fun j _ ↦ fourierDiffMat_zero_left N j)
    (fun i _ ↦ fourierDiffMat_zero_right N i) 1 (1 / 2)

/-- Skew-symmetry relation `𝓕ᵀ 𝓓ᵀ W 𝓕 = -(𝓕ᵀ W 𝓓 𝓕)` for the collocation derivative-quadrature
matrix in Appendix A. -/
theorem fourierMat_transpose_mul_diff_transpose_mul_weight_mul_fourierMat (N : ℕ) :
    (fourierMat N)ᵀ * (fourierDiffMat N)ᵀ * fourierWeightMat N * fourierMat N =
      -((fourierMat N)ᵀ * fourierWeightMat N * fourierDiffMat N * fourierMat N) := by
  rw [fourierDiffMat_transpose, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.mul_assoc (fourierMat N)ᵀ (fourierDiffMat N) (fourierWeightMat N),
    fourierDiffMat_mul_weight, ← Matrix.mul_assoc (fourierMat N)ᵀ]

/-! ### Continuous L²-orthogonality and exact trigonometric quadrature -/

/-- Unit periodicity `B(φ + 1) = B(φ)` of the real Fourier basis row vector. -/
theorem fourierBasisRow_periodic (N : ℕ) : Function.Periodic (fourierBasisRow N) 1 := fun φ ↦ by
  ext i
  refine fin_fourierModes_cases ?_ ?_ ?_ i
  · simp
  · intro k
    simp only [fourierBasisRow_cosModeIdx]
    have h : 2 * Real.pi * (k.val + 1 : ℝ) * (φ + 1) =
        2 * Real.pi * (k.val + 1 : ℝ) * φ + (k.val + 1 : ℕ) * (2 * Real.pi) := by
      push_cast; ring
    rw [h, Real.cos_add_nat_mul_two_pi]
  · intro k
    simp only [fourierBasisRow_sinModeIdx]
    have h : 2 * Real.pi * (k.val + 1 : ℝ) * (φ + 1) =
        2 * Real.pi * (k.val + 1 : ℝ) * φ + (k.val + 1 : ℕ) * (2 * Real.pi) := by
      push_cast; ring
    rw [h, Real.sin_add_nat_mul_two_pi]

private lemma continuous_fourierBasisRow_apply (N : ℕ) (i : Fin (2 * N + 1)) :
    Continuous (fun φ ↦ fourierBasisRow N φ i) :=
  continuous_iff_continuousAt.mpr fun φ ↦ (hasDerivAt_fourierBasisRow_apply N φ i).continuousAt

private lemma continuous_mul_fn {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun φ ↦ f φ * g φ) :=
  continuous_mul.comp (hf.prodMk hg)

private lemma continuous_sum_univ {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun φ ↦ ∑ i : ι, f i φ) := by
  classical
  refine Finset.induction_on Finset.univ continuous_const fun a s ha ih ↦ ?_
  simp only [Finset.sum_insert ha]
  exact continuous_add.comp ((hf a).prodMk ih)

private lemma intervalIntegral_sum_univ {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    (hf : ∀ i, Continuous (f i)) :
    (∫ φ in (0 : ℝ)..1, ∑ i : ι, f i φ) = ∑ i : ι, ∫ φ in (0 : ℝ)..1, f i φ := by
  classical
  have hsum : ∀ s : Finset ι,
      (∫ φ in (0 : ℝ)..1, ∑ i ∈ s, f i φ) = ∑ i ∈ s, ∫ φ in (0 : ℝ)..1, f i φ := fun s ↦ by
    refine Finset.induction_on s (by simp) fun a t ha ih ↦ ?_
    have ht_cont : Continuous (fun φ ↦ ∑ i ∈ t, f i φ) := by
      refine Finset.induction_on t continuous_const fun b u hb ihu ↦ ?_
      simp only [Finset.sum_insert hb]
      exact continuous_add.comp ((hf b).prodMk ihu)
    simp only [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add ((hf a).intervalIntegrable 0 1)
      (ht_cont.intervalIntegrable 0 1), ih]
  exact hsum Finset.univ

/-- Continuous L²-Gram identity `∫₀¹ B_i(φ) B_{i'}(φ) dφ = W_{i, i'}` on `[0, 1]`. -/
theorem intervalIntegral_fourierBasisRow_mul (N : ℕ) (i i' : Fin (2 * N + 1)) :
    (∫ φ in (0 : ℝ)..1, fourierBasisRow N φ i * fourierBasisRow N φ i') =
      fourierWeightMat N i i' := by
  let g : ℝ → ℝ := fun φ ↦ fourierBasisRow N φ i * fourierBasisRow N φ i'
  have hg_cont : Continuous g :=
    continuous_mul_fn (continuous_fourierBasisRow_apply N i) (continuous_fourierBasisRow_apply N i')
  have hg_per : Function.Periodic g 1 := fun φ ↦ by
    dsimp [g]; rw [fourierBasisRow_periodic N φ]
  have hshift : ∀ j : Fin (2 * N + 1),
      (∫ φ in (0 : ℝ)..1, g (φ + collocationNode N j)) = ∫ φ in (0 : ℝ)..1, g φ := fun j ↦ by
    rw [intervalIntegral.integral_comp_add_right g (collocationNode N j), zero_add,
      add_comm (1 : ℝ), hg_per.intervalIntegral_add_eq (collocationNode N j) 0, zero_add]
  have hsum_shift : ∀ φ : ℝ,
      ∑ j : Fin (2 * N + 1), g (φ + collocationNode N j) =
        (2 * N + 1 : ℝ) * fourierWeightMat N i i' := fun φ ↦ by
    have hpt : ∀ j : Fin (2 * N + 1),
        g (φ + collocationNode N j) =
          (fourierInvMat N * fourierRotMat N φ) j i *
            (fourierInvMat N * fourierRotMat N φ) j i' := fun j ↦ by
      dsimp [g]
      rw [add_comm φ, fourierBasisRow_add]
      rfl
    simp_rw [hpt]
    change ((fourierInvMat N * fourierRotMat N φ)ᵀ *
      (fourierInvMat N * fourierRotMat N φ)) i i' = _
    have hgram : (fourierInvMat N)ᵀ * fourierInvMat N = (2 * N + 1 : ℝ) • fourierWeightMat N := by
      ext r s
      simp [Matrix.mul_apply, sum_fourierBasisRow_mul_collocationNode]
    rw [Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (fourierInvMat N)ᵀ (fourierInvMat N), hgram, Matrix.smul_mul,
      Matrix.mul_smul, ← fourierRotMat_mul_weight, ← Matrix.mul_assoc,
      fourierRotMat_transpose_mul_self, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
  have hint_sum :
      (∑ j : Fin (2 * N + 1), ∫ φ in (0 : ℝ)..1, g (φ + collocationNode N j)) =
        ∫ φ in (0 : ℝ)..1, ∑ j : Fin (2 * N + 1), g (φ + collocationNode N j) :=
    (intervalIntegral_sum_univ fun j ↦
      hg_cont.comp (continuous_add.comp (continuous_id.prodMk continuous_const))).symm
  have hcard : (2 * N + 1 : ℝ) * (∫ φ in (0 : ℝ)..1, g φ) =
      (2 * N + 1 : ℝ) * fourierWeightMat N i i' := by
    calc
      (2 * N + 1 : ℝ) * (∫ φ in (0 : ℝ)..1, g φ)
          = ∑ _j : Fin (2 * N + 1), ∫ φ in (0 : ℝ)..1, g φ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; rfl
      _ = ∑ j : Fin (2 * N + 1), ∫ φ in (0 : ℝ)..1, g (φ + collocationNode N j) := by
            simp_rw [hshift]
      _ = ∫ φ in (0 : ℝ)..1, ∑ j : Fin (2 * N + 1), g (φ + collocationNode N j) := hint_sum
      _ = (2 * N + 1 : ℝ) * fourierWeightMat N i i' := by
            simp_rw [hsum_shift]; simp
  exact mul_left_cancel₀ (by positivity : (2 * N + 1 : ℝ) ≠ 0) hcard

private lemma inner_collocation_basis_eq {n N : ℕ} (v w : Fin (2 * N + 1) → ℝ)
    (μ γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    ⟪∑ j : Fin (2 * N + 1), v j • μ (collocationNode N j),
      ∑ l : Fin (2 * N + 1), w l • γ (collocationNode N l)⟫ =
      ∑ j : Fin (2 * N + 1), ∑ l : Fin (2 * N + 1),
        (v j * w l) * ⟪μ (collocationNode N j), γ (collocationNode N l)⟫ := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]

private lemma dotProduct_collocationVec_eq {n N : ℕ}
    (μ γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    collocationVec N μ ⬝ᵥ collocationVec N γ =
      ∑ j : Fin (2 * N + 1), ⟪μ (collocationNode N j), γ (collocationNode N j)⟫ := by
  simp only [dotProduct, Fintype.sum_prod_type, collocationVec_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private lemma dotProduct_kronecker_one_collocationVec {n N : ℕ}
    (A : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ)
    (μ γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    collocationVec N μ ⬝ᵥ ((A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ collocationVec N γ) =
      ∑ j : Fin (2 * N + 1), ∑ l : Fin (2 * N + 1),
        A j l * ⟪μ (collocationNode N j), γ (collocationNode N l)⟫ := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, collocationVec_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    ∑ r : Fin n, (μ (collocationNode N j)).ofLp r *
        ∑ l : Fin (2 * N + 1), ∑ s : Fin n,
          A j l * (if r = s then 1 else 0) * (γ (collocationNode N l)).ofLp s
      = ∑ r : Fin n, ∑ l : Fin (2 * N + 1),
          A j l * ((μ (collocationNode N j)).ofLp r * (γ (collocationNode N l)).ofLp r) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_eq_single r]
          · simp; ring
          · intro s _ hs; simp [hs.symm]
          · intro hr; exact absurd (Finset.mem_univ r) hr
    _ = ∑ l : Fin (2 * N + 1),
          A j l * ⟪μ (collocationNode N j), γ (collocationNode N l)⟫ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private lemma intervalIntegral_vecMul_mul_vecMul {N : ℕ}
    (P Q : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ) (j l : Fin (2 * N + 1)) :
    (∫ φ in (0 : ℝ)..1,
      (fourierBasisRow N φ ᵥ* P) j * (fourierBasisRow N φ ᵥ* Q) l) =
      (Pᵀ * fourierWeightMat N * Q) j l := by
  have hprod : ∀ φ : ℝ,
      (fourierBasisRow N φ ᵥ* P) j * (fourierBasisRow N φ ᵥ* Q) l =
        ∑ i : Fin (2 * N + 1), ∑ i' : Fin (2 * N + 1),
          (P i j * Q i' l) * (fourierBasisRow N φ i * fourierBasisRow N φ i') := fun φ ↦ by
    simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ ↦ by ring
  simp_rw [hprod]
  rw [intervalIntegral_sum_univ fun i ↦ continuous_sum_univ fun i' ↦
    continuous_mul_fn continuous_const
      (continuous_mul_fn (continuous_fourierBasisRow_apply N i)
        (continuous_fourierBasisRow_apply N i'))]
  have hinner : ∀ i : Fin (2 * N + 1),
      (∫ φ in (0 : ℝ)..1, ∑ i' : Fin (2 * N + 1),
        (P i j * Q i' l) * (fourierBasisRow N φ i * fourierBasisRow N φ i')) =
        ∑ i' : Fin (2 * N + 1), P i j * fourierWeightMat N i i' * Q i' l := fun i ↦ by
    rw [intervalIntegral_sum_univ fun i' ↦
      continuous_mul_fn continuous_const
        (continuous_mul_fn (continuous_fourierBasisRow_apply N i)
          (continuous_fourierBasisRow_apply N i'))]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral_fourierBasisRow_mul]
    ring
  simp_rw [hinner]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma continuous_vecMul_fourierBasisRow {N : ℕ}
    (P : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ) (j : Fin (2 * N + 1)) :
    Continuous (fun φ ↦ (fourierBasisRow N φ ᵥ* P) j) := by
  simp only [Matrix.vecMul, dotProduct]
  exact continuous_sum_univ fun i ↦
    continuous_mul_fn (continuous_fourierBasisRow_apply N i) continuous_const

private lemma intervalIntegral_sum_collocation {n N : ℕ}
    (P Q : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ)
    (μ γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    (∫ φ in (0 : ℝ)..1,
      ∑ j : Fin (2 * N + 1), ∑ l : Fin (2 * N + 1),
        ((fourierBasisRow N φ ᵥ* P) j * (fourierBasisRow N φ ᵥ* Q) l) *
          ⟪μ (collocationNode N j), γ (collocationNode N l)⟫) =
      collocationVec N μ ⬝ᵥ
        (((Pᵀ * fourierWeightMat N * Q) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
          collocationVec N γ) := by
  rw [dotProduct_kronecker_one_collocationVec,
    intervalIntegral_sum_univ fun j ↦ continuous_sum_univ fun l ↦
      continuous_mul_fn (continuous_mul_fn (continuous_vecMul_fourierBasisRow P j)
        (continuous_vecMul_fourierBasisRow Q l)) continuous_const]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral_sum_univ fun l ↦
    continuous_mul_fn (continuous_mul_fn (continuous_vecMul_fourierBasisRow P j)
      (continuous_vecMul_fourierBasisRow Q l)) continuous_const]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral_vecMul_mul_vecMul]

/-- Exact discrete quadrature `∫₀¹ ⟨μ(φ), γ(φ)⟩ dφ = (2N + 1)⁻¹ (M ⬝ᵥ G)` for trigonometric
polynomials `μ, γ` of degree at most `N` in `EuclideanSpace ℝ (Fin n)`. -/
theorem intervalIntegral_inner_trigPoly_eq {n N : ℕ} {μ γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hμ : IsTrigPoly N μ) (hγ : IsTrigPoly N γ) :
    (∫ φ in (0 : ℝ)..1, ⟪μ φ, γ φ⟫) =
      (1 / (2 * N + 1 : ℝ)) * (collocationVec N μ ⬝ᵥ collocationVec N γ) := by
  have hexp : ∀ φ : ℝ, ⟪μ φ, γ φ⟫ =
      ∑ j : Fin (2 * N + 1), ∑ l : Fin (2 * N + 1),
        ((fourierBasisRow N φ ᵥ* fourierMat N) j *
          (fourierBasisRow N φ ᵥ* fourierMat N) l) *
          ⟪μ (collocationNode N j), γ (collocationNode N l)⟫ := fun φ ↦ by
    rw [trigPoly_eq_sum_collocationNode hμ φ, trigPoly_eq_sum_collocationNode hγ φ,
      inner_collocation_basis_eq]
  simp_rw [hexp]
  rw [intervalIntegral_sum_collocation, fourierMat_transpose_mul_weight_mul_fourierMat,
    Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]

/-- Exact spectral derivative of a degree-`≤ N` trigonometric polynomial in a real normed space,
expressed via `fourierBasisRow N φ ᵥ* (fourierDiffMat N * fourierMat N)` at the collocation
nodes. -/
theorem IsTrigPoly.hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {γ : ℝ → E} (hγ : IsTrigPoly N γ) (φ : ℝ) :
    HasDerivAt γ (∑ l : Fin (2 * N + 1),
      ((fourierBasisRow N φ ᵥ* (fourierDiffMat N * fourierMat N)) l) •
        γ (collocationNode N l)) φ := by
  have hfun : γ = fun x ↦ ∑ l : Fin (2 * N + 1),
      ((fourierBasisRow N x ᵥ* fourierMat N) l) • γ (collocationNode N l) :=
    funext hγ.eq_sum_collocationNode
  nth_rw 1 [hfun]
  refine HasDerivAt.fun_sum fun l _ ↦ ?_
  have hsc : HasDerivAt (fun x ↦ (fourierBasisRow N x ᵥ* fourierMat N) l)
      ((fourierBasisRow N φ ᵥ* (fourierDiffMat N * fourierMat N)) l) φ := by
    simp only [Matrix.vecMul, dotProduct]
    refine (HasDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_fourierBasisRow_apply N φ i).mul_const (fourierMat N i l)).congr_deriv ?_
    simp only [Matrix.vecMul, Matrix.mul_apply, dotProduct, Finset.sum_mul, Finset.mul_sum,
      mul_assoc]
    exact Finset.sum_comm
  exact hsc.smul_const (γ (collocationNode N l))

private lemma neg_kronecker_one {n m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    (-A) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) = -(A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  ext p q; simp

/-- Exact discrete derivative-quadrature identity for trigonometric polynomials `μ, γ` of degree at
most `N`:
`∫₀¹ ⟨μ(φ), γ'(φ)⟩ dφ = M ⬝ᵥ ((𝓕ᵀ W 𝓓 𝓕 ⊗ I_n) G) = -M ⬝ᵥ ((𝓕ᵀ 𝓓ᵀ W 𝓕 ⊗ I_n) G)`. -/
theorem intervalIntegral_inner_trigPoly_deriv_eq {n N : ℕ} {μ γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hμ : IsTrigPoly N μ) (hγ : IsTrigPoly N γ) :
    (∫ φ in (0 : ℝ)..1, ⟪μ φ, deriv γ φ⟫) =
      -(collocationVec N μ ⬝ᵥ
        ((((fourierMat N)ᵀ * (fourierDiffMat N)ᵀ * fourierWeightMat N * fourierMat N) ⊗ₖ
          (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ collocationVec N γ)) := by
  have hexp : ∀ φ : ℝ, ⟪μ φ, deriv γ φ⟫ =
      ∑ j : Fin (2 * N + 1), ∑ l : Fin (2 * N + 1),
        ((fourierBasisRow N φ ᵥ* fourierMat N) j *
          (fourierBasisRow N φ ᵥ* (fourierDiffMat N * fourierMat N)) l) *
          ⟪μ (collocationNode N j), γ (collocationNode N l)⟫ := fun φ ↦ by
    rw [(hγ.hasDerivAt φ).deriv]
    nth_rw 1 [trigPoly_eq_sum_collocationNode hμ φ]
    exact inner_collocation_basis_eq _ _ μ γ
  simp_rw [hexp]
  rw [intervalIntegral_sum_collocation, ← Matrix.mul_assoc,
    ← neg_neg ((fourierMat N)ᵀ * fourierWeightMat N * fourierDiffMat N * fourierMat N),
    ← fourierMat_transpose_mul_diff_transpose_mul_weight_mul_fourierMat,
    neg_kronecker_one, Matrix.neg_mulVec, dotProduct_neg]

end Papers.arxiv_2404_13429
