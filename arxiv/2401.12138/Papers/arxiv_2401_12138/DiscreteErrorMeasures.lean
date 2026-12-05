/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuwei Geng, Jasdeep Singh, Lili Ju, Boris
   Kramer, Zhu Wang, "Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models
   for Equations with Gradient Structure", arXiv:2401.12138, https://arxiv.org/abs/2401.12138,
   DOI: https://doi.org/10.1016/j.cma.2024.117033. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian
public import Papers.arxiv_2401_12138.ErrorEstimate

/-!
# Time-Discretized Numerical Error Measures, Periodic Stencils, and Block POD Congruence

Formalization of Section 5.1 (`\label{sec:num_errors}`, lines 935–977), the gradient projection
error measure (`\label{sec:num}`, line 1534), and block POD symplectic congruence reduction
(lines 1098–1104 and 1479–1484) from Yuwei Geng, Jasdeep Singh, Lili Ju, Boris Kramer, and
Zhu Wang, *Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models for
Equations with Gradient Structure* (`arXiv:2401.12138`,
`manuscript_R1.tex`).

## Main declarations

- **Discrete numerical error measures (`\label{sec:num_errors}`, L940–954, L1534)**:
  `Papers.«arxiv-2401.12138».discreteApproxErrorMeasure`,
  `Papers.«arxiv-2401.12138».discreteProjErrorMeasure`,
  `Papers.«arxiv-2401.12138».discreteOptErrorMeasure`,
  `Papers.«arxiv-2401.12138».discreteGradProjErrorMeasure`,
  `Papers.«arxiv-2401.12138».discreteApproxErrorMeasure_nonneg`,
  `Papers.«arxiv-2401.12138».discreteProjErrorMeasure_nonneg`,
  `Papers.«arxiv-2401.12138».discreteOptErrorMeasure_nonneg`,
  `Papers.«arxiv-2401.12138».discreteGradProjErrorMeasure_nonneg`,
  `Papers.«arxiv-2401.12138».discreteGradProjErrorMeasure_eq_discreteProjErrorMeasure`,
  `Papers.«arxiv-2401.12138».discreteApproxErrorMeasure_eq_add`,
  `Papers.«arxiv-2401.12138».discreteApproxErrorMeasure_eq_add_reduced`,
  `Papers.«arxiv-2401.12138».discreteProjErrorMeasure_le_discreteApproxErrorMeasure`.
- **Periodic finite-difference stencils (L956–977)**:
  `Papers.«arxiv-2401.12138».periodicLaplacianNeg`,
  `Papers.«arxiv-2401.12138».isSymm_periodicLaplacianNeg`,
  `Papers.«arxiv-2401.12138».posSemidef_neg_periodicLaplacianNeg`,
  `Papers.«arxiv-2401.12138».isNegSemidef_periodicLaplacianNeg`,
  `Papers.«arxiv-2401.12138».periodicLaplacianNeg_mulVec`,
  `Papers.«arxiv-2401.12138».sum_periodicLaplacianNeg_mulVec`,
  `Papers.«arxiv-2401.12138».dotProduct_periodicLaplacianNeg_mulVec`,
  `Papers.«arxiv-2401.12138».periodicSkewDiff`,
  `Papers.«arxiv-2401.12138».periodicSkewDiff_transpose`,
  `Papers.«arxiv-2401.12138».periodicSkewDiff_mulVec`,
  `Papers.«arxiv-2401.12138».sum_periodicSkewDiff_mulVec`,
  `Papers.«arxiv-2401.12138».dotProduct_periodicSkewDiff_mulVec`.
- **Block POD subspaces and symplectic congruence (L1098–1104, L1479–1484)**:
  `Papers.«arxiv-2401.12138».blockPODBasis`,
  `Papers.«arxiv-2401.12138».blockPODBasis_isQOrthonormal`,
  `Papers.«arxiv-2401.12138».reducedOperator_blockPOD_canonicalSymplectic`,
  `Papers.«arxiv-2401.12138».reducedOperator_blockPOD_canonicalSymplectic_cotangent`.

## Source correspondence

- `manuscript_R1.tex`, strictly before `\end{document}`:
  - Section 5.1 (`\label{sec:num_errors}`, L940–954):
    `Papers.«arxiv-2401.12138».discreteApproxErrorMeasure`,
    `Papers.«arxiv-2401.12138».discreteProjErrorMeasure`,
    `Papers.«arxiv-2401.12138».discreteOptErrorMeasure`.
  - Section 5.1 (`\label{sec:num_errors}`, L956–977):
    `Papers.«arxiv-2401.12138».periodicLaplacianNeg` (`\mathbf{L}_n`),
    `Papers.«arxiv-2401.12138».periodicSkewDiff` (`\mathbf{S}_n`).
  - Section 5.2.1 (L1098–1104) & Section 5.2.3 (L1479–1484):
    `Papers.«arxiv-2401.12138».blockPODBasis`,
    `Papers.«arxiv-2401.12138».blockPODBasis_isQOrthonormal`,
    `Papers.«arxiv-2401.12138».reducedOperator_blockPOD_canonicalSymplectic`,
    `Papers.«arxiv-2401.12138».reducedOperator_blockPOD_canonicalSymplectic_cotangent`.
  - Section 5.2.3 (L1534): `Papers.«arxiv-2401.12138».discreteGradProjErrorMeasure`.
-/

public section

noncomputable section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2401_12138

/-! ### 1. Time-Discretized Numerical Error Measures -/

section DiscreteErrorMeasures

/-- Time-discretized ROM approximation error measure
`(T * ΔA / N) ∑_{j=0}^{N-1} ‖y(t^j) - Φ y_r(t^j)‖₂²`. -/
def discreteApproxErrorMeasure {n r : Type*} {N : ℕ} [Fintype n] [Fintype r]
    [DecidableEq n] (T dA : ℝ) (y : Fin N → n → ℝ) (yr : Fin N → r → ℝ) (Phi : Matrix n r ℝ) :
    ℝ :=
  (T * dA / (N : ℝ)) *
    ∑ j : Fin N, Matrix.qNormSq (1 : Matrix n n ℝ) (romApproxError Phi (y j) (yr j))

/-- Definitional expansion of `Papers.«arxiv-2401.12138».discreteApproxErrorMeasure`. -/
theorem discreteApproxErrorMeasure_def {n r : Type*} {N : ℕ} [Fintype n] [Fintype r]
    [DecidableEq n] (T dA : ℝ) (y : Fin N → n → ℝ) (yr : Fin N → r → ℝ)
    (Phi : Matrix n r ℝ) :
    discreteApproxErrorMeasure T dA y yr Phi =
      (T * dA / (N : ℝ)) *
        ∑ j : Fin N, Matrix.qNormSq (1 : Matrix n n ℝ) (romApproxError Phi (y j) (yr j)) := by
  rfl

/-- Nonnegativity of `Papers.«arxiv-2401.12138».discreteApproxErrorMeasure` when `0 ≤ T` and
`0 ≤ dA`. -/
theorem discreteApproxErrorMeasure_nonneg {n r : Type*} {N : ℕ} [Fintype n] [Fintype r]
    [DecidableEq n] {T dA : ℝ} (hT : 0 ≤ T) (hdA : 0 ≤ dA) (y : Fin N → n → ℝ)
    (yr : Fin N → r → ℝ) (Phi : Matrix n r ℝ) :
    0 ≤ discreteApproxErrorMeasure T dA y yr Phi := by
  rw [discreteApproxErrorMeasure_def]
  exact mul_nonneg (div_nonneg (mul_nonneg hT hdA) (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ Matrix.qNormSq_nonneg Matrix.PosDef.one.posSemidef _)

/-- Time-discretized POD projection error measure
`(T * ΔA / N) ∑_{j=0}^{N-1} ‖y(t^j) - Φ Φᵀ y(t^j)‖₂²`. -/
def discreteProjErrorMeasure {n r : Type*} {N : ℕ} [Fintype n] [Fintype r]
    [DecidableEq n] (T dA : ℝ) (y : Fin N → n → ℝ) (Phi : Matrix n r ℝ) : ℝ :=
  (T * dA / (N : ℝ)) *
    ∑ j : Fin N, Matrix.qNormSq (1 : Matrix n n ℝ) (projErrorRho Phi (y j))

/-- Definitional expansion of `Papers.«arxiv-2401.12138».discreteProjErrorMeasure`. -/
theorem discreteProjErrorMeasure_def {n r : Type*} {N : ℕ} [Fintype n] [Fintype r]
    [DecidableEq n] (T dA : ℝ) (y : Fin N → n → ℝ) (Phi : Matrix n r ℝ) :
    discreteProjErrorMeasure T dA y Phi =
      (T * dA / (N : ℝ)) *
        ∑ j : Fin N, Matrix.qNormSq (1 : Matrix n n ℝ) (projErrorRho Phi (y j)) := by
  rfl

/-- Nonnegativity of `Papers.«arxiv-2401.12138».discreteProjErrorMeasure` when `0 ≤ T` and
`0 ≤ dA`. -/
theorem discreteProjErrorMeasure_nonneg {n r : Type*} {N : ℕ} [Fintype n] [Fintype r]
    [DecidableEq n] {T dA : ℝ} (hT : 0 ≤ T) (hdA : 0 ≤ dA) (y : Fin N → n → ℝ)
    (Phi : Matrix n r ℝ) :
    0 ≤ discreteProjErrorMeasure T dA y Phi := by
  rw [discreteProjErrorMeasure_def]
  exact mul_nonneg (div_nonneg (mul_nonneg hT hdA) (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ Matrix.qNormSq_nonneg Matrix.PosDef.one.posSemidef _)

/-- Time-discretized GP-OpInf optimization error measure
`(T * ΔA / N) ∑_{j=0}^{N-1} ‖Φᵀ D_t[y^j] - D_r Φᵀ ∇_y H(y^j)‖₂²`. -/
def discreteOptErrorMeasure {n r : Type*} {N : ℕ} [Fintype n] [Fintype r]
    [DecidableEq r] (T dA : ℝ) (Dt_y y : Fin N → n → ℝ) (Dr : Matrix r r ℝ)
    (gradH : (n → ℝ) → (n → ℝ)) (Phi : Matrix n r ℝ) : ℝ :=
  (T * dA / (N : ℝ)) *
    ∑ j : Fin N, Matrix.qNormSq (1 : Matrix r r ℝ) (optErrorEta Phi Dr gradH (Dt_y j) (y j))

/-- Definitional expansion of `Papers.«arxiv-2401.12138».discreteOptErrorMeasure`. -/
theorem discreteOptErrorMeasure_def {n r : Type*} {N : ℕ} [Fintype n] [Fintype r]
    [DecidableEq r] (T dA : ℝ) (Dt_y y : Fin N → n → ℝ) (Dr : Matrix r r ℝ)
    (gradH : (n → ℝ) → (n → ℝ)) (Phi : Matrix n r ℝ) :
    discreteOptErrorMeasure T dA Dt_y y Dr gradH Phi =
      (T * dA / (N : ℝ)) * ∑ j : Fin N,
        Matrix.qNormSq (1 : Matrix r r ℝ) (optErrorEta Phi Dr gradH (Dt_y j) (y j)) := by
  rfl

/-- Nonnegativity of `Papers.«arxiv-2401.12138».discreteOptErrorMeasure` when `0 ≤ T` and
`0 ≤ dA`. -/
theorem discreteOptErrorMeasure_nonneg {n r : Type*} {N : ℕ} [Fintype n] [Fintype r]
    [DecidableEq r] {T dA : ℝ} (hT : 0 ≤ T) (hdA : 0 ≤ dA) (Dt_y y : Fin N → n → ℝ)
    (Dr : Matrix r r ℝ) (gradH : (n → ℝ) → (n → ℝ)) (Phi : Matrix n r ℝ) :
    0 ≤ discreteOptErrorMeasure T dA Dt_y y Dr gradH Phi := by
  rw [discreteOptErrorMeasure_def]
  exact mul_nonneg (div_nonneg (mul_nonneg hT hdA) (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ Matrix.qNormSq_nonneg Matrix.PosDef.one.posSemidef _)

/-- Time-discretized Hamiltonian gradient projection error measure
`(T * ΔA / N) ∑_{j=0}^{N-1} ‖∇H(y^j) - Φ Φᵀ ∇H(y^j)‖₂²`. -/
def discreteGradProjErrorMeasure {n r : Type*} {N : ℕ} [Fintype n] [Fintype r]
    [DecidableEq n] (T dA : ℝ) (y : Fin N → n → ℝ) (gradH : (n → ℝ) → (n → ℝ))
    (Phi : Matrix n r ℝ) : ℝ :=
  (T * dA / (N : ℝ)) *
    ∑ j : Fin N, Matrix.qNormSq (1 : Matrix n n ℝ) (gradH (y j) - (Phi * Phiᵀ) *ᵥ gradH (y j))

/-- Definitional expansion of `Papers.«arxiv-2401.12138».discreteGradProjErrorMeasure`. -/
theorem discreteGradProjErrorMeasure_def {n r : Type*} {N : ℕ} [Fintype n] [Fintype r]
    [DecidableEq n] (T dA : ℝ) (y : Fin N → n → ℝ) (gradH : (n → ℝ) → (n → ℝ))
    (Phi : Matrix n r ℝ) :
    discreteGradProjErrorMeasure T dA y gradH Phi =
      (T * dA / (N : ℝ)) *
        ∑ j : Fin N,
          Matrix.qNormSq (1 : Matrix n n ℝ) (gradH (y j) - (Phi * Phiᵀ) *ᵥ gradH (y j)) := by
  rfl

/-- `discreteGradProjErrorMeasure` equals `discreteProjErrorMeasure` applied to the gradient
snapshots `fun j ↦ gradH (y j)`. -/
theorem discreteGradProjErrorMeasure_eq_discreteProjErrorMeasure {n r : Type*} {N : ℕ}
    [Fintype n] [Fintype r] [DecidableEq n] (T dA : ℝ) (y : Fin N → n → ℝ)
    (gradH : (n → ℝ) → (n → ℝ)) (Phi : Matrix n r ℝ) :
    discreteGradProjErrorMeasure T dA y gradH Phi =
      discreteProjErrorMeasure T dA (fun j ↦ gradH (y j)) Phi := by
  rw [discreteGradProjErrorMeasure_def, discreteProjErrorMeasure_def]
  simp only [projErrorRho_def]

/-- Nonnegativity of `Papers.«arxiv-2401.12138».discreteGradProjErrorMeasure` when `0 ≤ T` and
`0 ≤ dA`. -/
theorem discreteGradProjErrorMeasure_nonneg {n r : Type*} {N : ℕ} [Fintype n]
    [Fintype r] [DecidableEq n] {T dA : ℝ} (hT : 0 ≤ T) (hdA : 0 ≤ dA) (y : Fin N → n → ℝ)
    (gradH : (n → ℝ) → (n → ℝ)) (Phi : Matrix n r ℝ) :
    0 ≤ discreteGradProjErrorMeasure T dA y gradH Phi := by
  rw [discreteGradProjErrorMeasure_eq_discreteProjErrorMeasure]
  exact discreteProjErrorMeasure_nonneg hT hdA _ Phi

/-- Discrete Pythagorean decomposition when `Phi` has orthonormal columns:
`discreteApproxErrorMeasure = discreteProjErrorMeasure + (T * dA / N) * ∑ j, ‖θ(t^j)‖₂²`. -/
theorem discreteApproxErrorMeasure_eq_add {n r : Type*} {N : ℕ} [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r] (T dA : ℝ) (y : Fin N → n → ℝ) (yr : Fin N → r → ℝ)
    {Phi : Matrix n r ℝ} (hPhi : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Phi) :
    discreteApproxErrorMeasure T dA y yr Phi =
      discreteProjErrorMeasure T dA y Phi +
        (T * dA / (N : ℝ)) *
          ∑ j : Fin N, Matrix.qNormSq (1 : Matrix n n ℝ) (reducedErrorTheta Phi (y j) (yr j)) := by
  rw [discreteApproxErrorMeasure_def, discreteProjErrorMeasure_def]
  have hsum : (∑ j : Fin N, Matrix.qNormSq (1 : Matrix n n ℝ) (romApproxError Phi (y j) (yr j))) =
      (∑ j : Fin N, Matrix.qNormSq (1 : Matrix n n ℝ) (projErrorRho Phi (y j))) +
        ∑ j : Fin N, Matrix.qNormSq (1 : Matrix n n ℝ) (reducedErrorTheta Phi (y j) (yr j)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ qNormSq_one_romApproxError hPhi (y j) (yr j)
  rw [hsum, mul_add]

/-- Reduced-coordinate form of `discreteApproxErrorMeasure_eq_add`:
`‖θ(t^j)‖₂² = ‖Φᵀ y(t^j) - y_r(t^j)‖₂²`. -/
theorem discreteApproxErrorMeasure_eq_add_reduced {n r : Type*} {N : ℕ} [Fintype n]
    [Fintype r] [DecidableEq n] [DecidableEq r] (T dA : ℝ) (y : Fin N → n → ℝ) (yr : Fin N → r → ℝ)
    {Phi : Matrix n r ℝ} (hPhi : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Phi) :
    discreteApproxErrorMeasure T dA y yr Phi =
      discreteProjErrorMeasure T dA y Phi +
        (T * dA / (N : ℝ)) *
          ∑ j : Fin N, Matrix.qNormSq (1 : Matrix r r ℝ) (Phiᵀ *ᵥ y j - yr j) := by
  rw [discreteApproxErrorMeasure_eq_add T dA y yr hPhi]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [reducedErrorTheta_eq_mulVec, hPhi.qNormSq_mulVec, Matrix.qNormSq_one]

/-- Projection error lower bound: when `Phi` has orthonormal columns, `0 ≤ T`, `0 ≤ dA`, and
`0 < N`, `discreteProjErrorMeasure ≤ discreteApproxErrorMeasure`. -/
theorem discreteProjErrorMeasure_le_discreteApproxErrorMeasure {n r : Type*} {N : ℕ}
    [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r] {T dA : ℝ}
    (hN : 0 < N) (hT : 0 ≤ T) (hdA : 0 ≤ dA) (y : Fin N → n → ℝ) (yr : Fin N → r → ℝ)
    {Phi : Matrix n r ℝ} (hPhi : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Phi) :
    discreteProjErrorMeasure T dA y Phi ≤ discreteApproxErrorMeasure T dA y yr Phi := by
  rw [discreteApproxErrorMeasure_eq_add T dA y yr hPhi]
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hθ : 0 ≤ (T * dA / (N : ℝ)) *
      ∑ j : Fin N, Matrix.qNormSq (1 : Matrix n n ℝ) (reducedErrorTheta Phi (y j) (yr j)) :=
    mul_nonneg (div_nonneg (mul_nonneg hT hdA) hN'.le)
      (Finset.sum_nonneg fun _ _ ↦ Matrix.qNormSq_nonneg Matrix.PosDef.one.posSemidef _)
  linarith

end DiscreteErrorMeasures

/-! ### 2. Periodic 1D Finite-Difference Stencil Matrices `L_n` and `S_n` -/

section PeriodicStencils

/-- Negative-semidefinite periodic 1D discrete second-derivative stencil
`-Matrix.periodicLaplacian n`, with diagonal `-2` and cyclic off-diagonal entries `+1`. -/
def periodicLaplacianNeg (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℝ :=
  -Matrix.periodicLaplacian n

/-- Definitional expansion of `Papers.«arxiv-2401.12138».periodicLaplacianNeg`. -/
theorem periodicLaplacianNeg_def (n : ℕ) [NeZero n] :
    periodicLaplacianNeg n = -Matrix.periodicLaplacian n := by
  rfl

@[simp, grind =] theorem periodicLaplacianNeg_apply (n : ℕ) [NeZero n] (i j : ZMod n) :
    periodicLaplacianNeg n i j =
      (if j = i + 1 then (1 : ℝ) else 0) + (if j = i - 1 then 1 else 0) -
        (if j = i then 2 else 0) := by
  rw [periodicLaplacianNeg_def, Matrix.neg_apply, Matrix.periodicLaplacian_apply]
  ring

/-- `periodicLaplacianNeg n` is symmetric. -/
theorem isSymm_periodicLaplacianNeg (n : ℕ) [NeZero n] : (periodicLaplacianNeg n).IsSymm := by
  rw [Matrix.IsSymm, periodicLaplacianNeg_def, transpose_neg,
    (Matrix.isSymm_periodicLaplacian n).eq]

/-- `(-periodicLaplacianNeg n).PosSemidef`. -/
theorem posSemidef_neg_periodicLaplacianNeg (n : ℕ) [NeZero n] :
    (-periodicLaplacianNeg n).PosSemidef := by
  rw [periodicLaplacianNeg_def, neg_neg]
  exact Matrix.posSemidef_periodicLaplacian n

/-- `periodicLaplacianNeg n` is negative semi-definite. -/
theorem isNegSemidef_periodicLaplacianNeg (n : ℕ) [NeZero n] :
    IsNegSemidef (periodicLaplacianNeg n) :=
  neg_posSemidef_imp_isNegSemidef (posSemidef_neg_periodicLaplacianNeg n)

/-- Stencil action `(periodicLaplacianNeg n *ᵥ u) i = u (i + 1) - 2 * u i + u (i - 1)`. -/
theorem periodicLaplacianNeg_mulVec (n : ℕ) [NeZero n] (u : ZMod n → ℝ) (i : ZMod n) :
    (periodicLaplacianNeg n *ᵥ u) i = u (i + 1) - 2 * u i + u (i - 1) := by
  rw [periodicLaplacianNeg_def, Matrix.neg_mulVec, Pi.neg_apply, Matrix.periodicLaplacian_mulVec]
  ring

/-- Conservation property: components of `periodicLaplacianNeg n *ᵥ u` sum to zero. -/
theorem sum_periodicLaplacianNeg_mulVec (n : ℕ) [NeZero n] (u : ZMod n → ℝ) :
    ∑ i : ZMod n, (periodicLaplacianNeg n *ᵥ u) i = 0 := by
  simp only [periodicLaplacianNeg_def, Matrix.neg_mulVec, Pi.neg_apply, Finset.sum_neg_distrib,
    Matrix.sum_periodicLaplacian_mulVec, neg_zero]

/-- Quadratic-form energy identity:
`u ⬝ᵥ periodicLaplacianNeg n *ᵥ u = -∑ i, (u (i + 1) - u i) ^ 2`. -/
theorem dotProduct_periodicLaplacianNeg_mulVec (n : ℕ) [NeZero n] (u : ZMod n → ℝ) :
    u ⬝ᵥ periodicLaplacianNeg n *ᵥ u = -∑ i : ZMod n, (u (i + 1) - u i) ^ 2 := by
  rw [periodicLaplacianNeg_def, Matrix.neg_mulVec, dotProduct_neg,
    Matrix.dotProduct_periodicLaplacian_mulVec]

/-- Periodic central-difference skew-symmetric matrix `D_n - D_nᵀ`, where
`D_n = Matrix.periodicDiffMatrix n`. -/
def periodicSkewDiff (n : ℕ) : Matrix (ZMod n) (ZMod n) ℝ :=
  Matrix.periodicDiffMatrix n - (Matrix.periodicDiffMatrix n)ᵀ

/-- Definitional expansion of `Papers.«arxiv-2401.12138».periodicSkewDiff`. -/
theorem periodicSkewDiff_def (n : ℕ) :
    periodicSkewDiff n = Matrix.periodicDiffMatrix n - (Matrix.periodicDiffMatrix n)ᵀ := by
  rfl

@[simp, grind =] theorem periodicSkewDiff_apply (n : ℕ) (i j : ZMod n) :
    periodicSkewDiff n i j =
      (if j = i + 1 then (1 : ℝ) else 0) - (if j = i - 1 then 1 else 0) := by
  rw [periodicSkewDiff_def, Matrix.sub_apply, Matrix.transpose_apply,
    Matrix.periodicDiffMatrix_apply, Matrix.periodicDiffMatrix_apply]
  have hiff : (i = j + 1) ↔ (j = i - 1) :=
    ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩
  have hiff2 : (i = j) ↔ (j = i) := eq_comm
  simp_rw [hiff, hiff2]
  ring

/-- `periodicSkewDiff n` is skew-symmetric for every `n : ℕ`. -/
theorem periodicSkewDiff_transpose (n : ℕ) :
    (periodicSkewDiff n)ᵀ = -periodicSkewDiff n := by
  rw [periodicSkewDiff_def, transpose_sub, transpose_transpose, neg_sub]

/-- Stencil action `(periodicSkewDiff n *ᵥ u) i = u (i + 1) - u (i - 1)`. -/
theorem periodicSkewDiff_mulVec (n : ℕ) [NeZero n] (u : ZMod n → ℝ) (i : ZMod n) :
    (periodicSkewDiff n *ᵥ u) i = u (i + 1) - u (i - 1) := by
  simp only [mulVec, dotProduct, periodicSkewDiff_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Conservation property: components of `periodicSkewDiff n *ᵥ u` sum to zero. -/
theorem sum_periodicSkewDiff_mulVec (n : ℕ) [NeZero n] (u : ZMod n → ℝ) :
    ∑ i : ZMod n, (periodicSkewDiff n *ᵥ u) i = 0 := by
  simp_rw [periodicSkewDiff_mulVec, Finset.sum_sub_distrib]
  have h1 : ∑ i : ZMod n, u (i + 1) = ∑ i : ZMod n, u i :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) u
  have h2 : ∑ i : ZMod n, u (i - 1) = ∑ i : ZMod n, u i :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod n)) u
  rw [h1, h2, sub_self]

/-- Quadratic-form identity: `u ⬝ᵥ periodicSkewDiff n *ᵥ u = 0`. -/
theorem dotProduct_periodicSkewDiff_mulVec (n : ℕ) [NeZero n] (u : ZMod n → ℝ) :
    u ⬝ᵥ periodicSkewDiff n *ᵥ u = 0 :=
  dotProduct_mulVec_skewSymm_eq_zero (periodicSkewDiff_transpose n) u

end PeriodicStencils

/-! ### 3. Block POD Subspaces and Symplectic Congruence Reduction -/

section BlockPOD

/-- Block-diagonal POD basis `Matrix.fromBlocks PhiU 0 0 PhiV` for split state vectors `(u, v)`. -/
def blockPODBasis {n₁ n₂ r₁ r₂ : Type*} (PhiU : Matrix n₁ r₁ ℝ) (PhiV : Matrix n₂ r₂ ℝ) :
    Matrix (n₁ ⊕ n₂) (r₁ ⊕ r₂) ℝ :=
  Matrix.fromBlocks PhiU 0 0 PhiV

/-- Definitional expansion of `Papers.«arxiv-2401.12138».blockPODBasis`. -/
theorem blockPODBasis_def {n₁ n₂ r₁ r₂ : Type*} (PhiU : Matrix n₁ r₁ ℝ)
    (PhiV : Matrix n₂ r₂ ℝ) :
    blockPODBasis PhiU PhiV = Matrix.fromBlocks PhiU 0 0 PhiV := by
  rfl

@[simp, grind =] theorem blockPODBasis_toBlocks₁₁ {n₁ n₂ r₁ r₂ : Type*}
    (PhiU : Matrix n₁ r₁ ℝ) (PhiV : Matrix n₂ r₂ ℝ) :
    (blockPODBasis PhiU PhiV).toBlocks₁₁ = PhiU := by
  rfl

@[simp, grind =] theorem blockPODBasis_toBlocks₁₂ {n₁ n₂ r₁ r₂ : Type*}
    (PhiU : Matrix n₁ r₁ ℝ) (PhiV : Matrix n₂ r₂ ℝ) :
    (blockPODBasis PhiU PhiV).toBlocks₁₂ = 0 := by
  rfl

@[simp, grind =] theorem blockPODBasis_toBlocks₂₁ {n₁ n₂ r₁ r₂ : Type*}
    (PhiU : Matrix n₁ r₁ ℝ) (PhiV : Matrix n₂ r₂ ℝ) :
    (blockPODBasis PhiU PhiV).toBlocks₂₁ = 0 := by
  rfl

@[simp, grind =] theorem blockPODBasis_toBlocks₂₂ {n₁ n₂ r₁ r₂ : Type*}
    (PhiU : Matrix n₁ r₁ ℝ) (PhiV : Matrix n₂ r₂ ℝ) :
    (blockPODBasis PhiU PhiV).toBlocks₂₂ = PhiV := by
  rfl

/-- Block-diagonal combination of orthonormal bases `PhiU` and `PhiV` is orthonormal. -/
theorem blockPODBasis_isQOrthonormal {n₁ n₂ r₁ r₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq r₁] [DecidableEq r₂]
    {PhiU : Matrix n₁ r₁ ℝ} {PhiV : Matrix n₂ r₂ ℝ}
    (hU : Matrix.IsQOrthonormal (1 : Matrix n₁ n₁ ℝ) PhiU)
    (hV : Matrix.IsQOrthonormal (1 : Matrix n₂ n₂ ℝ) PhiV) :
    Matrix.IsQOrthonormal (1 : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (blockPODBasis PhiU PhiV) := by
  have hU' : PhiUᵀ * PhiU = 1 := by
    simpa only [Matrix.mul_one] using (Matrix.isQOrthonormal_def (1 : Matrix n₁ n₁ ℝ) PhiU).mp hU
  have hV' : PhiVᵀ * PhiV = 1 := by
    simpa only [Matrix.mul_one] using (Matrix.isQOrthonormal_def (1 : Matrix n₂ n₂ ℝ) PhiV).mp hV
  rw [Matrix.isQOrthonormal_def, Matrix.mul_one, blockPODBasis_def, fromBlocks_transpose,
    fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [hU', hV', Matrix.one_apply]

/-- Congruence reduction of `canonicalSymplecticMat n` by a general block POD basis
`blockPODBasis PhiU PhiV`. -/
theorem reducedOperator_blockPOD_canonicalSymplectic {n r₁ r₂ : Type*} [Fintype n] [DecidableEq n]
    (PhiU : Matrix n r₁ ℝ) (PhiV : Matrix n r₂ ℝ) :
    reducedOperator (blockPODBasis PhiU PhiV) (canonicalSymplecticMat n) =
      Matrix.fromBlocks 0 (PhiUᵀ * PhiV) (-(PhiVᵀ * PhiU)) 0 := by
  rw [reducedOperator_def, blockPODBasis_def, canonicalSymplecticMat_def, fromBlocks_transpose,
    fromBlocks_multiply, fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [Matrix.neg_mul]

/-- Cotangent-lift block POD reduction (`PhiUᵀ * PhiV = 1`) preserves the canonical symplectic
matrix `canonicalSymplecticMat r` exactly. -/
theorem reducedOperator_blockPOD_canonicalSymplectic_cotangent {n r : Type*} [Fintype n]
    [DecidableEq n] [DecidableEq r] {PhiU PhiV : Matrix n r ℝ} (hUV : PhiUᵀ * PhiV = 1) :
    reducedOperator (blockPODBasis PhiU PhiV) (canonicalSymplecticMat n) =
      canonicalSymplecticMat r := by
  have hVU : PhiVᵀ * PhiU = 1 := by
    have ht := congrArg Matrix.transpose hUV
    simpa [Matrix.transpose_mul] using ht
  rw [reducedOperator_blockPOD_canonicalSymplectic, hUV, hVU, canonicalSymplecticMat_def]

end BlockPOD

end Papers.arxiv_2401_12138
