module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Green, Jonathan Lindbloom, Anne Gelb,
   "Complex-Valued Signal Recovery using the Bayesian LASSO", arXiv:2403.16992,
   https://arxiv.org/abs/2403.16992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.LinearAlgebra.Matrix.Realify
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.VonMises.Angle

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.ExpCos
import TauCeti.Probability.Density

/-!
# Complex-Valued Bayesian LASSO: Splitting and Magnitude Conditionals

This module formalizes the complex-to-real splitting identities, sparse-magnitude Gaussian
conditional derivations, conditional magnitude posterior Gaussianity (`thm:magpost`), and unitary
simplification (`thm:Funitary`) for the complex-valued Bayesian LASSO (CVBL) from Green, Lindbloom,
and Gelb (`arXiv:2403.16992v1`) under standard Lean axioms.

## Main declarations

- Real–complex splitting and sparse-magnitude conditionals: `splitVecReIm`, `splitMatrixReIm`,
  `splitMatrixNegImRe`, `splitVecReIm_eq_complexToRealPi`,
  `fromCols_splitMatrixReIm_splitMatrixNegImRe_eq_realify`, `normSq_sub_mulVec_ofReal`,
  `splitMatrixNegImRe_transpose_mul_self`, `normSq_sub_mulVec_split`, `cvblSparseMagPrecision`,
  `cvblSparseMagMeanA`, `cvblSparseMagMeanB`, `posDef_cvblSparseMagPrecision`,
  `cvblSparseMag_completionA`, `cvblSparseMag_completionB`, `cvblSparseMag_unitary_simp`.
- Conditional magnitude posterior: `phaseDiag`, `cvblMagPrecision`, `cvblMagMean`,
  `magpostLogKernel`, `magpostKernel`, `magpostConst`, `posDef_cvblMagPrecision`,
  `magpost_completion_of_square`, `magpost_eq_const_mul_multivariateGaussianPDFReal`,
  `withDensity_magpost_eq_multivariateGaussian`, `tilted_magpost_eq_multivariateGaussian`.
- Unitary simplification for the magnitude posterior: `splitMatrix_transpose_mul_self_of_unitary`,
  `splitMatrix_transpose_mulVec_of_polar`, `cvblMagPrecision_of_unitary`,
  `cvblMagMean_of_unitary`, `magpost_of_unitary_eq_const_mul_multivariateGaussianPDFReal`.

## Source correspondence

- `3_proposed_methods.tex`:
  - `eq:mathfact`: `normSq_sub_mulVec_ofReal`.
  - `eq:splitting`, `eq:splitobservationdata`, `eq:condA_signalL1`, `eq:condB_signalL1`,
    `rem:unitary`: `splitVecReIm`, `splitMatrixReIm`, `splitMatrixNegImRe`,
    `splitMatrixNegImRe_transpose_mul_self`, `normSq_sub_mulVec_split`, `cvblSparseMagPrecision`,
    `cvblSparseMagMeanA`, `cvblSparseMagMeanB`, `posDef_cvblSparseMagPrecision`,
    `cvblSparseMag_completionA`, `cvblSparseMag_completionB`, `cvblSparseMag_unitary_simp`.
  - `thm:magpost` (`appendix_proofs.tex`): `phaseDiag`, `cvblMagPrecision`, `cvblMagMean`,
    `posDef_cvblMagPrecision`, `magpost_completion_of_square`,
    `magpost_eq_const_mul_multivariateGaussianPDFReal`,
    `withDensity_magpost_eq_multivariateGaussian`, `tilted_magpost_eq_multivariateGaussian`.
  - `thm:Funitary` (`appendix_proofs.tex`): `splitMatrix_transpose_mul_self_of_unitary`,
    `splitMatrix_transpose_mulVec_of_polar`, `cvblMagPrecision_of_unitary`,
    `cvblMagMean_of_unitary`, `magpost_of_unitary_eq_const_mul_multivariateGaussianPDFReal`.

## Formalization notes

None for the results in this module.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Matrix
open scoped ComplexConjugate ENNReal RealInnerProductSpace

namespace Papers.arxiv_2403_16992

/-! ### Private completion-of-the-square helper -/

private lemma quad_completion_of_square {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (P₀ : Matrix n n ℝ) (hP₀ : P₀.IsSymm) (c : ℝ) (w : m → ℝ) (x : n → ℝ)
    (hP_unit : IsUnit ((2 * c) • (Mᵀ * M) + P₀).det) :
    let P := (2 * c) • (Mᵀ * M) + P₀
    let xbar := P⁻¹ *ᵥ ((2 * c) • (Mᵀ *ᵥ w))
    c * ‖WithLp.toLp 2 (w - M *ᵥ x)‖ ^ 2 + (1 / 2 : ℝ) * (x ⬝ᵥ (P₀ *ᵥ x)) =
      (1 / 2 : ℝ) * ((x - xbar) ⬝ᵥ (P *ᵥ (x - xbar))) +
        (c * (w ⬝ᵥ w) - (1 / 2 : ℝ) * (xbar ⬝ᵥ (P *ᵥ xbar))) := by
  intro P xbar
  have hPsymm : P.IsSymm := by
    rw [Matrix.IsSymm, transpose_add, transpose_smul, transpose_mul, transpose_transpose, hP₀.eq]
  have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP_unit
  have hPxbar : P *ᵥ xbar = (2 * c) • (Mᵀ *ᵥ w) := by
    dsimp [xbar]
    rw [mulVec_mulVec, hPPinv, one_mulVec]
  have hxPbar : x ⬝ᵥ (P *ᵥ xbar) = 2 * c * (w ⬝ᵥ (M *ᵥ x)) := by
    rw [hPxbar, dotProduct_smul, smul_eq_mul, dotProduct_mulVec, ← mulVec_transpose,
      transpose_transpose, dotProduct_comm]
  have hbarPx : xbar ⬝ᵥ (P *ᵥ x) = 2 * c * (w ⬝ᵥ (M *ᵥ x)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hPsymm.eq, dotProduct_comm, hxPbar]
  have hMx : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ ((Mᵀ * M) *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have hnorm : ‖WithLp.toLp 2 (w - M *ᵥ x)‖ ^ 2 = (w - M *ᵥ x) ⬝ᵥ (w - M *ᵥ x) := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [dotProduct, Real.norm_eq_abs, sq]
  have hLHS : c * ‖WithLp.toLp 2 (w - M *ᵥ x)‖ ^ 2 + (1 / 2 : ℝ) * (x ⬝ᵥ (P₀ *ᵥ x)) =
      c * (w ⬝ᵥ w) - 2 * c * (w ⬝ᵥ (M *ᵥ x)) + (1 / 2 : ℝ) * (x ⬝ᵥ (P *ᵥ x)) := by
    rw [hnorm, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (M *ᵥ x) w, hMx]
    have hPdef : x ⬝ᵥ (P *ᵥ x) = 2 * c * (x ⬝ᵥ ((Mᵀ * M) *ᵥ x)) + x ⬝ᵥ (P₀ *ᵥ x) := by
      simp [P, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
    linarith
  have hRHS : (1 / 2 : ℝ) * ((x - xbar) ⬝ᵥ (P *ᵥ (x - xbar))) +
      (c * (w ⬝ᵥ w) - (1 / 2 : ℝ) * (xbar ⬝ᵥ (P *ᵥ xbar))) =
      c * (w ⬝ᵥ w) - 2 * c * (w ⬝ᵥ (M *ᵥ x)) + (1 / 2 : ℝ) * (x ⬝ᵥ (P *ᵥ x)) := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hxPbar, hbarPx]
    ring
  rw [hLHS, hRHS]

/-! ### Real–complex vector and matrix splitting -/

section Splitting

variable {m n : Type*}

/-- Stacks the real and imaginary parts of a complex vector `y : m → ℂ` into a real vector
indexed by `m ⊕ m`. -/
def splitVecReIm (y : m → ℂ) : m ⊕ m → ℝ :=
  Sum.elim (fun i ↦ (y i).re) (fun i ↦ (y i).im)

/-- Unfolding equation for `splitVecReIm`. -/
theorem splitVecReIm_def (y : m → ℂ) :
    splitVecReIm y = Sum.elim (fun i ↦ (y i).re) (fun i ↦ (y i).im) := rfl

/-- Evaluation of `splitVecReIm` on the real block. -/
@[simp, grind =]
theorem splitVecReIm_apply_inl (y : m → ℂ) (i : m) :
    splitVecReIm y (Sum.inl i) = (y i).re := rfl

/-- Evaluation of `splitVecReIm` on the imaginary block. -/
@[simp, grind =]
theorem splitVecReIm_apply_inr (y : m → ℂ) (i : m) :
    splitVecReIm y (Sum.inr i) = (y i).im := rfl

/-- `splitVecReIm` preserves addition. -/
@[simp]
theorem splitVecReIm_add (y₁ y₂ : m → ℂ) :
    splitVecReIm (y₁ + y₂) = splitVecReIm y₁ + splitVecReIm y₂ := by
  ext (i | i) <;> simp

/-- `splitVecReIm` preserves subtraction. -/
@[simp]
theorem splitVecReIm_sub (y₁ y₂ : m → ℂ) :
    splitVecReIm (y₁ - y₂) = splitVecReIm y₁ - splitVecReIm y₂ := by
  ext (i | i) <;> simp

/-- `splitVecReIm` commutes with real scalar multiplication. -/
@[simp]
theorem splitVecReIm_smul (c : ℝ) (y : m → ℂ) :
    splitVecReIm (c • y) = c • splitVecReIm y := by
  ext (i | i) <;> simp

/-- Stacks the real and imaginary parts of a complex matrix `F` vertically as
`[Re(F); Im(F)]`. -/
def splitMatrixReIm (F : Matrix m n ℂ) : Matrix (m ⊕ m) n ℝ :=
  Matrix.fromRows (F.map Complex.re) (F.map Complex.im)

/-- Unfolding equation for `splitMatrixReIm`. -/
theorem splitMatrixReIm_def (F : Matrix m n ℂ) :
    splitMatrixReIm F = Matrix.fromRows (F.map Complex.re) (F.map Complex.im) := rfl

/-- Evaluation of `splitMatrixReIm` on the top (real) block. -/
@[simp, grind =]
theorem splitMatrixReIm_apply_inl (F : Matrix m n ℂ) (i : m) (j : n) :
    splitMatrixReIm F (Sum.inl i) j = (F i j).re := rfl

/-- Evaluation of `splitMatrixReIm` on the bottom (imaginary) block. -/
@[simp, grind =]
theorem splitMatrixReIm_apply_inr (F : Matrix m n ℂ) (i : m) (j : n) :
    splitMatrixReIm F (Sum.inr i) j = (F i j).im := rfl

/-- Stacks the negated imaginary part and real part of a complex matrix `F` vertically as
`[-Im(F); Re(F)]`. -/
def splitMatrixNegImRe (F : Matrix m n ℂ) : Matrix (m ⊕ m) n ℝ :=
  Matrix.fromRows (-F.map Complex.im) (F.map Complex.re)

/-- Unfolding equation for `splitMatrixNegImRe`. -/
theorem splitMatrixNegImRe_def (F : Matrix m n ℂ) :
    splitMatrixNegImRe F = Matrix.fromRows (-F.map Complex.im) (F.map Complex.re) := rfl

/-- Evaluation of `splitMatrixNegImRe` on the top block. -/
@[simp, grind =]
theorem splitMatrixNegImRe_apply_inl (F : Matrix m n ℂ) (i : m) (j : n) :
    splitMatrixNegImRe F (Sum.inl i) j = -(F i j).im := rfl

/-- Evaluation of `splitMatrixNegImRe` on the bottom block. -/
@[simp, grind =]
theorem splitMatrixNegImRe_apply_inr (F : Matrix m n ℂ) (i : m) (j : n) :
    splitMatrixNegImRe F (Sum.inr i) j = (F i j).re := rfl

/-- `splitVecReIm y` coincides with the canonical realification equivalence
`TauCeti.complexToRealPi m y`. -/
theorem splitVecReIm_eq_complexToRealPi [Fintype m] (y : m → ℂ) :
    splitVecReIm y = TauCeti.complexToRealPi m y := by
  ext (i | i) <;> simp [TauCeti.complexToRealPi_apply]

/-- Stacking `[splitMatrixReIm F, splitMatrixNegImRe F]` horizontally recovers the canonical
matrix realification `F.realify`. -/
theorem fromCols_splitMatrixReIm_splitMatrixNegImRe_eq_realify (F : Matrix m n ℂ) :
    Matrix.fromCols (splitMatrixReIm F) (splitMatrixNegImRe F) = F.realify := by
  ext (i | i) (j | j) <;> simp [Matrix.realify_apply_inl_inl, Matrix.realify_apply_inl_inr,
    Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr]

/-- The squared Euclidean norm of `splitVecReIm y` equals the sum of squared complex moduli of `y`.
-/
theorem splitVecReIm_dotProduct_self [Fintype m] (y : m → ℂ) :
    splitVecReIm y ⬝ᵥ splitVecReIm y = ∑ i, ‖y i‖ ^ 2 := by
  simp only [dotProduct, Fintype.sum_sum_type, splitVecReIm_apply_inl, splitVecReIm_apply_inr,
    ← Finset.sum_add_distrib, ← sq, Complex.sq_norm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.normSq_apply, sq, sq]

/-- The `EuclideanSpace` norm squared of `splitVecReIm y` equals that of `y`. -/
theorem normSq_toLp_splitVecReIm [Fintype m] (y : m → ℂ) :
    ‖WithLp.toLp 2 (splitVecReIm y)‖ ^ 2 = ‖WithLp.toLp 2 y‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type,
    splitVecReIm_apply_inl, splitVecReIm_apply_inr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

/-- Real–imaginary splitting of `F *ᵥ (a + i b)` as `splitMatrixReIm F *ᵥ a +
splitMatrixNegImRe F *ᵥ b`. -/
theorem splitVecReIm_mulVec_split [Fintype n] (F : Matrix m n ℂ) (a b : n → ℝ) :
    splitVecReIm (F *ᵥ fun j ↦ (a j : ℂ) + (b j : ℂ) * Complex.I) =
      splitMatrixReIm F *ᵥ a + splitMatrixNegImRe F *ᵥ b := by
  ext (i | i)
  · simp [mulVec, dotProduct, Complex.add_re, Complex.mul_re,
      Finset.sum_add_distrib, sub_eq_add_neg]
  · simp [mulVec, dotProduct, Complex.add_im, Complex.mul_im, Finset.sum_add_distrib, add_comm]

/-- Real–imaginary splitting of `F *ᵥ x` for a real vector `x`. -/
theorem splitVecReIm_mulVec_ofReal [Fintype n] (F : Matrix m n ℂ) (x : n → ℝ) :
    splitVecReIm (F *ᵥ fun j ↦ (x j : ℂ)) = splitMatrixReIm F *ᵥ x := by
  have h := splitVecReIm_mulVec_split F x 0
  simpa using h

/-- Real–complex `L²` norm identity for a real vector `x`:
`‖y - F *ᵥ x‖₂² = ‖splitVecReIm y - splitMatrixReIm F *ᵥ x‖₂²`. -/
theorem normSq_sub_mulVec_ofReal [Fintype m] [Fintype n] (y : m → ℂ) (F : Matrix m n ℂ)
    (x : n → ℝ) :
    ‖WithLp.toLp 2 (y - F *ᵥ fun j ↦ (x j : ℂ))‖ ^ 2 =
      ‖WithLp.toLp 2 (splitVecReIm y - splitMatrixReIm F *ᵥ x)‖ ^ 2 := by
  rw [← normSq_toLp_splitVecReIm, splitVecReIm_sub, splitVecReIm_mulVec_ofReal]

/-- The real Gram matrix `(splitMatrixReIm F)ᵀ * splitMatrixReIm F` equals the entrywise real
part of `Fᴴ * F`. -/
theorem splitMatrixReIm_transpose_mul_self [Fintype m] (F : Matrix m n ℂ) :
    (splitMatrixReIm F)ᵀ * splitMatrixReIm F = (Fᴴ * F).map Complex.re := by
  rw [splitMatrixReIm_def, transpose_fromRows, fromCols_mul_fromRows]
  ext i j
  simp [Matrix.mul_apply, Complex.mul_re, conjTranspose_apply, Finset.sum_add_distrib]

/-- Both realified matrices share the same Gram matrix:
`(splitMatrixNegImRe F)ᵀ * splitMatrixNegImRe F = (splitMatrixReIm F)ᵀ * splitMatrixReIm F`. -/
theorem splitMatrixNegImRe_transpose_mul_self [Fintype m] (F : Matrix m n ℂ) :
    (splitMatrixNegImRe F)ᵀ * splitMatrixNegImRe F =
      (splitMatrixReIm F)ᵀ * splitMatrixReIm F := by
  rw [splitMatrixNegImRe_def, splitMatrixReIm_def, transpose_fromRows, transpose_fromRows,
    fromCols_mul_fromRows, fromCols_mul_fromRows]
  ext i j
  simp [Matrix.mul_apply, add_comm]

/-- Multiplying `(splitMatrixReIm F)ᵀ` by `splitVecReIm w` gives the real part of `Fᴴ *ᵥ w`. -/
theorem splitMatrixReIm_transpose_mulVec [Fintype m] (F : Matrix m n ℂ) (w : m → ℂ) :
    (splitMatrixReIm F)ᵀ *ᵥ splitVecReIm w = fun j ↦ ((Fᴴ *ᵥ w) j).re := by
  ext j
  simp [splitMatrixReIm_def, splitVecReIm_def, mulVec, dotProduct, Fintype.sum_sum_type,
    Complex.mul_re, conjTranspose_apply, Finset.sum_add_distrib]

/-- Multiplying `(splitMatrixNegImRe F)ᵀ` by `splitVecReIm w` gives the imaginary part of
`Fᴴ *ᵥ w`. -/
theorem splitMatrixNegImRe_transpose_mulVec [Fintype m] (F : Matrix m n ℂ) (w : m → ℂ) :
    (splitMatrixNegImRe F)ᵀ *ᵥ splitVecReIm w = fun j ↦ ((Fᴴ *ᵥ w) j).im := by
  ext j
  simp only [splitMatrixNegImRe_def, splitVecReIm_def, mulVec, dotProduct,
    Fintype.sum_sum_type, transpose_apply, fromRows_apply_inl, fromRows_apply_inr,
    map_apply, conjTranspose_apply, Complex.star_def]
  simp [Finset.sum_add_distrib, add_comm]

/-- Splitting the complex data misfit `‖y - F *ᵥ (a + i b)‖₂²` into two equivalent real-valued
least-squares forms separating `a` and `b`. -/
theorem normSq_sub_mulVec_split [Fintype m] [Fintype n] (y : m → ℂ) (F : Matrix m n ℂ)
    (a b : n → ℝ) :
    ‖WithLp.toLp 2 (y - F *ᵥ fun j ↦ (a j : ℂ) + (b j : ℂ) * Complex.I)‖ ^ 2 =
        ‖WithLp.toLp 2
          ((splitVecReIm y - splitMatrixNegImRe F *ᵥ b) - splitMatrixReIm F *ᵥ a)‖ ^ 2 ∧
      ‖WithLp.toLp 2 (y - F *ᵥ fun j ↦ (a j : ℂ) + (b j : ℂ) * Complex.I)‖ ^ 2 =
        ‖WithLp.toLp 2
          ((splitVecReIm y - splitMatrixReIm F *ᵥ a) - splitMatrixNegImRe F *ᵥ b)‖ ^ 2 := by
  have hbase :
      ‖WithLp.toLp 2 (y - F *ᵥ fun j ↦ (a j : ℂ) + (b j : ℂ) * Complex.I)‖ ^ 2 =
        ‖WithLp.toLp 2
          (splitVecReIm y - (splitMatrixReIm F *ᵥ a + splitMatrixNegImRe F *ᵥ b))‖ ^ 2 := by
    rw [← normSq_toLp_splitVecReIm, splitVecReIm_sub, splitVecReIm_mulVec_split]
  constructor
  · rw [hbase]
    congr 2
    ext (i | i) <;> simp <;> ring
  · rw [hbase]
    congr 2
    ext (i | i) <;> simp <;> ring

/-! ### Conditional Gaussian posteriors for the sparse-magnitude model -/

/-- Precision matrix `(2 / σ²) (F̃)ᵀ F̃ + D(τ²)⁻¹` for the real/imaginary parts in the
sparse-magnitude CVBL Gibbs sampler. -/
def cvblSparseMagPrecision [Fintype m] [DecidableEq n] (F : Matrix m n ℂ) (σ : ℝ)
    (τSq : n → ℝ) : Matrix n n ℝ :=
  (2 / σ ^ 2) • ((splitMatrixReIm F)ᵀ * splitMatrixReIm F) +
    Matrix.diagonal (fun j ↦ (τSq j)⁻¹)

/-- Unfolding equation for `cvblSparseMagPrecision`. -/
theorem cvblSparseMagPrecision_def [Fintype m] [DecidableEq n] (F : Matrix m n ℂ) (σ : ℝ)
    (τSq : n → ℝ) :
    cvblSparseMagPrecision F σ τSq =
      (2 / σ ^ 2) • ((splitMatrixReIm F)ᵀ * splitMatrixReIm F) +
        Matrix.diagonal (fun j ↦ (τSq j)⁻¹) := rfl

/-- Conditional mean vector for the real part `a` in the sparse-magnitude CVBL sampler. -/
def cvblSparseMagMeanA [Fintype m] [Fintype n] [DecidableEq n] (F : Matrix m n ℂ) (σ : ℝ)
    (τSq : n → ℝ) (y : m → ℂ) (b : n → ℝ) : n → ℝ :=
  (cvblSparseMagPrecision F σ τSq)⁻¹ *ᵥ
    ((2 / σ ^ 2) • ((splitMatrixReIm F)ᵀ *ᵥ (splitVecReIm y - splitMatrixNegImRe F *ᵥ b)))

/-- Unfolding equation for `cvblSparseMagMeanA`. -/
theorem cvblSparseMagMeanA_def [Fintype m] [Fintype n] [DecidableEq n] (F : Matrix m n ℂ)
    (σ : ℝ) (τSq : n → ℝ) (y : m → ℂ) (b : n → ℝ) :
    cvblSparseMagMeanA F σ τSq y b =
      (cvblSparseMagPrecision F σ τSq)⁻¹ *ᵥ
        ((2 / σ ^ 2) •
          ((splitMatrixReIm F)ᵀ *ᵥ (splitVecReIm y - splitMatrixNegImRe F *ᵥ b))) := rfl

/-- Conditional mean vector for the imaginary part `b` in the sparse-magnitude CVBL sampler. -/
def cvblSparseMagMeanB [Fintype m] [Fintype n] [DecidableEq n] (F : Matrix m n ℂ) (σ : ℝ)
    (τSq : n → ℝ) (y : m → ℂ) (a : n → ℝ) : n → ℝ :=
  (cvblSparseMagPrecision F σ τSq)⁻¹ *ᵥ
    ((2 / σ ^ 2) • ((splitMatrixNegImRe F)ᵀ *ᵥ (splitVecReIm y - splitMatrixReIm F *ᵥ a)))

/-- Unfolding equation for `cvblSparseMagMeanB`. -/
theorem cvblSparseMagMeanB_def [Fintype m] [Fintype n] [DecidableEq n] (F : Matrix m n ℂ)
    (σ : ℝ) (τSq : n → ℝ) (y : m → ℂ) (a : n → ℝ) :
    cvblSparseMagMeanB F σ τSq y a =
      (cvblSparseMagPrecision F σ τSq)⁻¹ *ᵥ
        ((2 / σ ^ 2) •
          ((splitMatrixNegImRe F)ᵀ *ᵥ (splitVecReIm y - splitMatrixReIm F *ᵥ a))) := rfl

/-- The sparse-magnitude conditional precision matrix is symmetric. -/
theorem isSymm_cvblSparseMagPrecision [Fintype m] [DecidableEq n] (F : Matrix m n ℂ) (σ : ℝ)
    (τSq : n → ℝ) : (cvblSparseMagPrecision F σ τSq).IsSymm := by
  rw [cvblSparseMagPrecision_def, Matrix.IsSymm, transpose_add, transpose_smul, transpose_mul,
    transpose_transpose, isSymm_diagonal _ |>.eq]

/-- The sparse-magnitude conditional precision matrix is positive definite whenever `σ > 0` and
all scale parameters `τSq j > 0`. -/
theorem posDef_cvblSparseMagPrecision [Fintype m] [Finite n] [DecidableEq n] (F : Matrix m n ℂ)
    {σ : ℝ} (hσ : 0 < σ) {τSq : n → ℝ} (hτ : ∀ j, 0 < τSq j) :
    (cvblSparseMagPrecision F σ τSq).PosDef := by
  have := Fintype.ofFinite n
  rw [cvblSparseMagPrecision_def]
  have hdiag : (Matrix.diagonal (fun j ↦ (τSq j)⁻¹)).PosDef :=
    Matrix.PosDef.diagonal fun j ↦ inv_pos.mpr (hτ j)
  have hgram : ((splitMatrixReIm F)ᵀ * splitMatrixReIm F).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (splitMatrixReIm F)
  have hσ2 : 0 ≤ 2 / σ ^ 2 := div_nonneg zero_le_two (sq_pos_of_pos hσ).le
  exact Matrix.PosDef.posSemidef_add (Matrix.PosSemidef.smul hgram hσ2) hdiag

/-- Completion of the square for the conditional distribution of the real part `a` in the
sparse-magnitude CVBL sampler. -/
theorem cvblSparseMag_completionA [Fintype m] [Fintype n] [DecidableEq n] (F : Matrix m n ℂ)
    {σ : ℝ} (hσ : 0 < σ) {τSq : n → ℝ} (hτ : ∀ j, 0 < τSq j) (y : m → ℂ) (a b : n → ℝ) :
    ‖WithLp.toLp 2 (y - F *ᵥ fun j ↦ (a j : ℂ) + (b j : ℂ) * Complex.I)‖ ^ 2 / σ ^ 2 +
        (1 / 2 : ℝ) * (a ⬝ᵥ (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ a)) =
      (1 / 2 : ℝ) *
          ((a - cvblSparseMagMeanA F σ τSq y b) ⬝ᵥ
            (cvblSparseMagPrecision F σ τSq *ᵥ (a - cvblSparseMagMeanA F σ τSq y b))) +
        ((splitVecReIm y - splitMatrixNegImRe F *ᵥ b) ⬝ᵥ
            (splitVecReIm y - splitMatrixNegImRe F *ᵥ b) / σ ^ 2 -
          (1 / 2 : ℝ) *
            (cvblSparseMagMeanA F σ τSq y b ⬝ᵥ
              (cvblSparseMagPrecision F σ τSq *ᵥ cvblSparseMagMeanA F σ τSq y b))) := by
  have hP := posDef_cvblSparseMagPrecision F hσ hτ
  have hPunit : IsUnit (cvblSparseMagPrecision F σ τSq).det :=
    isUnit_iff_ne_zero.mpr hP.det_pos.ne'
  rw [cvblSparseMagPrecision_def] at hPunit
  have hcomp := quad_completion_of_square (splitMatrixReIm F)
    (Matrix.diagonal (fun j ↦ (τSq j)⁻¹)) (isSymm_diagonal _) (1 / σ ^ 2)
    (splitVecReIm y - splitMatrixNegImRe F *ᵥ b) a (by
      simpa only [show 2 * (1 / σ ^ 2) = 2 / σ ^ 2 by ring] using hPunit)
  have hsplit := (normSq_sub_mulVec_split y F a b).1
  rw [hsplit]
  have hcomp' :
      (1 / σ ^ 2) *
          ‖WithLp.toLp 2
            (splitVecReIm y - splitMatrixNegImRe F *ᵥ b - splitMatrixReIm F *ᵥ a)‖ ^ 2 +
          (1 / 2 : ℝ) * (a ⬝ᵥ (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ a)) =
        (1 / 2 : ℝ) *
            ((a - cvblSparseMagMeanA F σ τSq y b) ⬝ᵥ
              (cvblSparseMagPrecision F σ τSq *ᵥ (a - cvblSparseMagMeanA F σ τSq y b))) +
          ((1 / σ ^ 2) *
              ((splitVecReIm y - splitMatrixNegImRe F *ᵥ b) ⬝ᵥ
                (splitVecReIm y - splitMatrixNegImRe F *ᵥ b)) -
            (1 / 2 : ℝ) *
              (cvblSparseMagMeanA F σ τSq y b ⬝ᵥ
                (cvblSparseMagPrecision F σ τSq *ᵥ cvblSparseMagMeanA F σ τSq y b))) := by
    simpa only [show 2 * (1 / σ ^ 2) = 2 / σ ^ 2 by ring, ← cvblSparseMagPrecision_def,
      ← cvblSparseMagMeanA_def] using hcomp
  simpa only [one_div, inv_mul_eq_div] using hcomp'

/-- Completion of the square for the conditional distribution of the imaginary part `b` in the
sparse-magnitude CVBL sampler. -/
theorem cvblSparseMag_completionB [Fintype m] [Fintype n] [DecidableEq n] (F : Matrix m n ℂ)
    {σ : ℝ} (hσ : 0 < σ) {τSq : n → ℝ} (hτ : ∀ j, 0 < τSq j) (y : m → ℂ) (a b : n → ℝ) :
    ‖WithLp.toLp 2 (y - F *ᵥ fun j ↦ (a j : ℂ) + (b j : ℂ) * Complex.I)‖ ^ 2 / σ ^ 2 +
        (1 / 2 : ℝ) * (b ⬝ᵥ (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ b)) =
      (1 / 2 : ℝ) *
          ((b - cvblSparseMagMeanB F σ τSq y a) ⬝ᵥ
            (cvblSparseMagPrecision F σ τSq *ᵥ (b - cvblSparseMagMeanB F σ τSq y a))) +
        ((splitVecReIm y - splitMatrixReIm F *ᵥ a) ⬝ᵥ
            (splitVecReIm y - splitMatrixReIm F *ᵥ a) / σ ^ 2 -
          (1 / 2 : ℝ) *
            (cvblSparseMagMeanB F σ τSq y a ⬝ᵥ
              (cvblSparseMagPrecision F σ τSq *ᵥ cvblSparseMagMeanB F σ τSq y a))) := by
  have hP := posDef_cvblSparseMagPrecision F hσ hτ
  have hPunit : IsUnit (cvblSparseMagPrecision F σ τSq).det :=
    isUnit_iff_ne_zero.mpr hP.det_pos.ne'
  rw [cvblSparseMagPrecision_def, ← splitMatrixNegImRe_transpose_mul_self] at hPunit
  have hcomp := quad_completion_of_square (splitMatrixNegImRe F)
    (Matrix.diagonal (fun j ↦ (τSq j)⁻¹)) (isSymm_diagonal _) (1 / σ ^ 2)
    (splitVecReIm y - splitMatrixReIm F *ᵥ a) b (by
      simpa only [show 2 * (1 / σ ^ 2) = 2 / σ ^ 2 by ring] using hPunit)
  have hsplit := (normSq_sub_mulVec_split y F a b).2
  rw [hsplit]
  have hcomp' :
      (1 / σ ^ 2) *
          ‖WithLp.toLp 2
            (splitVecReIm y - splitMatrixReIm F *ᵥ a - splitMatrixNegImRe F *ᵥ b)‖ ^ 2 +
          (1 / 2 : ℝ) * (b ⬝ᵥ (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ b)) =
        (1 / 2 : ℝ) *
            ((b - cvblSparseMagMeanB F σ τSq y a) ⬝ᵥ
              (cvblSparseMagPrecision F σ τSq *ᵥ (b - cvblSparseMagMeanB F σ τSq y a))) +
          ((1 / σ ^ 2) *
              ((splitVecReIm y - splitMatrixReIm F *ᵥ a) ⬝ᵥ
                (splitVecReIm y - splitMatrixReIm F *ᵥ a)) -
            (1 / 2 : ℝ) *
              (cvblSparseMagMeanB F σ τSq y a ⬝ᵥ
                (cvblSparseMagPrecision F σ τSq *ᵥ cvblSparseMagMeanB F σ τSq y a))) := by
    simpa only [show 2 * (1 / σ ^ 2) = 2 / σ ^ 2 by ring, splitMatrixNegImRe_transpose_mul_self,
      ← cvblSparseMagPrecision_def, ← cvblSparseMagMeanB_def] using hcomp
  simpa only [one_div, inv_mul_eq_div] using hcomp'

/-- When `F` is unitary (`Fᴴ * F = 1`), the sparse-magnitude precision matrix is diagonal and the
conditional means simplify to real and imaginary parts of `Fᴴ *ᵥ ...`. -/
theorem cvblSparseMag_unitary_simp [Fintype n] [DecidableEq n] (F : Matrix n n ℂ)
    (hF : Fᴴ * F = 1) (σ : ℝ) (τSq : n → ℝ) (y : n → ℂ) (a b : n → ℝ) :
    cvblSparseMagPrecision F σ τSq =
        (2 / σ ^ 2) • (1 : Matrix n n ℝ) + Matrix.diagonal (fun j ↦ (τSq j)⁻¹) ∧
      cvblSparseMagMeanA F σ τSq y b =
        ((2 / σ ^ 2) • (1 : Matrix n n ℝ) + Matrix.diagonal (fun j ↦ (τSq j)⁻¹))⁻¹ *ᵥ
          ((2 / σ ^ 2) • fun j ↦
            ((Fᴴ *ᵥ (y - F *ᵥ fun k ↦ (b k : ℂ) * Complex.I)) j).re) ∧
      cvblSparseMagMeanB F σ τSq y a =
        ((2 / σ ^ 2) • (1 : Matrix n n ℝ) + Matrix.diagonal (fun j ↦ (τSq j)⁻¹))⁻¹ *ᵥ
          ((2 / σ ^ 2) • fun j ↦
            ((Fᴴ *ᵥ (y - F *ᵥ fun k ↦ (a k : ℂ))) j).im) := by
  have hgram : (splitMatrixReIm F)ᵀ * splitMatrixReIm F = 1 := by
    rw [splitMatrixReIm_transpose_mul_self, hF]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hprec : cvblSparseMagPrecision F σ τSq =
      (2 / σ ^ 2) • (1 : Matrix n n ℝ) + Matrix.diagonal (fun j ↦ (τSq j)⁻¹) := by
    rw [cvblSparseMagPrecision_def, hgram]
  have hy1 : splitVecReIm y - splitMatrixNegImRe F *ᵥ b =
      splitVecReIm (y - F *ᵥ fun k ↦ (b k : ℂ) * Complex.I) := by
    have hsplit := splitVecReIm_mulVec_split F 0 b
    simp only [mulVec_zero, zero_add] at hsplit
    rw [splitVecReIm_sub]
    congr 1
    simpa using hsplit.symm
  have hy2 : splitVecReIm y - splitMatrixReIm F *ᵥ a =
      splitVecReIm (y - F *ᵥ fun k ↦ (a k : ℂ)) := by
    rw [splitVecReIm_sub, splitVecReIm_mulVec_ofReal]
  refine ⟨hprec, ?_, ?_⟩
  · rw [cvblSparseMagMeanA_def, hprec, hy1, splitMatrixReIm_transpose_mulVec]
  · rw [cvblSparseMagMeanB_def, hprec, hy2, splitMatrixNegImRe_transpose_mulVec]

end Splitting

/-! ### Conditional magnitude posterior (`thm:magpost` & `thm:Funitary`) -/

section MagnitudePosterior

/-- Diagonal complex phase matrix `diag(exp(i ϕ))`. -/
def phaseDiag {n : Type*} [DecidableEq n] (ϕ : n → ℝ) : Matrix n n ℂ :=
  Matrix.diagonal (fun j ↦ Complex.exp ((ϕ j : ℂ) * Complex.I))

/-- Unfolding equation for `phaseDiag`. -/
theorem phaseDiag_def {n : Type*} [DecidableEq n] (ϕ : n → ℝ) :
    phaseDiag ϕ = Matrix.diagonal (fun j ↦ Complex.exp ((ϕ j : ℂ) * Complex.I)) := rfl

/-- Entrywise evaluation of `phaseDiag`. -/
@[simp, grind =]
theorem phaseDiag_apply {n : Type*} [DecidableEq n] (ϕ : n → ℝ) (i j : n) :
    phaseDiag ϕ i j = if i = j then Complex.exp ((ϕ i : ℂ) * Complex.I) else 0 := by
  simp [phaseDiag_def, Matrix.diagonal_apply]

/-- `phaseDiag ϕ` is unitary: `(phaseDiag ϕ)ᴴ * phaseDiag ϕ = 1`. -/
theorem phaseDiag_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n] (ϕ : n → ℝ) :
    (phaseDiag ϕ)ᴴ * phaseDiag ϕ = 1 := by
  rw [phaseDiag_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  ext j
  simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero]

variable {k m n : Type*} [Fintype k] [DecidableEq k] [Fintype m] [Fintype n] [DecidableEq n]

/-- Precision matrix `Γ = Lᵀ D(τ²)⁻¹ L + (2 / σ²) (F̃₁)ᵀ F̃₁` for the conditional magnitude
posterior. -/
def cvblMagPrecision (L : Matrix k n ℝ) (F : Matrix m n ℂ) (σ : ℝ) (τSq : k → ℝ)
    (ϕ : n → ℝ) : Matrix n n ℝ :=
  Lᵀ * Matrix.diagonal (fun j ↦ (τSq j)⁻¹) * L +
    (2 / σ ^ 2) • ((splitMatrixReIm (F * phaseDiag ϕ))ᵀ * splitMatrixReIm (F * phaseDiag ϕ))

/-- Unfolding equation for `cvblMagPrecision`. -/
theorem cvblMagPrecision_def (L : Matrix k n ℝ) (F : Matrix m n ℂ) (σ : ℝ) (τSq : k → ℝ)
    (ϕ : n → ℝ) :
    cvblMagPrecision L F σ τSq ϕ =
      Lᵀ * Matrix.diagonal (fun j ↦ (τSq j)⁻¹) * L +
        (2 / σ ^ 2) •
          ((splitMatrixReIm (F * phaseDiag ϕ))ᵀ * splitMatrixReIm (F * phaseDiag ϕ)) := rfl

/-- Mean vector `ḡ = Γ⁻¹ ((2 / σ²) (F̃₁)ᵀ ỹ)` for the conditional magnitude posterior. -/
def cvblMagMean (L : Matrix k n ℝ) (F : Matrix m n ℂ) (σ : ℝ) (τSq : k → ℝ) (ϕ : n → ℝ)
    (y : m → ℂ) : n → ℝ :=
  (cvblMagPrecision L F σ τSq ϕ)⁻¹ *ᵥ
    ((2 / σ ^ 2) • ((splitMatrixReIm (F * phaseDiag ϕ))ᵀ *ᵥ splitVecReIm y))

/-- Unfolding equation for `cvblMagMean`. -/
theorem cvblMagMean_def (L : Matrix k n ℝ) (F : Matrix m n ℂ) (σ : ℝ) (τSq : k → ℝ)
    (ϕ : n → ℝ) (y : m → ℂ) :
    cvblMagMean L F σ τSq ϕ y =
      (cvblMagPrecision L F σ τSq ϕ)⁻¹ *ᵥ
        ((2 / σ ^ 2) • ((splitMatrixReIm (F * phaseDiag ϕ))ᵀ *ᵥ splitVecReIm y)) := rfl

/-- Log-kernel of the untruncated conditional magnitude density. -/
def magpostLogKernel (L : Matrix k n ℝ) (F : Matrix m n ℂ) (σ : ℝ) (τSq : k → ℝ)
    (ϕ : n → ℝ) (y : m → ℂ) (g : n → ℝ) : ℝ :=
  -‖WithLp.toLp 2 (y - (F * phaseDiag ϕ) *ᵥ fun j ↦ (g j : ℂ))‖ ^ 2 / σ ^ 2 -
    (1 / 2 : ℝ) * ((L *ᵥ g) ⬝ᵥ (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ (L *ᵥ g)))

/-- Unfolding equation for `magpostLogKernel`. -/
theorem magpostLogKernel_def (L : Matrix k n ℝ) (F : Matrix m n ℂ) (σ : ℝ) (τSq : k → ℝ)
    (ϕ : n → ℝ) (y : m → ℂ) (g : n → ℝ) :
    magpostLogKernel L F σ τSq ϕ y g =
      -‖WithLp.toLp 2 (y - (F * phaseDiag ϕ) *ᵥ fun j ↦ (g j : ℂ))‖ ^ 2 / σ ^ 2 -
        (1 / 2 : ℝ) * ((L *ᵥ g) ⬝ᵥ (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ (L *ᵥ g))) := rfl

/-- Unnormalized untruncated conditional magnitude density kernel `exp (magpostLogKernel ...)`. -/
def magpostKernel (L : Matrix k n ℝ) (F : Matrix m n ℂ) (σ : ℝ) (τSq : k → ℝ)
    (ϕ : n → ℝ) (y : m → ℂ) (g : n → ℝ) : ℝ :=
  Real.exp (magpostLogKernel L F σ τSq ϕ y g)

/-- Unfolding equation for `magpostKernel`. -/
theorem magpostKernel_def (L : Matrix k n ℝ) (F : Matrix m n ℂ) (σ : ℝ) (τSq : k → ℝ)
    (ϕ : n → ℝ) (y : m → ℂ) (g : n → ℝ) :
    magpostKernel L F σ τSq ϕ y g = Real.exp (magpostLogKernel L F σ τSq ϕ y g) := rfl

/-- Explicit positive proportionality constant between `magpostKernel` and the multivariate
Gaussian density `N(ḡ, Γ⁻¹)`. -/
def magpostConst (L : Matrix k n ℝ) (F : Matrix m n ℂ) (σ : ℝ) (τSq : k → ℝ) (ϕ : n → ℝ)
    (y : m → ℂ) : ℝ :=
  Real.exp ((1 / 2 : ℝ) *
      (cvblMagMean L F σ τSq ϕ y ⬝ᵥ (cvblMagPrecision L F σ τSq ϕ *ᵥ cvblMagMean L F σ τSq ϕ y)) -
      (splitVecReIm y ⬝ᵥ splitVecReIm y) / σ ^ 2) *
    (2 * Real.pi) ^ ((Fintype.card n : ℝ) / 2) *
    ((cvblMagPrecision L F σ τSq ϕ)⁻¹).det ^ ((1 : ℝ) / 2)

/-- Unfolding equation for `magpostConst`. -/
theorem magpostConst_def (L : Matrix k n ℝ) (F : Matrix m n ℂ) (σ : ℝ) (τSq : k → ℝ)
    (ϕ : n → ℝ) (y : m → ℂ) :
    magpostConst L F σ τSq ϕ y =
      Real.exp ((1 / 2 : ℝ) *
          (cvblMagMean L F σ τSq ϕ y ⬝ᵥ
            (cvblMagPrecision L F σ τSq ϕ *ᵥ cvblMagMean L F σ τSq ϕ y)) -
          (splitVecReIm y ⬝ᵥ splitVecReIm y) / σ ^ 2) *
        (2 * Real.pi) ^ ((Fintype.card n : ℝ) / 2) *
        ((cvblMagPrecision L F σ τSq ϕ)⁻¹).det ^ ((1 : ℝ) / 2) := rfl

/-- The conditional magnitude precision matrix is symmetric. -/
theorem isSymm_cvblMagPrecision (L : Matrix k n ℝ) (F : Matrix m n ℂ) (σ : ℝ) (τSq : k → ℝ)
    (ϕ : n → ℝ) : (cvblMagPrecision L F σ τSq ϕ).IsSymm := by
  rw [cvblMagPrecision_def, Matrix.IsSymm, transpose_add, transpose_mul, transpose_mul,
    transpose_transpose, isSymm_diagonal _ |>.eq, transpose_smul, transpose_mul,
    transpose_transpose, Matrix.mul_assoc]

omit [Fintype n] [DecidableEq n] in
/-- The prior quadratic precision matrix `Lᵀ D(τ²)⁻¹ L` is symmetric. -/
private lemma isSymm_priorMagPrecision
    (L : Matrix k n ℝ) (τSq : k → ℝ) :
    (Lᵀ * Matrix.diagonal (fun j ↦ (τSq j)⁻¹) * L).IsSymm := by
  rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    isSymm_diagonal _ |>.eq, Matrix.mul_assoc]

/-- The conditional magnitude precision matrix is positive definite whenever `σ > 0`,
all `τSq j > 0`, and `L` has trivial kernel (full column rank). -/
theorem posDef_cvblMagPrecision (L : Matrix k n ℝ) (F : Matrix m n ℂ) {σ : ℝ} (hσ : 0 < σ)
    {τSq : k → ℝ} (hτ : ∀ j, 0 < τSq j) (hL : LinearMap.ker (Matrix.mulVecLin L) = ⊥)
    (ϕ : n → ℝ) : (cvblMagPrecision L F σ τSq ϕ).PosDef := by
  rw [cvblMagPrecision_def]
  have hL_inj : Function.Injective L.mulVec := LinearMap.ker_eq_bot.mp hL
  have hdiag : (Matrix.diagonal (fun j ↦ (τSq j)⁻¹)).PosDef :=
    Matrix.PosDef.diagonal fun j ↦ inv_pos.mpr (hτ j)
  have hLpart : (Lᵀ * Matrix.diagonal (fun j ↦ (τSq j)⁻¹) * L).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hdiag.conjTranspose_mul_mul_same (B := L) hL_inj
  have hFpart :
      ((splitMatrixReIm (F * phaseDiag ϕ))ᵀ *
        splitMatrixReIm (F * phaseDiag ϕ)).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (splitMatrixReIm (F * phaseDiag ϕ))
  have hσ2 : 0 ≤ 2 / σ ^ 2 := div_nonneg zero_le_two (sq_pos_of_pos hσ).le
  exact hLpart.add_posSemidef (hFpart.smul hσ2)

/-- Positivity of `magpostConst` under the standing hypotheses of the magnitude conditional. -/
theorem magpostConst_pos (L : Matrix k n ℝ) (F : Matrix m n ℂ) {σ : ℝ} (hσ : 0 < σ)
    {τSq : k → ℝ} (hτ : ∀ j, 0 < τSq j) (hL : LinearMap.ker (Matrix.mulVecLin L) = ⊥)
    (ϕ : n → ℝ) (y : m → ℂ) : 0 < magpostConst L F σ τSq ϕ y := by
  have hΓ := posDef_cvblMagPrecision L F hσ hτ hL ϕ
  have hdet : 0 < (cvblMagPrecision L F σ τSq ϕ)⁻¹.det := hΓ.inv.det_pos
  rw [magpostConst_def]
  positivity

/-- Completion of the square for the log-kernel of the untruncated conditional magnitude
density. -/
theorem magpost_completion_of_square (L : Matrix k n ℝ) (F : Matrix m n ℂ) {σ : ℝ} (hσ : 0 < σ)
    {τSq : k → ℝ} (hτ : ∀ j, 0 < τSq j) (hL : LinearMap.ker (Matrix.mulVecLin L) = ⊥)
    (ϕ : n → ℝ) (y : m → ℂ) (g : n → ℝ) :
    magpostLogKernel L F σ τSq ϕ y g =
      -(1 / 2 : ℝ) *
          ((g - cvblMagMean L F σ τSq ϕ y) ⬝ᵥ
            (cvblMagPrecision L F σ τSq ϕ *ᵥ (g - cvblMagMean L F σ τSq ϕ y))) +
        ((1 / 2 : ℝ) *
            (cvblMagMean L F σ τSq ϕ y ⬝ᵥ
              (cvblMagPrecision L F σ τSq ϕ *ᵥ cvblMagMean L F σ τSq ϕ y)) -
          (splitVecReIm y ⬝ᵥ splitVecReIm y) / σ ^ 2) := by
  have hΓ := posDef_cvblMagPrecision L F hσ hτ hL ϕ
  have hΓunit : IsUnit (cvblMagPrecision L F σ τSq ϕ).det :=
    isUnit_iff_ne_zero.mpr hΓ.det_pos.ne'
  rw [cvblMagPrecision_def, add_comm] at hΓunit
  have hcomp := quad_completion_of_square (splitMatrixReIm (F * phaseDiag ϕ))
    (Lᵀ * Matrix.diagonal (fun j ↦ (τSq j)⁻¹) * L) (isSymm_priorMagPrecision L τSq)
    (1 / σ ^ 2) (splitVecReIm y) g (by
      simpa only [show 2 * (1 / σ ^ 2) = 2 / σ ^ 2 by ring] using hΓunit)
  have hquad : (L *ᵥ g) ⬝ᵥ (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ (L *ᵥ g)) =
      g ⬝ᵥ ((Lᵀ * Matrix.diagonal (fun j ↦ (τSq j)⁻¹) * L) *ᵥ g) := by
    calc
      (L *ᵥ g) ⬝ᵥ (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ (L *ᵥ g)) =
          (L *ᵥ g) ⬝ᵥ ((Matrix.diagonal (fun j ↦ (τSq j)⁻¹) * L) *ᵥ g) := by
        rw [mulVec_mulVec]
      _ = ((Matrix.diagonal (fun j ↦ (τSq j)⁻¹) * L) *ᵥ g) ⬝ᵥ (L *ᵥ g) := by
        rw [dotProduct_comm]
      _ = (((Matrix.diagonal (fun j ↦ (τSq j)⁻¹) * L) *ᵥ g) ᵥ* L) ⬝ᵥ g := by
        rw [dotProduct_mulVec]
      _ = (Lᵀ *ᵥ ((Matrix.diagonal (fun j ↦ (τSq j)⁻¹) * L) *ᵥ g)) ⬝ᵥ g := by
        rw [← mulVec_transpose]
      _ = g ⬝ᵥ ((Lᵀ * Matrix.diagonal (fun j ↦ (τSq j)⁻¹) * L) *ᵥ g) := by
        rw [dotProduct_comm, mulVec_mulVec, Matrix.mul_assoc]
  have hnorm := normSq_sub_mulVec_ofReal y (F * phaseDiag ϕ) g
  rw [magpostLogKernel_def, neg_div, hnorm, hquad]
  have hcomp' :
      (1 / σ ^ 2) *
          ‖WithLp.toLp 2 (splitVecReIm y - splitMatrixReIm (F * phaseDiag ϕ) *ᵥ g)‖ ^ 2 +
          (1 / 2 : ℝ) * (g ⬝ᵥ ((Lᵀ * Matrix.diagonal (fun j ↦ (τSq j)⁻¹) * L) *ᵥ g)) =
        (1 / 2 : ℝ) *
            ((g - cvblMagMean L F σ τSq ϕ y) ⬝ᵥ
              (cvblMagPrecision L F σ τSq ϕ *ᵥ (g - cvblMagMean L F σ τSq ϕ y))) +
          ((1 / σ ^ 2) * (splitVecReIm y ⬝ᵥ splitVecReIm y) -
            (1 / 2 : ℝ) *
              (cvblMagMean L F σ τSq ϕ y ⬝ᵥ
                (cvblMagPrecision L F σ τSq ϕ *ᵥ cvblMagMean L F σ τSq ϕ y))) := by
    simpa only [show 2 * (1 / σ ^ 2) = 2 / σ ^ 2 by ring,
      show (Lᵀ * Matrix.diagonal (fun j ↦ (τSq j)⁻¹) * L) +
          (2 / σ ^ 2) • ((splitMatrixReIm (F * phaseDiag ϕ))ᵀ *
            splitMatrixReIm (F * phaseDiag ϕ)) =
        cvblMagPrecision L F σ τSq ϕ from (cvblMagPrecision_def L F σ τSq ϕ).symm,
      add_comm ((2 / σ ^ 2) • _), ← cvblMagMean_def] using hcomp
  simp only [one_div, inv_mul_eq_div] at hcomp'
  linarith

/-- The untruncated conditional magnitude kernel equals a positive `g`-independent constant times
the multivariate Gaussian density `multivariateGaussianPDFReal (WithLp.toLp 2 ḡ) Γ⁻¹`. -/
theorem magpost_eq_const_mul_multivariateGaussianPDFReal (L : Matrix k n ℝ) (F : Matrix m n ℂ)
    {σ : ℝ} (hσ : 0 < σ) {τSq : k → ℝ} (hτ : ∀ j, 0 < τSq j)
    (hL : LinearMap.ker (Matrix.mulVecLin L) = ⊥) (ϕ : n → ℝ) (y : m → ℂ) (g : n → ℝ) :
    magpostKernel L F σ τSq ϕ y g =
      magpostConst L F σ τSq ϕ y *
        TauCeti.Probability.multivariateGaussianPDFReal
          (WithLp.toLp 2 (cvblMagMean L F σ τSq ϕ y))
          (cvblMagPrecision L F σ τSq ϕ)⁻¹ (WithLp.toLp 2 g) := by
  have hΓ := posDef_cvblMagPrecision L F hσ hτ hL ϕ
  have hdet : 0 < (cvblMagPrecision L F σ τSq ϕ)⁻¹.det := hΓ.inv.det_pos
  have hinv : ((cvblMagPrecision L F σ τSq ϕ)⁻¹)⁻¹ = cvblMagPrecision L F σ τSq ϕ := by
    let _ := hΓ.isUnit.invertible
    exact Matrix.inv_inv_of_invertible (cvblMagPrecision L F σ τSq ϕ)
  have hinner :
      ⟪WithLp.toLp 2 g - WithLp.toLp 2 (cvblMagMean L F σ τSq ϕ y),
          ((cvblMagPrecision L F σ τSq ϕ)⁻¹)⁻¹.toEuclideanLin
            (WithLp.toLp 2 g - WithLp.toLp 2 (cvblMagMean L F σ τSq ϕ y))⟫ =
        (g - cvblMagMean L F σ τSq ϕ y) ⬝ᵥ
          (cvblMagPrecision L F σ τSq ϕ *ᵥ (g - cvblMagMean L F σ τSq ϕ y)) := by
    rw [hinv]
    simp only [PiLp.inner_apply, PiLp.sub_apply, Matrix.toLpLin_apply, RCLike.inner_apply,
      conj_trivial, WithLp.ofLp_sub, dotProduct, mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact mul_comm _ _
  have hpi_pow : (2 * Real.pi) ^ ((Fintype.card n : ℝ) / 2) *
      (2 * Real.pi) ^ (-(Fintype.card n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity)]
    have hexp : (Fintype.card n : ℝ) / 2 + -(Fintype.card n : ℝ) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hdet_pow : ((cvblMagPrecision L F σ τSq ϕ)⁻¹).det ^ ((1 : ℝ) / 2) *
      ((cvblMagPrecision L F σ τSq ϕ)⁻¹).det ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hdet]
    have hexp : (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero]
  rw [magpostKernel_def, magpost_completion_of_square L F hσ hτ hL ϕ y g, Real.exp_add,
    TauCeti.Probability.multivariateGaussianPDFReal_def, magpostConst_def]
  change Real.exp (-(1 / 2 : ℝ) * ((g - cvblMagMean L F σ τSq ϕ y) ⬝ᵥ
      (cvblMagPrecision L F σ τSq ϕ *ᵥ (g - cvblMagMean L F σ τSq ϕ y)))) *
      Real.exp ((1 / 2 : ℝ) * (cvblMagMean L F σ τSq ϕ y ⬝ᵥ
        (cvblMagPrecision L F σ τSq ϕ *ᵥ cvblMagMean L F σ τSq ϕ y)) -
        (splitVecReIm y ⬝ᵥ splitVecReIm y) / σ ^ 2) =
    Real.exp ((1 / 2 : ℝ) * (cvblMagMean L F σ τSq ϕ y ⬝ᵥ
        (cvblMagPrecision L F σ τSq ϕ *ᵥ cvblMagMean L F σ τSq ϕ y)) -
        (splitVecReIm y ⬝ᵥ splitVecReIm y) / σ ^ 2) *
      (2 * Real.pi) ^ ((Fintype.card n : ℝ) / 2) *
      ((cvblMagPrecision L F σ τSq ϕ)⁻¹).det ^ ((1 : ℝ) / 2) *
      ((2 * Real.pi) ^ (-(Fintype.card n : ℝ) / 2) *
        ((cvblMagPrecision L F σ τSq ϕ)⁻¹).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪WithLp.toLp 2 g - WithLp.toLp 2 (cvblMagMean L F σ τSq ϕ y),
          ((cvblMagPrecision L F σ τSq ϕ)⁻¹)⁻¹.toEuclideanLin
            (WithLp.toLp 2 g - WithLp.toLp 2 (cvblMagMean L F σ τSq ϕ y))⟫ / 2))
  rw [hinner]
  have hexp_eq :
      -(1 / 2 : ℝ) * ((g - cvblMagMean L F σ τSq ϕ y) ⬝ᵥ
          (cvblMagPrecision L F σ τSq ϕ *ᵥ (g - cvblMagMean L F σ τSq ϕ y))) =
        -((g - cvblMagMean L F σ τSq ϕ y) ⬝ᵥ
            (cvblMagPrecision L F σ τSq ϕ *ᵥ (g - cvblMagMean L F σ τSq ϕ y))) / 2 := by ring
  rw [hexp_eq]
  calc
    Real.exp (-((g - cvblMagMean L F σ τSq ϕ y) ⬝ᵥ
        (cvblMagPrecision L F σ τSq ϕ *ᵥ (g - cvblMagMean L F σ τSq ϕ y))) / 2) *
        Real.exp ((1 / 2 : ℝ) *
            (cvblMagMean L F σ τSq ϕ y ⬝ᵥ
              (cvblMagPrecision L F σ τSq ϕ *ᵥ cvblMagMean L F σ τSq ϕ y)) -
          (splitVecReIm y ⬝ᵥ splitVecReIm y) / σ ^ 2) =
      Real.exp ((1 / 2 : ℝ) *
            (cvblMagMean L F σ τSq ϕ y ⬝ᵥ
              (cvblMagPrecision L F σ τSq ϕ *ᵥ cvblMagMean L F σ τSq ϕ y)) -
          (splitVecReIm y ⬝ᵥ splitVecReIm y) / σ ^ 2) *
        ((2 * Real.pi) ^ ((Fintype.card n : ℝ) / 2) *
          (2 * Real.pi) ^ (-(Fintype.card n : ℝ) / 2)) *
        (((cvblMagPrecision L F σ τSq ϕ)⁻¹).det ^ ((1 : ℝ) / 2) *
          ((cvblMagPrecision L F σ τSq ϕ)⁻¹).det ^ (-(1 : ℝ) / 2)) *
        Real.exp (-((g - cvblMagMean L F σ τSq ϕ y) ⬝ᵥ
            (cvblMagPrecision L F σ τSq ϕ *ᵥ (g - cvblMagMean L F σ τSq ϕ y))) / 2) := by
      rw [hpi_pow, hdet_pow]; ring
    _ = _ := by ring

/-- The normalized `withDensity` measure of the untruncated magnitude conditional equals the
multivariate Gaussian law `multivariateGaussian (WithLp.toLp 2 ḡ) Γ⁻¹`. -/
theorem withDensity_magpost_eq_multivariateGaussian (L : Matrix k n ℝ) (F : Matrix m n ℂ)
    {σ : ℝ} (hσ : 0 < σ) {τSq : k → ℝ} (hτ : ∀ j, 0 < τSq j)
    (hL : LinearMap.ker (Matrix.mulVecLin L) = ⊥) (ϕ : n → ℝ) (y : m → ℂ) :
    let μ : Measure (EuclideanSpace ℝ n) :=
      volume.withDensity fun g ↦ ENNReal.ofReal (magpostKernel L F σ τSq ϕ y g.ofLp)
    (μ Set.univ)⁻¹ • μ =
      ProbabilityTheory.multivariateGaussian
        (WithLp.toLp 2 (cvblMagMean L F σ τSq ϕ y)) (cvblMagPrecision L F σ τSq ϕ)⁻¹ := by
  intro μ
  have hΓ := posDef_cvblMagPrecision L F hσ hτ hL ϕ
  have hCpos := magpostConst_pos L F hσ hτ hL ϕ y
  set ν := ProbabilityTheory.multivariateGaussian
    (WithLp.toLp 2 (cvblMagMean L F σ τSq ϕ y)) (cvblMagPrecision L F σ τSq ϕ)⁻¹
  have hν : ν = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF
      (WithLp.toLp 2 (cvblMagMean L F σ τSq ϕ y)) (cvblMagPrecision L F σ τSq ϕ)⁻¹) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hΓ.inv _
  have hμ : μ = ENNReal.ofReal (magpostConst L F σ τSq ϕ y) • ν := by
    have hfun : (fun g : EuclideanSpace ℝ n ↦ ENNReal.ofReal (magpostKernel L F σ τSq ϕ y g.ofLp)) =
        ENNReal.ofReal (magpostConst L F σ τSq ϕ y) •
          TauCeti.Probability.multivariateGaussianPDF
            (WithLp.toLp 2 (cvblMagMean L F σ τSq ϕ y)) (cvblMagPrecision L F σ τSq ϕ)⁻¹ := by
      funext g
      rw [Pi.smul_apply, smul_eq_mul,
        magpost_eq_const_mul_multivariateGaussianPDFReal L F hσ hτ hL ϕ y g.ofLp,
        ENNReal.ofReal_mul hCpos.le, TauCeti.Probability.multivariateGaussianPDF_def]
    dsimp [μ]
    rw [hfun, withDensity_smul' _ _ ENNReal.ofReal_ne_top, ← hν]
  rw [hμ, smul_apply, smul_eq_mul, measure_univ, mul_one, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hCpos).ne' ENNReal.ofReal_ne_top, one_smul]

/-- The exponentially tilted Lebesgue measure on `EuclideanSpace ℝ n` with potential
`magpostLogKernel` equals `multivariateGaussian (WithLp.toLp 2 ḡ) Γ⁻¹`. -/
theorem tilted_magpost_eq_multivariateGaussian (L : Matrix k n ℝ) (F : Matrix m n ℂ)
    {σ : ℝ} (hσ : 0 < σ) {τSq : k → ℝ} (hτ : ∀ j, 0 < τSq j)
    (hL : LinearMap.ker (Matrix.mulVecLin L) = ⊥) (ϕ : n → ℝ) (y : m → ℂ) :
    volume.tilted (fun g : EuclideanSpace ℝ n ↦ magpostLogKernel L F σ τSq ϕ y g.ofLp) =
      ProbabilityTheory.multivariateGaussian
        (WithLp.toLp 2 (cvblMagMean L F σ τSq ϕ y)) (cvblMagPrecision L F σ τSq ϕ)⁻¹ := by
  have hΓ := posDef_cvblMagPrecision L F hσ hτ hL ϕ
  have hCpos := magpostConst_pos L F hσ hτ hL ϕ y
  set gbar := WithLp.toLp 2 (cvblMagMean L F σ τSq ϕ y)
  set Γinv := (cvblMagPrecision L F σ τSq ϕ)⁻¹
  have hν : ProbabilityTheory.multivariateGaussian gbar Γinv =
      volume.withDensity (TauCeti.Probability.multivariateGaussianPDF gbar Γinv) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hΓ.inv gbar
  have hν' : ProbabilityTheory.multivariateGaussian gbar Γinv =
      volume.withDensity (fun x ↦
        ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal gbar Γinv x)) := by
    simpa only [TauCeti.Probability.multivariateGaussianPDF_def] using hν
  have hint_pdf : ∫ g : EuclideanSpace ℝ n,
      TauCeti.Probability.multivariateGaussianPDFReal gbar Γinv g = 1 := by
    have hm : AEMeasurable (TauCeti.Probability.multivariateGaussianPDFReal gbar Γinv) volume :=
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal gbar Γinv).aemeasurable
    have hnn : 0 ≤ᵐ[volume] TauCeti.Probability.multivariateGaussianPDFReal gbar Γinv :=
      ae_of_all _ fun g ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg gbar Γinv g
    have hint := TauCeti.Probability.integrable_of_eq_withDensity hν' hm hnn
    have hmass : ENNReal.ofReal
        (∫ g : EuclideanSpace ℝ n, TauCeti.Probability.multivariateGaussianPDFReal gbar Γinv g) =
        ENNReal.ofReal 1 := by
      have hlint :
          ∫⁻ g : EuclideanSpace ℝ n,
              ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal gbar Γinv g) = 1 := by
        have huniv := withDensity_apply
          (fun x ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal gbar Γinv x))
          (MeasurableSet.univ (α := EuclideanSpace ℝ n))
          (μ := (volume : Measure (EuclideanSpace ℝ n)))
        rw [← hν', Measure.restrict_univ, measure_univ] at huniv
        exact huniv.symm
      rw [ofReal_integral_eq_lintegral_ofReal hint hnn, hlint, ENNReal.ofReal_one]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦
      TauCeti.Probability.multivariateGaussianPDFReal_nonneg gbar Γinv _) zero_le_one).mp hmass
  have hint_exp : ∫ g : EuclideanSpace ℝ n, Real.exp (magpostLogKernel L F σ τSq ϕ y g.ofLp) =
      magpostConst L F σ τSq ϕ y := by
    have heq : (fun g : EuclideanSpace ℝ n ↦ Real.exp (magpostLogKernel L F σ τSq ϕ y g.ofLp)) =
        fun g ↦ magpostConst L F σ τSq ϕ y *
          TauCeti.Probability.multivariateGaussianPDFReal gbar Γinv g := by
      funext g
      simpa [magpostKernel_def] using
        magpost_eq_const_mul_multivariateGaussianPDFReal L F hσ hτ hL ϕ y g.ofLp
    rw [heq, integral_const_mul, hint_pdf, mul_one]
  rw [Measure.tilted, hν]
  congr 1
  funext g
  have hker := magpost_eq_const_mul_multivariateGaussianPDFReal L F hσ hτ hL ϕ y g.ofLp
  rw [magpostKernel_def] at hker
  rw [hint_exp, hker, mul_div_cancel_left₀ _ hCpos.ne',
    TauCeti.Probability.multivariateGaussianPDF_def]

/-! ### Unitary simplification for the magnitude posterior (`thm:Funitary`) -/

/-- For a unitary matrix `F` (`Fᴴ * F = 1`), the realified matrix
`splitMatrixReIm (F * phaseDiag ϕ)` has orthonormal columns:
`(splitMatrixReIm (F * phaseDiag ϕ))ᵀ * splitMatrixReIm (F * phaseDiag ϕ) = 1`. -/
theorem splitMatrix_transpose_mul_self_of_unitary (F : Matrix n n ℂ) (hF : Fᴴ * F = 1)
    (ϕ : n → ℝ) :
    (splitMatrixReIm (F * phaseDiag ϕ))ᵀ * splitMatrixReIm (F * phaseDiag ϕ) = 1 := by
  have hF1 : (F * phaseDiag ϕ)ᴴ * (F * phaseDiag ϕ) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ F, hF, Matrix.one_mul,
      phaseDiag_conjTranspose_mul_self]
  rw [splitMatrixReIm_transpose_mul_self, hF1]
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- In polar form `(F * phaseDiag ϕ)ᴴ *ᵥ y = fun j ↦ (q j : ℂ) * exp (i * φ j)`, the projected
realified data vector `(splitMatrixReIm (F * phaseDiag ϕ))ᵀ *ᵥ splitVecReIm y` equals
`fun j ↦ q j * Real.cos (φ j)`. -/
theorem splitMatrix_transpose_mulVec_of_polar (F : Matrix n n ℂ) (ϕ : n → ℝ) (y : n → ℂ)
    (q φ : n → ℝ)
    (hq :
      (F * phaseDiag ϕ)ᴴ *ᵥ y = fun j ↦ (q j : ℂ) * Complex.exp ((φ j : ℂ) * Complex.I)) :
    (splitMatrixReIm (F * phaseDiag ϕ))ᵀ *ᵥ splitVecReIm y =
      fun j ↦ q j * Real.cos (φ j) := by
  rw [splitMatrixReIm_transpose_mulVec, hq]
  ext j
  simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Simplified precision matrix `Lᵀ D(τ²)⁻¹ L + (2 / σ²) I` when `F` is unitary. -/
theorem cvblMagPrecision_of_unitary (L : Matrix k n ℝ) (F : Matrix n n ℂ) (hF : Fᴴ * F = 1)
    (σ : ℝ) (τSq : k → ℝ) (ϕ : n → ℝ) :
    cvblMagPrecision L F σ τSq ϕ =
      Lᵀ * Matrix.diagonal (fun j ↦ (τSq j)⁻¹) * L + (2 / σ ^ 2) • (1 : Matrix n n ℝ) := by
  rw [cvblMagPrecision_def, splitMatrix_transpose_mul_self_of_unitary F hF ϕ]

/-- Simplified mean vector `(Lᵀ D(τ²)⁻¹ L + (2 / σ²) I)⁻¹ *ᵥ ((2 / σ²) (q * cos φ))` when `F`
is unitary and `(F * phaseDiag ϕ)ᴴ *ᵥ y = q * exp (i * φ)`. -/
theorem cvblMagMean_of_unitary (L : Matrix k n ℝ) (F : Matrix n n ℂ) (hF : Fᴴ * F = 1)
    (σ : ℝ) (τSq : k → ℝ) (ϕ : n → ℝ) (y : n → ℂ) (q φ : n → ℝ)
    (hq :
      (F * phaseDiag ϕ)ᴴ *ᵥ y = fun j ↦ (q j : ℂ) * Complex.exp ((φ j : ℂ) * Complex.I)) :
    cvblMagMean L F σ τSq ϕ y =
      (Lᵀ * Matrix.diagonal (fun j ↦ (τSq j)⁻¹) * L + (2 / σ ^ 2) • (1 : Matrix n n ℝ))⁻¹ *ᵥ
        ((2 / σ ^ 2) • fun j ↦ q j * Real.cos (φ j)) := by
  rw [cvblMagMean_def, cvblMagPrecision_of_unitary L F hF σ τSq ϕ,
    splitMatrix_transpose_mulVec_of_polar F ϕ y q φ hq]

/-- Unitary-simplified form of the untruncated conditional magnitude Gaussian density relation. -/
theorem magpost_of_unitary_eq_const_mul_multivariateGaussianPDFReal (L : Matrix k n ℝ)
    (F : Matrix n n ℂ) (hF : Fᴴ * F = 1) {σ : ℝ} (hσ : 0 < σ) {τSq : k → ℝ}
    (hτ : ∀ j, 0 < τSq j) (hL : LinearMap.ker (Matrix.mulVecLin L) = ⊥) (ϕ : n → ℝ)
    (y : n → ℂ) (q φ : n → ℝ)
    (hq :
      (F * phaseDiag ϕ)ᴴ *ᵥ y = fun j ↦ (q j : ℂ) * Complex.exp ((φ j : ℂ) * Complex.I))
    (g : n → ℝ) :
    let Γ := Lᵀ * Matrix.diagonal (fun j ↦ (τSq j)⁻¹) * L + (2 / σ ^ 2) • (1 : Matrix n n ℝ)
    let gbar := Γ⁻¹ *ᵥ ((2 / σ ^ 2) • fun j ↦ q j * Real.cos (φ j))
    magpostKernel L F σ τSq ϕ y g =
      magpostConst L F σ τSq ϕ y *
        TauCeti.Probability.multivariateGaussianPDFReal
          (WithLp.toLp 2 gbar) Γ⁻¹ (WithLp.toLp 2 g) := by
  intro Γ gbar
  have hΓ : Γ = cvblMagPrecision L F σ τSq ϕ :=
    (cvblMagPrecision_of_unitary L F hF σ τSq ϕ).symm
  have hgbar : gbar = cvblMagMean L F σ τSq ϕ y :=
    (cvblMagMean_of_unitary L F hF σ τSq ϕ y q φ hq).symm
  rw [hΓ, hgbar]
  exact magpost_eq_const_mul_multivariateGaussianPDFReal L F hσ hτ hL ϕ y g

end MagnitudePosterior

end Papers.arxiv_2403_16992

end
