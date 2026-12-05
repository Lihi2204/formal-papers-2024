module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neel Mishra, Bamdev Mishra, Pratik
   Jawanpuria, Pawan Kumar, "A Gauss-Newton Approach for Min-Max Optimization in Generative
   Adversarial Networks", arXiv:2404.07172 (v1), https://arxiv.org/abs/2404.07172. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.InvariantSubmanifold
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2404_07172.Solver

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Saddle-Point Jacobian Spectrum and Hurwitz Step-Size Stability Criterion

Formalization under standard Lean axioms of the spectral definiteness predicates for possibly
unsymmetric matrices, saddle-point Jacobian eigenvalue localization, second-order local Nash
conditions, explicit counterexamples to the unguarded converse and sign directions, and the Hurwitz
step-size stability bound for preconditioned fixed-point updates from arXiv:2404.07172v1
("A Gauss-Newton Approach for Min-Max Optimization in Generative Adversarial Networks").

## Main declarations

- **Spectral definiteness**: `IsSpectralNegDef`, `IsSpectralNegSemidef`, `IsSpectralPosDef`,
  `IsSpectralPosSemidef`, negation and positive-scaling equivalences, bridges to
  `Dynamics.complexifiedSpectrum`, and symmetric positive (semi)definite bridges.
- **Saddle-point Jacobian spectrum and second-order optimality**:
  `isSpectralNegSemidef_minimaxJacobianMatrix_of_posSemidef`,
  `isSpectralNegDef_minimaxJacobianMatrix_of_posDef`,
  `isSpectralNegSemidef_neg_minimaxJacobianMatrix_of_posSemidef`,
  `isSpectralNegDef_neg_minimaxJacobianMatrix_of_posDef`,
  `hessianMatrix_posSemidef_of_isLocalMin`, `isStrictLocalMin_of_fderiv_eq_zero_of_posDef`,
  `hessXX_posSemidef_and_neg_hessYY_posSemidef_of_isLocalNashEq`,
  `isSpectralNegSemidef_neg_minimaxJacobianMatrix_of_isLocalNashEq`,
  `isSpectralNegSemidef_minimaxJacobianMatrix_of_isMaxMinLocalNashEq`,
  `isStrictLocalNashEq_of_stationary_of_posDef`, `isLocalNashEq_of_stationary_of_posDef`,
  `isStrictMaxMinLocalNashEq_of_stationary_of_posDef`,
  `isMaxMinLocalNashEq_of_stationary_of_posDef`.
- **Counterexamples**: `coupledQuadraticGame` (disproving necessity in the block-Hessian
  spectral criterion and the unguarded converse of the local Nash corollary under both min-max and
  max-min conventions) and `bilinearSaddleGame` (disproving the un-negated forward spectral
  implication under the min-max local Nash convention).
- **Hurwitz step-size stability**: `hurwitzStepBound`, `norm_one_add_smul_lt_one_iff`,
  `eigenvalues_one_add_smul_norm_lt_one_iff`, `eigenvalues_one_add_sigma_norm_lt_one_iff`,
  `complexifiedSpectrum_one_add_smul_norm_lt_one_iff`,
  `complexifiedSpectrum_one_add_sigma_norm_lt_one_iff`,
  `not_eigenvalues_one_add_sigma_norm_lt_one_of_one_lt_lam`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.07172v1`, Section 3):

- Remark 2 (lines 308–310): `IsSpectralNegDef`, `IsSpectralNegSemidef`, `IsSpectralPosDef`,
  `IsSpectralPosSemidef`.
- `\label{lem:ifandonlyif}` (lines 312–318):
  `isSpectralNegSemidef_minimaxJacobianMatrix_of_posSemidef`,
  `isSpectralNegDef_minimaxJacobianMatrix_of_posDef`,
  `not_negSemidef_hessXX_coupledQuadraticGame`.
- `\label{cor:negdef}` (lines 322–327):
  `isSpectralNegSemidef_neg_minimaxJacobianMatrix_of_isLocalNashEq`,
  `isSpectralNegSemidef_minimaxJacobianMatrix_of_isMaxMinLocalNashEq`,
  `isStrictLocalNashEq_of_stationary_of_posDef`,
  `isStrictMaxMinLocalNashEq_of_stationary_of_posDef`,
  `not_isSpectralNegSemidef_minimaxJacobianMatrix_bilinearSaddleGame`,
  `not_isLocalNashEq_coupledQuadraticGame_zero`.
- `\label{lem:real_part}`, `\eqref{eqn:tbound}`, `\eqref{eqn:sigma_definition}`
  (lines 364–394): `hurwitzStepBound`, `norm_one_add_smul_lt_one_iff`,
  `eigenvalues_one_add_smul_norm_lt_one_iff`, `eigenvalues_one_add_sigma_norm_lt_one_iff`,
  `not_eigenvalues_one_add_sigma_norm_lt_one_of_one_lt_lam`.

## Formalization Notes

1. In `\label{cor:negdef}`, under `\eqref{eqn:vxy}`
   (`v(x, y) = [\nabla_x f(x, y), -\nabla_y f(x, y)]^T`) and `\eqref{eq:nash_point}`
   (`f(\bar{x}, y) \le f(\bar{x}, \bar{y}) \le f(x, \bar{y})`), second-order necessity yields
   `\nabla_{xx}^2 f(\bar{p}) \succeq 0` and `-\nabla_{yy}^2 f(\bar{p}) \succeq 0`, so `-v'(\bar{p})`
   (rather than `v'(\bar{p})`) is negative semidefinite (`bilinearSaddleGame` has
   `v'(0, 0) = 2 I`), whereas `v'(\bar{p})` negative (semi)definite corresponds to max-min local
   Nash equilibria (`IsMaxMinLocalNashEq`).
2. In `\label{lem:ifandonlyif}`, the sufficient block-definiteness condition is stated as an
   equivalence, whereas skew-symmetric off-diagonal coupling allows `v'(p)` to have eigenvalues
   with negative real part even when `\nabla_{xx}^2 f(p) \succ 0` (`coupledQuadraticGame`).
3. In `\label{lem:real_part}`, `\sigma = h(1/\lambda - 1)` from `\eqref{eqn:sigma_definition}`
   requires `\lambda \in (0, 1)` so that `\sigma > 0`; when `\lambda > 1`, `\sigma < 0`
   trivially satisfies `\eqref{eqn:tbound}` while `I + \sigma U` has an eigenvalue of modulus
   strictly greater than `1` (`not_eigenvalues_one_add_sigma_norm_lt_one_of_one_lt_lam`).
-/

@[expose] public section

open Filter Matrix Metric Set Topology
open scoped BigOperators ContDiff InnerProductSpace

namespace Papers.arxiv_2404_07172

/-! ### 1. Spectral Definiteness for Possibly Unsymmetric Real Matrices -/

section SpectralDefiniteness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `M` is spectrally negative definite if every complex root `μ` of its
characteristic polynomial has strictly negative real part (`μ.re < 0`). -/
def IsSpectralNegDef (M : Matrix ι ι ℝ) : Prop :=
  ∀ μ : ℂ, Polynomial.aeval μ M.charpoly = 0 → μ.re < 0

theorem isSpectralNegDef_def (M : Matrix ι ι ℝ) :
    IsSpectralNegDef M = (∀ μ : ℂ, Polynomial.aeval μ M.charpoly = 0 → μ.re < 0) := rfl

@[simp, grind =]
theorem isSpectralNegDef_iff (M : Matrix ι ι ℝ) :
    IsSpectralNegDef M ↔ ∀ μ : ℂ, Polynomial.aeval μ M.charpoly = 0 → μ.re < 0 := Iff.rfl

/-- A real square matrix `M` is spectrally negative semidefinite if every complex root `μ` of its
characteristic polynomial has nonpositive real part (`μ.re ≤ 0`). -/
def IsSpectralNegSemidef (M : Matrix ι ι ℝ) : Prop :=
  ∀ μ : ℂ, Polynomial.aeval μ M.charpoly = 0 → μ.re ≤ 0

theorem isSpectralNegSemidef_def (M : Matrix ι ι ℝ) :
    IsSpectralNegSemidef M = (∀ μ : ℂ, Polynomial.aeval μ M.charpoly = 0 → μ.re ≤ 0) := rfl

@[simp, grind =]
theorem isSpectralNegSemidef_iff (M : Matrix ι ι ℝ) :
    IsSpectralNegSemidef M ↔ ∀ μ : ℂ, Polynomial.aeval μ M.charpoly = 0 → μ.re ≤ 0 := Iff.rfl

/-- A real square matrix `M` is spectrally positive definite if every complex root `μ` of its
characteristic polynomial has strictly positive real part (`0 < μ.re`). -/
def IsSpectralPosDef (M : Matrix ι ι ℝ) : Prop :=
  ∀ μ : ℂ, Polynomial.aeval μ M.charpoly = 0 → 0 < μ.re

theorem isSpectralPosDef_def (M : Matrix ι ι ℝ) :
    IsSpectralPosDef M = (∀ μ : ℂ, Polynomial.aeval μ M.charpoly = 0 → 0 < μ.re) := rfl

@[simp, grind =]
theorem isSpectralPosDef_iff (M : Matrix ι ι ℝ) :
    IsSpectralPosDef M ↔ ∀ μ : ℂ, Polynomial.aeval μ M.charpoly = 0 → 0 < μ.re := Iff.rfl

/-- A real square matrix `M` is spectrally positive semidefinite if every complex root `μ` of its
characteristic polynomial has nonnegative real part (`0 ≤ μ.re`). -/
def IsSpectralPosSemidef (M : Matrix ι ι ℝ) : Prop :=
  ∀ μ : ℂ, Polynomial.aeval μ M.charpoly = 0 → 0 ≤ μ.re

theorem isSpectralPosSemidef_def (M : Matrix ι ι ℝ) :
    IsSpectralPosSemidef M = (∀ μ : ℂ, Polynomial.aeval μ M.charpoly = 0 → 0 ≤ μ.re) := rfl

@[simp, grind =]
theorem isSpectralPosSemidef_iff (M : Matrix ι ι ℝ) :
    IsSpectralPosSemidef M ↔ ∀ μ : ℂ, Polynomial.aeval μ M.charpoly = 0 → 0 ≤ μ.re := Iff.rfl

/-- Spectral negative definiteness implies spectral negative semidefiniteness. -/
theorem IsSpectralNegDef.isSpectralNegSemidef {M : Matrix ι ι ℝ} (h : IsSpectralNegDef M) :
    IsSpectralNegSemidef M := fun μ hμ ↦ (h μ hμ).le

/-- Spectral positive definiteness implies spectral positive semidefiniteness. -/
theorem IsSpectralPosDef.isSpectralPosSemidef {M : Matrix ι ι ℝ} (h : IsSpectralPosDef M) :
    IsSpectralPosSemidef M := fun μ hμ ↦ (h μ hμ).le

private lemma aeval_charpoly_eq_det (M : Matrix ι ι ℝ) (μ : ℂ) :
    Polynomial.aeval μ M.charpoly =
      (Matrix.diagonal (fun _ : ι ↦ μ) - M.map (algebraMap ℝ ℂ)).det := by
  let φ : Polynomial ℝ →+* ℂ := Polynomial.eval₂RingHom (algebraMap ℝ ℂ) μ
  change φ M.charpoly = _
  rw [Matrix.charpoly, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [φ, Matrix.charmatrix_apply_eq]
  · simp [φ, Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.diagonal_apply_ne _ hij]

private lemma aeval_charpoly_smul_one_add_smul (M : Matrix ι ι ℝ) (a : ℝ) {b : ℝ} (hb : b ≠ 0)
    (μ : ℂ) :
    Polynomial.aeval μ (a • (1 : Matrix ι ι ℝ) + b • M).charpoly =
      (b : ℂ) ^ Fintype.card ι * Polynomial.aeval ((μ - a) / b) M.charpoly := by
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  rw [aeval_charpoly_eq_det, aeval_charpoly_eq_det, ← Matrix.det_smul]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    change μ - ((a + b * M i i : ℝ) : ℂ) = (b : ℂ) * ((μ - (a : ℂ)) / (b : ℂ) - (M i i : ℂ))
    push_cast; field_simp [hbC]; ring
  · simp only [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, zero_sub, Matrix.map_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero,
      zero_add]
    change -((b * M i j : ℝ) : ℂ) = (b : ℂ) * (-(M i j : ℂ))
    push_cast; ring

private lemma aeval_charpoly_neg_iff (M : Matrix ι ι ℝ) (μ : ℂ) :
    Polynomial.aeval μ (-M).charpoly = 0 ↔ Polynomial.aeval (-μ) M.charpoly = 0 := by
  have hneg : (-M : Matrix ι ι ℝ) = (0 : ℝ) • (1 : Matrix ι ι ℝ) + (-1 : ℝ) • M := by ext i j; simp
  rw [hneg, aeval_charpoly_smul_one_add_smul M 0 (by norm_num : (-1 : ℝ) ≠ 0)]
  have hpow : ((-1 : ℝ) : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (by norm_num)
  have hdiv : (μ - ((0 : ℝ) : ℂ)) / ((-1 : ℝ) : ℂ) = -μ := by
    rw [Complex.ofReal_zero, sub_zero, Complex.ofReal_neg, Complex.ofReal_one, div_neg, div_one]
  rw [hdiv]
  exact mul_eq_zero_iff_left hpow

private lemma aeval_charpoly_smul_iff (M : Matrix ι ι ℝ) {c : ℝ} (hc : c ≠ 0) (μ : ℂ) :
    Polynomial.aeval μ (c • M).charpoly = 0 ↔ Polynomial.aeval (μ / c) M.charpoly = 0 := by
  have hsm : (c • M : Matrix ι ι ℝ) = (0 : ℝ) • (1 : Matrix ι ι ℝ) + c • M := by ext i j; simp
  rw [hsm, aeval_charpoly_smul_one_add_smul M 0 hc]
  have hpow : (c : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hc)
  simp [hpow]

private lemma aeval_charpoly_one_add_smul_iff (U : Matrix ι ι ℝ) {σ : ℝ} (hσ : σ ≠ 0) (μ : ℂ) :
    Polynomial.aeval μ (1 + σ • U).charpoly = 0 ↔
      Polynomial.aeval ((μ - 1) / σ) U.charpoly = 0 := by
  have hone : (1 + σ • U : Matrix ι ι ℝ) = (1 : ℝ) • (1 : Matrix ι ι ℝ) + σ • U := by
    ext i j; simp
  rw [hone, aeval_charpoly_smul_one_add_smul U 1 hσ]
  have hpow : (σ : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hσ)
  simp [hpow]

/-- Negation swaps spectral negative definiteness and spectral positive definiteness. -/
theorem isSpectralNegDef_neg_iff (M : Matrix ι ι ℝ) :
    IsSpectralNegDef (-M) ↔ IsSpectralPosDef M := by
  simp only [isSpectralNegDef_iff, isSpectralPosDef_iff, aeval_charpoly_neg_iff]
  exact ⟨fun h μ hμ ↦ by simpa [Complex.neg_re] using h (-μ) (by simpa using hμ),
    fun h μ hμ ↦ by simpa [Complex.neg_re] using h (-μ) hμ⟩

/-- Negation swaps spectral positive definiteness and spectral negative definiteness. -/
theorem isSpectralPosDef_neg_iff (M : Matrix ι ι ℝ) :
    IsSpectralPosDef (-M) ↔ IsSpectralNegDef M := by
  simpa using (isSpectralNegDef_neg_iff (-M)).symm

/-- Negation swaps spectral negative semidefiniteness and spectral positive semidefiniteness. -/
theorem isSpectralNegSemidef_neg_iff (M : Matrix ι ι ℝ) :
    IsSpectralNegSemidef (-M) ↔ IsSpectralPosSemidef M := by
  simp only [isSpectralNegSemidef_iff, isSpectralPosSemidef_iff, aeval_charpoly_neg_iff]
  exact ⟨fun h μ hμ ↦ by simpa [Complex.neg_re] using h (-μ) (by simpa using hμ),
    fun h μ hμ ↦ by simpa [Complex.neg_re] using h (-μ) hμ⟩

/-- Negation swaps spectral positive semidefiniteness and spectral negative semidefiniteness. -/
theorem isSpectralPosSemidef_neg_iff (M : Matrix ι ι ℝ) :
    IsSpectralPosSemidef (-M) ↔ IsSpectralNegSemidef M := by
  simpa using (isSpectralNegSemidef_neg_iff (-M)).symm

private lemma div_ofReal_re (μ : ℂ) (c : ℝ) : (μ / (c : ℂ)).re = μ.re / c := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]

/-- Positive scalar multiplication preserves spectral negative definiteness. -/
theorem isSpectralNegDef_smul_iff_of_pos (M : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c) :
    IsSpectralNegDef (c • M) ↔ IsSpectralNegDef M := by
  simp only [isSpectralNegDef_iff, aeval_charpoly_smul_iff M hc.ne']
  constructor
  · intro h μ hμ
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have h1 := h ((c : ℂ) * μ) (by simpa [mul_div_cancel_left₀ μ hcC] using hμ)
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h1
    exact (mul_neg_iff.mp h1).resolve_right (not_and.mpr fun hle _ ↦ not_lt_of_gt hc hle) |>.2
  · intro h μ hμ
    have h2 := h (μ / c) hμ
    rw [div_ofReal_re] at h2
    by_contra hle
    push Not at hle
    exact not_lt_of_ge (div_nonneg hle hc.le) h2

/-- Positive scalar multiplication preserves spectral negative semidefiniteness. -/
theorem isSpectralNegSemidef_smul_iff_of_pos (M : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c) :
    IsSpectralNegSemidef (c • M) ↔ IsSpectralNegSemidef M := by
  simp only [isSpectralNegSemidef_iff, aeval_charpoly_smul_iff M hc.ne']
  constructor
  · intro h μ hμ
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have h1 := h ((c : ℂ) * μ) (by simpa [mul_div_cancel_left₀ μ hcC] using hμ)
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h1
    exact nonpos_of_mul_nonpos_right h1 hc
  · intro h μ hμ
    have h2 := h (μ / c) hμ
    rw [div_ofReal_re] at h2
    by_contra hlt
    push Not at hlt
    exact not_le_of_gt (div_pos hlt hc) h2

/-- Positive scalar multiplication preserves spectral positive definiteness. -/
theorem isSpectralPosDef_smul_iff_of_pos (M : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c) :
    IsSpectralPosDef (c • M) ↔ IsSpectralPosDef M := by
  rw [← isSpectralNegDef_neg_iff, ← isSpectralNegDef_neg_iff, ← smul_neg]
  exact isSpectralNegDef_smul_iff_of_pos (-M) hc

/-- Positive scalar multiplication preserves spectral positive semidefiniteness. -/
theorem isSpectralPosSemidef_smul_iff_of_pos (M : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c) :
    IsSpectralPosSemidef (c • M) ↔ IsSpectralPosSemidef M := by
  rw [← isSpectralNegSemidef_neg_iff, ← isSpectralNegSemidef_neg_iff, ← smul_neg]
  exact isSpectralNegSemidef_smul_iff_of_pos (-M) hc

private lemma charpoly_toEuclideanLin (M : Matrix ι ι ℝ) :
    M.toEuclideanLin.charpoly = M.charpoly := by
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  rw [← LinearMap.charpoly_toMatrix M.toEuclideanLin b, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.toMatrix_toLin]

/-- Membership in `Dynamics.complexifiedSpectrum M.toEuclideanLin` coincides with being a complex
root of `M.charpoly`. -/
theorem mem_complexifiedSpectrum_toEuclideanLin_iff (M : Matrix ι ι ℝ) (μ : ℂ) :
    μ ∈ Dynamics.complexifiedSpectrum M.toEuclideanLin ↔ Polynomial.aeval μ M.charpoly = 0 := by
  rw [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly, charpoly_toEuclideanLin]

/-- Spectral negative definiteness of `M` is equivalent to every element of
`Dynamics.complexifiedSpectrum M.toEuclideanLin` having strictly negative real part. -/
theorem isSpectralNegDef_iff_complexifiedSpectrum (M : Matrix ι ι ℝ) :
    IsSpectralNegDef M ↔
      ∀ μ ∈ Dynamics.complexifiedSpectrum M.toEuclideanLin, μ.re < 0 := by
  simp only [isSpectralNegDef_iff, mem_complexifiedSpectrum_toEuclideanLin_iff]

/-- Spectral negative semidefiniteness of `M` is equivalent to every element of
`Dynamics.complexifiedSpectrum M.toEuclideanLin` having nonpositive real part. -/
theorem isSpectralNegSemidef_iff_complexifiedSpectrum (M : Matrix ι ι ℝ) :
    IsSpectralNegSemidef M ↔
      ∀ μ ∈ Dynamics.complexifiedSpectrum M.toEuclideanLin, μ.re ≤ 0 := by
  simp only [isSpectralNegSemidef_iff, mem_complexifiedSpectrum_toEuclideanLin_iff]

/-- Spectral positive definiteness of `M` is equivalent to every element of
`Dynamics.complexifiedSpectrum M.toEuclideanLin` having strictly positive real part. -/
theorem isSpectralPosDef_iff_complexifiedSpectrum (M : Matrix ι ι ℝ) :
    IsSpectralPosDef M ↔
      ∀ μ ∈ Dynamics.complexifiedSpectrum M.toEuclideanLin, 0 < μ.re := by
  simp only [isSpectralPosDef_iff, mem_complexifiedSpectrum_toEuclideanLin_iff]

/-- Spectral positive semidefiniteness of `M` is equivalent to every element of
`Dynamics.complexifiedSpectrum M.toEuclideanLin` having nonnegative real part. -/
theorem isSpectralPosSemidef_iff_complexifiedSpectrum (M : Matrix ι ι ℝ) :
    IsSpectralPosSemidef M ↔
      ∀ μ ∈ Dynamics.complexifiedSpectrum M.toEuclideanLin, 0 ≤ μ.re := by
  simp only [isSpectralPosSemidef_iff, mem_complexifiedSpectrum_toEuclideanLin_iff]

private lemma aeval_charpoly_eq_zero_iff_exists_mulVec (M : Matrix ι ι ℝ) (μ : ℂ) :
    Polynomial.aeval μ M.charpoly = 0 ↔
      ∃ v : ι → ℂ, v ≠ 0 ∧ M.map (algebraMap ℝ ℂ) *ᵥ v = μ • v := by
  rw [aeval_charpoly_eq_det, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.sub_mulVec, sub_eq_zero, eq_comm]
  have hdiag : (Matrix.diagonal fun _ : ι ↦ μ) *ᵥ v = μ • v := by ext i; simp
  rw [hdiag]

private lemma re_star_mul_ofReal_mul (a b : ℂ) (r : ℝ) :
    (star a * ((r : ℂ) * b)).re = a.re * (r * b.re) + a.im * (r * b.im) := by
  simp [Complex.mul_re, Complex.mul_im]

private lemma re_star_dotProduct_mulVec_map {κ : Type*} [Fintype κ]
    (M : Matrix κ κ ℝ) (u : κ → ℂ) :
    (star u ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ u)).re =
      (fun i ↦ (u i).re) ⬝ᵥ (M *ᵥ fun i ↦ (u i).re) +
        (fun i ↦ (u i).im) ⬝ᵥ (M *ᵥ fun i ↦ (u i).im) := by
  simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, Complex.re_sum, Pi.star_apply,
    Complex.coe_algebraMap, re_star_mul_ofReal_mul, Finset.sum_add_distrib]

private lemma star_dotProduct_self_eq_ofReal {κ : Type*} [Fintype κ] (u : κ → ℂ) :
    star u ⬝ᵥ u = ((∑ i, ((u i).re ^ 2 + (u i).im ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add, sq, Complex.ofReal_re]
  · simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.star_def, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    ring

private lemma sum_normSq_pos_of_ne_zero {κ : Type*} [Fintype κ] {u : κ → ℂ} (hu : u ≠ 0) :
    0 < ∑ i, ((u i).re ^ 2 + (u i).im ^ 2) := by
  have hex : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hterm : 0 < (u i₀).re ^ 2 + (u i₀).im ^ 2 := by
    by_contra hle
    push Not at hle
    have hre : (u i₀).re = 0 := by nlinarith [sq_nonneg (u i₀).re, sq_nonneg (u i₀).im]
    have him : (u i₀).im = 0 := by nlinarith [sq_nonneg (u i₀).re, sq_nonneg (u i₀).im]
    exact hi₀ (Complex.ext (by simpa using hre) (by simpa using him))
  exact Finset.sum_pos' (fun i _ ↦ by positivity) ⟨i₀, Finset.mem_univ i₀, hterm⟩

private lemma re_or_im_ne_zero_of_ne_zero {κ : Type*} {u : κ → ℂ} (hu : u ≠ 0) :
    (fun i ↦ (u i).re) ≠ 0 ∨ (fun i ↦ (u i).im) ≠ 0 := by
  by_contra h
  push Not at h
  exact hu (funext fun i ↦ Complex.ext (congr_fun h.1 i) (congr_fun h.2 i))

/-- Every real positive semidefinite matrix is spectrally positive semidefinite. -/
theorem posSemidef_isSpectralPosSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    IsSpectralPosSemidef M := by
  intro μ hμ
  obtain ⟨u, hu, heig⟩ := (aeval_charpoly_eq_zero_iff_exists_mulVec M μ).mp hμ
  have h1 : (star u ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ u)).re =
      μ.re * ∑ i, ((u i).re ^ 2 + (u i).im ^ 2) := by
    rw [heig, dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [re_star_dotProduct_mulVec_map] at h1
  have hnn : 0 ≤ (fun i ↦ (u i).re) ⬝ᵥ (M *ᵥ fun i ↦ (u i).re) +
      (fun i ↦ (u i).im) ⬝ᵥ (M *ᵥ fun i ↦ (u i).im) :=
    add_nonneg (by simpa using hM.dotProduct_mulVec_nonneg (fun i ↦ (u i).re))
      (by simpa using hM.dotProduct_mulVec_nonneg (fun i ↦ (u i).im))
  rw [h1] at hnn
  exact nonneg_of_mul_nonneg_left hnn (sum_normSq_pos_of_ne_zero hu)

/-- Every real positive definite matrix is spectrally positive definite. -/
theorem posDef_isSpectralPosDef {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    IsSpectralPosDef M := by
  intro μ hμ
  obtain ⟨u, hu, heig⟩ := (aeval_charpoly_eq_zero_iff_exists_mulVec M μ).mp hμ
  have h1 : (star u ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ u)).re =
      μ.re * ∑ i, ((u i).re ^ 2 + (u i).im ^ 2) := by
    rw [heig, dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [re_star_dotProduct_mulVec_map] at h1
  have hpos : 0 < (fun i ↦ (u i).re) ⬝ᵥ (M *ᵥ fun i ↦ (u i).re) +
      (fun i ↦ (u i).im) ⬝ᵥ (M *ᵥ fun i ↦ (u i).im) := by
    rcases re_or_im_ne_zero_of_ne_zero hu with hre | him
    · exact add_pos_of_pos_of_nonneg (by simpa using hM.dotProduct_mulVec_pos hre)
        (by simpa using hM.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (u i).im))
    · exact add_pos_of_nonneg_of_pos
        (by simpa using hM.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (u i).re))
        (by simpa using hM.dotProduct_mulVec_pos him)
  rw [h1] at hpos
  exact pos_of_mul_pos_left hpos (sum_normSq_pos_of_ne_zero hu).le

/-- If `-M` is positive semidefinite, then `M` is spectrally negative semidefinite. -/
theorem posSemidef_neg_isSpectralNegSemidef {M : Matrix ι ι ℝ} (hM : (-M).PosSemidef) :
    IsSpectralNegSemidef M :=
  (isSpectralPosSemidef_neg_iff M).mp (posSemidef_isSpectralPosSemidef hM)

/-- If `-M` is positive definite, then `M` is spectrally negative definite. -/
theorem posDef_neg_isSpectralNegDef {M : Matrix ι ι ℝ} (hM : (-M).PosDef) :
    IsSpectralNegDef M :=
  (isSpectralPosDef_neg_iff M).mp (posDef_isSpectralPosDef hM)

end SpectralDefiniteness

/-! ### 2. Saddle-Point Jacobian Spectrum and Second-Order Local Nash Conditions -/

section SaddleJacobianAndOptimality

private lemma re_star_dotProduct_mulVec_cross_sub {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℝ) (u : ι → ℂ) (v : κ → ℂ) :
    (star u ⬝ᵥ (B.map (algebraMap ℝ ℂ) *ᵥ v)).re -
      (star v ⬝ᵥ (Bᵀ.map (algebraMap ℝ ℂ) *ᵥ u)).re = 0 := by
  have h1 : (star u ⬝ᵥ (B.map (algebraMap ℝ ℂ) *ᵥ v)).re =
      ∑ i, ∑ j, ((u i).re * B i j * (v j).re + (u i).im * B i j * (v j).im) := by
    simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, Complex.re_sum, Pi.star_apply,
      Complex.coe_algebraMap, re_star_mul_ofReal_mul, mul_assoc]
  have h2 : (star v ⬝ᵥ (Bᵀ.map (algebraMap ℝ ℂ) *ᵥ u)).re =
      ∑ j, ∑ i, ((v j).re * B i j * (u i).re + (v j).im * B i j * (u i).im) := by
    simp only [dotProduct, mulVec, Matrix.map_apply, transpose_apply, Finset.mul_sum,
      Complex.re_sum, Pi.star_apply, Complex.coe_algebraMap, re_star_mul_ofReal_mul, mul_assoc]
  rw [h1, h2, Finset.sum_comm, sub_eq_zero]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma re_saddleBlock_quadForm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ κ ℝ) (z : (ι ⊕ κ) → ℂ) :
    (star z ⬝ᵥ ((Matrix.fromBlocks A B (-Bᵀ) (-D)).map (algebraMap ℝ ℂ) *ᵥ z)).re =
      -(((fun i ↦ (z (Sum.inl i)).re) ⬝ᵥ ((-A) *ᵥ fun i ↦ (z (Sum.inl i)).re)) +
        ((fun i ↦ (z (Sum.inl i)).im) ⬝ᵥ ((-A) *ᵥ fun i ↦ (z (Sum.inl i)).im)) +
        ((fun j ↦ (z (Sum.inr j)).re) ⬝ᵥ (D *ᵥ fun j ↦ (z (Sum.inr j)).re)) +
        ((fun j ↦ (z (Sum.inr j)).im) ⬝ᵥ (D *ᵥ fun j ↦ (z (Sum.inr j)).im))) := by
  let u : ι → ℂ := fun i ↦ z (Sum.inl i)
  let v : κ → ℂ := fun j ↦ z (Sum.inr j)
  let φ := algebraMap ℝ ℂ
  have hsplit : star z ⬝ᵥ ((Matrix.fromBlocks A B (-Bᵀ) (-D)).map φ *ᵥ z) =
      -(star u ⬝ᵥ ((-A).map φ *ᵥ u)) +
        (star u ⬝ᵥ (B.map φ *ᵥ v) - star v ⬝ᵥ (Bᵀ.map φ *ᵥ u)) -
        star v ⬝ᵥ (D.map φ *ᵥ v) := by
    simp only [dotProduct, mulVec, Fintype.sum_sum_type, Matrix.map_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, map_neg, Pi.star_apply, mul_add, neg_mul,
      mul_neg, Finset.mul_sum, Finset.sum_neg_distrib, u, v, φ]
    simp_rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  rw [hsplit, Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.sub_re,
    re_star_dotProduct_mulVec_cross_sub B u v, add_zero, re_star_dotProduct_mulVec_map (-A) u,
    re_star_dotProduct_mulVec_map D v]
  ring

private lemma isSpectralNegSemidef_saddleBlock {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (B : Matrix ι κ ℝ) {D : Matrix κ κ ℝ}
    (hA : (-A).PosSemidef) (hD : D.PosSemidef) :
    IsSpectralNegSemidef (Matrix.fromBlocks A B (-Bᵀ) (-D)) := by
  intro μ hμ
  obtain ⟨z, hz, heig⟩ :=
    (aeval_charpoly_eq_zero_iff_exists_mulVec (Matrix.fromBlocks A B (-Bᵀ) (-D)) μ).mp hμ
  have h1 : (star z ⬝ᵥ
      ((Matrix.fromBlocks A B (-Bᵀ) (-D)).map (algebraMap ℝ ℂ) *ᵥ z)).re =
      μ.re * ∑ k, ((z k).re ^ 2 + (z k).im ^ 2) := by
    rw [heig, dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [re_saddleBlock_quadForm A B D z] at h1
  have hq1 : 0 ≤ (fun i ↦ (z (Sum.inl i)).re) ⬝ᵥ ((-A) *ᵥ fun i ↦ (z (Sum.inl i)).re) := by
    simpa using hA.dotProduct_mulVec_nonneg (fun i ↦ (z (Sum.inl i)).re)
  have hq2 : 0 ≤ (fun i ↦ (z (Sum.inl i)).im) ⬝ᵥ ((-A) *ᵥ fun i ↦ (z (Sum.inl i)).im) := by
    simpa using hA.dotProduct_mulVec_nonneg (fun i ↦ (z (Sum.inl i)).im)
  have hq3 : 0 ≤ (fun j ↦ (z (Sum.inr j)).re) ⬝ᵥ (D *ᵥ fun j ↦ (z (Sum.inr j)).re) := by
    simpa using hD.dotProduct_mulVec_nonneg (fun j ↦ (z (Sum.inr j)).re)
  have hq4 : 0 ≤ (fun j ↦ (z (Sum.inr j)).im) ⬝ᵥ (D *ᵥ fun j ↦ (z (Sum.inr j)).im) := by
    simpa using hD.dotProduct_mulVec_nonneg (fun j ↦ (z (Sum.inr j)).im)
  have hprod : μ.re * ∑ k, ((z k).re ^ 2 + (z k).im ^ 2) ≤ 0 := by linarith
  exact nonpos_of_mul_nonpos_left hprod (sum_normSq_pos_of_ne_zero hz)

private lemma isSpectralNegDef_saddleBlock {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (B : Matrix ι κ ℝ) {D : Matrix κ κ ℝ}
    (hA : (-A).PosDef) (hD : D.PosDef) :
    IsSpectralNegDef (Matrix.fromBlocks A B (-Bᵀ) (-D)) := by
  intro μ hμ
  obtain ⟨z, hz, heig⟩ :=
    (aeval_charpoly_eq_zero_iff_exists_mulVec (Matrix.fromBlocks A B (-Bᵀ) (-D)) μ).mp hμ
  have h1 : (star z ⬝ᵥ
      ((Matrix.fromBlocks A B (-Bᵀ) (-D)).map (algebraMap ℝ ℂ) *ᵥ z)).re =
      μ.re * ∑ k, ((z k).re ^ 2 + (z k).im ^ 2) := by
    rw [heig, dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [re_saddleBlock_quadForm A B D z] at h1
  let u : ι → ℂ := fun i ↦ z (Sum.inl i)
  let v : κ → ℂ := fun j ↦ z (Sum.inr j)
  have hq1 : 0 ≤ (fun i ↦ (u i).re) ⬝ᵥ ((-A) *ᵥ fun i ↦ (u i).re) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (u i).re)
  have hq2 : 0 ≤ (fun i ↦ (u i).im) ⬝ᵥ ((-A) *ᵥ fun i ↦ (u i).im) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (u i).im)
  have hq3 : 0 ≤ (fun j ↦ (v j).re) ⬝ᵥ (D *ᵥ fun j ↦ (v j).re) := by
    simpa using hD.posSemidef.dotProduct_mulVec_nonneg (fun j ↦ (v j).re)
  have hq4 : 0 ≤ (fun j ↦ (v j).im) ⬝ᵥ (D *ᵥ fun j ↦ (v j).im) := by
    simpa using hD.posSemidef.dotProduct_mulVec_nonneg (fun j ↦ (v j).im)
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    ext (i | j)
    · exact congr_fun h.1 i
    · exact congr_fun h.2 j
  have hsum_pos : 0 <
      ((fun i ↦ (u i).re) ⬝ᵥ ((-A) *ᵥ fun i ↦ (u i).re)) +
      ((fun i ↦ (u i).im) ⬝ᵥ ((-A) *ᵥ fun i ↦ (u i).im)) +
      ((fun j ↦ (v j).re) ⬝ᵥ (D *ᵥ fun j ↦ (v j).re)) +
      ((fun j ↦ (v j).im) ⬝ᵥ (D *ᵥ fun j ↦ (v j).im)) := by
    rcases huv with hu | hv
    · rcases re_or_im_ne_zero_of_ne_zero hu with hre | him
      · have hp : 0 < (fun i ↦ (u i).re) ⬝ᵥ ((-A) *ᵥ fun i ↦ (u i).re) := by
          simpa using hA.dotProduct_mulVec_pos hre
        linarith
      · have hp : 0 < (fun i ↦ (u i).im) ⬝ᵥ ((-A) *ᵥ fun i ↦ (u i).im) := by
          simpa using hA.dotProduct_mulVec_pos him
        linarith
    · rcases re_or_im_ne_zero_of_ne_zero hv with hre | him
      · have hp : 0 < (fun j ↦ (v j).re) ⬝ᵥ (D *ᵥ fun j ↦ (v j).re) := by
          simpa using hD.dotProduct_mulVec_pos hre
        linarith
      · have hp : 0 < (fun j ↦ (v j).im) ⬝ᵥ (D *ᵥ fun j ↦ (v j).im) := by
          simpa using hD.dotProduct_mulVec_pos him
        linarith
  have hprod : μ.re * ∑ k, ((z k).re ^ 2 + (z k).im ^ 2) < 0 := by linarith
  exact neg_of_mul_neg_left hprod (sum_normSq_pos_of_ne_zero hz).le

section BlockJacobian

variable {m n : ℕ}

/-- If `f` is `C^2` at `p`, `-∇²_{xx} f(p)` is positive semidefinite, and `∇²_{yy} f(p)` is
positive semidefinite, then `minimaxJacobianMatrix f p` is spectrally negative semidefinite. -/
theorem isSpectralNegSemidef_minimaxJacobianMatrix_of_posSemidef
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) p)
    (hxx : (-hessXX f p.1 p.2).PosSemidef)
    (hyy : (hessYY f p.1 p.2).PosSemidef) :
    IsSpectralNegSemidef (minimaxJacobianMatrix f p) := by
  rw [minimaxJacobianMatrix_def, ← transpose_hessXY_eq_hessYX f hf]
  exact isSpectralNegSemidef_saddleBlock (hessXY f p.1 p.2) hxx hyy

/-- If `f` is `C^2` at `p`, `-∇²_{xx} f(p)` is positive definite, and `∇²_{yy} f(p)` is positive
definite, then `minimaxJacobianMatrix f p` is spectrally negative definite. -/
theorem isSpectralNegDef_minimaxJacobianMatrix_of_posDef
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) p)
    (hxx : (-hessXX f p.1 p.2).PosDef)
    (hyy : (hessYY f p.1 p.2).PosDef) :
    IsSpectralNegDef (minimaxJacobianMatrix f p) := by
  rw [minimaxJacobianMatrix_def, ← transpose_hessXY_eq_hessYX f hf]
  exact isSpectralNegDef_saddleBlock (hessXY f p.1 p.2) hxx hyy

private lemma neg_minimaxJacobianMatrix_eq
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) p) :
    -minimaxJacobianMatrix f p =
      Matrix.fromBlocks (-hessXX f p.1 p.2) (-hessXY f p.1 p.2)
        (-(-hessXY f p.1 p.2)ᵀ) (-(-hessYY f p.1 p.2)) := by
  rw [minimaxJacobianMatrix_def, ← transpose_hessXY_eq_hessYX f hf, Matrix.fromBlocks_neg,
    Matrix.transpose_neg, neg_neg]

/-- Dual min-max spectral negative semidefiniteness: if `f` is `C^2` at `p`, `∇²_{xx} f(p)` is
positive semidefinite, and `-∇²_{yy} f(p)` is positive semidefinite, then
`-minimaxJacobianMatrix f p` is spectrally negative semidefinite. -/
theorem isSpectralNegSemidef_neg_minimaxJacobianMatrix_of_posSemidef
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) p)
    (hxx : (hessXX f p.1 p.2).PosSemidef)
    (hyy : (-hessYY f p.1 p.2).PosSemidef) :
    IsSpectralNegSemidef (-minimaxJacobianMatrix f p) := by
  rw [neg_minimaxJacobianMatrix_eq f hf]
  exact isSpectralNegSemidef_saddleBlock (-hessXY f p.1 p.2) (by simpa using hxx) hyy

/-- Dual min-max spectral negative definiteness: if `f` is `C^2` at `p`, `∇²_{xx} f(p)` is
positive definite, and `-∇²_{yy} f(p)` is positive definite, then `-minimaxJacobianMatrix f p`
is spectrally negative definite. -/
theorem isSpectralNegDef_neg_minimaxJacobianMatrix_of_posDef
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) p)
    (hxx : (hessXX f p.1 p.2).PosDef)
    (hyy : (-hessYY f p.1 p.2).PosDef) :
    IsSpectralNegDef (-minimaxJacobianMatrix f p) := by
  rw [neg_minimaxJacobianMatrix_eq f hf]
  exact isSpectralNegDef_saddleBlock (-hessXY f p.1 p.2) (by simpa using hxx) hyy

end BlockJacobian

section UnconstrainedSecondOrder

private lemma fderiv_fderiv_nonneg_of_isLocalMin {ι : Type*} [Fintype ι]
    {φ : EuclideanSpace ℝ ι → ℝ} {x₀ : EuclideanSpace ℝ ι}
    (hφ : ContDiffAt ℝ 2 φ x₀) (hmin : IsLocalMin φ x₀) (w : EuclideanSpace ℝ ι) :
    0 ≤ fderiv ℝ (fderiv ℝ φ) x₀ w w := by
  by_contra hneg
  push Not at hneg
  have hd0 : fderiv ℝ φ x₀ = 0 := hmin.fderiv_eq_zero
  let g : ℝ → ℝ := fun t ↦ φ (x₀ + t • w)
  let g' : ℝ → ℝ := fun t ↦ fderiv ℝ φ (x₀ + t • w) w
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x₀ + s • w) w t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const w).const_add x₀
  have hd2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x₀) (x₀ + (0 : ℝ) • w) := by
    simpa using ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hg'_deriv : HasDerivAt g' (fderiv ℝ (fderiv ℝ φ) x₀ w w) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt 0
      (hd2.comp_hasDerivAt 0 (hline 0))
  obtain ⟨η, hη, hη_sub⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp hg'_deriv) (-fderiv ℝ (fderiv ℝ φ) x₀ w w) (neg_pos.mpr hneg)
  have hg'0 : g' 0 = 0 := by simp [g', hd0]
  obtain ⟨r, hr, hr_diff⟩ := Metric.eventually_nhds_iff.mp
    ((hφ.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num))
  obtain ⟨δ, hδ, hδ_min⟩ := Metric.eventually_nhds_iff.mp hmin
  have hbound : ∃ t : ℝ, 0 < t ∧ t < η ∧ t * (‖w‖ + 1) < min r δ := by
    refine ⟨min (η / 2) ((min r δ) / (2 * (‖w‖ + 1))), by positivity,
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη), ?_⟩
    have ht_le : min (η / 2) ((min r δ) / (2 * (‖w‖ + 1))) ≤
        (min r δ) / (2 * (‖w‖ + 1)) := min_le_right _ _
    have hpos : (0 : ℝ) < ‖w‖ + 1 := by positivity
    calc min (η / 2) ((min r δ) / (2 * (‖w‖ + 1))) * (‖w‖ + 1)
        ≤ ((min r δ) / (2 * (‖w‖ + 1))) * (‖w‖ + 1) :=
          mul_le_mul_of_nonneg_right ht_le hpos.le
      _ = (min r δ) / 2 := by field_simp [hpos.ne']
      _ < min r δ := half_lt_self (lt_min hr hδ)
  obtain ⟨t, ht0, htη, htrδ⟩ := hbound
  have hball : ∀ s ∈ Icc (0 : ℝ) t, dist (x₀ + s • w) x₀ < min r δ := by
    intro s hs
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact ((mul_le_mul_of_nonneg_right hs.2 (norm_nonneg w)).trans
      (mul_le_mul_of_nonneg_left (by linarith) ht0.le)).trans_lt htrδ
  have hg_deriv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt g (g' s) s := fun s hs ↦
    (hr_diff ((hball s hs).trans_le (min_le_left r δ))).hasFDerivAt.comp_hasDerivAt s (hline s)
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope g g' ht0
    (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hg_deriv s (Ioo_subset_Icc_self hs))
  have hc_dist : dist c 0 < η := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hc.1]; exact hc.2.trans htη
  have hc_sl := hη_sub hc.1.ne' hc_dist
  rw [slope_def_field, hg'0, sub_zero, sub_zero, Real.dist_eq] at hc_sl
  have hc_div : g' c / c < 0 := by linarith [(abs_lt.mp hc_sl).2]
  have hg'c : g' c < 0 := by
    by_contra hge; push Not at hge
    exact not_lt_of_ge (div_nonneg hge hc.1.le) hc_div
  have hgt_lt : g t < g 0 := by
    have hmul : (g t - g 0) / t < 0 := by simpa [sub_zero, hcs] using hg'c
    have hsub : g t - g 0 < 0 := by
      by_contra hge; push Not at hge
      exact not_lt_of_ge (div_nonneg hge ht0.le) hmul
    linarith
  have hgt_ge : g 0 ≤ g t := by
    simpa [g] using hδ_min ((hball t ⟨ht0.le, le_rfl⟩).trans_le (min_le_right r δ))
  exact not_lt_of_ge hgt_ge hgt_lt

/-- Second-order necessary condition for an unconstrained local minimum on `EuclideanSpace ℝ ι`:
if `φ` is `C^2` at `x₀` and `IsLocalMin φ x₀`, then `Optimization.hessianMatrix φ x₀` is
positive semidefinite. -/
theorem hessianMatrix_posSemidef_of_isLocalMin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : EuclideanSpace ℝ ι → ℝ} {x₀ : EuclideanSpace ℝ ι}
    (hφ : ContDiffAt ℝ 2 φ x₀) (hmin : IsLocalMin φ x₀) :
    (Optimization.hessianMatrix φ x₀).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Optimization.hessianMatrix_isSymm hφ)
    fun v ↦ ?_
  simp only [star_trivial]
  have hq := Optimization.fderiv_fderiv_eq_dotProduct_mulVec φ x₀
    (WithLp.toLp 2 v) (WithLp.toLp 2 v)
  rw [WithLp.ofLp_toLp] at hq
  rw [← hq]
  exact fderiv_fderiv_nonneg_of_isLocalMin hφ hmin (WithLp.toLp 2 v)

/-- Second-order sufficient condition for an unconstrained strict local minimum on
`EuclideanSpace ℝ ι`: if `φ` is `C^2` at `x₀`, `fderiv ℝ φ x₀ = 0`, and
`Optimization.hessianMatrix φ x₀` is positive definite, then `x₀` is a strict local minimizer
on `Set.univ`. -/
theorem isStrictLocalMin_of_fderiv_eq_zero_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : EuclideanSpace ℝ ι → ℝ} {x₀ : EuclideanSpace ℝ ι}
    (hφ : ContDiffAt ℝ 2 φ x₀) (hd : fderiv ℝ φ x₀ = 0)
    (hpos : (Optimization.hessianMatrix φ x₀).PosDef) :
    Optimization.IsStrictLocalMinOn φ Set.univ x₀ := by
  let P : Optimization.NonlinearProgram (EuclideanSpace ℝ ι) Empty Empty :=
    ⟨φ, isEmptyElim, isEmptyElim⟩
  have hfeas : P.feasibleSet = Set.univ := by
    ext y
    simp [P, Optimization.NonlinearProgram.mem_feasibleSet_iff,
      Optimization.NonlinearProgram.isFeasible_iff]
  have hkkt : P.IsKKTPoint x₀ isEmptyElim isEmptyElim :=
    (P.isKKTPoint_iff x₀ isEmptyElim isEmptyElim).2
      ⟨(P.isFeasible_iff x₀).2 ⟨isEmptyElim, isEmptyElim⟩, isEmptyElim, isEmptyElim, by
        simp [P, hd]⟩
  have hstrict : P.HasStrictComplementarity x₀ isEmptyElim :=
    (P.hasStrictComplementarity_iff x₀ isEmptyElim).2 isEmptyElim
  have hhess : P.lagrangianHessianMatrix x₀ isEmptyElim isEmptyElim =
      Optimization.hessianMatrix φ x₀ := by
    rw [P.lagrangianHessianMatrix_eq_sub isEmptyElim isEmptyElim hφ isEmptyElim isEmptyElim]
    simp [P]
  have hpd : ∀ p : ι → ℝ, WithLp.toLp 2 p ∈ P.activeKernel x₀ → p ≠ 0 →
      0 < p ⬝ᵥ (P.lagrangianHessianMatrix x₀ isEmptyElim isEmptyElim *ᵥ p) := by
    intro p _ hp
    rw [hhess]
    simpa using hpos.dotProduct_mulVec_pos hp
  have hmin := P.isStrictLocalMinOn_of_ssosc_matrix hφ isEmptyElim isEmptyElim hkkt hstrict hpd
  rwa [hfeas] at hmin

/-- Filter neighborhood characterization of unconstrained strict local minimality
`Optimization.IsStrictLocalMinOn φ Set.univ x₀`. -/
theorem isStrictLocalMinOn_univ_iff {ι : Type*} (φ : EuclideanSpace ℝ ι → ℝ)
    (x₀ : EuclideanSpace ℝ ι) :
    Optimization.IsStrictLocalMinOn φ Set.univ x₀ ↔ ∀ᶠ y in 𝓝 x₀, y ≠ x₀ → φ x₀ < φ y := by
  simp [Optimization.isStrictLocalMinOn_iff]

end UnconstrainedSecondOrder

section CorollaryOne

variable {m n : ℕ}

private lemma contDiffAt_fst_slice
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) p) :
    ContDiffAt ℝ 2 (fun u ↦ f u p.2) p.1 :=
  hf.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

private lemma contDiffAt_snd_slice
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) p) :
    ContDiffAt ℝ 2 (fun w ↦ f p.1 w) p.2 :=
  hf.comp (g := Function.uncurry f) p.2 (contDiffAt_const.prodMk contDiffAt_id)

private lemma fderiv_fun_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (x : E) : fderiv ℝ (fun w ↦ -g w) x = -fderiv ℝ g x :=
  fderiv_neg (f := g) (x := x)

private lemma hessianMatrix_neg {k : ℕ}
    (g : EuclideanSpace ℝ (Fin k) → ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    Optimization.hessianMatrix (fun w ↦ -g w) y = -Optimization.hessianMatrix g y := by
  ext j k'
  have hf : fderiv ℝ (fun w ↦ -g w) = fun w ↦ -fderiv ℝ g w := funext (fderiv_fun_neg g)
  have hf2 : fderiv ℝ (fun w ↦ -fderiv ℝ g w) y = -fderiv ℝ (fderiv ℝ g) y :=
    fderiv_neg (f := fderiv ℝ g) (x := y)
  simp only [Optimization.hessianMatrix_apply, Matrix.neg_apply, hf, hf2]
  rfl

/-- Second-order necessary condition at a `C^2` local Nash equilibrium `pBar` for
`min_x max_y f(x, y)`: `∇²_{xx} f(pBar)` and `-∇²_{yy} f(pBar)` are positive semidefinite. -/
theorem hessXX_posSemidef_and_neg_hessYY_posSemidef_of_isLocalNashEq
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {pBar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) pBar)
    (hnash : IsLocalNashEq f pBar) :
    (hessXX f pBar.1 pBar.2).PosSemidef ∧ (-hessYY f pBar.1 pBar.2).PosSemidef := by
  obtain ⟨ε, hε, hb⟩ := (isLocalNashEq_iff f pBar).mp hnash
  have hminX : IsLocalMin (fun u ↦ f u pBar.2) pBar.1 := by
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
    refine ⟨ε, hε, fun u hu ↦ (hb (u, pBar.2) ?_).2⟩
    simpa [Prod.dist_eq, max_lt_iff, dist_self, hε] using hu
  have hminY : IsLocalMin (fun w ↦ -f pBar.1 w) pBar.2 := by
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
    refine ⟨ε, hε, fun w hw ↦ neg_le_neg ((hb (pBar.1, w) ?_).1)⟩
    simpa [Prod.dist_eq, max_lt_iff, dist_self, hε] using hw
  refine ⟨?_, ?_⟩
  · rw [hessXX_def]
    exact hessianMatrix_posSemidef_of_isLocalMin (contDiffAt_fst_slice hf) hminX
  · rw [hessYY_def, ← hessianMatrix_neg]
    exact hessianMatrix_posSemidef_of_isLocalMin (contDiffAt_snd_slice hf).neg hminY

/-- At any `C^2` local Nash equilibrium `pBar` of `min_x max_y f(x, y)`, the negated minimax
Jacobian `-minimaxJacobianMatrix f pBar` is spectrally negative semidefinite. -/
theorem isSpectralNegSemidef_neg_minimaxJacobianMatrix_of_isLocalNashEq
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {pBar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) pBar)
    (hnash : IsLocalNashEq f pBar) :
    IsSpectralNegSemidef (-minimaxJacobianMatrix f pBar) := by
  obtain ⟨hxx, hyy⟩ := hessXX_posSemidef_and_neg_hessYY_posSemidef_of_isLocalNashEq hf hnash
  exact isSpectralNegSemidef_neg_minimaxJacobianMatrix_of_posSemidef hf hxx hyy

private lemma minimaxJacobianMatrix_neg
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    minimaxJacobianMatrix (fun x y ↦ -f x y) p = -minimaxJacobianMatrix f p := by
  have hfd : fderiv ℝ (Function.uncurry fun x y ↦ -f x y) =
      fun q ↦ -fderiv ℝ (Function.uncurry f) q :=
    funext fun q ↦ fderiv_fun_neg (Function.uncurry f) q
  have hfd2 : fderiv ℝ (fderiv ℝ (Function.uncurry fun x y ↦ -f x y)) p =
      -fderiv ℝ (fderiv ℝ (Function.uncurry f)) p := by
    rw [hfd]; exact fderiv_neg
  ext (i | j) (i' | j')
  · simp only [minimaxJacobianMatrix_def, Matrix.fromBlocks_apply₁₁, hessXX_def,
      hessianMatrix_neg, Matrix.neg_apply]
  · simp only [minimaxJacobianMatrix_def, Matrix.fromBlocks_apply₁₂, hessXY_apply, hfd2,
      Matrix.neg_apply]
    rfl
  · simp only [minimaxJacobianMatrix_def, Matrix.fromBlocks_apply₂₁, hessYX_apply, hfd2,
      Matrix.neg_apply]
    rfl
  · simp only [minimaxJacobianMatrix_def, Matrix.fromBlocks_apply₂₂, hessYY_def,
      hessianMatrix_neg, Matrix.neg_apply, neg_neg]

/-- At any `C^2` max-min local Nash equilibrium `pBar` of `max_x min_y f(x, y)`, the minimax
Jacobian `minimaxJacobianMatrix f pBar` is spectrally negative semidefinite. -/
theorem isSpectralNegSemidef_minimaxJacobianMatrix_of_isMaxMinLocalNashEq
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {pBar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) pBar)
    (hnash : IsMaxMinLocalNashEq f pBar) :
    IsSpectralNegSemidef (minimaxJacobianMatrix f pBar) := by
  have hneg : IsLocalNashEq (fun x y ↦ -f x y) pBar :=
    (isMaxMinLocalNashEq_iff_isLocalNashEq_neg f pBar).mp hnash
  have hf_neg : ContDiffAt ℝ 2 (Function.uncurry fun x y ↦ -f x y) pBar := by
    change ContDiffAt ℝ 2 (fun q ↦ -Function.uncurry f q) pBar
    exact hf.neg
  have hspec := isSpectralNegSemidef_neg_minimaxJacobianMatrix_of_isLocalNashEq hf_neg hneg
  rwa [minimaxJacobianMatrix_neg f pBar, neg_neg] at hspec

private lemma fderiv_eq_zero_of_gradient_eq_zero {ι : Type*} [Fintype ι]
    {g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} (hg : gradient g x = 0) :
    fderiv ℝ g x = 0 := by
  classical
  ext v
  have hv : v = ∑ i, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  rw [hv, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  have hgi : ⟪gradient g x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 0 := by simp [hg]
  rw [gradient, InnerProductSpace.toDual_symm_apply] at hgi
  rw [hgi, mul_zero]

/-- Second-order sufficient condition for a strict local Nash equilibrium of `min_x max_y f(x, y)`:
if `f` is `C^2` at `pBar`, `minimaxVec f pBar = 0`, `∇²_{xx} f(pBar)` is positive definite, and
`-∇²_{yy} f(pBar)` is positive definite, then `pBar` is a strict local Nash equilibrium. -/
theorem isStrictLocalNashEq_of_stationary_of_posDef
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {pBar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) pBar)
    (hv : minimaxVec f pBar = 0)
    (hxx : (hessXX f pBar.1 pBar.2).PosDef)
    (hyy : (-hessYY f pBar.1 pBar.2).PosDef) :
    IsStrictLocalNashEq f pBar := by
  obtain ⟨hx0, hy0⟩ := (minimaxVec_eq_zero_iff f pBar).mp hv
  rw [gradX_def] at hx0
  rw [gradY_def] at hy0
  have hdx : fderiv ℝ (fun u ↦ f u pBar.2) pBar.1 = 0 := fderiv_eq_zero_of_gradient_eq_zero hx0
  have hdy : fderiv ℝ (fun w ↦ -f pBar.1 w) pBar.2 = 0 := by
    rw [fderiv_fun_neg, fderiv_eq_zero_of_gradient_eq_zero hy0, neg_zero]
  have hminX := isStrictLocalMin_of_fderiv_eq_zero_of_posDef (contDiffAt_fst_slice hf) hdx
    (by rwa [← hessXX_def])
  have hminY := isStrictLocalMin_of_fderiv_eq_zero_of_posDef (contDiffAt_snd_slice hf).neg hdy
    (by rwa [hessianMatrix_neg, ← hessYY_def])
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.eventually_nhds_iff.mp
    ((isStrictLocalMinOn_univ_iff (fun u ↦ f u pBar.2) pBar.1).mp hminX)
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.eventually_nhds_iff.mp
    ((isStrictLocalMinOn_univ_iff (fun w ↦ -f pBar.1 w) pBar.2).mp hminY)
  rw [isStrictLocalNashEq_iff]
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun p hp ↦ ⟨?_, ?_⟩⟩
  · intro hp2
    have hdist2 : dist p.2 pBar.2 < ε₂ :=
      (by rw [Prod.dist_eq]; exact le_max_right _ _ : dist p.2 pBar.2 ≤ dist p pBar).trans_lt
        (hp.trans_le (min_le_right ε₁ ε₂))
    linarith [hb₂ hdist2 hp2]
  · intro hp1
    have hdist1 : dist p.1 pBar.1 < ε₁ :=
      (by rw [Prod.dist_eq]; exact le_max_left _ _ : dist p.1 pBar.1 ≤ dist p pBar).trans_lt
        (hp.trans_le (min_le_left ε₁ ε₂))
    exact hb₁ hdist1 hp1

/-- Second-order sufficient condition for a local Nash equilibrium of `min_x max_y f(x, y)`. -/
theorem isLocalNashEq_of_stationary_of_posDef
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {pBar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) pBar)
    (hv : minimaxVec f pBar = 0)
    (hxx : (hessXX f pBar.1 pBar.2).PosDef)
    (hyy : (-hessYY f pBar.1 pBar.2).PosDef) :
    IsLocalNashEq f pBar :=
  (isStrictLocalNashEq_of_stationary_of_posDef hf hv hxx hyy).isLocalNashEq

/-- Second-order sufficient condition for a strict max-min local Nash equilibrium of
`max_x min_y f(x, y)`: if `f` is `C^2` at `pBar`, `minimaxVec f pBar = 0`, `-∇²_{xx} f(pBar)`
is positive definite, and `∇²_{yy} f(pBar)` is positive definite, then `pBar` is a strict
max-min local Nash equilibrium. -/
theorem isStrictMaxMinLocalNashEq_of_stationary_of_posDef
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {pBar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) pBar)
    (hv : minimaxVec f pBar = 0)
    (hxx : (-hessXX f pBar.1 pBar.2).PosDef)
    (hyy : (hessYY f pBar.1 pBar.2).PosDef) :
    IsStrictMaxMinLocalNashEq f pBar := by
  rw [isStrictMaxMinLocalNashEq_iff_isStrictLocalNashEq_neg]
  have hf_neg : ContDiffAt ℝ 2 (Function.uncurry fun x y ↦ -f x y) pBar := by
    change ContDiffAt ℝ 2 (fun q ↦ -Function.uncurry f q) pBar
    exact hf.neg
  have hv_neg : minimaxVec (fun x y ↦ -f x y) pBar = 0 := by
    obtain ⟨hx0, hy0⟩ := (minimaxVec_eq_zero_iff f pBar).mp hv
    rw [minimaxVec_eq_zero_iff]
    refine ⟨?_, ?_⟩
    · ext i
      have hxi := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i) hx0
      rw [gradX_apply] at hxi
      rw [gradX_apply, fderiv_fun_neg, neg_apply, hxi]
      simp
    · ext j
      have hyj := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp j) hy0
      rw [gradY_apply] at hyj
      rw [gradY_apply, fderiv_fun_neg, neg_apply, hyj]
      simp
  have hxx_neg : (hessXX (fun x y ↦ -f x y) pBar.1 pBar.2).PosDef := by
    rwa [hessXX_def, hessianMatrix_neg, ← hessXX_def]
  have hyy_neg : (-hessYY (fun x y ↦ -f x y) pBar.1 pBar.2).PosDef := by
    rwa [hessYY_def, hessianMatrix_neg, neg_neg, ← hessYY_def]
  exact isStrictLocalNashEq_of_stationary_of_posDef hf_neg hv_neg hxx_neg hyy_neg

/-- Second-order sufficient condition for a max-min local Nash equilibrium of
`max_x min_y f(x, y)`. -/
theorem isMaxMinLocalNashEq_of_stationary_of_posDef
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {pBar : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) pBar)
    (hv : minimaxVec f pBar = 0)
    (hxx : (-hessXX f pBar.1 pBar.2).PosDef)
    (hyy : (hessYY f pBar.1 pBar.2).PosDef) :
    IsMaxMinLocalNashEq f pBar :=
  (isStrictMaxMinLocalNashEq_of_stationary_of_posDef hf hv hxx hyy).isMaxMinLocalNashEq

end CorollaryOne

end SaddleJacobianAndOptimality

/-! ### 3. Explicit Counterexamples for Saddle-Point Necessity and Sign Convention -/

section Counterexamples

/-- Coupled quadratic two-player game `f(x, y) = x₀² + 3 x₀ y₀ + 2 y₀²` on `ℝ¹ × ℝ¹`:
its minimax Jacobian `[[2, 3], [-3, -4]]` has double eigenvalue `-1 < 0`, yet `∇²_{xx} f = 2 > 0`
and `(0, 0)` is neither a min-max nor a max-min local Nash equilibrium. -/
def coupledQuadraticGame :
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun x y ↦ (x.ofLp 0) ^ 2 + 3 * (x.ofLp 0) * (y.ofLp 0) + 2 * (y.ofLp 0) ^ 2

theorem coupledQuadraticGame_def :
    coupledQuadraticGame =
      fun x y : EuclideanSpace ℝ (Fin 1) ↦
        (x.ofLp 0) ^ 2 + 3 * (x.ofLp 0) * (y.ofLp 0) + 2 * (y.ofLp 0) ^ 2 := rfl

@[simp, grind =]
theorem coupledQuadraticGame_apply (x y : EuclideanSpace ℝ (Fin 1)) :
    coupledQuadraticGame x y =
      (x.ofLp 0) ^ 2 + 3 * (x.ofLp 0) * (y.ofLp 0) + 2 * (y.ofLp 0) ^ 2 := rfl

private noncomputable def coordX :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ _ _)

private noncomputable def coordY :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)

@[simp]
private lemma coordX_apply (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    coordX p = p.1.ofLp 0 := rfl

@[simp]
private lemma coordY_apply (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    coordY p = p.2.ofLp 0 := rfl

private lemma fin_one_minimaxJacobian_charpoly
    {f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) p) {a b d : ℝ}
    (h2 : ∀ v₁ v₂, fderiv ℝ (fderiv ℝ (Function.uncurry f)) p v₁ v₂ =
      (a * coordX v₁ + b * coordY v₁) * coordX v₂ +
        (b * coordX v₁ + d * coordY v₁) * coordY v₂) :
    hessXX f p.1 p.2 0 0 = a ∧
      (minimaxJacobianMatrix f p).charpoly =
        (Polynomial.X - Polynomial.C a) * (Polynomial.X + Polynomial.C d) +
          Polynomial.C (b ^ 2) := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he0 : e0.ofLp 0 = 1 := by simp [e0]
  have hxx : hessXX f p.1 p.2 0 0 = a := by
    have h1 := fderiv_fderiv_uncurry_eq f hf e0 e0 0 0
    have h2' := h2 (e0, 0) (e0, 0)
    simp only [WithLp.ofLp_zero, Pi.zero_apply, dotProduct, mulVec, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, he0, coordX_apply, coordY_apply]
      at h1 h2'
    linarith
  have hxy : hessXY f p.1 p.2 0 0 = b := by
    have h1 := fderiv_fderiv_uncurry_eq f hf e0 0 0 e0
    have h2' := h2 (e0, 0) (0, e0)
    simp only [WithLp.ofLp_zero, Pi.zero_apply, dotProduct, mulVec, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, he0, coordX_apply, coordY_apply]
      at h1 h2'
    linarith
  have hyx : hessYX f p.1 p.2 0 0 = b := by
    rw [← transpose_hessXY_eq_hessYX f hf, Matrix.transpose_apply, hxy]
  have hyy : hessYY f p.1 p.2 0 0 = d := by
    have h1 := fderiv_fderiv_uncurry_eq f hf 0 0 e0 e0
    have h2' := h2 (0, e0) (0, e0)
    simp only [WithLp.ofLp_zero, Pi.zero_apply, dotProduct, mulVec, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, he0, coordX_apply, coordY_apply]
      at h1 h2'
    linarith
  refine ⟨hxx, ?_⟩
  rw [← Matrix.charpoly_reindex finSumFinEquiv, Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), Matrix.reindex_apply]
  have h00 : (minimaxJacobianMatrix f p).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm 0 0 = a := by
    rw [Matrix.submatrix_apply, minimaxJacobianMatrix_def]; exact hxx
  have h01 : (minimaxJacobianMatrix f p).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm 0 1 = b := by
    rw [Matrix.submatrix_apply, minimaxJacobianMatrix_def]; exact hxy
  have h10 : (minimaxJacobianMatrix f p).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm 1 0 = -b := by
    rw [Matrix.submatrix_apply, minimaxJacobianMatrix_def]; exact congr_arg Neg.neg hyx
  have h11 : (minimaxJacobianMatrix f p).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm 1 1 = -d := by
    rw [Matrix.submatrix_apply, minimaxJacobianMatrix_def]; exact congr_arg Neg.neg hyy
  rw [h00, h01, h10, h11]
  simp only [map_neg, map_pow]
  ring

/-- `Function.uncurry coupledQuadraticGame` is globally `C^∞`. -/
theorem contDiff_coupledQuadraticGame :
    ContDiff ℝ ⊤ (Function.uncurry coupledQuadraticGame) := by
  have heq : Function.uncurry coupledQuadraticGame =
      fun p ↦ (coordX p) ^ 2 + 3 * (coordX p) * (coordY p) + 2 * (coordY p) ^ 2 := rfl
  rw [heq]
  exact ((coordX.contDiff.pow 2).add ((contDiff_const.mul coordX.contDiff).mul coordY.contDiff)).add
    (contDiff_const.mul (coordY.contDiff.pow 2))

private lemma fderiv_uncurry_coupledQuadraticGame :
    fderiv ℝ (Function.uncurry coupledQuadraticGame) =
      fun p ↦ (2 * coordX p + 3 * coordY p) • coordX + (3 * coordX p + 4 * coordY p) • coordY := by
  refine funext fun p ↦ ContinuousLinearMap.ext fun v ↦ ?_
  have h1 : HasFDerivAt (fun q ↦ (coordX q) ^ 2) ((2 * coordX p) • coordX) p := by
    simpa [pow_one, mul_comm] using coordX.hasFDerivAt.pow 2
  have h2 : HasFDerivAt (fun q ↦ 3 * coordX q * coordY q)
      ((3 * coordY p) • coordX + (3 * coordX p) • coordY) p := by
    have hmul := ((coordX.hasFDerivAt (x := p)).const_mul (3 : ℝ)).mul
      (coordY.hasFDerivAt (x := p))
    refine hmul.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp; ring
  have h3 : HasFDerivAt (fun q ↦ 2 * (coordY q) ^ 2) ((4 * coordY p) • coordY) p := by
    have hpow := ((coordY.hasFDerivAt (x := p)).pow 2).const_mul (2 : ℝ)
    refine hpow.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp; ring
  have hsum := (h1.fun_add h2).fun_add h3
  change fderiv ℝ (fun q ↦ (coordX q) ^ 2 + 3 * coordX q * coordY q + 2 * (coordY q) ^ 2) p v = _
  rw [hsum.fderiv]
  simp [add_smul]
  ring

private lemma fderiv_fderiv_uncurry_coupledQuadraticGame
    (p v₁ v₂ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fderiv ℝ (Function.uncurry coupledQuadraticGame)) p v₁ v₂ =
      (2 * coordX v₁ + 3 * coordY v₁) * coordX v₂ +
        (3 * coordX v₁ + 4 * coordY v₁) * coordY v₂ := by
  rw [fderiv_uncurry_coupledQuadraticGame]
  have hd1 : HasFDerivAt (fun q ↦ (2 * coordX q + 3 * coordY q) • coordX)
      (((2 : ℝ) • coordX + (3 : ℝ) • coordY).smulRight coordX) p :=
    ((coordX.hasFDerivAt.const_mul 2).fun_add (coordY.hasFDerivAt.const_mul 3)).smul_const coordX
  have hd2 : HasFDerivAt (fun q ↦ (3 * coordX q + 4 * coordY q) • coordY)
      (((3 : ℝ) • coordX + (4 : ℝ) • coordY).smulRight coordY) p :=
    ((coordX.hasFDerivAt.const_mul 3).fun_add (coordY.hasFDerivAt.const_mul 4)).smul_const coordY
  rw [(hd1.fun_add hd2).fderiv]
  simp

/-- `(0, 0)` is a stationary point of `minimaxVec coupledQuadraticGame`. -/
theorem minimaxVec_coupledQuadraticGame_zero :
    minimaxVec coupledQuadraticGame (0, 0) = 0 := by
  rw [minimaxVec_eq_zero_iff]
  let px : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i
    have hmul := (px.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 1)))).fun_mul
      (px.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 1))))
    have h0 : px (0 : EuclideanSpace ℝ (Fin 1)) = 0 := rfl
    rw [h0, zero_smul, add_zero] at hmul
    have heq : (fun u : EuclideanSpace ℝ (Fin 1) ↦ coupledQuadraticGame u 0) =
        fun u ↦ px u * px u := by
      ext u
      simp [coupledQuadraticGame, px, sq]
    rw [gradX_apply, heq, hmul.fderiv]
    simp
  · ext j; fin_cases j
    have hmul := ((px.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 1)))).const_mul (2 : ℝ)).fun_mul
      (px.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 1))))
    have h0 : px (0 : EuclideanSpace ℝ (Fin 1)) = 0 := rfl
    rw [h0, mul_zero, zero_smul, zero_smul, add_zero] at hmul
    have heq : (fun w : EuclideanSpace ℝ (Fin 1) ↦ coupledQuadraticGame 0 w) =
        fun w ↦ 2 * px w * px w := by
      ext w
      simp [coupledQuadraticGame, px, sq, mul_assoc]
    rw [gradY_apply, heq, hmul.fderiv]
    simp

/-- At every point `p`, the characteristic polynomial of
`minimaxJacobianMatrix coupledQuadraticGame p` is `(X + 1) ^ 2`. -/
theorem charpoly_minimaxJacobianMatrix_coupledQuadraticGame
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    (minimaxJacobianMatrix coupledQuadraticGame p).charpoly = (Polynomial.X + 1) ^ 2 := by
  have hf : ContDiffAt ℝ 2 (Function.uncurry coupledQuadraticGame) p :=
    (contDiff_coupledQuadraticGame.contDiffAt (x := p)).of_le (by simp)
  have hchar := (fin_one_minimaxJacobian_charpoly hf
    (fderiv_fderiv_uncurry_coupledQuadraticGame p)).2
  rw [hchar]
  have h2 : Polynomial.C (2 : ℝ) = 2 := map_ofNat Polynomial.C 2
  have h4 : Polynomial.C (4 : ℝ) = 4 := map_ofNat Polynomial.C 4
  have h9 : Polynomial.C ((3 : ℝ) ^ 2) = 9 := by
    rw [show (3 : ℝ) ^ 2 = 9 by norm_num]
    exact map_ofNat Polynomial.C 9
  rw [h2, h4, h9]
  ring

/-- `minimaxJacobianMatrix coupledQuadraticGame p` is spectrally negative definite everywhere. -/
theorem isSpectralNegDef_minimaxJacobianMatrix_coupledQuadraticGame
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    IsSpectralNegDef (minimaxJacobianMatrix coupledQuadraticGame p) := by
  intro μ hμ
  rw [charpoly_minimaxJacobianMatrix_coupledQuadraticGame p, map_pow, map_add,
    Polynomial.aeval_X, map_one, sq_eq_zero_iff, add_eq_zero_iff_eq_neg] at hμ
  rw [hμ]
  norm_num

/-- `-hessXX coupledQuadraticGame p.1 p.2` is not positive semidefinite at any `p`, refuting
necessity in the block-Hessian spectral criterion. -/
theorem not_negSemidef_hessXX_coupledQuadraticGame
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    ¬ (-hessXX coupledQuadraticGame p.1 p.2).PosSemidef := by
  intro hneg
  have hf : ContDiffAt ℝ 2 (Function.uncurry coupledQuadraticGame) p :=
    (contDiff_coupledQuadraticGame.contDiffAt (x := p)).of_le (by simp)
  have hxx := (fin_one_minimaxJacobian_charpoly hf
    (fderiv_fderiv_uncurry_coupledQuadraticGame p)).1
  have hdiag := hneg.diag_nonneg (i := 0)
  rw [Matrix.neg_apply, hxx] at hdiag
  linarith

/-- `(0, 0)` is not a min-max local Nash equilibrium of `coupledQuadraticGame`. -/
theorem not_isLocalNashEq_coupledQuadraticGame_zero :
    ¬ IsLocalNashEq coupledQuadraticGame (0, 0) := by
  intro hnash
  obtain ⟨ε, hε, hb⟩ := (isLocalNashEq_iff coupledQuadraticGame (0, 0)).mp hnash
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![ε / 2]
  have hmem : ((0 : EuclideanSpace ℝ (Fin 1)), y) ∈
      Metric.ball ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_zero_right,
      EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Real.norm_eq_abs,
      Finset.sum_singleton, abs_div, Nat.abs_ofNat, y, Matrix.cons_val_zero]
    rw [abs_of_pos hε, Real.sqrt_sq (half_pos hε).le]
    exact half_lt_self hε
  have hle := (hb (0, y) hmem).1
  simp only [coupledQuadraticGame_apply, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, y, Matrix.cons_val_zero] at hle
  have hpos : 0 < 2 * (ε / 2) ^ 2 := by positivity
  linarith

/-- `(0, 0)` is not a max-min local Nash equilibrium of `coupledQuadraticGame`. -/
theorem not_isMaxMinLocalNashEq_coupledQuadraticGame_zero :
    ¬ IsMaxMinLocalNashEq coupledQuadraticGame (0, 0) := by
  intro hnash
  obtain ⟨ε, hε, hb⟩ := (isMaxMinLocalNashEq_iff coupledQuadraticGame (0, 0)).mp hnash
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![ε / 2]
  have hmem : (x, (0 : EuclideanSpace ℝ (Fin 1))) ∈
      Metric.ball ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_zero_right,
      EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Real.norm_eq_abs,
      Finset.sum_singleton, abs_div, Nat.abs_ofNat, x, Matrix.cons_val_zero]
    rw [abs_of_pos hε, Real.sqrt_sq (half_pos hε).le]
    exact half_lt_self hε
  have hle := (hb (x, 0) hmem).1
  simp only [coupledQuadraticGame_apply, PiLp.zero_apply, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, x, Matrix.cons_val_zero] at hle
  have hpos : 0 < (ε / 2) ^ 2 := by positivity
  linarith

/-- Decoupled bilinear-quadratic saddle game `f(x, y) = x₀² - y₀²` on `ℝ¹ × ℝ¹`. -/
def bilinearSaddleGame :
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun x y ↦ (x.ofLp 0) ^ 2 - (y.ofLp 0) ^ 2

theorem bilinearSaddleGame_def :
    bilinearSaddleGame =
      fun x y : EuclideanSpace ℝ (Fin 1) ↦ (x.ofLp 0) ^ 2 - (y.ofLp 0) ^ 2 := rfl

@[simp, grind =]
theorem bilinearSaddleGame_apply (x y : EuclideanSpace ℝ (Fin 1)) :
    bilinearSaddleGame x y = (x.ofLp 0) ^ 2 - (y.ofLp 0) ^ 2 := rfl

/-- `(0, 0)` is a strict local Nash equilibrium of `bilinearSaddleGame`. -/
theorem isStrictLocalNashEq_bilinearSaddleGame_zero :
    IsStrictLocalNashEq bilinearSaddleGame (0, 0) := by
  rw [isStrictLocalNashEq_iff]
  refine ⟨1, zero_lt_one, fun p _ ↦ ⟨?_, ?_⟩⟩
  · intro h2
    have hy0 : p.2.ofLp 0 ≠ 0 := fun h0 ↦ h2 (by ext i; fin_cases i; exact h0)
    simp [bilinearSaddleGame_apply, sq_pos_of_ne_zero hy0]
  · intro h1
    have hx0 : p.1.ofLp 0 ≠ 0 := fun h0 ↦ h1 (by ext i; fin_cases i; exact h0)
    simp [bilinearSaddleGame_apply, sq_pos_of_ne_zero hx0]

private lemma contDiff_bilinearSaddleGame :
    ContDiff ℝ ⊤ (Function.uncurry bilinearSaddleGame) := by
  have heq : Function.uncurry bilinearSaddleGame =
      fun p ↦ (coordX p) ^ 2 - (coordY p) ^ 2 := rfl
  rw [heq]
  exact (coordX.contDiff.pow 2).sub (coordY.contDiff.pow 2)

private lemma fderiv_fderiv_uncurry_bilinearSaddleGame
    (p v₁ v₂ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fderiv ℝ (Function.uncurry bilinearSaddleGame)) p v₁ v₂ =
      (2 * coordX v₁ + 0 * coordY v₁) * coordX v₂ +
        (0 * coordX v₁ + (-2) * coordY v₁) * coordY v₂ := by
  have hfd : fderiv ℝ (Function.uncurry bilinearSaddleGame) =
      fun q ↦ (2 * coordX q) • coordX - (2 * coordY q) • coordY := by
    refine funext fun q ↦ ContinuousLinearMap.ext fun v ↦ ?_
    have h1 : HasFDerivAt (fun z ↦ (coordX z) ^ 2) ((2 * coordX q) • coordX) q := by
      simpa [pow_one, mul_comm] using coordX.hasFDerivAt.pow 2
    have h2 : HasFDerivAt (fun z ↦ (coordY z) ^ 2) ((2 * coordY q) • coordY) q := by
      simpa [pow_one, mul_comm] using coordY.hasFDerivAt.pow 2
    change fderiv ℝ (fun z ↦ (coordX z) ^ 2 - (coordY z) ^ 2) q v = _
    rw [(h1.fun_sub h2).fderiv]
  rw [hfd]
  have hd1 : HasFDerivAt (fun q ↦ (2 * coordX q) • coordX)
      (((2 : ℝ) • coordX).smulRight coordX) p :=
    (coordX.hasFDerivAt.const_mul 2).smul_const coordX
  have hd2 : HasFDerivAt (fun q ↦ (2 * coordY q) • coordY)
      (((2 : ℝ) • coordY).smulRight coordY) p :=
    (coordY.hasFDerivAt.const_mul 2).smul_const coordY
  rw [(hd1.fun_sub hd2).fderiv]
  simp
  ring

/-- `minimaxJacobianMatrix bilinearSaddleGame (0, 0)` has eigenvalue `2` and is therefore not
spectrally negative semidefinite, refuting the un-negated forward local Nash statement. -/
theorem not_isSpectralNegSemidef_minimaxJacobianMatrix_bilinearSaddleGame :
    ¬ IsSpectralNegSemidef (minimaxJacobianMatrix bilinearSaddleGame (0, 0)) := by
  have hf : ContDiffAt ℝ 2 (Function.uncurry bilinearSaddleGame)
      ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))) :=
    (contDiff_bilinearSaddleGame.contDiffAt
      (x := ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))))).of_le (by simp)
  have hchar := (fin_one_minimaxJacobian_charpoly hf
    (fderiv_fderiv_uncurry_bilinearSaddleGame (0, 0))).2
  intro hneg
  have hroot : Polynomial.aeval (2 : ℂ) (minimaxJacobianMatrix bilinearSaddleGame (0, 0)).charpoly =
      0 := by rw [hchar]; simp
  have hle := hneg 2 hroot
  norm_num at hle

end Counterexamples

/-! ### 4. Hurwitz Step-Size Stability Criterion -/

section HurwitzStepSize

/-- Hurwitz step-size upper bound `(1 / |ξ.re|) * (2 / (1 + (ξ.im / ξ.re)²))` for an eigenvalue
`ξ ∈ ℂ` with negative real part. -/
noncomputable def hurwitzStepBound (ξ : ℂ) : ℝ :=
  (1 / |ξ.re|) * (2 / (1 + (ξ.im / ξ.re) ^ 2))

theorem hurwitzStepBound_def (ξ : ℂ) :
    hurwitzStepBound ξ = (1 / |ξ.re|) * (2 / (1 + (ξ.im / ξ.re) ^ 2)) := rfl

@[simp, grind =]
theorem hurwitzStepBound_eq (ξ : ℂ) :
    hurwitzStepBound ξ = (1 / |ξ.re|) * (2 / (1 + (ξ.im / ξ.re) ^ 2)) := rfl

/-- Positivity of `hurwitzStepBound ξ` whenever `ξ.re ≠ 0`. -/
theorem hurwitzStepBound_pos {ξ : ℂ} (hξ : ξ.re ≠ 0) : 0 < hurwitzStepBound ξ := by
  rw [hurwitzStepBound_eq]
  positivity

private lemma hurwitzStepBound_eq_of_re_neg {ξ : ℂ} (hξ : ξ.re < 0) :
    hurwitzStepBound ξ = (-2 * ξ.re) / (ξ.re ^ 2 + ξ.im ^ 2) := by
  rw [hurwitzStepBound_eq, abs_of_neg hξ]
  have hre : ξ.re ≠ 0 := hξ.ne
  have hden : ξ.re ^ 2 + ξ.im ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hre) (sq_nonneg ξ.im)).ne'
  field_simp [hre, hden]

/-- Scalar Hurwitz stability criterion: for `ξ ∈ ℂ` with `ξ.re < 0` and `σ > 0`,
`‖1 + σ ξ‖ < 1` if and only if `σ < hurwitzStepBound ξ`. -/
theorem norm_one_add_smul_lt_one_iff {ξ : ℂ} (hξ : ξ.re < 0) {σ : ℝ} (hσ : 0 < σ) :
    ‖(1 : ℂ) + (σ : ℂ) * ξ‖ < 1 ↔ σ < hurwitzStepBound ξ := by
  have hsq_lt : ‖(1 : ℂ) + (σ : ℂ) * ξ‖ < 1 ↔ ‖(1 : ℂ) + (σ : ℂ) * ξ‖ ^ 2 < 1 := by
    constructor <;> intro h <;> nlinarith [norm_nonneg ((1 : ℂ) + (σ : ℂ) * ξ)]
  have hnorm_sq : ‖(1 : ℂ) + (σ : ℂ) * ξ‖ ^ 2 =
      1 + 2 * σ * ξ.re + σ ^ 2 * (ξ.re ^ 2 + ξ.im ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
      zero_add]
    ring
  rw [hsq_lt, hnorm_sq, hurwitzStepBound_eq_of_re_neg hξ]
  have hden : 0 < ξ.re ^ 2 + ξ.im ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hξ.ne) (sq_nonneg ξ.im)
  rw [lt_div_iff₀ hden]
  have hfactor : 1 + 2 * σ * ξ.re + σ ^ 2 * (ξ.re ^ 2 + ξ.im ^ 2) < 1 ↔
      σ * (σ * (ξ.re ^ 2 + ξ.im ^ 2) - (-2 * ξ.re)) < 0 := by
    constructor <;> intro h <;> linarith
  rw [hfactor, mul_neg_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> linarith
  · intro h; exact Or.inl ⟨hσ, sub_neg.mpr h⟩

section MatrixHurwitz

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix Hurwitz stability criterion: for a spectrally negative definite matrix `U` and `σ > 0`,
all complex eigenvalues `μ` of `1 + σ • U` satisfy `‖μ‖ < 1` if and only if every complex
eigenvalue `ξ` of `U` satisfies `σ < hurwitzStepBound ξ`. -/
theorem eigenvalues_one_add_smul_norm_lt_one_iff
    (U : Matrix ι ι ℝ) (hU : IsSpectralNegDef U) {σ : ℝ} (hσ : 0 < σ) :
    (∀ μ : ℂ, Polynomial.aeval μ (1 + σ • U).charpoly = 0 → ‖μ‖ < 1) ↔
      (∀ ξ : ℂ, Polynomial.aeval ξ U.charpoly = 0 → σ < hurwitzStepBound ξ) := by
  have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  constructor
  · intro h ξ hξ
    have hξ_re : ξ.re < 0 := hU ξ hξ
    have hμ : Polynomial.aeval ((1 : ℂ) + (σ : ℂ) * ξ) (1 + σ • U).charpoly = 0 := by
      rw [aeval_charpoly_one_add_smul_iff U hσ.ne']
      have hsub : (((1 : ℂ) + (σ : ℂ) * ξ) - 1) / (σ : ℂ) = ξ := by field_simp [hσC]; ring
      rwa [hsub]
    exact (norm_one_add_smul_lt_one_iff hξ_re hσ).mp (h _ hμ)
  · intro h μ hμ
    rw [aeval_charpoly_one_add_smul_iff U hσ.ne'] at hμ
    have hξ_re : ((μ - 1) / (σ : ℂ)).re < 0 := hU _ hμ
    have hlt := (norm_one_add_smul_lt_one_iff hξ_re hσ).mpr (h _ hμ)
    have heq : (1 : ℂ) + (σ : ℂ) * ((μ - 1) / (σ : ℂ)) = μ := by field_simp [hσC]; ring
    rwa [heq] at hlt

/-- Preconditioned Hurwitz step-size criterion for `σ = h * (1 / lam - 1)` with `0 < h` and
`lam ∈ (0, 1)`. -/
theorem eigenvalues_one_add_sigma_norm_lt_one_iff
    (U : Matrix ι ι ℝ) (hU : IsSpectralNegDef U)
    {h lam : ℝ} (hh : 0 < h) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (∀ μ : ℂ, Polynomial.aeval μ (1 + (h * (1 / lam - 1)) • U).charpoly = 0 → ‖μ‖ < 1) ↔
      (∀ ξ : ℂ, Polynomial.aeval ξ U.charpoly = 0 →
        h * (1 / lam - 1) < hurwitzStepBound ξ) := by
  have hσ : 0 < h * (1 / lam - 1) := mul_pos hh (sub_pos.mpr (one_lt_one_div hlam0 hlam1))
  exact eigenvalues_one_add_smul_norm_lt_one_iff U hU hσ

/-- Complexified-spectrum bridge for `eigenvalues_one_add_smul_norm_lt_one_iff`. -/
theorem complexifiedSpectrum_one_add_smul_norm_lt_one_iff
    (U : Matrix ι ι ℝ) (hU : IsSpectralNegDef U) {σ : ℝ} (hσ : 0 < σ) :
    (∀ μ ∈ Dynamics.complexifiedSpectrum (1 + σ • U).toEuclideanLin, ‖μ‖ < 1) ↔
      (∀ ξ ∈ Dynamics.complexifiedSpectrum U.toEuclideanLin, σ < hurwitzStepBound ξ) := by
  simp only [mem_complexifiedSpectrum_toEuclideanLin_iff]
  exact eigenvalues_one_add_smul_norm_lt_one_iff U hU hσ

/-- Complexified-spectrum bridge for `eigenvalues_one_add_sigma_norm_lt_one_iff`. -/
theorem complexifiedSpectrum_one_add_sigma_norm_lt_one_iff
    (U : Matrix ι ι ℝ) (hU : IsSpectralNegDef U)
    {h lam : ℝ} (hh : 0 < h) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (∀ μ ∈ Dynamics.complexifiedSpectrum (1 + (h * (1 / lam - 1)) • U).toEuclideanLin, ‖μ‖ < 1) ↔
      (∀ ξ ∈ Dynamics.complexifiedSpectrum U.toEuclideanLin,
        h * (1 / lam - 1) < hurwitzStepBound ξ) := by
  simp only [mem_complexifiedSpectrum_toEuclideanLin_iff]
  exact eigenvalues_one_add_sigma_norm_lt_one_iff U hU hh hlam0 hlam1

end MatrixHurwitz

/-- Necessity of `lam < 1`: for `U = -1` (`1 × 1`), `h = 1 > 0`, and `lam = 2 > 1`, the effective
step `σ = h * (1 / lam - 1) = -1 / 2` satisfies `σ < hurwitzStepBound (-1) = 2`, yet `1 + σ • U`
has eigenvalue `3 / 2` with `‖3 / 2‖ ≥ 1`. -/
theorem not_eigenvalues_one_add_sigma_norm_lt_one_of_one_lt_lam :
    ∃ (U : Matrix (Fin 1) (Fin 1) ℝ) (h lam : ℝ),
      IsSpectralNegDef U ∧ 0 < h ∧ 0 < lam ∧ 1 < lam ∧
      (∀ ξ : ℂ, Polynomial.aeval ξ U.charpoly = 0 →
        h * (1 / lam - 1) < hurwitzStepBound ξ) ∧
      ¬ (∀ μ : ℂ, Polynomial.aeval μ (1 + (h * (1 / lam - 1)) • U).charpoly = 0 →
        ‖μ‖ < 1) := by
  let U : Matrix (Fin 1) (Fin 1) ℝ := -(1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hcharU : U.charpoly = Polynomial.X + 1 := by
    rw [Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq]
    simp [U, sub_neg_eq_add]
  have hU : IsSpectralNegDef U := by
    intro ξ hξ
    rw [hcharU, map_add, Polynomial.aeval_X, map_one, add_eq_zero_iff_eq_neg] at hξ
    rw [hξ]; norm_num
  refine ⟨U, 1, 2, hU, zero_lt_one, by norm_num, by norm_num, ?_, ?_⟩
  · intro ξ hξ
    rw [hcharU, map_add, Polynomial.aeval_X, map_one, add_eq_zero_iff_eq_neg] at hξ
    rw [hξ, hurwitzStepBound_eq]; norm_num
  · intro hball
    have hcharM : (1 + ((1 : ℝ) * (1 / (2 : ℝ) - 1)) • U).charpoly =
        Polynomial.X - Polynomial.C (3 / 2 : ℝ) := by
      rw [Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.neg_apply,
        smul_eq_mul, U]
      congr 2; norm_num
    have hroot : Polynomial.aeval (3 / 2 : ℂ)
        (1 + ((1 : ℝ) * (1 / (2 : ℝ) - 1)) • U).charpoly = 0 := by
      rw [hcharM, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; norm_num
    have hlt := hball (3 / 2 : ℂ) hroot
    have hnorm : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by
      have h32 : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by norm_num
      rw [h32, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith

end HurwitzStepSize

end Papers.arxiv_2404_07172
