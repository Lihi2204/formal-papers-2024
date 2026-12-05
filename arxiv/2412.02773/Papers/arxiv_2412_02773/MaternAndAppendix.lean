module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julianne Chung, Scot M. Miller, Malena
   Sabate Landman, Arvind K. Saibaba, "Efficient hyperparameter estimation in Bayesian inverse
   problems using sample average approximation", arXiv:2412.02773,
   https://arxiv.org/abs/2412.02773v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.MaternKernel
public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.PositiveDefinite.StrictPosDef
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Matérn Covariance Matrices, Dynamic Kronecker Structure, and Parametric Kernel Approximation

Formalization of Matérn prior covariance matrices, dynamic spatiotemporal Kronecker covariance
and preconditioner structure, and Chebyshev parametric kernel low-rank approximation from Chung,
Miller, Sabaté Landman, and Saibaba (`arXiv:2412.02773`).

## Main declarations

* `maternCovMatrix`, `maternCovMatrix_isSymm`, `maternCovMatrix_posSemidef`,
  `maternCovMatrix_posDef`, `maternCovMatrix_one_half`, `maternCovMatrix_three_halves`,
  `maternCovMatrix_five_halves`: Matérn prior covariance matrix, symmetry, positive
  semidefiniteness via `Real.isPositiveDefiniteSub_maternCorrelation`, strict positive
  definiteness for distinct evaluation points, and half-integer closed forms for
  $\nu \in \{1/2, 3/2, 5/2\}$.
* `dynamicMaternPriorCov_posDef`, `dynamicMarginalCov_eq`, `dynamicMarginalCov_posDef`,
  `dynamicMaternMarginalCov_posDef`, `kronecker_precond_factorization`,
  `kronecker_precond_posSemidef`: Kronecker prior and marginal covariance identities, strict
  positive definiteness, and preconditioner factorization.
* `affineIntervalMap`, `affineIntervalInv`, `affineIntervalMap_bijOn`, `chebyshevIntervalNode`,
  `chebyshevInterpKernel`, `chebyshevInterpKernel_cardinal`: affine interval maps, first-kind
  Chebyshev nodes on $[\alpha, \beta]$, interpolating kernel, and exact Lagrange cardinal
  orthogonality at Chebyshev nodes.
* `chebyshevFactorMatrix`, `faceSplittingProd`, `paramChebyshevVec`, `paramKernelTensor`,
  `paramLowRankMiddle`, `paramLowRankApprox`, `paramLowRankMiddle_isSymm`,
  `paramLowRankApprox_isSymm`, `paramLowRankApprox_exact_on_chebyshevGrid`: Chebyshev coordinate
  factor matrices, face-splitting product, mode-contracted core matrix, symmetry for all
  parameters $\theta$, exact kernel reproduction on Chebyshev interpolation grids, and concrete
  non-vacuity witnesses.

## Source correspondence

* Section 2 (`sec:background`) and Section 4.1 (`sec:numerics`): Matérn covariance matrix and
  half-integer cases $\nu \in \{1/2, 3/2, 5/2\}$ (`maternCovMatrix`, `maternCovMatrix_posDef`,
  `maternCovMatrix_one_half`, `maternCovMatrix_three_halves`, `maternCovMatrix_five_halves`).
* Section 4.2 (`sec:numerics_dynamic`): spatiotemporal Kronecker forward, prior, marginal, and
  preconditioner structure (`dynamicMaternPriorCov_posDef`, `dynamicMarginalCov_eq`,
  `dynamicMaternMarginalCov_posDef`, `kronecker_precond_factorization`,
  `kronecker_precond_posSemidef`).
* Appendix A (`app:paramlowrank`): Chebyshev parametric kernel low-rank approximation with
  $(p + 1)$ first-kind Chebyshev nodes per coordinate and parameter axis (`affineIntervalMap`,
  `chebyshevIntervalNode`, `chebyshevInterpKernel_cardinal`, `faceSplittingProd`,
  `paramLowRankMiddle`, `paramLowRankApprox`, `paramLowRankApprox_exact_on_chebyshevGrid`).

## Formalization Notes

None.

## Axioms

Only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_02773

open Polynomial.Chebyshev
open scoped BigOperators ComplexOrder Kronecker Matrix MatrixOrder

/-! ### Matérn Covariance Matrix -/

section MaternCovariance

/-- The $n \times n$ Matérn prior covariance matrix associated with spatial locations
`x : Fin n → EuclideanSpace ℝ (Fin d)`, marginal variance `σn ^ 2`, smoothness `ν`, and
length scale `ell`. -/
def maternCovMatrix {d n : ℕ} (σn ν ell : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ σn ^ 2 * Real.maternCorrelation ν (Real.sqrt (2 * ν) / ell) (x i - x j)

/-- Definitional formula for `maternCovMatrix`. -/
theorem maternCovMatrix_def {d n : ℕ} (σn ν ell : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    maternCovMatrix σn ν ell x =
      Matrix.of fun i j ↦
        σn ^ 2 * Real.maternCorrelation ν (Real.sqrt (2 * ν) / ell) (x i - x j) := by rfl

/-- Entrywise formula for `maternCovMatrix`. -/
@[simp, grind =]
theorem maternCovMatrix_apply {d n : ℕ} (σn ν ell : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (i j : Fin n) :
    maternCovMatrix σn ν ell x i j =
      σn ^ 2 * Real.maternCorrelation ν (Real.sqrt (2 * ν) / ell) (x i - x j) := by rfl

/-- Diagonal entries of `maternCovMatrix` equal the marginal variance `σn ^ 2`. -/
theorem maternCovMatrix_diag {d n : ℕ} (σn ν ell : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) :
    maternCovMatrix σn ν ell x i i = σn ^ 2 := by
  simp [maternCovMatrix_apply]

/-- `maternCovMatrix` is symmetric for all parameters `σn, ν, ell`. -/
theorem maternCovMatrix_isSymm {d n : ℕ} (σn ν ell : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (maternCovMatrix σn ν ell x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, maternCovMatrix_apply]
  rw [← neg_sub (x i) (x j), Real.maternCorrelation_neg]

/-- For `σn ≠ 0`, `0 < ν`, and `0 < ell`, every entry of `maternCovMatrix` is strictly
positive. -/
theorem maternCovMatrix_pos {d n : ℕ} {σn ν ell : ℝ} (hσn : σn ≠ 0) (hν : 0 < ν) (hell : 0 < ell)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    0 < maternCovMatrix σn ν ell x i j := by
  have ha : 0 < Real.sqrt (2 * ν) / ell := div_pos (Real.sqrt_pos.mpr (by linarith)) hell
  exact mul_pos (sq_pos_of_ne_zero hσn) (Real.maternCorrelation_pos hν ha (x i - x j))

/-- For `0 < ν` and `0 < ell`, `maternCovMatrix` is positive semidefinite. -/
theorem maternCovMatrix_posSemidef {d n : ℕ} (σn : ℝ) {ν ell : ℝ} (hν : 0 < ν)
    (hell : 0 < ell) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (maternCovMatrix σn ν ell x).PosSemidef := by
  classical
  have ha : 0 < Real.sqrt (2 * ν) / ell := div_pos (Real.sqrt_pos.mpr (by linarith)) hell
  have hpd := Real.isPositiveDefiniteSub_maternCorrelation
    (E := EuclideanSpace ℝ (Fin d)) hν ha
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg] at hpd
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (maternCovMatrix_isSymm σn ν ell x)) fun v ↦ ?_
  have hsumC : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      (v i : ℂ) * starRingEnd ℂ (v j : ℂ) *
        (Real.maternCorrelation ν (Real.sqrt (2 * ν) / ell) (x i - x j) : ℂ) :=
    hpd n (fun i ↦ (v i : ℂ)) x
  have hcast :
      (∑ i : Fin n, ∑ j : Fin n,
        (v i : ℂ) * starRingEnd ℂ (v j : ℂ) *
          (Real.maternCorrelation ν (Real.sqrt (2 * ν) / ell) (x i - x j) : ℂ)) =
      ((∑ i : Fin n, ∑ j : Fin n,
        v i * v j * Real.maternCorrelation ν (Real.sqrt (2 * ν) / ell) (x i - x j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  rw [hcast, Complex.zero_le_real] at hsumC
  have hquad :
      star v ⬝ᵥ (maternCovMatrix σn ν ell x *ᵥ v) =
        σn ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          v i * v j * Real.maternCorrelation ν (Real.sqrt (2 * ν) / ell) (x i - x j) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, maternCovMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hquad]
  exact mul_nonneg (sq_nonneg σn) hsumC

/-- Strict positive definiteness of `maternCovMatrix`: for `σn ≠ 0`, `0 < ν`, `0 < ell`, and
pairwise distinct evaluation points `x`, the Matérn prior covariance matrix is strictly symmetric
positive definite. -/
theorem maternCovMatrix_posDef {d n : ℕ} {σn ν ell : ℝ} (hσn : σn ≠ 0) (hν : 0 < ν)
    (hell : 0 < ell) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    (maternCovMatrix σn ν ell x).PosDef := by
  let a : ℝ := Real.sqrt (2 * ν) / ell
  have ha : 0 < a := div_pos (Real.sqrt_pos.mpr (by linarith)) hell
  have hpd := Real.isPositiveDefiniteSub_maternCorrelation
    (E := EuclideanSpace ℝ (Fin d)) hν ha
  have hspdC : TauCeti.IsStrictlyPositiveDefiniteSub
      (fun h : EuclideanSpace ℝ (Fin d) ↦ (Real.maternCorrelation ν a h : ℂ)) :=
    hpd.isStrictlyPositiveDefiniteSub_of_integrable
      (Complex.continuous_ofReal.comp (Real.continuous_maternCorrelation hν ha))
      (Real.integrable_maternCorrelation hν ha).ofReal
      ⟨0, by simp [Real.maternCorrelation_zero]⟩
  have hspdR : Matrix.IsStrictlyPosDef
      (fun u v : EuclideanSpace ℝ (Fin d) ↦ Real.maternCorrelation ν a (u - v)) :=
    (Matrix.isStrictlyPosDef_ofReal_iff (𝕜 := ℂ)).mp
      (TauCeti.isStrictlyPositiveDefiniteSub_iff.mp hspdC)
  have hspd_scaled : Matrix.IsStrictlyPosDef
      (fun u v : EuclideanSpace ℝ (Fin d) ↦ σn ^ 2 * Real.maternCorrelation ν a (u - v)) :=
    hspdR.const_mul_of_pos (sq_pos_of_ne_zero hσn)
  rw [maternCovMatrix_def]
  exact hspd_scaled.posDef_submatrix hx

/-- Explicit closed form for `maternCovMatrix` at smoothness `ν = 1 / 2` (exponential kernel). -/
theorem maternCovMatrix_one_half {d n : ℕ} (σn : ℝ) {ell : ℝ} (hell : 0 < ell)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    maternCovMatrix σn (1 / 2) ell x i j = σn ^ 2 * Real.exp (-‖x i - x j‖ / ell) := by
  have ha : 0 < Real.sqrt (2 * (1 / 2 : ℝ)) / ell := by norm_num; positivity
  rw [maternCovMatrix_apply, Real.maternCorrelation_one_half ha]
  congr 2
  norm_num
  ring

/-- Explicit closed form for `maternCovMatrix` at smoothness `ν = 3 / 2`. -/
theorem maternCovMatrix_three_halves {d n : ℕ} (σn : ℝ) {ell : ℝ} (hell : 0 < ell)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    maternCovMatrix σn (3 / 2) ell x i j =
      σn ^ 2 * (1 + Real.sqrt 3 * ‖x i - x j‖ / ell) *
        Real.exp (-Real.sqrt 3 * ‖x i - x j‖ / ell) := by
  have ha : 0 < Real.sqrt (2 * (3 / 2 : ℝ)) / ell := by
    rw [show 2 * (3 / 2 : ℝ) = 3 by norm_num]
    positivity
  rw [maternCovMatrix_apply, Real.maternCorrelation_three_halves ha]
  have h23 : (2 * (3 / 2 : ℝ)) = 3 := by norm_num
  rw [h23]
  ring_nf

/-- Explicit closed form for `maternCovMatrix` at smoothness `ν = 5 / 2`. -/
theorem maternCovMatrix_five_halves {d n : ℕ} (σn : ℝ) {ell : ℝ} (hell : 0 < ell)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    maternCovMatrix σn (5 / 2) ell x i j =
      σn ^ 2 * (1 + Real.sqrt 5 * ‖x i - x j‖ / ell +
        5 * ‖x i - x j‖ ^ 2 / (3 * ell ^ 2)) *
      Real.exp (-Real.sqrt 5 * ‖x i - x j‖ / ell) := by
  rw [maternCovMatrix_apply]
  have h25 : (2 * (5 / 2 : ℝ)) = 5 := by norm_num
  rw [h25]
  set a : ℝ := Real.sqrt 5 / ell
  have ha : 0 < a := div_pos (Real.sqrt_pos.mpr (by norm_num)) hell
  set h : EuclideanSpace ℝ (Fin d) := x i - x j
  by_cases hh : h = 0
  · simp [hh, Real.maternCorrelation_zero]
  · rw [Real.maternCorrelation_of_ne_zero _ _ hh]
    set z : ℝ := a * ‖h‖
    have hz : 0 < z := mul_pos ha (norm_pos_iff.mpr hh)
    have hK52 : Real.besselK (5 / 2) z =
        Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z) * (1 + 3 / z + 3 / z ^ 2) := by
      have hrec := Real.besselK_add_one_sub_besselK_sub_one (3 / 2) hz
      rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by ring, show (3 / 2 : ℝ) - 1 = 1 / 2 by ring,
        Real.besselK_one_half hz, Real.besselK_three_halves hz] at hrec
      have hsub := eq_add_of_sub_eq hrec
      rw [hsub]
      calc 2 * (3 / 2) / z * (Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z) * (1 + 1 / z)) +
            Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z)
          = Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z) *
              (2 * (3 / 2) / z * (1 + 1 / z) + 1) := by ring
        _ = Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z) * (1 + 3 / z + 3 / z ^ 2) := by
            congr 1; field_simp [hz.ne']; ring
    have hγ : Real.Gamma (5 / 2 : ℝ) = 3 * Real.sqrt Real.pi / 4 := by
      rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    have h2 : (2 : ℝ) ^ (1 - (5 / 2 : ℝ)) = (2 * Real.sqrt 2)⁻¹ := by
      rw [show (1 : ℝ) - 5 / 2 = -(1 + 1 / 2) by ring, Real.rpow_neg zero_le_two,
        Real.rpow_add zero_lt_two, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hz52 : z ^ (5 / 2 : ℝ) = z ^ 2 * Real.sqrt z := by
      rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add hz, Real.rpow_natCast,
        ← Real.sqrt_eq_rpow]
    rw [hK52, hγ, h2, hz52]
    have hsq : ((2 * Real.sqrt 2)⁻¹ / (3 * Real.sqrt Real.pi / 4) * Real.sqrt z *
        Real.sqrt (Real.pi / (2 * z))) ^ 2 = (1 / 3 : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, inv_pow, mul_pow, div_pow, mul_pow,
        Real.sq_sqrt zero_le_two, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hz.le,
        Real.sq_sqrt (by positivity)]
      field_simp [Real.pi_ne_zero, hz.ne']
      ring
    have hpos : 0 < (2 * Real.sqrt 2)⁻¹ / (3 * Real.sqrt Real.pi / 4) * Real.sqrt z *
        Real.sqrt (Real.pi / (2 * z)) := by positivity
    have hprod : (2 * Real.sqrt 2)⁻¹ / (3 * Real.sqrt Real.pi / 4) * Real.sqrt z *
        Real.sqrt (Real.pi / (2 * z)) = 1 / 3 :=
      (sq_eq_sq₀ hpos.le (by positivity)).mp hsq
    have hzmul : (1 / 3 : ℝ) * (z ^ 2 * (1 + 3 / z + 3 / z ^ 2)) = 1 + z + z ^ 2 / 3 := by
      field_simp [hz.ne']; ring
    have hz_eq : z = Real.sqrt 5 * ‖h‖ / ell := by
      dsimp only [z, a]; ring
    have hz2_eq : z ^ 2 / 3 = 5 * ‖h‖ ^ 2 / (3 * ell ^ 2) := by
      rw [hz_eq, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      field_simp [hell.ne']
    have hexp_eq : -z = -Real.sqrt 5 * ‖h‖ / ell := by
      rw [hz_eq]; ring
    calc σn ^ 2 * ((2 * Real.sqrt 2)⁻¹ / (3 * Real.sqrt Real.pi / 4) * (z ^ 2 * Real.sqrt z) *
            (Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z) * (1 + 3 / z + 3 / z ^ 2)))
        = σn ^ 2 * (((2 * Real.sqrt 2)⁻¹ / (3 * Real.sqrt Real.pi / 4) * Real.sqrt z *
            Real.sqrt (Real.pi / (2 * z))) * (z ^ 2 * (1 + 3 / z + 3 / z ^ 2))) *
            Real.exp (-z) := by ring
      _ = σn ^ 2 * (1 + z + z ^ 2 / 3) * Real.exp (-z) := by rw [hprod, hzmul]
      _ = σn ^ 2 * (1 + Real.sqrt 5 * ‖h‖ / ell + 5 * ‖h‖ ^ 2 / (3 * ell ^ 2)) *
            Real.exp (-Real.sqrt 5 * ‖h‖ / ell) := by
          rw [← hz2_eq, ← hz_eq, hexp_eq]

end MaternCovariance

/-! ### Dynamic Spatiotemporal Kronecker Structure -/

section DynamicKronecker

private lemma marginalCov_posDef {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) :
    (A * Q * Aᵀ + R).PosDef := by
  have hAQA : (A * Q * Aᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQ.mul_mul_conjTranspose_same A
  exact Matrix.PosDef.posSemidef_add hAQA hR

/-- Dynamic spatiotemporal Kronecker prior covariance `Q = Qt ⊗ₖ Qs` is strictly symmetric
positive definite whenever `t_pts` and `x_pts` are injective, `σn ≠ 0`, `0 < ell_t`, and
`0 < ell_s`. -/
theorem dynamicMaternPriorCov_posDef {nt n_s d : ℕ}
    {t_pts : Fin nt → EuclideanSpace ℝ (Fin 1)} (ht_inj : Function.Injective t_pts)
    {x_pts : Fin n_s → EuclideanSpace ℝ (Fin d)} (hx_inj : Function.Injective x_pts)
    {σn ell_t ell_s : ℝ} (hσn : σn ≠ 0) (ht : 0 < ell_t) (hs : 0 < ell_s) :
    (maternCovMatrix 1 (5 / 2) ell_t t_pts ⊗ₖ
      maternCovMatrix σn (3 / 2) ell_s x_pts).PosDef :=
  (maternCovMatrix_posDef one_ne_zero (by norm_num) ht ht_inj).kronecker
    (maternCovMatrix_posDef hσn (by norm_num) hs hx_inj)

/-- Kronecker simplification of the dynamic marginal covariance matrix `Ψ = A * Q * Aᵀ + R` when
`A = I ⊗ₖ As`, `Q = Qt ⊗ₖ Qs`, and `R = σm ^ 2 • I`. -/
theorem dynamicMarginalCov_eq {nt m_s n_s : ℕ}
    (As : Matrix (Fin m_s) (Fin n_s) ℝ) (Qt : Matrix (Fin nt) (Fin nt) ℝ)
    (Qs : Matrix (Fin n_s) (Fin n_s) ℝ) (σm : ℝ) :
    let A : Matrix (Fin nt × Fin m_s) (Fin nt × Fin n_s) ℝ :=
      (1 : Matrix (Fin nt) (Fin nt) ℝ) ⊗ₖ As
    let Q : Matrix (Fin nt × Fin n_s) (Fin nt × Fin n_s) ℝ := Qt ⊗ₖ Qs
    let R : Matrix (Fin nt × Fin m_s) (Fin nt × Fin m_s) ℝ :=
      σm ^ 2 • (1 : Matrix (Fin nt × Fin m_s) (Fin nt × Fin m_s) ℝ)
    A * Q * Aᵀ + R =
      Qt ⊗ₖ (As * Qs * Asᵀ) +
        σm ^ 2 • (1 : Matrix (Fin nt × Fin m_s) (Fin nt × Fin m_s) ℝ) := by
  dsimp only
  rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- Positive definiteness of the dynamic marginal covariance matrix when `0 < σm` and both `Qt`
and `Qs` are positive semidefinite. -/
theorem dynamicMarginalCov_posDef {nt m_s n_s : ℕ}
    (As : Matrix (Fin m_s) (Fin n_s) ℝ) {Qt : Matrix (Fin nt) (Fin nt) ℝ}
    {Qs : Matrix (Fin n_s) (Fin n_s) ℝ} (hQt : Qt.PosSemidef) (hQs : Qs.PosSemidef)
    {σm : ℝ} (hσm : 0 < σm) :
    let A : Matrix (Fin nt × Fin m_s) (Fin nt × Fin n_s) ℝ :=
      (1 : Matrix (Fin nt) (Fin nt) ℝ) ⊗ₖ As
    let Q : Matrix (Fin nt × Fin n_s) (Fin nt × Fin n_s) ℝ := Qt ⊗ₖ Qs
    let R : Matrix (Fin nt × Fin m_s) (Fin nt × Fin m_s) ℝ :=
      σm ^ 2 • (1 : Matrix (Fin nt × Fin m_s) (Fin nt × Fin m_s) ℝ)
    (A * Q * Aᵀ + R).PosDef := by
  dsimp only
  exact marginalCov_posDef ((1 : Matrix (Fin nt) (Fin nt) ℝ) ⊗ₖ As)
    (hQt.kronecker hQs) (Matrix.PosDef.one.smul (sq_pos_of_pos hσm))

/-- Positive definiteness of the simplified Kronecker marginal covariance matrix
`Qt ⊗ₖ (As * Qs * Asᵀ) + σm ^ 2 • I` for `0 < σm` and positive semidefinite `Qt`, `Qs`. -/
theorem dynamicMarginalCov_kronecker_posDef {nt m_s n_s : ℕ}
    (As : Matrix (Fin m_s) (Fin n_s) ℝ) {Qt : Matrix (Fin nt) (Fin nt) ℝ}
    {Qs : Matrix (Fin n_s) (Fin n_s) ℝ} (hQt : Qt.PosSemidef) (hQs : Qs.PosSemidef)
    {σm : ℝ} (hσm : 0 < σm) :
    (Qt ⊗ₖ (As * Qs * Asᵀ) +
      σm ^ 2 • (1 : Matrix (Fin nt × Fin m_s) (Fin nt × Fin m_s) ℝ)).PosDef := by
  rw [← dynamicMarginalCov_eq As Qt Qs σm]
  exact dynamicMarginalCov_posDef As hQt hQs hσm

/-- Dynamic spatiotemporal model with temporal Matérn ($\nu = 5/2$) and spatial Matérn
($\nu = 3/2$) covariance factors: the marginal covariance matrix `Ψ` is positive definite whenever
`0 < ell_t`, `0 < ell_s`, and `0 < σm`. -/
theorem dynamicMaternMarginalCov_posDef {nt m_s n_s d : ℕ}
    (As : Matrix (Fin m_s) (Fin n_s) ℝ)
    (t_pts : Fin nt → EuclideanSpace ℝ (Fin 1))
    (x_pts : Fin n_s → EuclideanSpace ℝ (Fin d))
    {σn ell_t ell_s σm : ℝ} (ht : 0 < ell_t) (hs : 0 < ell_s) (hσm : 0 < σm) :
    let Qt := maternCovMatrix 1 (5 / 2) ell_t t_pts
    let Qs := maternCovMatrix σn (3 / 2) ell_s x_pts
    let A := (1 : Matrix (Fin nt) (Fin nt) ℝ) ⊗ₖ As
    let R := σm ^ 2 • (1 : Matrix (Fin nt × Fin m_s) (Fin nt × Fin m_s) ℝ)
    (A * (Qt ⊗ₖ Qs) * Aᵀ + R).PosDef :=
  dynamicMarginalCov_posDef As
    (maternCovMatrix_posSemidef 1 (by norm_num) ht t_pts)
    (maternCovMatrix_posSemidef σn (by norm_num) hs x_pts)
    hσm

/-- Kronecker preconditioner factorization:
`(Ut * Mt * Utᵀ) ⊗ₖ (Us * Ms * Usᵀ) = (Ut ⊗ₖ Us) * (Mt ⊗ₖ Ms) * (Ut ⊗ₖ Us)ᵀ`. -/
theorem kronecker_precond_factorization {ιt κt ιs κs R : Type*}
    [Fintype κt] [Fintype κs] [CommSemiring R]
    (Ut : Matrix ιt κt R) (Mt : Matrix κt κt R)
    (Us : Matrix ιs κs R) (Ms : Matrix κs κs R) :
    (Ut * Mt * Utᵀ) ⊗ₖ (Us * Ms * Usᵀ) =
      (Ut ⊗ₖ Us) * (Mt ⊗ₖ Ms) * (Ut ⊗ₖ Us)ᵀ := by
  rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, Matrix.kroneckerMap_transpose]

/-- When `Mt` and `Ms` are positive semidefinite, the Kronecker preconditioner is positive
semidefinite. -/
theorem kronecker_precond_posSemidef {ιt κt ιs κs : Type*}
    [Finite ιt] [Fintype κt] [Finite ιs] [Fintype κs]
    (Ut : Matrix ιt κt ℝ) {Mt : Matrix κt κt ℝ}
    (Us : Matrix ιs κs ℝ) {Ms : Matrix κs κs ℝ}
    (hMt : Mt.PosSemidef) (hMs : Ms.PosSemidef) :
    ((Ut * Mt * Utᵀ) ⊗ₖ (Us * Ms * Usᵀ)).PosSemidef := by
  rw [kronecker_precond_factorization]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (hMt.kronecker hMs).mul_mul_conjTranspose_same (Ut ⊗ₖ Us)

end DynamicKronecker

/-! ### Chebyshev Parametric Kernel Low-Rank Approximation -/

section AppendixAChebyshev

/-- Affine map `φ_{[α, β]}(x) = ((β - α) / 2) * x + (α + β) / 2` sending `[-1, 1]` onto
`[α, β]`. -/
def affineIntervalMap (α β x : ℝ) : ℝ := ((β - α) / 2) * x + (α + β) / 2

/-- Definitional formula for `affineIntervalMap`. -/
theorem affineIntervalMap_def (α β x : ℝ) :
    affineIntervalMap α β x = ((β - α) / 2) * x + (α + β) / 2 := by rfl

/-- Left endpoint `-1` maps to `α` under `affineIntervalMap`. -/
@[simp, grind =]
theorem affineIntervalMap_neg_one (α β : ℝ) : affineIntervalMap α β (-1) = α := by
  rw [affineIntervalMap_def]; ring

/-- Right endpoint `1` maps to `β` under `affineIntervalMap`. -/
@[simp, grind =]
theorem affineIntervalMap_one (α β : ℝ) : affineIntervalMap α β 1 = β := by
  rw [affineIntervalMap_def]; ring

/-- If `α ≤ β` and `x ∈ [-1, 1]`, then `affineIntervalMap α β x ∈ [α, β]`. -/
theorem affineIntervalMap_mem_Icc {α β x : ℝ} (hαβ : α ≤ β) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    affineIntervalMap α β x ∈ Set.Icc α β := by
  rw [affineIntervalMap_def]
  constructor <;> nlinarith [hx.1, hx.2]

/-- Inverse affine map `φ_{[α, β]}⁻¹(y) = (2 * y - (α + β)) / (β - α)` sending `[α, β]` back to
`[-1, 1]`. -/
def affineIntervalInv (α β y : ℝ) : ℝ := (2 * y - (α + β)) / (β - α)

/-- Definitional formula for `affineIntervalInv`. -/
theorem affineIntervalInv_def (α β y : ℝ) :
    affineIntervalInv α β y = (2 * y - (α + β)) / (β - α) := by rfl

/-- Left inverse property `φ_{[α, β]}⁻¹(φ_{[α, β]}(x)) = x` whenever `α ≠ β`. -/
theorem affineIntervalInv_affineIntervalMap {α β : ℝ} (hαβ : α ≠ β) (x : ℝ) :
    affineIntervalInv α β (affineIntervalMap α β x) = x := by
  have hne : β - α ≠ 0 := sub_ne_zero.mpr hαβ.symm
  rw [affineIntervalInv_def, affineIntervalMap_def]
  field_simp [hne]
  ring

/-- Right inverse property `φ_{[α, β]}(φ_{[α, β]}⁻¹(y)) = y` whenever `α ≠ β`. -/
theorem affineIntervalMap_affineIntervalInv {α β : ℝ} (hαβ : α ≠ β) (y : ℝ) :
    affineIntervalMap α β (affineIntervalInv α β y) = y := by
  have hne : β - α ≠ 0 := sub_ne_zero.mpr hαβ.symm
  rw [affineIntervalMap_def, affineIntervalInv_def]
  field_simp [hne]
  ring

/-- If `α < β` and `y ∈ [α, β]`, then `affineIntervalInv α β y ∈ [-1, 1]`. -/
theorem affineIntervalInv_mem_Icc {α β y : ℝ} (hαβ : α < β) (hy : y ∈ Set.Icc α β) :
    affineIntervalInv α β y ∈ Set.Icc (-1 : ℝ) 1 := by
  have hpos : 0 < β - α := sub_pos.mpr hαβ
  rw [affineIntervalInv_def, Set.mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor <;> linarith [hy.1, hy.2]

/-- For `α < β`, `affineIntervalMap α β` is a bijection from `[-1, 1]` onto `[α, β]`. -/
theorem affineIntervalMap_bijOn {α β : ℝ} (hαβ : α < β) :
    Set.BijOn (affineIntervalMap α β) (Set.Icc (-1 : ℝ) 1) (Set.Icc α β) := by
  refine ⟨fun _ hx ↦ affineIntervalMap_mem_Icc hαβ.le hx, ?_, ?_⟩
  · intro x₁ _ x₂ _ h
    have h1 := congr_arg (affineIntervalInv α β) h
    rwa [affineIntervalInv_affineIntervalMap hαβ.ne,
      affineIntervalInv_affineIntervalMap hαβ.ne] at h1
  · intro y hy
    exact ⟨affineIntervalInv α β y, affineIntervalInv_mem_Icc hαβ hy,
      affineIntervalMap_affineIntervalInv hαβ.ne y⟩

/-- The `(p + 1)` Chebyshev interpolation nodes on `[α, β]`, obtained by mapping the roots of
`T_{p + 1}` (`Polynomial.Chebyshev.chebyshevZeroNode p`) via `affineIntervalMap α β`. -/
noncomputable def chebyshevIntervalNode (α β : ℝ) (p : ℕ) (t : Fin (p + 1)) : ℝ :=
  affineIntervalMap α β (chebyshevZeroNode p t)

/-- Definitional formula for `chebyshevIntervalNode`. -/
theorem chebyshevIntervalNode_def (α β : ℝ) (p : ℕ) (t : Fin (p + 1)) :
    chebyshevIntervalNode α β p t = affineIntervalMap α β (chebyshevZeroNode p t) := by rfl

/-- Every Chebyshev interpolation node on `[α, β]` lies in `[α, β]` when `α ≤ β`. -/
theorem chebyshevIntervalNode_mem_Icc {α β : ℝ} (hαβ : α ≤ β) (p : ℕ) (t : Fin (p + 1)) :
    chebyshevIntervalNode α β p t ∈ Set.Icc α β :=
  affineIntervalMap_mem_Icc hαβ (chebyshevZeroNode_mem_Icc p t)

/-- Pulling a Chebyshev node back along `affineIntervalInv` recovers `chebyshevZeroNode p t`. -/
theorem affineIntervalInv_chebyshevIntervalNode {α β : ℝ} (hαβ : α ≠ β) (p : ℕ)
    (t : Fin (p + 1)) :
    affineIntervalInv α β (chebyshevIntervalNode α β p t) = chebyshevZeroNode p t :=
  affineIntervalInv_affineIntervalMap hαβ (chebyshevZeroNode p t)

/-- For `α < β`, the `(p + 1)` Chebyshev nodes on `[α, β]` are pairwise distinct. -/
theorem injective_chebyshevIntervalNode {α β : ℝ} (hαβ : α < β) (p : ℕ) :
    Function.Injective (chebyshevIntervalNode α β p) := by
  intro a b h
  have hinv := congr_arg (affineIntervalInv α β) h
  rw [affineIntervalInv_chebyshevIntervalNode hαβ.ne,
    affineIntervalInv_chebyshevIntervalNode hαβ.ne] at hinv
  exact injective_chebyshevZeroNode p hinv

/-- Chebyshev interpolating kernel `φ_{[α, β]}(x, y)` on `[α, β]` with `p + 1` nodes. -/
noncomputable def chebyshevInterpKernel (α β : ℝ) (p : ℕ) (x y : ℝ) : ℝ :=
  (1 / (p + 1 : ℝ)) +
    (2 / (p + 1 : ℝ)) *
      ∑ j ∈ Finset.Icc 1 (p + 1),
        (Polynomial.Chebyshev.T ℝ j).eval (affineIntervalInv α β x) *
          (Polynomial.Chebyshev.T ℝ j).eval (affineIntervalInv α β y)

/-- Definitional formula for `chebyshevInterpKernel`. -/
theorem chebyshevInterpKernel_def (α β : ℝ) (p : ℕ) (x y : ℝ) :
    chebyshevInterpKernel α β p x y =
      (1 / (p + 1 : ℝ)) +
        (2 / (p + 1 : ℝ)) *
          ∑ j ∈ Finset.Icc 1 (p + 1),
            (Polynomial.Chebyshev.T ℝ j).eval (affineIntervalInv α β x) *
              (Polynomial.Chebyshev.T ℝ j).eval (affineIntervalInv α β y) := by rfl

/-- `chebyshevInterpKernel` is symmetric in `x` and `y`. -/
theorem chebyshevInterpKernel_symm (α β : ℝ) (p : ℕ) (x y : ℝ) :
    chebyshevInterpKernel α β p x y = chebyshevInterpKernel α β p y x := by
  rw [chebyshevInterpKernel_def, chebyshevInterpKernel_def]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma dirichlet_chebyshev_sum (p : ℕ) (k : ℤ) (α : ℝ)
    (hα : α = (k : ℝ) * Real.pi / (p + 1 : ℝ)) (hsin : Real.sin (α / 2) ≠ 0) :
    1 + 2 * ∑ j ∈ Finset.Icc 1 p, Real.cos ((j : ℝ) * α) = -((-1 : ℝ) ^ k) := by
  have hrange : 1 + 2 * ∑ j ∈ Finset.Icc 1 p, Real.cos ((j : ℝ) * α) =
      2 * ∑ j ∈ Finset.range (p + 1), Real.cos (α * (j : ℝ) + 0) - 1 := by
    have hsplit : ∑ j ∈ Finset.range (p + 1), Real.cos (α * (j : ℝ) + 0) =
        1 + ∑ j ∈ Finset.Icc 1 p, Real.cos ((j : ℝ) * α) := by
      rw [Finset.sum_range_succ', Nat.cast_zero, mul_zero, add_zero, Real.cos_zero]
      have hIcc : ∑ j ∈ Finset.Icc 1 p, Real.cos ((j : ℝ) * α) =
          ∑ j ∈ Finset.range p, Real.cos (α * ((j + 1 : ℕ) : ℝ) + 0) := by
        rw [show Finset.Icc 1 p = Finset.Ico 1 (p + 1) from rfl, Finset.sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.add_comm 1 j, mul_comm α]
      rw [hIcc, add_comm]
    rw [hsplit]
    ring
  rw [hrange]
  apply mul_left_cancel₀ hsin
  have hsum := Real.sin_mul_sum_cos (p + 1) α 0
  have hprod : 2 * (Real.sin (((p + 1 : ℕ) : ℝ) * α / 2) *
      Real.cos ((((p + 1 : ℕ) : ℝ) - 1) * α / 2 + 0)) =
      Real.sin (((2 * p + 1 : ℕ) : ℝ) * α / 2) + Real.sin (α / 2) := by
    have hadd := Real.sin_add_sin (((2 * p + 1 : ℕ) : ℝ) * α / 2) (α / 2)
    have h1 : (((2 * p + 1 : ℕ) : ℝ) * α / 2 + α / 2) / 2 =
        ((p + 1 : ℕ) : ℝ) * α / 2 := by
      push_cast; ring
    have h2 : (((2 * p + 1 : ℕ) : ℝ) * α / 2 - α / 2) / 2 =
        (((p + 1 : ℕ) : ℝ) - 1) * α / 2 + 0 := by
      push_cast; ring
    rw [h1, h2] at hadd
    linarith
  have hang : ((2 * p + 1 : ℕ) : ℝ) * α / 2 =
      -(α / 2) + (k : ℝ) * Real.pi := by
    rw [hα]
    have hp1 : (p + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hp1]
    ring
  have hsin_end : Real.sin (((2 * p + 1 : ℕ) : ℝ) * α / 2) =
      -((-1 : ℝ) ^ k) * Real.sin (α / 2) := by
    rw [hang, Real.sin_add_int_mul_pi, Real.sin_neg]
    ring
  calc Real.sin (α / 2) *
        (2 * ∑ j ∈ Finset.range (p + 1), Real.cos (α * (j : ℝ) + 0) - 1)
      = 2 * (Real.sin (α / 2) * ∑ j ∈ Finset.range (p + 1), Real.cos (α * (j : ℝ) + 0)) -
          Real.sin (α / 2) := by ring
    _ = 2 * (Real.sin (((p + 1 : ℕ) : ℝ) * α / 2) *
          Real.cos ((((p + 1 : ℕ) : ℝ) - 1) * α / 2 + 0)) - Real.sin (α / 2) := by rw [hsum]
    _ = Real.sin (((2 * p + 1 : ℕ) : ℝ) * α / 2) := by linarith
    _ = Real.sin (α / 2) * -((-1 : ℝ) ^ k) := by rw [hsin_end]; ring

/-- **Lagrange cardinal / discrete orthogonality property** at the Chebyshev interpolation nodes on
`[α, β]` (`α < β`): `φ_{[α, β]}(η_a, η_b) = δ_{ab}` for all `a, b : Fin (p + 1)`. -/
theorem chebyshevInterpKernel_cardinal {α β : ℝ} (hαβ : α < β) (p : ℕ) (a b : Fin (p + 1)) :
    chebyshevInterpKernel α β p (chebyshevIntervalNode α β p a)
        (chebyshevIntervalNode α β p b) =
      if a = b then 1 else 0 := by
  have hp1_pos : (0 : ℝ) < (p + 1 : ℝ) := by positivity
  rw [chebyshevInterpKernel_def, affineIntervalInv_chebyshevIntervalNode hαβ.ne,
    affineIntervalInv_chebyshevIntervalNode hαβ.ne]
  have hsplit_top :
      ∑ j ∈ Finset.Icc 1 (p + 1),
        (Polynomial.Chebyshev.T ℝ j).eval (chebyshevZeroNode p a) *
          (Polynomial.Chebyshev.T ℝ j).eval (chebyshevZeroNode p b) =
      ∑ j ∈ Finset.Icc 1 p,
        (Polynomial.Chebyshev.T ℝ j).eval (chebyshevZeroNode p a) *
          (Polynomial.Chebyshev.T ℝ j).eval (chebyshevZeroNode p b) := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ p + 1)]
    push_cast
    rw [eval_T_chebyshevZeroNode, zero_mul, add_zero]
  rw [hsplit_top]
  let θa : ℝ := ((2 * (a : ℕ) + 1 : ℝ) * Real.pi) / (2 * (p + 1 : ℝ))
  let θb : ℝ := ((2 * (b : ℕ) + 1 : ℝ) * Real.pi) / (2 * (p + 1 : ℝ))
  have hsum_cos :
      1 + 2 * ∑ j ∈ Finset.Icc 1 p,
          (Polynomial.Chebyshev.T ℝ j).eval (chebyshevZeroNode p a) *
            (Polynomial.Chebyshev.T ℝ j).eval (chebyshevZeroNode p b) =
        ((1 + 2 * ∑ j ∈ Finset.Icc 1 p, Real.cos ((j : ℝ) * (θa - θb))) +
          (1 + 2 * ∑ j ∈ Finset.Icc 1 p, Real.cos ((j : ℝ) * (θa + θb)))) / 2 := by
    have hprod_cos : ∀ j : ℕ,
        2 * ((Polynomial.Chebyshev.T ℝ j).eval (chebyshevZeroNode p a) *
          (Polynomial.Chebyshev.T ℝ j).eval (chebyshevZeroNode p b)) =
          Real.cos ((j : ℝ) * (θa - θb)) + Real.cos ((j : ℝ) * (θa + θb)) := fun j ↦ by
      rw [chebyshevZeroNode_def, chebyshevZeroNode_def, T_real_cos, T_real_cos, Int.cast_natCast]
      have hcc := Real.cos_add_cos ((j : ℝ) * (θa + θb)) ((j : ℝ) * (θa - θb))
      have h1 : ((j : ℝ) * (θa + θb) + (j : ℝ) * (θa - θb)) / 2 = (j : ℝ) * θa := by ring
      have h2 : ((j : ℝ) * (θa + θb) - (j : ℝ) * (θa - θb)) / 2 = (j : ℝ) * θb := by ring
      rw [h1, h2] at hcc
      dsimp only [θa, θb] at hcc ⊢
      linarith
    rw [Finset.mul_sum]
    simp_rw [hprod_cos, Finset.sum_add_distrib]
    ring
  have hadd_ang : θa + θb = (((a : ℤ) + (b : ℤ) + 1 : ℤ) : ℝ) * Real.pi / (p + 1 : ℝ) := by
    dsimp only [θa, θb]
    push_cast
    field_simp [hp1_pos.ne']
    ring
  have hsin_add : Real.sin ((θa + θb) / 2) ≠ 0 := by
    have hpos : 0 < (θa + θb) / 2 := by
      rw [hadd_ang]
      have hk_pos : (0 : ℝ) < ((a : ℤ) + (b : ℤ) + 1 : ℤ) := by
        have : (1 : ℤ) ≤ (a : ℤ) + (b : ℤ) + 1 := by omega
        exact_mod_cast this
      positivity
    have hlt : (θa + θb) / 2 < Real.pi := by
      rw [hadd_ang, div_div, div_lt_iff₀ (by positivity)]
      have hk_lt : (((a : ℤ) + (b : ℤ) + 1 : ℤ) : ℝ) < 2 * (p + 1 : ℝ) := by
        have ha_lt : a.1 ≤ p := Nat.lt_succ_iff.mp a.isLt
        have hb_lt : b.1 ≤ p := Nat.lt_succ_iff.mp b.isLt
        have : (a : ℤ) + (b : ℤ) + 1 < 2 * ((p + 1 : ℕ) : ℤ) := by omega
        exact_mod_cast this
      nlinarith [Real.pi_pos]
    exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
  have hsum_add : 1 + 2 * ∑ j ∈ Finset.Icc 1 p, Real.cos ((j : ℝ) * (θa + θb)) =
      (-1 : ℝ) ^ ((a : ℤ) + (b : ℤ)) := by
    rw [dirichlet_chebyshev_sum p ((a : ℤ) + (b : ℤ) + 1) (θa + θb) hadd_ang hsin_add,
      zpow_add₀ (by norm_num), zpow_one]
    ring
  have hkern_eq :
      (1 / (p + 1 : ℝ)) + (2 / (p + 1 : ℝ)) *
          ∑ j ∈ Finset.Icc 1 p,
            (Polynomial.Chebyshev.T ℝ j).eval (chebyshevZeroNode p a) *
              (Polynomial.Chebyshev.T ℝ j).eval (chebyshevZeroNode p b) =
        ((1 + 2 * ∑ j ∈ Finset.Icc 1 p, Real.cos ((j : ℝ) * (θa - θb))) +
          (-1 : ℝ) ^ ((a : ℤ) + (b : ℤ))) / (2 * (p + 1 : ℝ)) := by
    have hnum : 1 + 2 * ∑ j ∈ Finset.Icc 1 p,
          (Polynomial.Chebyshev.T ℝ j).eval (chebyshevZeroNode p a) *
            (Polynomial.Chebyshev.T ℝ j).eval (chebyshevZeroNode p b) =
        ((1 + 2 * ∑ j ∈ Finset.Icc 1 p, Real.cos ((j : ℝ) * (θa - θb))) +
          (-1 : ℝ) ^ ((a : ℤ) + (b : ℤ))) / 2 := by
      rw [hsum_cos, hsum_add]
    calc (1 / (p + 1 : ℝ)) + (2 / (p + 1 : ℝ)) *
          ∑ j ∈ Finset.Icc 1 p,
            (Polynomial.Chebyshev.T ℝ j).eval (chebyshevZeroNode p a) *
              (Polynomial.Chebyshev.T ℝ j).eval (chebyshevZeroNode p b)
        = (1 + 2 * ∑ j ∈ Finset.Icc 1 p,
            (Polynomial.Chebyshev.T ℝ j).eval (chebyshevZeroNode p a) *
              (Polynomial.Chebyshev.T ℝ j).eval (chebyshevZeroNode p b)) / (p + 1 : ℝ) := by
          ring
      _ = (((1 + 2 * ∑ j ∈ Finset.Icc 1 p, Real.cos ((j : ℝ) * (θa - θb))) +
            (-1 : ℝ) ^ ((a : ℤ) + (b : ℤ))) / 2) / (p + 1 : ℝ) := by rw [hnum]
      _ = ((1 + 2 * ∑ j ∈ Finset.Icc 1 p, Real.cos ((j : ℝ) * (θa - θb))) +
            (-1 : ℝ) ^ ((a : ℤ) + (b : ℤ))) / (2 * (p + 1 : ℝ)) := div_div _ _ _
  rw [hkern_eq]
  split_ifs with hab
  · subst hab
    have heven : (-1 : ℝ) ^ ((a : ℤ) + (a : ℤ)) = 1 := by
      rw [show (a : ℤ) + (a : ℤ) = 2 * (a : ℤ) by ring, zpow_mul, zpow_two, neg_one_mul,
        neg_neg, one_zpow]
    have hsum_zero : ∑ j ∈ Finset.Icc 1 p, Real.cos ((j : ℝ) * (θa - θa)) = p := by
      simp [sub_self, Real.cos_zero]
    rw [hsum_zero, heven]
    field_simp [hp1_pos.ne']
    ring
  · have hsub_ang : θa - θb = (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * Real.pi / (p + 1 : ℝ) := by
      dsimp only [θa, θb]
      push_cast
      field_simp [hp1_pos.ne']
      ring
    have hab_val : (a : ℤ) ≠ (b : ℤ) := fun h ↦ hab (Fin.ext (by omega))
    have hsin_sub : Real.sin ((θa - θb) / 2) ≠ 0 := by
      have ha_lt : a.1 ≤ p := Nat.lt_succ_iff.mp a.isLt
      have hb_lt : b.1 ≤ p := Nat.lt_succ_iff.mp b.isLt
      rcases lt_or_gt_of_ne hab_val with hlt | hgt
      · have hneg : (θa - θb) / 2 < 0 := by
          rw [hsub_ang]
          have hm : (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) < 0 := by exact_mod_cast sub_neg.mpr hlt
          have hmul : (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * Real.pi < 0 :=
            mul_neg_of_neg_of_pos hm Real.pi_pos
          exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos hmul hp1_pos) zero_lt_two
        have hpos : 0 < -((θa - θb) / 2) := neg_pos.mpr hneg
        have hlt_pi : -((θa - θb) / 2) < Real.pi := by
          have heq_neg : -((θa - θb) / 2) =
              (-(((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * Real.pi) / (2 * (p + 1 : ℝ)) := by
            rw [hsub_ang]; field_simp [hp1_pos.ne']
          rw [heq_neg, div_lt_iff₀ (by positivity)]
          have hm : -((a : ℤ) - (b : ℤ)) < 2 * ((p + 1 : ℕ) : ℤ) := by omega
          have hmR : -(((a : ℤ) - (b : ℤ) : ℤ) : ℝ) < 2 * (p + 1 : ℝ) := by exact_mod_cast hm
          nlinarith [Real.pi_pos]
        have hs := (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi).ne'
        rwa [Real.sin_neg, neg_ne_zero] at hs
      · have hpos : 0 < (θa - θb) / 2 := by
          rw [hsub_ang]
          have hm : (0 : ℝ) < (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) := by exact_mod_cast sub_pos.mpr hgt
          positivity
        have hlt_pi : (θa - θb) / 2 < Real.pi := by
          have heq_pos : (θa - θb) / 2 =
              ((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * Real.pi) / (2 * (p + 1 : ℝ)) := by
            rw [hsub_ang]; field_simp [hp1_pos.ne']
          rw [heq_pos, div_lt_iff₀ (by positivity)]
          have hm : (a : ℤ) - (b : ℤ) < 2 * ((p + 1 : ℕ) : ℤ) := by omega
          have hmR : (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) < 2 * (p + 1 : ℝ) := by exact_mod_cast hm
          nlinarith [Real.pi_pos]
        exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi).ne'
    have hsum_sub := dirichlet_chebyshev_sum p ((a : ℤ) - (b : ℤ)) (θa - θb) hsub_ang hsin_sub
    have hsign : (-1 : ℝ) ^ ((a : ℤ) - (b : ℤ)) = (-1 : ℝ) ^ ((a : ℤ) + (b : ℤ)) := by
      rw [show (a : ℤ) - (b : ℤ) = (a : ℤ) + (b : ℤ) + 2 * (-(b : ℤ)) by ring,
        zpow_add₀ (by norm_num), zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow, mul_one]
    rw [hsum_sub, hsign, neg_add_cancel, zero_div]

/-- Coordinate factor matrix `U_j` of size `n × (p + 1)` with entries
`[U_j]_{i, t} = φ_{[α_j, β_j]}(η_t^{(j)}, [x_i]_j)`. -/
noncomputable def chebyshevFactorMatrix {d n : ℕ} (α β : Fin d → ℝ) (p : ℕ)
    (x : Fin n → Fin d → ℝ) (j : Fin d) : Matrix (Fin n) (Fin (p + 1)) ℝ :=
  Matrix.of fun i t ↦
    chebyshevInterpKernel (α j) (β j) p (chebyshevIntervalNode (α j) (β j) p t) (x i j)

/-- Definitional formula for `chebyshevFactorMatrix`. -/
theorem chebyshevFactorMatrix_def {d n : ℕ} (α β : Fin d → ℝ) (p : ℕ)
    (x : Fin n → Fin d → ℝ) (j : Fin d) :
    chebyshevFactorMatrix α β p x j =
      Matrix.of fun i t ↦
        chebyshevInterpKernel (α j) (β j) p
          (chebyshevIntervalNode (α j) (β j) p t) (x i j) := by rfl

/-- Entrywise formula for `chebyshevFactorMatrix`. -/
@[simp, grind =]
theorem chebyshevFactorMatrix_apply {d n : ℕ} (α β : Fin d → ℝ) (p : ℕ)
    (x : Fin n → Fin d → ℝ) (j : Fin d) (i : Fin n) (t : Fin (p + 1)) :
    chebyshevFactorMatrix α β p x j i t =
      chebyshevInterpKernel (α j) (β j) p
        (chebyshevIntervalNode (α j) (β j) p t) (x i j) := by rfl

/-- Face-splitting (row-wise Kronecker) product across `d` factor matrices
`U j : Matrix ι κ R`, indexed by row `i : ι` and multi-index `t : Fin d → κ`. -/
def faceSplittingProd {d : ℕ} {ι κ R : Type*} [CommMonoid R]
    (U : Fin d → Matrix ι κ R) : Matrix ι (Fin d → κ) R :=
  Matrix.of fun i t ↦ ∏ j : Fin d, U j i (t j)

/-- Definitional formula for `faceSplittingProd`. -/
theorem faceSplittingProd_def {d : ℕ} {ι κ R : Type*} [CommMonoid R]
    (U : Fin d → Matrix ι κ R) :
    faceSplittingProd U = Matrix.of fun i t ↦ ∏ j : Fin d, U j i (t j) := by rfl

/-- Entrywise formula for `faceSplittingProd`. -/
@[simp, grind =]
theorem faceSplittingProd_apply {d : ℕ} {ι κ R : Type*} [CommMonoid R]
    (U : Fin d → Matrix ι κ R) (i : ι) (t : Fin d → κ) :
    faceSplittingProd U i t = ∏ j : Fin d, U j i (t j) := by rfl

/-- Parameter interpolating vector `q_k(θ_k) ∈ ℝ^{p + 1}` with entries
`φ_{[αp_k, βp_k]}(η_c^{(d+k)}, θ_k)`. -/
noncomputable def paramChebyshevVec {K : ℕ} (αp βp : Fin K → ℝ) (p : ℕ)
    (θ : Fin K → ℝ) (k : Fin K) (c : Fin (p + 1)) : ℝ :=
  chebyshevInterpKernel (αp k) (βp k) p
    (chebyshevIntervalNode (αp k) (βp k) p c) (θ k)

/-- Definitional formula for `paramChebyshevVec`. -/
theorem paramChebyshevVec_def {K : ℕ} (αp βp : Fin K → ℝ) (p : ℕ)
    (θ : Fin K → ℝ) (k : Fin K) (c : Fin (p + 1)) :
    paramChebyshevVec αp βp p θ k c =
      chebyshevInterpKernel (αp k) (βp k) p
        (chebyshevIntervalNode (αp k) (βp k) p c) (θ k) := by rfl

/-- When `θ k` equals the `c₀`-th Chebyshev node on `[αp k, βp k]` (`αp k < βp k`),
`paramChebyshevVec` evaluates to the Kronecker delta `δ_{c, c₀}`. -/
theorem paramChebyshevVec_at_node {K : ℕ} {αp βp : Fin K → ℝ} (hαβp : ∀ k, αp k < βp k)
    (p : ℕ) (θ : Fin K → ℝ) {k : Fin K} {c₀ : Fin (p + 1)}
    (hθk : θ k = chebyshevIntervalNode (αp k) (βp k) p c₀) (c : Fin (p + 1)) :
    paramChebyshevVec αp βp p θ k c = if c = c₀ then 1 else 0 := by
  rw [paramChebyshevVec_def, hθk, chebyshevInterpKernel_cardinal (hαβp k)]

/-- Parametric kernel tensor `M_tensor` of size `(p + 1)^{2d + K}` evaluated at spatial row
multi-index `t : Fin d → Fin (p + 1)`, parameter multi-index `s : Fin K → Fin (p + 1)`, and
spatial column multi-index `t' : Fin d → Fin (p + 1)`. -/
noncomputable def paramKernelTensor {d K : ℕ} (α β : Fin d → ℝ) (αp βp : Fin K → ℝ)
    (p : ℕ) (κ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin K → ℝ) → ℝ)
    (t : Fin d → Fin (p + 1)) (s : Fin K → Fin (p + 1)) (t' : Fin d → Fin (p + 1)) : ℝ :=
  κ (fun j ↦ chebyshevIntervalNode (α j) (β j) p (t j))
    (fun j ↦ chebyshevIntervalNode (α j) (β j) p (t' j))
    (fun k ↦ chebyshevIntervalNode (αp k) (βp k) p (s k))

/-- Definitional formula for `paramKernelTensor`. -/
theorem paramKernelTensor_def {d K : ℕ} (α β : Fin d → ℝ) (αp βp : Fin K → ℝ)
    (p : ℕ) (κ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin K → ℝ) → ℝ)
    (t : Fin d → Fin (p + 1)) (s : Fin K → Fin (p + 1)) (t' : Fin d → Fin (p + 1)) :
    paramKernelTensor α β αp βp p κ t s t' =
      κ (fun j ↦ chebyshevIntervalNode (α j) (β j) p (t j))
        (fun j ↦ chebyshevIntervalNode (α j) (β j) p (t' j))
        (fun k ↦ chebyshevIntervalNode (αp k) (βp k) p (s k)) := by rfl

/-- Mode-contracted and unfolded core matrix `M(θ) = M_F^{(d)}(θ)` of size
`(p + 1)^d × (p + 1)^d` obtained by contracting `paramKernelTensor` along all `K` parameter
modes with `paramChebyshevVec`. -/
noncomputable def paramLowRankMiddle {d K : ℕ} (α β : Fin d → ℝ) (αp βp : Fin K → ℝ)
    (p : ℕ) (θ : Fin K → ℝ) (κ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin K → ℝ) → ℝ) :
    Matrix (Fin d → Fin (p + 1)) (Fin d → Fin (p + 1)) ℝ :=
  Matrix.of fun t t' ↦
    ∑ s : Fin K → Fin (p + 1),
      paramKernelTensor α β αp βp p κ t s t' *
        ∏ k : Fin K, paramChebyshevVec αp βp p θ k (s k)

/-- Definitional formula for `paramLowRankMiddle`. -/
theorem paramLowRankMiddle_def {d K : ℕ} (α β : Fin d → ℝ) (αp βp : Fin K → ℝ)
    (p : ℕ) (θ : Fin K → ℝ) (κ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin K → ℝ) → ℝ) :
    paramLowRankMiddle α β αp βp p θ κ =
      Matrix.of fun t t' ↦
        ∑ s : Fin K → Fin (p + 1),
          paramKernelTensor α β αp βp p κ t s t' *
            ∏ k : Fin K, paramChebyshevVec αp βp p θ k (s k) := by rfl

/-- Entrywise formula for `paramLowRankMiddle`. -/
@[simp, grind =]
theorem paramLowRankMiddle_apply {d K : ℕ} (α β : Fin d → ℝ) (αp βp : Fin K → ℝ)
    (p : ℕ) (θ : Fin K → ℝ) (κ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin K → ℝ) → ℝ)
    (t t' : Fin d → Fin (p + 1)) :
    paramLowRankMiddle α β αp βp p θ κ t t' =
      ∑ s : Fin K → Fin (p + 1),
        paramKernelTensor α β αp βp p κ t s t' *
          ∏ k : Fin K, paramChebyshevVec αp βp p θ k (s k) := by rfl

/-- Parametric kernel low-rank approximation `U * M(θ) * Uᵀ`. -/
noncomputable def paramLowRankApprox {d K n : ℕ} (α β : Fin d → ℝ) (αp βp : Fin K → ℝ)
    (p : ℕ) (x : Fin n → Fin d → ℝ) (θ : Fin K → ℝ)
    (κ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin K → ℝ) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let U := faceSplittingProd (chebyshevFactorMatrix α β p x)
  U * paramLowRankMiddle α β αp βp p θ κ * Uᵀ

/-- Definitional formula for `paramLowRankApprox`. -/
theorem paramLowRankApprox_def {d K n : ℕ} (α β : Fin d → ℝ) (αp βp : Fin K → ℝ)
    (p : ℕ) (x : Fin n → Fin d → ℝ) (θ : Fin K → ℝ)
    (κ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin K → ℝ) → ℝ) :
    paramLowRankApprox α β αp βp p x θ κ =
      faceSplittingProd (chebyshevFactorMatrix α β p x) *
        paramLowRankMiddle α β αp βp p θ κ *
        (faceSplittingProd (chebyshevFactorMatrix α β p x))ᵀ := by rfl

/-- If the kernel `κ` is symmetric in its spatial arguments (`∀ x y θ, κ x y θ = κ y x θ`), then
the mode-contracted core matrix `M(θ)` is symmetric for **every** parameter vector `θ`. -/
theorem paramLowRankMiddle_isSymm {d K : ℕ} (α β : Fin d → ℝ) (αp βp : Fin K → ℝ)
    (p : ℕ) (θ : Fin K → ℝ) (κ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin K → ℝ) → ℝ)
    (hκ : ∀ x y θ', κ x y θ' = κ y x θ') :
    (paramLowRankMiddle α β αp βp p θ κ).IsSymm := by
  ext t t'
  simp only [Matrix.transpose_apply, paramLowRankMiddle_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [paramKernelTensor_def, paramKernelTensor_def, hκ]

/-- Symmetry of the full parametric low-rank approximation `U * M(θ) * Uᵀ` for every `θ`
whenever `κ` is symmetric in its spatial arguments. -/
theorem paramLowRankApprox_isSymm {d K n : ℕ} (α β : Fin d → ℝ) (αp βp : Fin K → ℝ)
    (p : ℕ) (x : Fin n → Fin d → ℝ) (θ : Fin K → ℝ)
    (κ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin K → ℝ) → ℝ)
    (hκ : ∀ y₁ y₂ θ', κ y₁ y₂ θ' = κ y₂ y₁ θ') :
    (paramLowRankApprox α β αp βp p x θ κ).IsSymm := by
  rw [paramLowRankApprox_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (paramLowRankMiddle_isSymm α β αp βp p θ κ hκ).eq,
    Matrix.mul_assoc]

private lemma prod_ite_eq_delta {ι : Type*} [Fintype ι] {κ : Type*}
    [DecidableEq κ] (t a : ι → κ) [Decidable (t = a)] :
    (∏ j : ι, if t j = a j then (1 : ℝ) else 0) = if t = a then 1 else 0 := by
  by_cases h : t = a
  · subst h
    simp
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right_iff.mpr fun hc ↦ (hj₀ hc).elim)

/-- **Exact reproduction on Chebyshev interpolation grids**: whenever spatial points `x i`,
`x i'` and parameter vector `θ` lie on the Chebyshev interpolation nodes defined by multi-indices
`a, b : Fin d → Fin (p + 1)` and `c : Fin K → Fin (p + 1)`, the parametric approximation
`(U * M(θ) * Uᵀ)_{i, i'}` recovers `κ (x i) (x i') θ` exactly. -/
theorem paramLowRankApprox_exact_on_chebyshevGrid {d K n : ℕ}
    {α β : Fin d → ℝ} {αp βp : Fin K → ℝ}
    (hαβ : ∀ j, α j < β j) (hαβp : ∀ k, αp k < βp k) (p : ℕ)
    (x : Fin n → Fin d → ℝ) (θ : Fin K → ℝ)
    (κ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin K → ℝ) → ℝ)
    {i i' : Fin n} (a b : Fin d → Fin (p + 1)) (c : Fin K → Fin (p + 1))
    (hxi : x i = fun j ↦ chebyshevIntervalNode (α j) (β j) p (a j))
    (hxi' : x i' = fun j ↦ chebyshevIntervalNode (α j) (β j) p (b j))
    (hθ : θ = fun k ↦ chebyshevIntervalNode (αp k) (βp k) p (c k)) :
    paramLowRankApprox α β αp βp p x θ κ i i' = κ (x i) (x i') θ := by
  classical
  let U := faceSplittingProd (chebyshevFactorMatrix α β p x)
  have hUi : ∀ t : Fin d → Fin (p + 1), U i t = if t = a then 1 else 0 := fun t ↦ by
    dsimp only [U]
    rw [faceSplittingProd_apply]
    have hfac : ∀ j : Fin d,
        chebyshevFactorMatrix α β p x j i (t j) = if t j = a j then 1 else 0 := fun j ↦ by
      rw [chebyshevFactorMatrix_apply, hxi]
      exact chebyshevInterpKernel_cardinal (hαβ j) p (t j) (a j)
    simp_rw [hfac]
    exact prod_ite_eq_delta t a
  have hUi' : ∀ t' : Fin d → Fin (p + 1), U i' t' = if t' = b then 1 else 0 := fun t' ↦ by
    dsimp only [U]
    rw [faceSplittingProd_apply]
    have hfac : ∀ j : Fin d,
        chebyshevFactorMatrix α β p x j i' (t' j) = if t' j = b j then 1 else 0 := fun j ↦ by
      rw [chebyshevFactorMatrix_apply, hxi']
      exact chebyshevInterpKernel_cardinal (hαβ j) p (t' j) (b j)
    simp_rw [hfac]
    exact prod_ite_eq_delta t' b
  have hq : ∀ s : Fin K → Fin (p + 1),
      (∏ k : Fin K, paramChebyshevVec αp βp p θ k (s k)) = if s = c then 1 else 0 := fun s ↦ by
    have hfac : ∀ k : Fin K,
        paramChebyshevVec αp βp p θ k (s k) = if s k = c k then 1 else 0 := fun k ↦ by
      exact paramChebyshevVec_at_node hαβp p θ (congr_fun hθ k) (s k)
    simp_rw [hfac]
    exact prod_ite_eq_delta s c
  have hM : paramLowRankMiddle α β αp βp p θ κ a b =
      paramKernelTensor α β αp βp p κ a c b := by
    rw [paramLowRankMiddle_apply]
    simp_rw [hq]
    simp
  rw [paramLowRankApprox_def]
  change (U * paramLowRankMiddle α β αp βp p θ κ * Uᵀ) i i' = κ (x i) (x i') θ
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hUi, hUi']
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [hM, paramKernelTensor_def, hxi, hxi', hθ]

/-! ### Non-Vacuity Witnesses (`d = 2, K = 1, p = 1`) -/

/-- Concrete non-vacuity witness of `maternCovMatrix_posDef` and `dynamicMaternPriorCov_posDef`
for distinct temporal nodes in `ℝ¹` and distinct spatial nodes in `ℝ²`. -/
theorem witnessDynamicMaternPrior_posDef :
    let t_pts : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ WithLp.toLp 2 fun _ ↦ (i.1 : ℝ)
    let x_pts : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ WithLp.toLp 2 fun j ↦ if j = 0 then (i.1 : ℝ) else 0
    (maternCovMatrix 1 (5 / 2) 1 t_pts).PosDef ∧
      (maternCovMatrix 1 (5 / 2) 1 t_pts ⊗ₖ
        maternCovMatrix 2 (3 / 2) 1 x_pts).PosDef := by
  dsimp only
  have ht_inj : Function.Injective
      (fun i : Fin 2 ↦ (WithLp.toLp 2 fun _ : Fin 1 ↦ (i.1 : ℝ))) := by
    intro a b h
    have h0 := congr_fun (WithLp.toLp_injective 2 h) 0
    exact Fin.ext (Nat.cast_injective h0)
  have hx_inj : Function.Injective
      (fun i : Fin 2 ↦ (WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then (i.1 : ℝ) else 0)) := by
    intro a b h
    have h0 := congr_fun (WithLp.toLp_injective 2 h) 0
    simp only [↓reduceIte] at h0
    exact Fin.ext (Nat.cast_injective h0)
  exact ⟨maternCovMatrix_posDef one_ne_zero (by norm_num) one_pos ht_inj,
    dynamicMaternPriorCov_posDef ht_inj hx_inj two_ne_zero one_pos one_pos⟩

/-- Concrete witness of `chebyshevInterpKernel_cardinal` for `p = 1` (two Chebyshev nodes) on
`[0, 1]`. -/
theorem witnessCardinal_eq (a b : Fin 2) :
    chebyshevInterpKernel 0 1 1 (chebyshevIntervalNode 0 1 1 a)
        (chebyshevIntervalNode 0 1 1 b) =
      if a = b then 1 else 0 :=
  chebyshevInterpKernel_cardinal (by norm_num) 1 a b

/-- Concrete non-vacuity witness (`d = 2, K = 1, p = 1`, two Chebyshev nodes per axis on
`[0, 1]^2 × [1, 2]`): verifies symmetry of `M(θ)` and exact grid reproduction of the parametric
Matérn-style exponential kernel `κ(x, y; θ) = θ₀ * exp(-‖x - y‖)`. -/
theorem witnessExactGrid_eq (i i' : Fin 2) :
    let α : Fin 2 → ℝ := fun _ ↦ 0
    let β : Fin 2 → ℝ := fun _ ↦ 1
    let αp : Fin 1 → ℝ := fun _ ↦ 1
    let βp : Fin 1 → ℝ := fun _ ↦ 2
    let idx : Fin 2 → Fin 2 → Fin 2 := fun row j ↦ if j = 0 then row else 0
    let x : Fin 2 → Fin 2 → ℝ :=
      fun row j ↦ chebyshevIntervalNode (α j) (β j) 1 (idx row j)
    let c : Fin 1 → Fin 2 := fun _ ↦ 0
    let θ : Fin 1 → ℝ := fun k ↦ chebyshevIntervalNode (αp k) (βp k) 1 (c k)
    let κ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ :=
      fun u v pvec ↦ pvec 0 * Real.exp (-‖WithLp.toLp 2 u - WithLp.toLp 2 v‖)
    (paramLowRankMiddle α β αp βp 1 θ κ).IsSymm ∧
      paramLowRankApprox α β αp βp 1 x θ κ i i' = κ (x i) (x i') θ := by
  dsimp only
  refine ⟨paramLowRankMiddle_isSymm _ _ _ _ 1 _ _ fun u v pvec ↦ ?_, ?_⟩
  · rw [norm_sub_rev]
  · exact paramLowRankApprox_exact_on_chebyshevGrid
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) 1 _ _ _
      (fun j ↦ if j = 0 then i else 0) (fun j ↦ if j = 0 then i' else 0) (fun _ ↦ 0)
      rfl rfl rfl

end AppendixAChebyshev

end Papers.arxiv_2412_02773

end
