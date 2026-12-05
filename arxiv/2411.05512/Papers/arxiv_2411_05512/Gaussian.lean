module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismihan Bayramoglu, Pelin Ersin, "The
   multivariate local dependence function", arXiv:2411.05512 (arXiv:2411.05512v1),
   https://arxiv.org/abs/2411.05512. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.OddMoments

/-!
# Multivariate Gaussian Densities, Conditional Means, and Equicorrelated Moments

This module formalizes under standard Lean axioms the trivariate and $n$-variate Gaussian
density, conditional-expectation, covariance, and mixed-moment infrastructure underlying the
three-variate normal calculations and high-dimensional examples of Bayramoglu and Ersin,
*The multivariate local dependence function* (`arXiv:2411.05512v1`).

## Main declarations

* `Papers.«arxiv-2411.05512».trivCofactor11`, `Papers.«arxiv-2411.05512».trivCofactor22`,
  `Papers.«arxiv-2411.05512».trivCofactor33`, `Papers.«arxiv-2411.05512».trivCofactor12`,
  `Papers.«arxiv-2411.05512».trivCofactor13`, `Papers.«arxiv-2411.05512».trivCofactor23`,
  `Papers.«arxiv-2411.05512».trivCofactorMatrix`: symmetric $3 \times 3$ cofactor formulas,
  Sarrus determinant identity (`det_eq_sarrus_of_isSymm`), adjugate product identity
  (`mul_trivCofactorMatrix_of_isSymm`), and inverse formula
  (`inv_eq_inv_det_smul_trivCofactorMatrix`).
* `Papers.«arxiv-2411.05512».trivOpenFormPDFReal` and
  `Papers.«arxiv-2411.05512».multivariateGaussianPDFReal_eq_trivOpenFormPDFReal`: the open-form
  trivariate normal probability density function and its equivalence with
  `TauCeti.Probability.multivariateGaussianPDFReal` for positive-definite covariance matrices.
* `Papers.«arxiv-2411.05512».trivGaussianCondMeanX`,
  `Papers.«arxiv-2411.05512».trivGaussianCondMeanY`,
  `Papers.«arxiv-2411.05512».trivGaussianCondMeanZ`: explicit scalar $1 \times 2$ Schur regression
  conditional mean functions, matrix-block representations, compatibility with
  `EuclideanSpace.gaussianCondMean`, and `=ᵐ[MeasureTheory.volume]` agreement with the integral of
  `ProbabilityTheory.condDistrib` under `ProbabilityTheory.multivariateGaussian`.
* `Papers.«arxiv-2411.05512».paperCovMatrix1` and `Papers.«arxiv-2411.05512».paperCovMatrix2`:
  the two concrete $3 \times 3$ covariance matrices studied numerically and graphically in the
  source paper, together with proofs of symmetry, exact determinants (`31 / 50` and `28 / 125`),
  positive definiteness, and exact conditional-mean evaluations.
* `Papers.«arxiv-2411.05512».equicorrMatrix`: the $n \times n$ equicorrelated covariance matrix
  with unit diagonal and off-diagonal correlation $\rho$, positive definiteness for
  $0 < \rho < 1$, `=ᵐ[MeasureTheory.volume]` regular conditional expectation of each coordinate
  given the remaining $n - 1$ coordinates, and latent-factor evaluation and nonnegativity of all
  subset moments $\mathbb{E}[\prod_{i \in S} X_i]$ for $0 \le \rho \le 1$.

## Source correspondence

* Section 3, Example 1 (lines 471–517 of `arXiv:2411.05512v1`): trivariate Gaussian density,
  Sarrus determinant formula, symmetric cofactors, and open-form quadratic exponent.
* Section 3 (lines 521–577 of `arXiv:2411.05512v1`): $1 \times 2$ block-matrix conditional mean
  formulas for $(X, Y, Z) \sim \mathcal{N}(\mu, \Sigma)$, coordinate moments, and vanishing third
  central mixed moment.
* Section 3, Equations `\eqref{nn1}`–`\eqref{nn2}` and increased-covariance specification
  (lines 580–615 and 748–763 of `arXiv:2411.05512v1`): concrete $3 \times 3$ covariance matrices
  `paperCovMatrix1` and `paperCovMatrix2`.
* Section 4 (lines 971–1072 of `arXiv:2411.05512v1`): multivariate Gaussian family
  `equicorrMatrix` providing conditional expectations and nonnegative mixed moments in arbitrary
  dimension $n \ge 1$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat RealInnerProductSpace MatrixOrder Matrix

namespace Papers.arxiv_2411_05512

/-! ### Symmetric 3x3 Cofactors, Sarrus Determinant, and Open-Form Trivariate Density -/

/-- The $(1, 1)$-cofactor $\sigma_{22}\sigma_{33} - \sigma_{23}^2$ of a $3 \times 3$ matrix. -/
def trivCofactor11 (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := S 1 1 * S 2 2 - S 1 2 ^ 2

/-- Defining formula for `trivCofactor11`. -/
theorem trivCofactor11_def (S : Matrix (Fin 3) (Fin 3) ℝ) :
    trivCofactor11 S = S 1 1 * S 2 2 - S 1 2 ^ 2 := by rfl

/-- Evaluation of `trivCofactor11`. -/
@[simp, grind =]
theorem trivCofactor11_apply (S : Matrix (Fin 3) (Fin 3) ℝ) :
    trivCofactor11 S = S 1 1 * S 2 2 - S 1 2 ^ 2 := by rfl

/-- The $(2, 2)$-cofactor $\sigma_{11}\sigma_{33} - \sigma_{13}^2$ of a $3 \times 3$ matrix. -/
def trivCofactor22 (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := S 0 0 * S 2 2 - S 0 2 ^ 2

/-- Defining formula for `trivCofactor22`. -/
theorem trivCofactor22_def (S : Matrix (Fin 3) (Fin 3) ℝ) :
    trivCofactor22 S = S 0 0 * S 2 2 - S 0 2 ^ 2 := by rfl

/-- Evaluation of `trivCofactor22`. -/
@[simp, grind =]
theorem trivCofactor22_apply (S : Matrix (Fin 3) (Fin 3) ℝ) :
    trivCofactor22 S = S 0 0 * S 2 2 - S 0 2 ^ 2 := by rfl

/-- The $(3, 3)$-cofactor $\sigma_{11}\sigma_{22} - \sigma_{12}^2$ of a $3 \times 3$ matrix. -/
def trivCofactor33 (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := S 0 0 * S 1 1 - S 0 1 ^ 2

/-- Defining formula for `trivCofactor33`. -/
theorem trivCofactor33_def (S : Matrix (Fin 3) (Fin 3) ℝ) :
    trivCofactor33 S = S 0 0 * S 1 1 - S 0 1 ^ 2 := by rfl

/-- Evaluation of `trivCofactor33`. -/
@[simp, grind =]
theorem trivCofactor33_apply (S : Matrix (Fin 3) (Fin 3) ℝ) :
    trivCofactor33 S = S 0 0 * S 1 1 - S 0 1 ^ 2 := by rfl

/-- The $(1, 2)$-cofactor $\sigma_{13}\sigma_{23} - \sigma_{12}\sigma_{33}$ of a symmetric
$3 \times 3$ matrix. -/
def trivCofactor12 (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := S 0 2 * S 1 2 - S 0 1 * S 2 2

/-- Defining formula for `trivCofactor12`. -/
theorem trivCofactor12_def (S : Matrix (Fin 3) (Fin 3) ℝ) :
    trivCofactor12 S = S 0 2 * S 1 2 - S 0 1 * S 2 2 := by rfl

/-- Evaluation of `trivCofactor12`. -/
@[simp, grind =]
theorem trivCofactor12_apply (S : Matrix (Fin 3) (Fin 3) ℝ) :
    trivCofactor12 S = S 0 2 * S 1 2 - S 0 1 * S 2 2 := by rfl

/-- The $(1, 3)$-cofactor $\sigma_{12}\sigma_{23} - \sigma_{13}\sigma_{22}$ of a symmetric
$3 \times 3$ matrix. -/
def trivCofactor13 (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := S 0 1 * S 1 2 - S 0 2 * S 1 1

/-- Defining formula for `trivCofactor13`. -/
theorem trivCofactor13_def (S : Matrix (Fin 3) (Fin 3) ℝ) :
    trivCofactor13 S = S 0 1 * S 1 2 - S 0 2 * S 1 1 := by rfl

/-- Evaluation of `trivCofactor13`. -/
@[simp, grind =]
theorem trivCofactor13_apply (S : Matrix (Fin 3) (Fin 3) ℝ) :
    trivCofactor13 S = S 0 1 * S 1 2 - S 0 2 * S 1 1 := by rfl

/-- The $(2, 3)$-cofactor $\sigma_{13}\sigma_{12} - \sigma_{11}\sigma_{23}$ of a symmetric
$3 \times 3$ matrix. -/
def trivCofactor23 (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := S 0 2 * S 0 1 - S 0 0 * S 1 2

/-- Defining formula for `trivCofactor23`. -/
theorem trivCofactor23_def (S : Matrix (Fin 3) (Fin 3) ℝ) :
    trivCofactor23 S = S 0 2 * S 0 1 - S 0 0 * S 1 2 := by rfl

/-- Evaluation of `trivCofactor23`. -/
@[simp, grind =]
theorem trivCofactor23_apply (S : Matrix (Fin 3) (Fin 3) ℝ) :
    trivCofactor23 S = S 0 2 * S 0 1 - S 0 0 * S 1 2 := by rfl

/-- The symmetric $3 \times 3$ cofactor matrix assembled from the six symmetric cofactors of `S`. -/
def trivCofactorMatrix (S : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![trivCofactor11 S, trivCofactor12 S, trivCofactor13 S],
    ![trivCofactor12 S, trivCofactor22 S, trivCofactor23 S],
    ![trivCofactor13 S, trivCofactor23 S, trivCofactor33 S]]

/-- Defining formula for `trivCofactorMatrix`. -/
theorem trivCofactorMatrix_def (S : Matrix (Fin 3) (Fin 3) ℝ) :
    trivCofactorMatrix S =
      Matrix.of ![![trivCofactor11 S, trivCofactor12 S, trivCofactor13 S],
        ![trivCofactor12 S, trivCofactor22 S, trivCofactor23 S],
        ![trivCofactor13 S, trivCofactor23 S, trivCofactor33 S]] := by rfl

/-- Entrywise evaluation of `trivCofactorMatrix`. -/
@[simp, grind =]
theorem trivCofactorMatrix_apply (S : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    trivCofactorMatrix S i j =
      ![![trivCofactor11 S, trivCofactor12 S, trivCofactor13 S],
        ![trivCofactor12 S, trivCofactor22 S, trivCofactor23 S],
        ![trivCofactor13 S, trivCofactor23 S, trivCofactor33 S]] i j := by rfl

/-- The cofactor matrix `trivCofactorMatrix S` is symmetric for every $3 \times 3$ matrix `S`. -/
theorem isSymm_trivCofactorMatrix (S : Matrix (Fin 3) (Fin 3) ℝ) :
    (trivCofactorMatrix S).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]; intro i j; fin_cases i <;> fin_cases j <;> rfl

/-- Sarrus expansion of the determinant of a symmetric $3 \times 3$ real matrix. -/
theorem det_eq_sarrus_of_isSymm {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm) :
    S.det =
      S 0 0 * S 1 1 * S 2 2 + 2 * S 0 1 * S 1 2 * S 2 0 -
        S 0 2 ^ 2 * S 1 1 - S 0 1 ^ 2 * S 2 2 - S 1 2 ^ 2 * S 0 0 := by
  rw [Matrix.det_fin_three, hS.apply 0 1, hS.apply 0 2, hS.apply 1 2]
  ring

/-- Multiplying a symmetric $3 \times 3$ matrix on the right by `trivCofactorMatrix S` yields
`S.det • 1`. -/
theorem mul_trivCofactorMatrix_of_isSymm {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm) :
    S * trivCofactorMatrix S = S.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have h10 : S 1 0 = S 0 1 := hS.apply 0 1
  have h20 : S 2 0 = S 0 2 := hS.apply 0 2
  have h21 : S 2 1 = S 1 2 := hS.apply 1 2
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three, det_eq_sarrus_of_isSymm hS]
  fin_cases i <;> fin_cases j <;>
    simp [trivCofactorMatrix, h10, h20, h21] <;> ring

/-- Multiplying a symmetric $3 \times 3$ matrix on the left by `trivCofactorMatrix S` yields
`S.det • 1`. -/
theorem trivCofactorMatrix_mul_of_isSymm {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm) :
    trivCofactorMatrix S * S = S.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have h := congrArg Matrix.transpose (mul_trivCofactorMatrix_of_isSymm hS)
  rwa [Matrix.transpose_mul, (isSymm_trivCofactorMatrix S).eq, hS.eq, Matrix.transpose_smul,
    Matrix.transpose_one] at h

/-- The inverse of a nonsingular symmetric $3 \times 3$ matrix equals `S.det⁻¹` times
`trivCofactorMatrix S`. -/
theorem inv_eq_inv_det_smul_trivCofactorMatrix {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S.IsSymm) (hdet : S.det ≠ 0) :
    S⁻¹ = S.det⁻¹ • trivCofactorMatrix S := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, mul_trivCofactorMatrix_of_isSymm hS, smul_smul, inv_mul_cancel₀ hdet,
    one_smul]

/-- The open-form trivariate Gaussian probability density function expressed in terms of the
determinant and symmetric cofactors of `S`. -/
def trivOpenFormPDFReal (μ : EuclideanSpace ℝ (Fin 3)) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / ((2 * Real.pi) ^ ((3 : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2))) *
    Real.exp (-(1 / (2 * S.det)) *
      (trivCofactor11 S * (x 0 - μ 0) ^ 2 + trivCofactor22 S * (x 1 - μ 1) ^ 2 +
        trivCofactor33 S * (x 2 - μ 2) ^ 2 +
        2 * trivCofactor12 S * (x 0 - μ 0) * (x 1 - μ 1) +
        2 * trivCofactor13 S * (x 0 - μ 0) * (x 2 - μ 2) +
        2 * trivCofactor23 S * (x 1 - μ 1) * (x 2 - μ 2)))

/-- Defining formula for `trivOpenFormPDFReal`. -/
theorem trivOpenFormPDFReal_def (μ : EuclideanSpace ℝ (Fin 3)) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    trivOpenFormPDFReal μ S = fun x ↦
      (1 / ((2 * Real.pi) ^ ((3 : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2))) *
        Real.exp (-(1 / (2 * S.det)) *
          (trivCofactor11 S * (x 0 - μ 0) ^ 2 + trivCofactor22 S * (x 1 - μ 1) ^ 2 +
            trivCofactor33 S * (x 2 - μ 2) ^ 2 +
            2 * trivCofactor12 S * (x 0 - μ 0) * (x 1 - μ 1) +
            2 * trivCofactor13 S * (x 0 - μ 0) * (x 2 - μ 2) +
            2 * trivCofactor23 S * (x 1 - μ 1) * (x 2 - μ 2))) := by rfl

/-- Pointwise evaluation of `trivOpenFormPDFReal`. -/
@[simp, grind =]
theorem trivOpenFormPDFReal_apply (μ : EuclideanSpace ℝ (Fin 3)) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    trivOpenFormPDFReal μ S x =
      (1 / ((2 * Real.pi) ^ ((3 : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2))) *
        Real.exp (-(1 / (2 * S.det)) *
          (trivCofactor11 S * (x 0 - μ 0) ^ 2 + trivCofactor22 S * (x 1 - μ 1) ^ 2 +
            trivCofactor33 S * (x 2 - μ 2) ^ 2 +
            2 * trivCofactor12 S * (x 0 - μ 0) * (x 1 - μ 1) +
            2 * trivCofactor13 S * (x 0 - μ 0) * (x 2 - μ 2) +
            2 * trivCofactor23 S * (x 1 - μ 1) * (x 2 - μ 2))) := by rfl

/-- For a positive-definite $3 \times 3$ covariance matrix `S`, the multivariate Gaussian density
`TauCeti.Probability.multivariateGaussianPDFReal μ S x` equals the open-form cofactor expression
`trivOpenFormPDFReal μ S x` at every point `x`. -/
theorem multivariateGaussianPDFReal_eq_trivOpenFormPDFReal
    (μ : EuclideanSpace ℝ (Fin 3)) {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.Probability.multivariateGaussianPDFReal μ S x = trivOpenFormPDFReal μ S x := by
  have hSymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have hdet_pos : 0 < S.det := hS.det_pos
  have h2pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def μ S) x,
    trivOpenFormPDFReal_apply]
  have hcard : (-(Fintype.card (Fin 3) : ℝ) / 2) = -((3 : ℝ) / 2) := by norm_num
  have hneg_half : (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) := by ring
  rw [hcard, hneg_half, Real.rpow_neg h2pi_nonneg, Real.rpow_neg hdet_pos.le,
    inv_eq_inv_det_smul_trivCofactorMatrix hSymm hdet_pos.ne']
  let Q : ℝ :=
    trivCofactor11 S * (x 0 - μ 0) ^ 2 + trivCofactor22 S * (x 1 - μ 1) ^ 2 +
      trivCofactor33 S * (x 2 - μ 2) ^ 2 +
      2 * trivCofactor12 S * (x 0 - μ 0) * (x 1 - μ 1) +
      2 * trivCofactor13 S * (x 0 - μ 0) * (x 2 - μ 2) +
      2 * trivCofactor23 S * (x 1 - μ 1) * (x 2 - μ 2)
  have hquad : ⟪x - μ, (S.det⁻¹ • trivCofactorMatrix S).toEuclideanLin (x - μ)⟫ = S.det⁻¹ * Q := by
    simp only [Q, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, PiLp.sub_apply, trivCofactorMatrix_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hexp : -(S.det⁻¹ * Q) / 2 = -(1 / (2 * S.det)) * Q := by ring
  change ((2 * Real.pi) ^ ((3 : ℝ) / 2))⁻¹ * (S.det ^ ((1 : ℝ) / 2))⁻¹ *
    Real.exp (-⟪x - μ, (S.det⁻¹ • trivCofactorMatrix S).toEuclideanLin (x - μ)⟫ / 2) =
    1 / ((2 * Real.pi) ^ ((3 : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2)) *
      Real.exp (-(1 / (2 * S.det)) * Q)
  rw [hquad, hexp]
  ring

/-! ### Coordinate Moments and Gaussian Regression Infrastructure -/

/-- Every coordinate projection of `multivariateGaussian μ S` belongs to $\mathcal{L}^p$ for all
finite $p \neq \infty$. -/
theorem memLp_eval_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (i : ι) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp (fun v : EuclideanSpace ℝ ι ↦ v i) p (multivariateGaussian μ S) :=
  ((IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian μ S)).map_fun
    (EuclideanSpace.proj (𝕜 := ℝ) i)).memLp hp

/-- Every coordinate projection of `multivariateGaussian μ S` belongs to $\mathcal{L}^3$. -/
theorem memLp_three_eval_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (i : ι) :
    MemLp (fun v : EuclideanSpace ℝ ι ↦ v i) 3 (multivariateGaussian μ S) :=
  memLp_eval_multivariateGaussian μ S i (by simp)

/-- Every coordinate projection of `multivariateGaussian μ S` is integrable. -/
theorem integrable_eval_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (i : ι) :
    Integrable (fun v : EuclideanSpace ℝ ι ↦ v i) (multivariateGaussian μ S) :=
  memLp_one_iff_integrable.mp (memLp_eval_multivariateGaussian μ S i (by simp))

/-- The variance of coordinate `i` under `multivariateGaussian μ S` with positive-semidefinite `S`
is `S i i`. -/
@[simp]
theorem variance_eval_multivariateGaussian_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) :
    Var[fun v : EuclideanSpace ℝ ι ↦ v i; multivariateGaussian μ S] = S i i :=
  ProbabilityTheory.variance_eval_multivariateGaussian hS i

/-- The covariance of coordinates `i` and `j` under `multivariateGaussian μ S` with
positive-semidefinite `S` is `S i j`. -/
@[simp]
theorem covariance_eval_multivariateGaussian_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    cov[fun v : EuclideanSpace ℝ ι ↦ v i, fun v ↦ v j; multivariateGaussian μ S] = S i j :=
  ProbabilityTheory.covariance_eval_multivariateGaussian hS i j

/-- Every diagonal entry of a positive-definite real matrix is strictly positive. -/
theorem diag_pos_of_posDef {ι : Type*} {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) :
    0 < S i i :=
  hS.diag_pos

/-- Every coordinate of a nondegenerate `multivariateGaussian μ S` has strictly positive
variance. -/
theorem variance_eval_multivariateGaussian_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) :
    0 < Var[fun v : EuclideanSpace ℝ ι ↦ v i; multivariateGaussian μ S] := by
  rw [variance_eval_multivariateGaussian_eq μ hS.posSemidef i]
  exact hS.diag_pos

/-- The third central mixed moment $\mathbb{E}[(X - \mu_X)(Y - \mu_Y)(Z - \mu_Z)]$ of any
trivariate Gaussian distribution vanishes identically. -/
@[simp]
theorem integral_mul_mul_sub_multivariateGaussian_eq_zero
    (μ : EuclideanSpace ℝ (Fin 3)) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    ∫ v : EuclideanSpace ℝ (Fin 3),
      (v 0 - μ 0) * (v 1 - μ 1) * (v 2 - μ 2) ∂(multivariateGaussian μ S) = 0 := by
  have hodd : Odd (Finset.univ : Finset (Fin 3)).card := by decide
  have h := TauCeti.Probability.integral_prod_sub_multivariateGaussian_eq_zero_of_odd
    μ S (Finset.univ : Finset (Fin 3)) id hodd
  simpa [Fin.prod_univ_three, mul_assoc] using h

private theorem volume_ac_map_multivariateGaussian
    {α κ γ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [MeasureSpace γ]
    (μ : EuclideanSpace ℝ α) {S : Matrix α α ℝ} (hS : S.PosDef)
    {f : κ → α} (hf : Function.Injective f)
    (e : (κ → ℝ) ≃ᵐ γ) (he_vol : MeasurePreserving e volume volume) :
    (volume : Measure γ) ≪
      (multivariateGaussian μ S).map (fun v ↦ e (fun k ↦ v (f k))) := by
  have : DecidableEq κ := Classical.typeDecidableEq κ
  let ψ : EuclideanSpace ℝ κ ≃ᵐ γ := (MeasurableEquiv.toLp 2 (κ → ℝ)).symm.trans e
  have hψ_vol : MeasurePreserving ψ volume volume :=
    he_vol.comp (PiLp.volume_preserving_ofLp κ)
  have hW'_comp :
      (fun v : EuclideanSpace ℝ α ↦ e (fun k ↦ v (f k))) =
        ψ ∘ (fun v : EuclideanSpace ℝ α ↦ WithLp.toLp 2 fun k ↦ v (f k)) := by
    ext v; rfl
  let m' : EuclideanSpace ℝ κ := WithLp.toLp 2 fun k ↦ μ (f k)
  let S' : Matrix κ κ ℝ := S.submatrix f f
  have hS' : S'.PosDef := hS.submatrix hf
  have hmap_W' :
      (multivariateGaussian μ S).map (fun v ↦ e (fun k ↦ v (f k))) =
        (volume : Measure γ).withDensity fun y ↦
          ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m' S' (ψ.symm y)) := by
    rw [hW'_comp, ← Measure.map_map ψ.measurable (by fun_prop),
      TauCeti.Probability.map_comp_multivariateGaussian μ hS.posSemidef f,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hS' m',
      MeasurableEquiv.map_withDensity ψ volume (TauCeti.Probability.multivariateGaussianPDF m' S'),
      hψ_vol.map_eq]
    exact withDensity_congr_ae (.of_forall fun y ↦
      congrFun (TauCeti.Probability.multivariateGaussianPDF_def m' S') (ψ.symm y))
  rw [hmap_W']
  exact MeasureTheory.absolutelyContinuous_withDensity_ofReal
    ((TauCeti.Probability.measurable_multivariateGaussianPDFReal m' S').comp
      ψ.symm.measurable).aemeasurable
    (.of_forall fun y ↦
      TauCeti.Probability.multivariateGaussianPDFReal_pos hS'.det_pos m' (ψ.symm y))

/-- Private master regression lemma: for `P = multivariateGaussian μ S` with `S.PosDef`, an
injective observed coordinate map `f : κ → α`, weights `β : κ → ℝ` solving the normal equations,
and a volume-preserving measurable equivalence `e : (κ → ℝ) ≃ᵐ γ`, the conditional expectation of
`v i₀` given `e (fun k ↦ v (f k))` agrees both `P.map`-a.e. and `volume`-a.e. with the affine
regression predictor. -/
private theorem condDistrib_integral_eval_multivariateGaussian_ae_eq
    {α κ γ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [MeasureSpace γ]
    (μ : EuclideanSpace ℝ α) {S : Matrix α α ℝ} (hS : S.PosDef)
    (i₀ : α) {f : κ → α} (hf : Function.Injective f) (β : κ → ℝ)
    (hβ : ∀ k : κ, ∑ l : κ, β l * S (f l) (f k) = S i₀ (f k))
    (e : (κ → ℝ) ≃ᵐ γ) (he_vol : MeasurePreserving e volume volume) :
    ((fun y : γ ↦
        ∫ u, u ∂(condDistrib (fun v : EuclideanSpace ℝ α ↦ v i₀)
          (fun v ↦ e (fun k ↦ v (f k))) (multivariateGaussian μ S) y)) =ᵐ[
        (multivariateGaussian μ S).map (fun v ↦ e (fun k ↦ v (f k)))]
      fun y ↦ μ i₀ + ∑ l : κ, β l * (e.symm y l - μ (f l))) ∧
      ((fun y : γ ↦
        ∫ u, u ∂(condDistrib (fun v : EuclideanSpace ℝ α ↦ v i₀)
          (fun v ↦ e (fun k ↦ v (f k))) (multivariateGaussian μ S) y)) =ᵐ[volume]
      fun y ↦ μ i₀ + ∑ l : κ, β l * (e.symm y l - μ (f l))) := by
  have hSymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  let Rlin : EuclideanSpace ℝ α →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) i₀ - ∑ l : κ, β l • EuclideanSpace.proj (𝕜 := ℝ) (f l)
  have hR_apply (v : EuclideanSpace ℝ α) : Rlin v = v i₀ - ∑ l : κ, β l * v (f l) := by
    simp [Rlin]
  have hR_gauss : HasGaussianLaw (fun v ↦ Rlin v) (multivariateGaussian μ S) :=
    (IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian μ S)).map_fun Rlin
  have hindep_WR :
      IndepFun (fun v : EuclideanSpace ℝ α ↦ fun k ↦ v (f k)) (fun v ↦ Rlin v)
        (multivariateGaussian μ S) := by
    let T : EuclideanSpace ℝ α →L[ℝ] (κ → ℝ) × (Unit → ℝ) :=
      (ContinuousLinearMap.pi fun k ↦ EuclideanSpace.proj (𝕜 := ℝ) (f k)).prod
        (ContinuousLinearMap.pi fun _ : Unit ↦ Rlin)
    have hjoint : HasGaussianLaw (fun v ↦ (fun k ↦ v (f k), fun _ : Unit ↦ Rlin v))
        (multivariateGaussian μ S) :=
      (IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian μ S)).map_fun T
    have hindep_unit := hjoint.indepFun_of_covariance_eval fun k _ ↦ by
      have hsub : (Rlin : EuclideanSpace ℝ α → ℝ) = (fun v : EuclideanSpace ℝ α ↦ v i₀) -
          ∑ l : κ, fun v : EuclideanSpace ℝ α ↦ β l * v (f l) := by
        ext v; simp [hR_apply, Finset.sum_apply]
      have hmem_coord (j : α) :
          MemLp (fun v : EuclideanSpace ℝ α ↦ v j) 2 (multivariateGaussian μ S) :=
        memLp_eval_multivariateGaussian μ S j (by simp)
      have hmem_sum :
          MemLp (∑ l : κ, fun v : EuclideanSpace ℝ α ↦ β l * v (f l)) 2
            (multivariateGaussian μ S) :=
        memLp_finsetSum' Finset.univ fun l _ ↦ (hmem_coord (f l)).const_mul (β l)
      rw [hsub, covariance_sub_right (hmem_coord (f k)) (hmem_coord i₀) hmem_sum,
        covariance_sum_right (fun l ↦ (hmem_coord (f l)).const_mul (β l)) (hmem_coord (f k))]
      simp only [covariance_const_mul_right, covariance_eval_multivariateGaussian hS.posSemidef]
      have hfk_i0 : S (f k) i₀ = S i₀ (f k) := hSymm.apply i₀ (f k)
      have hfk_fl (l : κ) : S (f k) (f l) = S (f l) (f k) := hSymm.apply (f l) (f k)
      simp_rw [hfk_i0, hfk_fl]
      linarith [hβ k]
    exact hindep_unit.comp measurable_id (measurable_pi_apply ())
  have hindep :
      IndepFun (fun v : EuclideanSpace ℝ α ↦ e (fun k ↦ v (f k))) (fun v ↦ Rlin v)
        (multivariateGaussian μ S) :=
    hindep_WR.comp e.measurable measurable_id
  let g : γ → ℝ := fun y ↦ ∑ l : κ, β l * e.symm y l
  have hg : Measurable g :=
    Finset.measurable_sum Finset.univ fun l _ ↦
      measurable_const.mul ((measurable_pi_apply l).comp e.symm.measurable)
  have hW'_meas : Measurable (fun v : EuclideanSpace ℝ α ↦ e (fun k ↦ v (f k))) :=
    e.measurable.comp (measurable_pi_iff.mpr fun k ↦ by fun_prop)
  have hR_meas : Measurable (fun v : EuclideanSpace ℝ α ↦ Rlin v) := Rlin.continuous.measurable
  let mR : ℝ := (multivariateGaussian μ S)[fun v ↦ Rlin v]
  let vR : ℝ≥0 := Var[fun v ↦ Rlin v; multivariateGaussian μ S].toNNReal
  let κ_kern : Kernel γ ℝ :=
    { toFun := fun y ↦ gaussianReal (mR + g y) vR
      measurable' := measurable_gaussianReal.comp
        ((measurable_const.add hg).prodMk measurable_const) }
  have : IsMarkovKernel κ_kern :=
    ⟨fun y ↦ inferInstanceAs (IsProbabilityMeasure (gaussianReal (mR + g y) vR))⟩
  have hκ_eq_map (y : γ) :
      κ_kern y = ((multivariateGaussian μ S).map (fun v ↦ Rlin v)).map (fun r ↦ r + g y) := by
    change gaussianReal (mR + g y) vR = _
    rw [hR_gauss.map_eq_gaussianReal, gaussianReal_map_add_const]
  let Φ : γ × ℝ → γ × ℝ := fun z ↦ (z.1, z.2 + g z.1)
  have hΦ : Measurable Φ :=
    measurable_fst.prodMk (measurable_snd.add (hg.comp measurable_fst))
  have hcompProd :
      (multivariateGaussian μ S).map (fun v ↦ (e (fun k ↦ v (f k)), v i₀)) =
        ((multivariateGaussian μ S).map (fun v ↦ e (fun k ↦ v (f k)))) ⊗ₘ κ_kern := by
    have hprod_map :
        ((multivariateGaussian μ S).map (fun v ↦ e (fun k ↦ v (f k)))) ⊗ₘ κ_kern =
          (((multivariateGaussian μ S).map (fun v ↦ e (fun k ↦ v (f k)))).prod
            ((multivariateGaussian μ S).map (fun v ↦ Rlin v))).map Φ := by
      ext s hs
      rw [Measure.compProd_apply hs, Measure.map_apply hΦ hs,
        Measure.prod_apply (hs.preimage hΦ)]
      congr with y
      rw [hκ_eq_map y, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
      rfl
    rw [hprod_map, ← hindep.map_prod_eq_prod_map_map hW'_meas.aemeasurable hR_meas.aemeasurable,
      Measure.map_map hΦ (hW'_meas.prodMk hR_meas)]
    congr 1
    ext v
    · rfl
    · simp [Φ, g, hR_apply]
  have hcond :
      condDistrib (fun v : EuclideanSpace ℝ α ↦ v i₀)
        (fun v ↦ e (fun k ↦ v (f k))) (multivariateGaussian μ S) =ᵐ[
          (multivariateGaussian μ S).map (fun v ↦ e (fun k ↦ v (f k)))] κ_kern :=
    condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hW'_meas (by fun_prop) hcompProd
  have hmR : mR = μ i₀ - ∑ l : κ, β l * μ (f l) := by
    calc
      mR = Rlin (∫ v, v ∂(multivariateGaussian μ S)) :=
        Rlin.integral_comp_comm IsGaussian.integrable_id
      _ = μ i₀ - ∑ l : κ, β l * μ (f l) := by
        rw [integral_id_multivariateGaussian]
        exact hR_apply μ
  have hae_map :
      (fun y : γ ↦
        ∫ u, u ∂(condDistrib (fun v : EuclideanSpace ℝ α ↦ v i₀)
          (fun v ↦ e (fun k ↦ v (f k))) (multivariateGaussian μ S) y)) =ᵐ[
        (multivariateGaussian μ S).map (fun v ↦ e (fun k ↦ v (f k)))]
      fun y ↦ μ i₀ + ∑ l : κ, β l * (e.symm y l - μ (f l)) := by
    filter_upwards [hcond] with y hy
    rw [hy]
    change ∫ u, u ∂(gaussianReal (mR + g y) vR) = _
    rw [integral_id_gaussianReal, hmR]
    simp only [g, sub_eq_add_neg, Finset.sum_add_distrib, mul_add, mul_neg,
      Finset.sum_neg_distrib]
    abel
  exact ⟨hae_map, (volume_ac_map_multivariateGaussian μ hS hf e he_vol).ae_eq hae_map⟩

/-! ### Trivariate Gaussian Conditional Means and 1x2 Schur Block Regression -/

/-- Explicit scalar regression conditional mean $\mathbb{E}[X \mid Y = y, Z = z]$ for a trivariate
Gaussian distribution with mean `μ` and covariance `S`. -/
def trivGaussianCondMeanX (μ : EuclideanSpace ℝ (Fin 3)) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (yz : ℝ × ℝ) : ℝ :=
  μ 0 +
    ((S 0 1 * S 2 2 - S 0 2 * S 1 2) * (yz.1 - μ 1) +
      (S 0 2 * S 1 1 - S 0 1 * S 1 2) * (yz.2 - μ 2)) /
      (S 1 1 * S 2 2 - S 1 2 ^ 2)

/-- Defining formula for `trivGaussianCondMeanX`. -/
theorem trivGaussianCondMeanX_def (μ : EuclideanSpace ℝ (Fin 3))
    (S : Matrix (Fin 3) (Fin 3) ℝ) :
    trivGaussianCondMeanX μ S = fun yz ↦
      μ 0 +
        ((S 0 1 * S 2 2 - S 0 2 * S 1 2) * (yz.1 - μ 1) +
          (S 0 2 * S 1 1 - S 0 1 * S 1 2) * (yz.2 - μ 2)) /
          (S 1 1 * S 2 2 - S 1 2 ^ 2) := by rfl

/-- Pointwise evaluation of `trivGaussianCondMeanX`. -/
@[simp, grind =]
theorem trivGaussianCondMeanX_apply (μ : EuclideanSpace ℝ (Fin 3))
    (S : Matrix (Fin 3) (Fin 3) ℝ) (yz : ℝ × ℝ) :
    trivGaussianCondMeanX μ S yz =
      μ 0 +
        ((S 0 1 * S 2 2 - S 0 2 * S 1 2) * (yz.1 - μ 1) +
          (S 0 2 * S 1 1 - S 0 1 * S 1 2) * (yz.2 - μ 2)) /
          (S 1 1 * S 2 2 - S 1 2 ^ 2) := by rfl

/-- Continuity of `trivGaussianCondMeanX μ S`. -/
@[fun_prop]
theorem continuous_trivGaussianCondMeanX (μ : EuclideanSpace ℝ (Fin 3))
    (S : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous (trivGaussianCondMeanX μ S) := by
  rw [trivGaussianCondMeanX_def]; fun_prop

/-- Explicit scalar regression conditional mean $\mathbb{E}[Y \mid X = x, Z = z]$ for a trivariate
Gaussian distribution with mean `μ` and covariance `S`. -/
def trivGaussianCondMeanY (μ : EuclideanSpace ℝ (Fin 3)) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (xz : ℝ × ℝ) : ℝ :=
  μ 1 +
    ((S 0 1 * S 2 2 - S 1 2 * S 0 2) * (xz.1 - μ 0) +
      (S 1 2 * S 0 0 - S 0 1 * S 0 2) * (xz.2 - μ 2)) /
      (S 0 0 * S 2 2 - S 0 2 ^ 2)

/-- Defining formula for `trivGaussianCondMeanY`. -/
theorem trivGaussianCondMeanY_def (μ : EuclideanSpace ℝ (Fin 3))
    (S : Matrix (Fin 3) (Fin 3) ℝ) :
    trivGaussianCondMeanY μ S = fun xz ↦
      μ 1 +
        ((S 0 1 * S 2 2 - S 1 2 * S 0 2) * (xz.1 - μ 0) +
          (S 1 2 * S 0 0 - S 0 1 * S 0 2) * (xz.2 - μ 2)) /
          (S 0 0 * S 2 2 - S 0 2 ^ 2) := by rfl

/-- Pointwise evaluation of `trivGaussianCondMeanY`. -/
@[simp, grind =]
theorem trivGaussianCondMeanY_apply (μ : EuclideanSpace ℝ (Fin 3))
    (S : Matrix (Fin 3) (Fin 3) ℝ) (xz : ℝ × ℝ) :
    trivGaussianCondMeanY μ S xz =
      μ 1 +
        ((S 0 1 * S 2 2 - S 1 2 * S 0 2) * (xz.1 - μ 0) +
          (S 1 2 * S 0 0 - S 0 1 * S 0 2) * (xz.2 - μ 2)) /
          (S 0 0 * S 2 2 - S 0 2 ^ 2) := by rfl

/-- Continuity of `trivGaussianCondMeanY μ S`. -/
@[fun_prop]
theorem continuous_trivGaussianCondMeanY (μ : EuclideanSpace ℝ (Fin 3))
    (S : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous (trivGaussianCondMeanY μ S) := by
  rw [trivGaussianCondMeanY_def]; fun_prop

/-- Explicit scalar regression conditional mean $\mathbb{E}[Z \mid X = x, Y = y]$ for a trivariate
Gaussian distribution with mean `μ` and covariance `S`. -/
def trivGaussianCondMeanZ (μ : EuclideanSpace ℝ (Fin 3)) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (xy : ℝ × ℝ) : ℝ :=
  μ 2 +
    ((S 0 2 * S 1 1 - S 1 2 * S 0 1) * (xy.1 - μ 0) +
      (S 1 2 * S 0 0 - S 0 2 * S 0 1) * (xy.2 - μ 1)) /
      (S 0 0 * S 1 1 - S 0 1 ^ 2)

/-- Defining formula for `trivGaussianCondMeanZ`. -/
theorem trivGaussianCondMeanZ_def (μ : EuclideanSpace ℝ (Fin 3))
    (S : Matrix (Fin 3) (Fin 3) ℝ) :
    trivGaussianCondMeanZ μ S = fun xy ↦
      μ 2 +
        ((S 0 2 * S 1 1 - S 1 2 * S 0 1) * (xy.1 - μ 0) +
          (S 1 2 * S 0 0 - S 0 2 * S 0 1) * (xy.2 - μ 1)) /
          (S 0 0 * S 1 1 - S 0 1 ^ 2) := by rfl

/-- Pointwise evaluation of `trivGaussianCondMeanZ`. -/
@[simp, grind =]
theorem trivGaussianCondMeanZ_apply (μ : EuclideanSpace ℝ (Fin 3))
    (S : Matrix (Fin 3) (Fin 3) ℝ) (xy : ℝ × ℝ) :
    trivGaussianCondMeanZ μ S xy =
      μ 2 +
        ((S 0 2 * S 1 1 - S 1 2 * S 0 1) * (xy.1 - μ 0) +
          (S 1 2 * S 0 0 - S 0 2 * S 0 1) * (xy.2 - μ 1)) /
          (S 0 0 * S 1 1 - S 0 1 ^ 2) := by rfl

/-- Continuity of `trivGaussianCondMeanZ μ S`. -/
@[fun_prop]
theorem continuous_trivGaussianCondMeanZ (μ : EuclideanSpace ℝ (Fin 3))
    (S : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous (trivGaussianCondMeanZ μ S) := by
  rw [trivGaussianCondMeanZ_def]; fun_prop

/-- Expression of `trivGaussianCondMeanX` in terms of the symmetric cofactors of `S`. -/
theorem trivGaussianCondMeanX_eq_cofactor (μ : EuclideanSpace ℝ (Fin 3))
    (S : Matrix (Fin 3) (Fin 3) ℝ) (yz : ℝ × ℝ) :
    trivGaussianCondMeanX μ S yz =
      μ 0 - (trivCofactor12 S * (yz.1 - μ 1) + trivCofactor13 S * (yz.2 - μ 2)) /
        trivCofactor11 S := by
  simp only [trivGaussianCondMeanX_apply, trivCofactor11_apply, trivCofactor12_apply,
    trivCofactor13_apply]
  ring

/-- Expression of `trivGaussianCondMeanY` in terms of the symmetric cofactors of `S`. -/
theorem trivGaussianCondMeanY_eq_cofactor (μ : EuclideanSpace ℝ (Fin 3))
    (S : Matrix (Fin 3) (Fin 3) ℝ) (xz : ℝ × ℝ) :
    trivGaussianCondMeanY μ S xz =
      μ 1 - (trivCofactor12 S * (xz.1 - μ 0) + trivCofactor23 S * (xz.2 - μ 2)) /
        trivCofactor22 S := by
  simp only [trivGaussianCondMeanY_apply, trivCofactor22_apply, trivCofactor12_apply,
    trivCofactor23_apply]
  ring

/-- Expression of `trivGaussianCondMeanZ` in terms of the symmetric cofactors of `S`. -/
theorem trivGaussianCondMeanZ_eq_cofactor (μ : EuclideanSpace ℝ (Fin 3))
    (S : Matrix (Fin 3) (Fin 3) ℝ) (xy : ℝ × ℝ) :
    trivGaussianCondMeanZ μ S xy =
      μ 2 - (trivCofactor13 S * (xy.1 - μ 0) + trivCofactor23 S * (xy.2 - μ 1)) /
        trivCofactor33 S := by
  simp only [trivGaussianCondMeanZ_apply, trivCofactor33_apply, trivCofactor13_apply,
    trivCofactor23_apply]
  ring

private theorem inv_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M⁻¹ = M.det⁻¹ • Matrix.of ![![M 1 1, -M 0 1], ![-M 1 0, M 0 0]] := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]

/-- Matrix-block representation $\mu_X + \Sigma_{X,(Y,Z)}\Sigma_{(Y,Z),(Y,Z)}^{-1}[y-\mu_Y,z-\mu_Z]$
of `trivGaussianCondMeanX` for a positive-definite $3 \times 3$ covariance matrix `S`. -/
theorem trivGaussianCondMeanX_eq_block (μ : EuclideanSpace ℝ (Fin 3))
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosDef) (y z : ℝ) :
    trivGaussianCondMeanX μ S (y, z) =
      μ 0 + ((S.submatrix ![0] ![1, 2] * (S.submatrix ![1, 2] ![1, 2])⁻¹).mulVec
        ![y - μ 1, z - μ 2]) 0 := by
  have hSymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have h21 : S 2 1 = S 1 2 := hSymm.apply 1 2
  have hdet_eq : (S.submatrix ![1, 2] ![1, 2]).det = S 1 1 * S 2 2 - S 1 2 ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h21, sq]
  rw [inv_fin_two, hdet_eq, trivGaussianCondMeanX_apply, div_eq_mul_inv]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
    smul_eq_mul, Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, h21]
  ring

/-- Matrix-block representation $\mu_Y + \Sigma_{Y,(X,Z)}\Sigma_{(X,Z),(X,Z)}^{-1}[x-\mu_X,z-\mu_Z]$
of `trivGaussianCondMeanY` for a positive-definite $3 \times 3$ covariance matrix `S`. -/
theorem trivGaussianCondMeanY_eq_block (μ : EuclideanSpace ℝ (Fin 3))
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosDef) (x z : ℝ) :
    trivGaussianCondMeanY μ S (x, z) =
      μ 1 + ((S.submatrix ![1] ![0, 2] * (S.submatrix ![0, 2] ![0, 2])⁻¹).mulVec
        ![x - μ 0, z - μ 2]) 0 := by
  have hSymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have h10 : S 1 0 = S 0 1 := hSymm.apply 0 1
  have h20 : S 2 0 = S 0 2 := hSymm.apply 0 2
  have hdet_eq : (S.submatrix ![0, 2] ![0, 2]).det = S 0 0 * S 2 2 - S 0 2 ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h20, sq]
  rw [inv_fin_two, hdet_eq, trivGaussianCondMeanY_apply, div_eq_mul_inv]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
    smul_eq_mul, Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, h10, h20]
  ring

/-- Matrix-block representation $\mu_Z + \Sigma_{Z,(X,Y)}\Sigma_{(X,Y),(X,Y)}^{-1}[x-\mu_X,y-\mu_Y]$
of `trivGaussianCondMeanZ` for a positive-definite $3 \times 3$ covariance matrix `S`. -/
theorem trivGaussianCondMeanZ_eq_block (μ : EuclideanSpace ℝ (Fin 3))
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosDef) (x y : ℝ) :
    trivGaussianCondMeanZ μ S (x, y) =
      μ 2 + ((S.submatrix ![2] ![0, 1] * (S.submatrix ![0, 1] ![0, 1])⁻¹).mulVec
        ![x - μ 0, y - μ 1]) 0 := by
  have hSymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have h10 : S 1 0 = S 0 1 := hSymm.apply 0 1
  have h20 : S 2 0 = S 0 2 := hSymm.apply 0 2
  have h21 : S 2 1 = S 1 2 := hSymm.apply 1 2
  have hdet_eq : (S.submatrix ![0, 1] ![0, 1]).det = S 0 0 * S 1 1 - S 0 1 ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h10, sq]
  rw [inv_fin_two, hdet_eq, trivGaussianCondMeanZ_apply, div_eq_mul_inv]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
    smul_eq_mul, Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, h10, h20, h21]
  ring

/-- Compatibility of `trivGaussianCondMeanX` with `EuclideanSpace.gaussianCondMean` along the
block partitioning `Sum.elim ![0] ![1, 2] : Fin 1 ⊕ Fin 2 → Fin 3`. -/
theorem trivGaussianCondMeanX_eq_gaussianCondMean (μ : EuclideanSpace ℝ (Fin 3))
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosDef) (y z : ℝ) :
    trivGaussianCondMeanX μ S (y, z) =
      (EuclideanSpace.gaussianCondMean
        (WithLp.toLp 2 (μ ∘ Sum.elim ![0] ![1, 2]))
        (S.submatrix (Sum.elim ![0] ![1, 2]) (Sum.elim ![0] ![1, 2]))
        (WithLp.toLp 2 ![y, z])) 0 := by
  have hinj : Function.Injective (![1, 2] : Fin 2 → Fin 3) := by decide
  have hS22 :
      ((S.submatrix (Sum.elim ![0] ![1, 2]) (Sum.elim ![0] ![1, 2])).submatrix
        Sum.inr Sum.inr).PosDef := by
    simpa [Matrix.submatrix_submatrix] using hS.submatrix hinj
  rw [EuclideanSpace.gaussianCondMean_of_posDef _ hS22, trivGaussianCondMeanX_eq_block μ hS y z]
  have hsub12 :
      (S.submatrix (Sum.elim ![0] ![1, 2]) (Sum.elim ![0] ![1, 2])).submatrix Sum.inl Sum.inr =
        S.submatrix ![0] ![1, 2] := by ext i j; rfl
  have hsub22 :
      (S.submatrix (Sum.elim ![0] ![1, 2]) (Sum.elim ![0] ![1, 2])).submatrix Sum.inr Sum.inr =
        S.submatrix ![1, 2] ![1, 2] := by ext i j; rfl
  rw [hsub12, hsub22]
  simp only [PiLp.add_apply, Matrix.toLpLin_apply]
  congr 1

private theorem condDistrib_integral_trivGaussianX_both (μ : EuclideanSpace ℝ (Fin 3))
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosDef) :
    ((fun p : ℝ × ℝ ↦
        ∫ u, u ∂(condDistrib (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0)
          (fun v ↦ (v 1, v 2)) (multivariateGaussian μ S) p)) =ᵐ[
        (multivariateGaussian μ S).map (fun v ↦ (v 1, v 2))]
      trivGaussianCondMeanX μ S) ∧
      ((fun p : ℝ × ℝ ↦
        ∫ u, u ∂(condDistrib (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0)
          (fun v ↦ (v 1, v 2)) (multivariateGaussian μ S) p)) =ᵐ[volume]
      trivGaussianCondMeanX μ S) := by
  have hSymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have hinj : Function.Injective (![1, 2] : Fin 2 → Fin 3) := by decide
  have h21 : S 2 1 = S 1 2 := hSymm.apply 1 2
  have hdet_eq : (S.submatrix ![1, 2] ![1, 2]).det = S 1 1 * S 2 2 - S 1 2 ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h21, sq]
  set D : ℝ := S 1 1 * S 2 2 - S 1 2 ^ 2 with hD_def
  have hD : D ≠ 0 := hdet_eq ▸ (hS.submatrix hinj).det_pos.ne'
  let β : Fin 2 → ℝ :=
    ![(S 0 1 * S 2 2 - S 0 2 * S 1 2) / D, (S 0 2 * S 1 1 - S 0 1 * S 1 2) / D]
  have hβ (k : Fin 2) : ∑ l : Fin 2, β l * S (![1, 2] l) (![1, 2] k) = S 0 (![1, 2] k) := by
    rw [Fin.sum_univ_two]
    fin_cases k
    · simp only [β, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, h21]
      field_simp [hD]; rw [hD_def]; ring
    · simp only [β, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hD]; rw [hD_def]; ring
  have hpair := condDistrib_integral_eval_multivariateGaussian_ae_eq μ hS 0 hinj β hβ
    MeasurableEquiv.finTwoArrow (volume_preserving_finTwoArrow ℝ)
  have hrhs (p : ℝ × ℝ) :
      μ 0 + ∑ l : Fin 2, β l * (MeasurableEquiv.finTwoArrow.symm p l - μ (![1, 2] l)) =
        trivGaussianCondMeanX μ S p := by
    simp only [Fin.sum_univ_two, β, MeasurableEquiv.finTwoArrow_symm_apply,
      Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      trivGaussianCondMeanX_apply, ← hD_def]
    field_simp [hD]
  exact ⟨hpair.1.trans (.of_forall hrhs), hpair.2.trans (.of_forall hrhs)⟩

private theorem condDistrib_integral_trivGaussianY_both (μ : EuclideanSpace ℝ (Fin 3))
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosDef) :
    ((fun p : ℝ × ℝ ↦
        ∫ u, u ∂(condDistrib (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1)
          (fun v ↦ (v 0, v 2)) (multivariateGaussian μ S) p)) =ᵐ[
        (multivariateGaussian μ S).map (fun v ↦ (v 0, v 2))]
      trivGaussianCondMeanY μ S) ∧
      ((fun p : ℝ × ℝ ↦
        ∫ u, u ∂(condDistrib (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1)
          (fun v ↦ (v 0, v 2)) (multivariateGaussian μ S) p)) =ᵐ[volume]
      trivGaussianCondMeanY μ S) := by
  have hSymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have hinj : Function.Injective (![0, 2] : Fin 2 → Fin 3) := by decide
  have h10 : S 1 0 = S 0 1 := hSymm.apply 0 1
  have h20 : S 2 0 = S 0 2 := hSymm.apply 0 2
  have hdet_eq : (S.submatrix ![0, 2] ![0, 2]).det = S 0 0 * S 2 2 - S 0 2 ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h20, sq]
  set D : ℝ := S 0 0 * S 2 2 - S 0 2 ^ 2 with hD_def
  have hD : D ≠ 0 := hdet_eq ▸ (hS.submatrix hinj).det_pos.ne'
  let β : Fin 2 → ℝ :=
    ![(S 0 1 * S 2 2 - S 1 2 * S 0 2) / D, (S 1 2 * S 0 0 - S 0 1 * S 0 2) / D]
  have hβ (k : Fin 2) : ∑ l : Fin 2, β l * S (![0, 2] l) (![0, 2] k) = S 1 (![0, 2] k) := by
    rw [Fin.sum_univ_two]
    fin_cases k
    · simp only [β, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, h10, h20]
      field_simp [hD]; rw [hD_def]; ring
    · simp only [β, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hD]; rw [hD_def]; ring
  have hpair := condDistrib_integral_eval_multivariateGaussian_ae_eq μ hS 1 hinj β hβ
    MeasurableEquiv.finTwoArrow (volume_preserving_finTwoArrow ℝ)
  have hrhs (p : ℝ × ℝ) :
      μ 1 + ∑ l : Fin 2, β l * (MeasurableEquiv.finTwoArrow.symm p l - μ (![0, 2] l)) =
        trivGaussianCondMeanY μ S p := by
    simp only [Fin.sum_univ_two, β, MeasurableEquiv.finTwoArrow_symm_apply,
      Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      trivGaussianCondMeanY_apply, ← hD_def]
    field_simp [hD]
  exact ⟨hpair.1.trans (.of_forall hrhs), hpair.2.trans (.of_forall hrhs)⟩

private theorem condDistrib_integral_trivGaussianZ_both (μ : EuclideanSpace ℝ (Fin 3))
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosDef) :
    ((fun p : ℝ × ℝ ↦
        ∫ u, u ∂(condDistrib (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2)
          (fun v ↦ (v 0, v 1)) (multivariateGaussian μ S) p)) =ᵐ[
        (multivariateGaussian μ S).map (fun v ↦ (v 0, v 1))]
      trivGaussianCondMeanZ μ S) ∧
      ((fun p : ℝ × ℝ ↦
        ∫ u, u ∂(condDistrib (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2)
          (fun v ↦ (v 0, v 1)) (multivariateGaussian μ S) p)) =ᵐ[volume]
      trivGaussianCondMeanZ μ S) := by
  have hSymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have hinj : Function.Injective (![0, 1] : Fin 2 → Fin 3) := by decide
  have h10 : S 1 0 = S 0 1 := hSymm.apply 0 1
  have h20 : S 2 0 = S 0 2 := hSymm.apply 0 2
  have h21 : S 2 1 = S 1 2 := hSymm.apply 1 2
  have hdet_eq : (S.submatrix ![0, 1] ![0, 1]).det = S 0 0 * S 1 1 - S 0 1 ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h10, sq]
  set D : ℝ := S 0 0 * S 1 1 - S 0 1 ^ 2 with hD_def
  have hD : D ≠ 0 := hdet_eq ▸ (hS.submatrix hinj).det_pos.ne'
  let β : Fin 2 → ℝ :=
    ![(S 0 2 * S 1 1 - S 1 2 * S 0 1) / D, (S 1 2 * S 0 0 - S 0 2 * S 0 1) / D]
  have hβ (k : Fin 2) : ∑ l : Fin 2, β l * S (![0, 1] l) (![0, 1] k) = S 2 (![0, 1] k) := by
    rw [Fin.sum_univ_two]
    fin_cases k
    · simp only [β, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, h10, h20]
      field_simp [hD]; rw [hD_def]; ring
    · simp only [β, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, h21]
      field_simp [hD]; rw [hD_def]; ring
  have hpair := condDistrib_integral_eval_multivariateGaussian_ae_eq μ hS 2 hinj β hβ
    MeasurableEquiv.finTwoArrow (volume_preserving_finTwoArrow ℝ)
  have hrhs (p : ℝ × ℝ) :
      μ 2 + ∑ l : Fin 2, β l * (MeasurableEquiv.finTwoArrow.symm p l - μ (![0, 1] l)) =
        trivGaussianCondMeanZ μ S p := by
    simp only [Fin.sum_univ_two, β, MeasurableEquiv.finTwoArrow_symm_apply,
      Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      trivGaussianCondMeanZ_apply, ← hD_def]
    field_simp [hD]
  exact ⟨hpair.1.trans (.of_forall hrhs), hpair.2.trans (.of_forall hrhs)⟩

/-- For $(X, Y, Z) \sim \mathcal{N}(\mu, S)$ with `S.PosDef`, the integral of the regular
conditional distribution of $X$ given $(Y, Z)$ equals `trivGaussianCondMeanX μ S` almost everywhere
with respect to Lebesgue measure on $\mathbb{R} \times \mathbb{R}$. -/
theorem condDistrib_integral_trivGaussianX_ae_eq (μ : EuclideanSpace ℝ (Fin 3))
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosDef) :
    (fun p : ℝ × ℝ ↦
      ∫ u, u ∂(condDistrib (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0)
        (fun v ↦ (v 1, v 2)) (multivariateGaussian μ S) p)) =ᵐ[volume]
      trivGaussianCondMeanX μ S :=
  (condDistrib_integral_trivGaussianX_both μ hS).2

/-- For $(X, Y, Z) \sim \mathcal{N}(\mu, S)$ with `S.PosDef`, the integral of the regular
conditional distribution of $Y$ given $(X, Z)$ equals `trivGaussianCondMeanY μ S` almost everywhere
with respect to Lebesgue measure on $\mathbb{R} \times \mathbb{R}$. -/
theorem condDistrib_integral_trivGaussianY_ae_eq (μ : EuclideanSpace ℝ (Fin 3))
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosDef) :
    (fun p : ℝ × ℝ ↦
      ∫ u, u ∂(condDistrib (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1)
        (fun v ↦ (v 0, v 2)) (multivariateGaussian μ S) p)) =ᵐ[volume]
      trivGaussianCondMeanY μ S :=
  (condDistrib_integral_trivGaussianY_both μ hS).2

/-- For $(X, Y, Z) \sim \mathcal{N}(\mu, S)$ with `S.PosDef`, the integral of the regular
conditional distribution of $Z$ given $(X, Y)$ equals `trivGaussianCondMeanZ μ S` almost everywhere
with respect to Lebesgue measure on $\mathbb{R} \times \mathbb{R}$. -/
theorem condDistrib_integral_trivGaussianZ_ae_eq (μ : EuclideanSpace ℝ (Fin 3))
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosDef) :
    (fun p : ℝ × ℝ ↦
      ∫ u, u ∂(condDistrib (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2)
        (fun v ↦ (v 0, v 1)) (multivariateGaussian μ S) p)) =ᵐ[volume]
      trivGaussianCondMeanZ μ S :=
  (condDistrib_integral_trivGaussianZ_both μ hS).2

/-- For $(X, Y, Z) \sim \mathcal{N}(\mu, S)$ with `S.PosDef`, the integral of the regular
conditional distribution of $X$ given $(Y, Z)$ equals `trivGaussianCondMeanX μ S` almost everywhere
under the marginal distribution of $(Y, Z)$. -/
theorem condDistrib_integral_trivGaussianX_ae_eq_map (μ : EuclideanSpace ℝ (Fin 3))
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosDef) :
    (fun p : ℝ × ℝ ↦
      ∫ u, u ∂(condDistrib (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0)
        (fun v ↦ (v 1, v 2)) (multivariateGaussian μ S) p)) =ᵐ[
      (multivariateGaussian μ S).map (fun v ↦ (v 1, v 2))]
      trivGaussianCondMeanX μ S :=
  (condDistrib_integral_trivGaussianX_both μ hS).1

/-- For $(X, Y, Z) \sim \mathcal{N}(\mu, S)$ with `S.PosDef`, the integral of the regular
conditional distribution of $Y$ given $(X, Z)$ equals `trivGaussianCondMeanY μ S` almost everywhere
under the marginal distribution of $(X, Z)$. -/
theorem condDistrib_integral_trivGaussianY_ae_eq_map (μ : EuclideanSpace ℝ (Fin 3))
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosDef) :
    (fun p : ℝ × ℝ ↦
      ∫ u, u ∂(condDistrib (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1)
        (fun v ↦ (v 0, v 2)) (multivariateGaussian μ S) p)) =ᵐ[
      (multivariateGaussian μ S).map (fun v ↦ (v 0, v 2))]
      trivGaussianCondMeanY μ S :=
  (condDistrib_integral_trivGaussianY_both μ hS).1

/-- For $(X, Y, Z) \sim \mathcal{N}(\mu, S)$ with `S.PosDef`, the integral of the regular
conditional distribution of $Z$ given $(X, Y)$ equals `trivGaussianCondMeanZ μ S` almost everywhere
under the marginal distribution of $(X, Y)$. -/
theorem condDistrib_integral_trivGaussianZ_ae_eq_map (μ : EuclideanSpace ℝ (Fin 3))
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosDef) :
    (fun p : ℝ × ℝ ↦
      ∫ u, u ∂(condDistrib (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2)
        (fun v ↦ (v 0, v 1)) (multivariateGaussian μ S) p)) =ᵐ[
      (multivariateGaussian μ S).map (fun v ↦ (v 0, v 1))]
      trivGaussianCondMeanZ μ S :=
  (condDistrib_integral_trivGaussianZ_both μ hS).1

/-! ### Concrete Trivariate Covariance Matrices -/

/-- The primary $3 \times 3$ covariance matrix with unit variances and pairwise covariances
`1 / 2`, `3 / 10`, and `2 / 5`. -/
def paperCovMatrix1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 1 / 2, 3 / 10], ![1 / 2, 1, 2 / 5], ![3 / 10, 2 / 5, 1]]

/-- Defining formula for `paperCovMatrix1`. -/
theorem paperCovMatrix1_def :
    paperCovMatrix1 =
      Matrix.of ![![1, 1 / 2, 3 / 10], ![1 / 2, 1, 2 / 5], ![3 / 10, 2 / 5, 1]] := by rfl

/-- Entrywise evaluation of `paperCovMatrix1`. -/
@[simp, grind =]
theorem paperCovMatrix1_apply (i j : Fin 3) :
    paperCovMatrix1 i j =
      ![![1, 1 / 2, 3 / 10], ![1 / 2, 1, 2 / 5], ![3 / 10, 2 / 5, 1]] i j := by rfl

/-- The covariance matrix `paperCovMatrix1` is symmetric. -/
theorem isSymm_paperCovMatrix1 : paperCovMatrix1.IsSymm := by
  rw [Matrix.IsSymm.ext_iff]; intro i j; fin_cases i <;> fin_cases j <;> norm_num [paperCovMatrix1]

/-- The determinant of `paperCovMatrix1` is `31 / 50`. -/
@[simp]
theorem det_paperCovMatrix1 : paperCovMatrix1.det = 31 / 50 := by
  rw [det_eq_sarrus_of_isSymm isSymm_paperCovMatrix1]; norm_num [paperCovMatrix1]

/-- The covariance matrix `paperCovMatrix1` is positive definite. -/
theorem posDef_paperCovMatrix1 : paperCovMatrix1.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr isSymm_paperCovMatrix1) fun x hx ↦ ?_
  have hquad :
      star x ⬝ᵥ (paperCovMatrix1 *ᵥ x) =
        (x 0 + (1 / 2) * x 1 + (3 / 10) * x 2) ^ 2 +
          (3 / 4) * (x 1 + (1 / 3) * x 2) ^ 2 +
          (62 / 75) * x 2 ^ 2 := by
    simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      paperCovMatrix1_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hquad]
  by_contra hle
  push Not at hle
  have hsq0 : 0 ≤ (x 0 + (1 / 2) * x 1 + (3 / 10) * x 2) ^ 2 := sq_nonneg _
  have hsq1 : 0 ≤ (x 1 + (1 / 3) * x 2) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ x 2 ^ 2 := sq_nonneg _
  have hz2 : x 2 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hz1 : x 1 = 0 := by
    linear_combination (sq_eq_zero_iff.mp (by nlinarith : (x 1 + (1 / 3) * x 2) ^ 2 = 0)) -
      (1 / 3) * hz2
  have hz0 : x 0 = 0 := by
    linear_combination
      (sq_eq_zero_iff.mp (by nlinarith : (x 0 + (1 / 2) * x 1 + (3 / 10) * x 2) ^ 2 = 0)) -
        (1 / 2) * hz1 - (3 / 10) * hz2
  apply hx
  ext i
  fin_cases i <;> assumption

/-- The inverse of `paperCovMatrix1` differs from its unscaled symmetric cofactor matrix
`trivCofactorMatrix paperCovMatrix1` because `paperCovMatrix1.det ≠ 1`. -/
theorem inv_paperCovMatrix1_ne_trivCofactorMatrix :
    paperCovMatrix1⁻¹ ≠ trivCofactorMatrix paperCovMatrix1 := by
  rw [inv_eq_inv_det_smul_trivCofactorMatrix isSymm_paperCovMatrix1 (by simp),
    det_paperCovMatrix1]
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
  norm_num [Matrix.smul_apply, trivCofactorMatrix, trivCofactor11, paperCovMatrix1] at h00

/-- At the nonzero point `(1, 0, 0)`, the centered multivariate Gaussian density for
`paperCovMatrix1` differs from the expression omitting the factor `1 / 2` in the quadratic
exponent. -/
theorem multivariateGaussianPDFReal_paperCovMatrix1_ne_unhalved :
    TauCeti.Probability.multivariateGaussianPDFReal 0 paperCovMatrix1 (WithLp.toLp 2 ![1, 0, 0]) ≠
      (2 * Real.pi) ^ (-(3 : ℝ) / 2) * paperCovMatrix1.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ),
          paperCovMatrix1⁻¹.toEuclideanLin (WithLp.toLp 2 ![1, 0, 0])⟫) := by
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  rw [congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def 0 paperCovMatrix1) x]
  have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
  have hq : ⟪x, paperCovMatrix1⁻¹.toEuclideanLin x⟫ = 42 / 31 := by
    rw [inv_eq_inv_det_smul_trivCofactorMatrix isSymm_paperCovMatrix1 (by simp),
      det_paperCovMatrix1]
    simp [x, PiLp.inner_apply, Matrix.toLpLin_apply, Fin.sum_univ_three, trivCofactorMatrix,
      trivCofactor11, trivCofactor12, trivCofactor13]
    norm_num
  rw [hcard, sub_zero, hq, det_paperCovMatrix1]
  intro h
  linarith [Real.exp_injective (mul_left_cancel₀ (by positivity) h)]

/-- Closed-form conditional mean of $X$ given $(Y, Z) = (y, z)$ for centered `paperCovMatrix1`. -/
theorem trivGaussianCondMeanX_paperCovMatrix1 (y z : ℝ) :
    trivGaussianCondMeanX 0 paperCovMatrix1 (y, z) = (19 / 42) * y + (5 / 42) * z := by
  simp only [trivGaussianCondMeanX_apply, PiLp.zero_apply, paperCovMatrix1_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Closed-form conditional mean of $Y$ given $(X, Z) = (x, z)$ for centered `paperCovMatrix1`. -/
theorem trivGaussianCondMeanY_paperCovMatrix1 (x z : ℝ) :
    trivGaussianCondMeanY 0 paperCovMatrix1 (x, z) = (38 / 91) * x + (25 / 91) * z := by
  simp only [trivGaussianCondMeanY_apply, PiLp.zero_apply, paperCovMatrix1_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Closed-form conditional mean of $Z$ given $(X, Y) = (x, y)$ for centered `paperCovMatrix1`. -/
theorem trivGaussianCondMeanZ_paperCovMatrix1 (x y : ℝ) :
    trivGaussianCondMeanZ 0 paperCovMatrix1 (x, y) = (2 / 15) * x + (1 / 3) * y := by
  simp only [trivGaussianCondMeanZ_apply, PiLp.zero_apply, paperCovMatrix1_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- The increased-covariance $3 \times 3$ matrix with unit variances and pairwise covariances
`4 / 5`, `3 / 5`, and `2 / 5`. -/
def paperCovMatrix2 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 4 / 5, 3 / 5], ![4 / 5, 1, 2 / 5], ![3 / 5, 2 / 5, 1]]

/-- Defining formula for `paperCovMatrix2`. -/
theorem paperCovMatrix2_def :
    paperCovMatrix2 =
      Matrix.of ![![1, 4 / 5, 3 / 5], ![4 / 5, 1, 2 / 5], ![3 / 5, 2 / 5, 1]] := by rfl

/-- Entrywise evaluation of `paperCovMatrix2`. -/
@[simp, grind =]
theorem paperCovMatrix2_apply (i j : Fin 3) :
    paperCovMatrix2 i j =
      ![![1, 4 / 5, 3 / 5], ![4 / 5, 1, 2 / 5], ![3 / 5, 2 / 5, 1]] i j := by rfl

/-- The covariance matrix `paperCovMatrix2` is symmetric. -/
theorem isSymm_paperCovMatrix2 : paperCovMatrix2.IsSymm := by
  rw [Matrix.IsSymm.ext_iff]; intro i j; fin_cases i <;> fin_cases j <;> norm_num [paperCovMatrix2]

/-- The determinant of `paperCovMatrix2` is `28 / 125`. -/
@[simp]
theorem det_paperCovMatrix2 : paperCovMatrix2.det = 28 / 125 := by
  rw [det_eq_sarrus_of_isSymm isSymm_paperCovMatrix2]; norm_num [paperCovMatrix2]

/-- The covariance matrix `paperCovMatrix2` is positive definite. -/
theorem posDef_paperCovMatrix2 : paperCovMatrix2.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr isSymm_paperCovMatrix2) fun x hx ↦ ?_
  have hquad :
      star x ⬝ᵥ (paperCovMatrix2 *ᵥ x) =
        (x 0 + (4 / 5) * x 1 + (3 / 5) * x 2) ^ 2 +
          (9 / 25) * (x 1 - (2 / 9) * x 2) ^ 2 +
          (28 / 45) * x 2 ^ 2 := by
    simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      paperCovMatrix2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hquad]
  by_contra hle
  push Not at hle
  have hsq0 : 0 ≤ (x 0 + (4 / 5) * x 1 + (3 / 5) * x 2) ^ 2 := sq_nonneg _
  have hsq1 : 0 ≤ (x 1 - (2 / 9) * x 2) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ x 2 ^ 2 := sq_nonneg _
  have hz2 : x 2 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hz1 : x 1 = 0 := by
    linear_combination (sq_eq_zero_iff.mp (by nlinarith : (x 1 - (2 / 9) * x 2) ^ 2 = 0)) +
      (2 / 9) * hz2
  have hz0 : x 0 = 0 := by
    linear_combination
      (sq_eq_zero_iff.mp (by nlinarith : (x 0 + (4 / 5) * x 1 + (3 / 5) * x 2) ^ 2 = 0)) -
        (4 / 5) * hz1 - (3 / 5) * hz2
  apply hx
  ext i
  fin_cases i <;> assumption

/-- Closed-form conditional mean of $X$ given $(Y, Z) = (y, z)$ for centered `paperCovMatrix2`. -/
theorem trivGaussianCondMeanX_paperCovMatrix2 (y z : ℝ) :
    trivGaussianCondMeanX 0 paperCovMatrix2 (y, z) = (2 / 3) * y + (1 / 3) * z := by
  simp only [trivGaussianCondMeanX_apply, PiLp.zero_apply, paperCovMatrix2_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Closed-form conditional mean of $Y$ given $(X, Z) = (x, z)$ for centered `paperCovMatrix2`. -/
theorem trivGaussianCondMeanY_paperCovMatrix2 (x z : ℝ) :
    trivGaussianCondMeanY 0 paperCovMatrix2 (x, z) = (7 / 8) * x - (1 / 8) * z := by
  simp only [trivGaussianCondMeanY_apply, PiLp.zero_apply, paperCovMatrix2_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Closed-form conditional mean of $Z$ given $(X, Y) = (x, y)$ for centered `paperCovMatrix2`. -/
theorem trivGaussianCondMeanZ_paperCovMatrix2 (x y : ℝ) :
    trivGaussianCondMeanZ 0 paperCovMatrix2 (x, y) = (7 / 9) * x - (2 / 9) * y := by
  simp only [trivGaussianCondMeanZ_apply, PiLp.zero_apply, paperCovMatrix2_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Exact conditional mean of $X$ given $(Y, Z) = (0, -3)$ for centered `paperCovMatrix2`,
corresponding to both evaluation points $(-2, 0, -3)$ and $(-3, 0, -3)$. -/
theorem trivGaussianCondMeanX_paperCovMatrix2_zero_neg_three :
    trivGaussianCondMeanX 0 paperCovMatrix2 (0, -3) = -1 := by
  rw [trivGaussianCondMeanX_paperCovMatrix2]; norm_num

/-- Exact conditional mean of $Y$ given $(X, Z) = (-2, -3)$ for centered `paperCovMatrix2`,
corresponding to the evaluation point $(-2, 0, -3)$. -/
theorem trivGaussianCondMeanY_paperCovMatrix2_neg_two_neg_three :
    trivGaussianCondMeanY 0 paperCovMatrix2 (-2, -3) = -(11 / 8) := by
  rw [trivGaussianCondMeanY_paperCovMatrix2]; norm_num

/-- Exact conditional mean of $Z$ given $(X, Y) = (-2, 0)$ for centered `paperCovMatrix2`,
corresponding to the evaluation point $(-2, 0, -3)$. -/
theorem trivGaussianCondMeanZ_paperCovMatrix2_neg_two_zero :
    trivGaussianCondMeanZ 0 paperCovMatrix2 (-2, 0) = -(14 / 9) := by
  rw [trivGaussianCondMeanZ_paperCovMatrix2]; norm_num

/-- Exact conditional mean of $Y$ given $(X, Z) = (-3, -3)$ for centered `paperCovMatrix2`,
corresponding to the evaluation point $(-3, 0, -3)$. -/
theorem trivGaussianCondMeanY_paperCovMatrix2_neg_three_neg_three :
    trivGaussianCondMeanY 0 paperCovMatrix2 (-3, -3) = -(9 / 4) := by
  rw [trivGaussianCondMeanY_paperCovMatrix2]; norm_num

/-- Exact conditional mean of $Z$ given $(X, Y) = (-3, 0)$ for centered `paperCovMatrix2`,
corresponding to the evaluation point $(-3, 0, -3)$. -/
theorem trivGaussianCondMeanZ_paperCovMatrix2_neg_three_zero :
    trivGaussianCondMeanZ 0 paperCovMatrix2 (-3, 0) = -(7 / 3) := by
  rw [trivGaussianCondMeanZ_paperCovMatrix2]; norm_num

/-! ### Equicorrelated n-Variate Gaussian Family -/

/-- The $n \times n$ equicorrelated covariance matrix with diagonal entries `1` and off-diagonal
entries `ρ`. -/
def equicorrMatrix (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else ρ

/-- Defining formula for `equicorrMatrix`. -/
theorem equicorrMatrix_def (n : ℕ) (ρ : ℝ) :
    equicorrMatrix n ρ = Matrix.of fun i j ↦ if i = j then 1 else ρ := by rfl

/-- Entrywise evaluation of `equicorrMatrix`. -/
@[simp, grind =]
theorem equicorrMatrix_apply (n : ℕ) (ρ : ℝ) (i j : Fin n) :
    equicorrMatrix n ρ i j = if i = j then 1 else ρ := by rfl

/-- Diagonal entries of `equicorrMatrix n ρ` equal `1`. -/
theorem equicorrMatrix_apply_self (n : ℕ) (ρ : ℝ) (i : Fin n) :
    equicorrMatrix n ρ i i = 1 := by simp

/-- Off-diagonal entries of `equicorrMatrix n ρ` equal `ρ`. -/
theorem equicorrMatrix_apply_ne {n : ℕ} (ρ : ℝ) {i j : Fin n} (h : i ≠ j) :
    equicorrMatrix n ρ i j = ρ := by simp [h]

/-- The equicorrelated matrix `equicorrMatrix n ρ` is symmetric for all `n` and `ρ`. -/
theorem isSymm_equicorrMatrix (n : ℕ) (ρ : ℝ) : (equicorrMatrix n ρ).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]; intro i j; simp [eq_comm]

/-- Quadratic-form decomposition of `equicorrMatrix n ρ`:
$v^\top \Sigma_\rho v = (1 - \rho) \sum_i v_i^2 + \rho (\sum_i v_i)^2$. -/
theorem dotProduct_equicorrMatrix_mulVec (n : ℕ) (ρ : ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ (equicorrMatrix n ρ *ᵥ v) =
      (1 - ρ) * (∑ i : Fin n, v i ^ 2) + ρ * (∑ i : Fin n, v i) ^ 2 := by
  have hentry (i j : Fin n) :
      (if i = j then (1 : ℝ) else ρ) = ρ + if i = j then 1 - ρ else 0 := by
    split_ifs <;> ring
  have hmulVec (i : Fin n) :
      (equicorrMatrix n ρ *ᵥ v) i = ρ * (∑ j : Fin n, v j) + (1 - ρ) * v i := by
    simp only [Matrix.mulVec, dotProduct, equicorrMatrix_apply, hentry, add_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  rw [dotProduct]
  simp_rw [hmulVec, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin n, v i * (ρ * ∑ j : Fin n, v j)) = ρ * (∑ i : Fin n, v i) ^ 2 := by
    calc
      (∑ i : Fin n, v i * (ρ * ∑ j : Fin n, v j)) =
          ∑ i : Fin n, (ρ * ∑ j : Fin n, v j) * v i :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ = (ρ * ∑ j : Fin n, v j) * ∑ i : Fin n, v i := (Finset.mul_sum _ _ _).symm
      _ = ρ * (∑ i : Fin n, v i) ^ 2 := by ring
  have h2 : (∑ i : Fin n, v i * ((1 - ρ) * v i)) = (1 - ρ) * ∑ i : Fin n, v i ^ 2 := by
    calc
      (∑ i : Fin n, v i * ((1 - ρ) * v i)) = ∑ i : Fin n, (1 - ρ) * v i ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (1 - ρ) * ∑ i : Fin n, v i ^ 2 := (Finset.mul_sum _ _ _).symm
  rw [h1, h2, add_comm]

/-- For $0 \le \rho \le 1$, `equicorrMatrix n ρ` is positive semidefinite in every dimension `n`. -/
theorem posSemidef_equicorrMatrix (n : ℕ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    (equicorrMatrix n ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_equicorrMatrix n ρ)) fun v ↦ ?_
  rw [star_trivial, dotProduct_equicorrMatrix_mulVec]
  have hsum_sq : 0 ≤ ∑ i : Fin n, v i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ₁
  positivity

/-- For $0 \le \rho < 1$, `equicorrMatrix n ρ` is positive definite in every dimension `n`. -/
theorem posDef_equicorrMatrix_of_nonneg (n : ℕ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (equicorrMatrix n ρ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_equicorrMatrix n ρ)) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_equicorrMatrix_mulVec]
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, v i ≠ 0 := Function.ne_iff.mp hv
  have hsum_pos : 0 < ∑ i : Fin n, v i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg (v i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hterm1 : 0 < (1 - ρ) * ∑ i : Fin n, v i ^ 2 := mul_pos (sub_pos.mpr hρ₁) hsum_pos
  have hterm2 : 0 ≤ ρ * (∑ i : Fin n, v i) ^ 2 := mul_nonneg hρ₀ (sq_nonneg _)
  linarith

/-- For $0 < \rho < 1$, `equicorrMatrix n ρ` is positive definite in every dimension `n`. -/
theorem posDef_equicorrMatrix (n : ℕ) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    (equicorrMatrix n ρ).PosDef :=
  posDef_equicorrMatrix_of_nonneg n hρ₀.le hρ₁

/-- Linear conditional-mean formula $(\rho / (1 + (n - 2)\rho)) \sum_{j \ne i} w_j$ for the
$i$th coordinate of a centered equicorrelated $n$-variate Gaussian given the other $n - 1$
coordinates. -/
def equicorrCondMean (n : ℕ) (ρ : ℝ) {i : Fin n} (w : {j : Fin n // j ≠ i} → ℝ) : ℝ :=
  (ρ / (1 + ((n : ℝ) - 2) * ρ)) * ∑ j : {j : Fin n // j ≠ i}, w j

/-- Defining formula for `equicorrCondMean`. -/
theorem equicorrCondMean_def (n : ℕ) (ρ : ℝ) (i : Fin n) :
    equicorrCondMean n ρ (i := i) = fun w ↦
      (ρ / (1 + ((n : ℝ) - 2) * ρ)) * ∑ j : {j : Fin n // j ≠ i}, w j := by rfl

/-- Pointwise evaluation of `equicorrCondMean`. -/
@[simp, grind =]
theorem equicorrCondMean_apply (n : ℕ) (ρ : ℝ) {i : Fin n}
    (w : {j : Fin n // j ≠ i} → ℝ) :
    equicorrCondMean n ρ w =
      (ρ / (1 + ((n : ℝ) - 2) * ρ)) * ∑ j : {j : Fin n // j ≠ i}, w j := by rfl

/-- Continuity of `equicorrCondMean n ρ`. -/
@[fun_prop]
theorem continuous_equicorrCondMean (n : ℕ) (ρ : ℝ) (i : Fin n) :
    Continuous (equicorrCondMean n ρ (i := i)) := by
  rw [equicorrCondMean_def]; fun_prop

/-- For $0 < \rho < 1$ and each coordinate `i : Fin n`, the integral of the regular conditional
distribution of `v i` given `(v j)_{j ≠ i}` under `multivariateGaussian 0 (equicorrMatrix n ρ)`
equals `(ρ / (1 + (n - 2) * ρ)) * ∑ j : {j : Fin n // j ≠ i}, w j` almost everywhere with respect
to Lebesgue measure. -/
theorem condDistrib_integral_equicorrMatrix_ae_eq {n : ℕ} {ρ : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (i : Fin n) :
    (fun w : ({j : Fin n // j ≠ i} → ℝ) ↦
      ∫ u, u ∂(condDistrib (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
        (fun v (j : {j : Fin n // j ≠ i}) ↦ v j.1)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (equicorrMatrix n ρ)) w)) =ᵐ[volume]
      fun w ↦ (ρ / (1 + ((n : ℝ) - 2) * ρ)) * ∑ j : {j : Fin n // j ≠ i}, w j := by
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  have hdenom_pos : 0 < 1 + ((n : ℝ) - 2) * ρ := by
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · norm_num; linarith
    · have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hnonneg : 0 ≤ ((n : ℝ) - 2) * ρ := mul_nonneg (sub_nonneg.mpr hn2_real) hρ₀.le
      linarith
  have hdenom_ne : 1 + ((n : ℝ) - 2) * ρ ≠ 0 := hdenom_pos.ne'
  let c : ℝ := ρ / (1 + ((n : ℝ) - 2) * ρ)
  let β : {j : Fin n // j ≠ i} → ℝ := fun _ ↦ c
  have hcard : (Fintype.card {j : Fin n // j ≠ i} : ℝ) = (n : ℝ) - 1 := by
    have hc : Fintype.card {j : Fin n // j ≠ i} = n - 1 := by simp [Fintype.card_subtype_compl]
    rw [hc, Nat.cast_sub hn1, Nat.cast_one]
  have hβ (k : {j : Fin n // j ≠ i}) :
      ∑ l : {j : Fin n // j ≠ i}, β l * equicorrMatrix n ρ l.1 k.1 = equicorrMatrix n ρ i k.1 := by
    rw [equicorrMatrix_apply_ne ρ k.2.symm]
    have hentry (l : {j : Fin n // j ≠ i}) :
        equicorrMatrix n ρ l.1 k.1 = ρ + if l = k then 1 - ρ else 0 := by
      rw [equicorrMatrix_apply]
      by_cases hlk : l = k
      · subst hlk; simp
      · have hval : l.1 ≠ k.1 := fun hv ↦ hlk (Subtype.ext hv)
        simp [hlk, hval]
    calc
      ∑ l : {j : Fin n // j ≠ i}, β l * equicorrMatrix n ρ l.1 k.1 =
          c * ∑ l : {j : Fin n // j ≠ i}, equicorrMatrix n ρ l.1 k.1 :=
        (Finset.mul_sum _ _ _).symm
      _ = c * ∑ l : {j : Fin n // j ≠ i}, (ρ + if l = k then 1 - ρ else 0) := by simp_rw [hentry]
      _ = c * ((Fintype.card {j : Fin n // j ≠ i} : ℝ) * ρ + (1 - ρ)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      _ = c * (1 + ((n : ℝ) - 2) * ρ) := by rw [hcard]; ring
      _ = ρ := div_mul_cancel₀ ρ hdenom_ne
  have hmain := (condDistrib_integral_eval_multivariateGaussian_ae_eq
    (0 : EuclideanSpace ℝ (Fin n)) (posDef_equicorrMatrix n hρ₀ hρ₁) i Subtype.val_injective β hβ
    (MeasurableEquiv.refl ({j : Fin n // j ≠ i} → ℝ)) (MeasurePreserving.id volume)).2
  refine hmain.trans (.of_forall fun w ↦ ?_)
  simp [β, c, Finset.mul_sum]

/-- Latent-factor rectangular $n \times (n + 1)$ matrix realizing `equicorrMatrix n ρ` from $n + 1$
independent standard Gaussians when $0 \le \rho \le 1$. -/
private def equicorrFactorMatrix (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  Matrix.of fun i k ↦ if k = 0 then √ρ else if k = i.succ then √(1 - ρ) else 0

private theorem equicorrFactorMatrix_mul_transpose (n : ℕ) {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    equicorrFactorMatrix n ρ * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *
      (equicorrFactorMatrix n ρ).transpose = equicorrMatrix n ρ := by
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ₁
  ext i j
  rw [Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [equicorrFactorMatrix, Matrix.transpose_apply, Matrix.of_apply, ↓reduceIte,
    Fin.succ_ne_zero, Fin.succ_inj, Real.mul_self_sqrt hρ₀, equicorrMatrix_apply]
  have hterm (m : Fin n) :
      (if m = i then √(1 - ρ) else 0) * (if m = j then √(1 - ρ) else 0) =
        if m = i then (if i = j then 1 - ρ else 0) else 0 := by
    split_ifs with hmi hmj hij <;> simp_all [Real.mul_self_sqrt h1ρ]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs <;> ring

private theorem equicorrFactorMatrix_toEuclideanLin_apply (n : ℕ) (ρ : ℝ)
    (z : Fin (n + 1) → ℝ) (i : Fin n) :
    ((equicorrFactorMatrix n ρ).toEuclideanLin (WithLp.toLp 2 z)) i =
      √ρ * z 0 + √(1 - ρ) * z i.succ := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    equicorrFactorMatrix, Matrix.of_apply, ↓reduceIte, Fin.succ_ne_zero, Fin.succ_inj, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ]

/-- Latent-factor identity for all subset moments of a centered equicorrelated Gaussian: for
$0 \le \rho \le 1$ and any subset `S : Finset (Fin n)`,
$\mathbb{E}[\prod_{i \in S} X_i] = \mathbb{E}[(\sqrt{\rho}\, Z_0)^{|S|}]$ where
$Z_0 \sim \mathcal{N}(0, 1)$. -/
theorem integral_prod_equicorrMatrix_eq {n : ℕ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (S : Finset (Fin n)) :
    (∫ v : EuclideanSpace ℝ (Fin n), (∏ i ∈ S, v i)
      ∂(multivariateGaussian 0 (equicorrMatrix n ρ))) =
      ∫ z₀ : ℝ, (√ρ * z₀) ^ S.card ∂(gaussianReal 0 1) := by
  let γ₁ : Measure ℝ := gaussianReal 0 1
  let γ : Fin (n + 1) → Measure ℝ := fun _ ↦ γ₁
  let γ_tail : Fin n → Measure ℝ := fun _ ↦ γ₁
  let L := equicorrFactorMatrix n ρ
  let T : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ L.toEuclideanLin (WithLp.toLp 2 z)
  have hT_meas : Measurable T := by fun_prop
  have hlaw :
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (equicorrMatrix n ρ) =
        (Measure.pi γ).map T := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin (n + 1))) Matrix.PosSemidef.one L 0
    simp only [map_zero, add_zero] at haff
    rw [equicorrFactorMatrix_mul_transpose n hρ₀ hρ₁] at haff
    rw [← haff, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ ∏ i ∈ S, v i
  have hF_meas : Measurable F := Finset.measurable_prod S fun i _ ↦ by fun_prop
  have hF_int : Integrable F (multivariateGaussian 0 (equicorrMatrix n ρ)) := by
    have hpow := TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) 0 (equicorrMatrix n ρ) (fun i ↦ if i ∈ S then 1 else 0)
    refine hpow.congr (.of_forall fun v ↦ ?_)
    calc
      (∏ i : Fin n, (v i - (0 : EuclideanSpace ℝ (Fin n)) i) ^ (if i ∈ S then 1 else 0)) =
          ∏ i : Fin n, if i ∈ S then v i else 1 := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ S <;> simp [hi]
      _ = ∏ i ∈ S, v i := by rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [hlaw, integral_map hT_meas.aemeasurable hF_meas.aestronglyMeasurable]
  have hT_int : Integrable (F ∘ T) (Measure.pi γ) := by
    rw [hlaw] at hF_int
    exact (integrable_map_measure hF_meas.aestronglyMeasurable hT_meas.aemeasurable).mp hF_int
  have hmp := (measurePreserving_piFinSuccAbove γ 0).symm
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  have hprod_int : Integrable ((F ∘ T) ∘ e) (γ₁.prod (Measure.pi γ_tail)) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hT_int
  change ∫ z : Fin (n + 1) → ℝ, (F ∘ T) z ∂Measure.pi γ = _
  rw [← hmp.integral_comp' (F ∘ T)]
  have heval (p : ℝ × (Fin n → ℝ)) :
      (F ∘ T) (e p) = ∏ i ∈ S, (√ρ * p.1 + √(1 - ρ) * p.2 i) := by
    simp only [Function.comp_apply, F, T]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [equicorrFactorMatrix_toEuclideanLin_apply]
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have hprod_int' :
      Integrable (fun p : ℝ × (Fin n → ℝ) ↦ ∏ i ∈ S, (√ρ * p.1 + √(1 - ρ) * p.2 i))
        (γ₁.prod (Measure.pi γ_tail)) :=
    hprod_int.congr (.of_forall heval)
  rw [integral_congr_ae (.of_forall heval), integral_prod _ hprod_int']
  refine integral_congr_ae (.of_forall fun z₀ ↦ ?_)
  have hrewrite (y : Fin n → ℝ) :
      (∏ i ∈ S, (√ρ * z₀ + √(1 - ρ) * y i)) =
        ∏ i : Fin n, (if i ∈ S then √ρ * z₀ + √(1 - ρ) * y i else 1) := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [hrewrite]
  rw [integral_fintype_prod_eq_prod
    (f := fun i (u : ℝ) ↦ if i ∈ S then √ρ * z₀ + √(1 - ρ) * u else 1)]
  have hfactor (i : Fin n) :
      (∫ u : ℝ, (if i ∈ S then √ρ * z₀ + √(1 - ρ) * u else 1) ∂(gaussianReal 0 1)) =
        if i ∈ S then √ρ * z₀ else 1 := by
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      have hu_int : Integrable (fun u : ℝ ↦ √(1 - ρ) * u) (gaussianReal 0 1) :=
        (IsGaussian.integrable_id (μ := gaussianReal 0 1)).const_mul _
      rw [integral_add (integrable_const _) hu_int, integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_id_gaussianReal, mul_zero, add_zero]
    · simp [hi]
  rw [Finset.prod_congr rfl fun i _ ↦ hfactor i, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

/-- Odd-cardinality subset moments of a centered equicorrelated Gaussian vanish. -/
theorem integral_prod_equicorrMatrix_eq_zero_of_odd {n : ℕ} (ρ : ℝ) {S : Finset (Fin n)}
    (hodd : Odd S.card) :
    (∫ v : EuclideanSpace ℝ (Fin n), (∏ i ∈ S, v i)
      ∂(multivariateGaussian 0 (equicorrMatrix n ρ))) = 0 := by
  have h := TauCeti.Probability.integral_prod_sub_multivariateGaussian_eq_zero_of_odd
    (0 : EuclideanSpace ℝ (Fin n)) (equicorrMatrix n ρ) S id hodd
  simpa using h

/-- Even-cardinality subset moments of a centered equicorrelated Gaussian ($0 \le \rho \le 1$)
equal $\rho^k (2k - 1)!!$ when $|S| = 2k$. -/
theorem integral_prod_equicorrMatrix_two_mul {n : ℕ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {S : Finset (Fin n)} {k : ℕ} (hcard : S.card = 2 * k) :
    (∫ v : EuclideanSpace ℝ (Fin n), (∏ i ∈ S, v i)
      ∂(multivariateGaussian 0 (equicorrMatrix n ρ))) =
      ρ ^ k * (2 * k - 1 : ℕ)‼ := by
  rw [integral_prod_equicorrMatrix_eq hρ₀ hρ₁ S, hcard]
  have hpow (z₀ : ℝ) : (√ρ * z₀) ^ (2 * k) = ρ ^ k * (z₀ - 0) ^ (2 * k) := by
    rw [sub_zero, mul_pow, pow_mul, Real.sq_sqrt hρ₀]
  simp_rw [hpow]
  rw [integral_const_mul, TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 k]
  simp

/-- Nonnegativity of all subset moments $\mathbb{E}[\prod_{i \in S} X_i]$ of the centered
equicorrelated $n$-variate Gaussian `multivariateGaussian 0 (equicorrMatrix n ρ)` for
$0 \le \rho \le 1$ and every subset `S : Finset (Fin n)`. -/
theorem integral_prod_equicorrMatrix_nonneg {n : ℕ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (S : Finset (Fin n)) :
    0 ≤ ∫ v : EuclideanSpace ℝ (Fin n), (∏ i ∈ S, v i)
      ∂(multivariateGaussian 0 (equicorrMatrix n ρ)) := by
  rcases Nat.even_or_odd S.card with ⟨k, hk⟩ | hodd
  · rw [integral_prod_equicorrMatrix_eq hρ₀ hρ₁ S, hk]
    refine integral_nonneg fun z₀ ↦ ?_
    rw [pow_add, ← sq]
    exact sq_nonneg _
  · rw [integral_prod_equicorrMatrix_eq_zero_of_odd ρ hodd]

end Papers.arxiv_2411_05512
