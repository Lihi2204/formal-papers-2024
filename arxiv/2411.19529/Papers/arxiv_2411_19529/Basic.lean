module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Paolo Giudici, and
   Giuseppe Toscani, "How to measure multidimensional variation?", arXiv:2411.19529,
   https://arxiv.org/abs/2411.19529, 2024. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Whitening.Procedures
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Moments.Variance

import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Foundations for Multidimensional Coefficients of Variation and Whitening

This module provides the univariate coefficient of variation and Gini indices, the Gaussian
Gini identity (and its comparison with the coefficient factor printed in the source), the
affine and independent-coupling laws of mean vectors and covariance matrices, the scale stability
of ZCA-cor whitening, and counterexamples to the transpose and inverse-square-root conventions
in Section 2.1 of Gennaro Auricchio, Paolo Giudici, and Giuseppe Toscani,
*How to measure multidimensional variation?* (`arXiv:2411.19529`).

## Main declarations

- **Univariate dispersion measures**: `Papers.arxiv_2411_19529.univCV`,
  `Papers.arxiv_2411_19529.univGini`,
  `Papers.arxiv_2411_19529.univGini2`,
  `Papers.arxiv_2411_19529.univGini2_eq_univCV`,
  `Papers.arxiv_2411_19529.gaussianReal_univCV_eq`,
  `Papers.arxiv_2411_19529.gaussianReal_univGini_eq`,
  `Papers.arxiv_2411_19529.erratum_gaussianReal_univGini_printed_ne`.
- **Multivariate mean, covariance, and Mahalanobis forms**:
  `Papers.arxiv_2411_19529.meanVec`,
  `Papers.arxiv_2411_19529.meanVec_map_linear`,
  `Papers.arxiv_2411_19529.meanVec_map_add_const`,
  `Papers.arxiv_2411_19529.covMatrix_map_linear`,
  `Papers.arxiv_2411_19529.covMatrix_map_add_const`,
  `Papers.arxiv_2411_19529.posDef_congruence`,
  `Papers.arxiv_2411_19529.mahalanobisForm_eq_norm_sq_whitening`,
  `Papers.arxiv_2411_19529.mahalanobisForm_map_linear`.
- **ZCA-cor scale stability and whitening errata**:
  `Papers.arxiv_2411_19529.covToCorr_diagonal_conj`,
  `Papers.arxiv_2411_19529.zcaCorrWhiten_scale_stable`,
  `Papers.arxiv_2411_19529.erratum_whitening_transpose_convention`,
  `Papers.arxiv_2411_19529.erratum_zcaCorr_formula_missing_inv_sqrt`.
- **Independent couplings and block/diagonal covariance**:
  `Papers.arxiv_2411_19529.sumProdEquiv`,
  `Papers.arxiv_2411_19529.indepCoupling`,
  `Papers.arxiv_2411_19529.meanVec_indepCoupling`,
  `Papers.arxiv_2411_19529.covMatrix_indepCoupling`,
  `Papers.arxiv_2411_19529.fromBlocks_zero_posDef_iff`,
  `Papers.arxiv_2411_19529.fromBlocks_zero_inv`,
  `Papers.arxiv_2411_19529.mahalanobisForm_fromBlocks_zero`,
  `Papers.arxiv_2411_19529.zcaCorrWhiten_fromBlocks_zero`,
  `Papers.arxiv_2411_19529.covMatrix_eq_diagonal_of_iIndepFun`,
  `Papers.arxiv_2411_19529.zcaCorrWhiten_diagonal`,
  `Papers.arxiv_2411_19529.zcaCorrWhiten_submatrix_equiv`.

## Source correspondence

Corresponds to Sections 1 and 2.1 of `arxiv_MCV.tex`
(`lines 124–370`):
- Eq. (1) (`line 132`): `univCV`.
- Eq. (2) (`line 152`): `univGini`.
- Gaussian Gini identity (`line 172`): `gaussianReal_univGini_eq`,
  `erratum_gaussianReal_univGini_printed_ne`.
- Eq. (3) (`line 181`): `univGini2`, `univGini2_eq_univCV`.
- Section 2.1 whitening & ZCA-cor scale stability (`lines 322–369`):
  `erratum_whitening_transpose_convention`, `erratum_zcaCorr_formula_missing_inv_sqrt`,
  `covToCorr_diagonal_conj`, `zcaCorrWhiten_scale_stable`.

## Formalization Notes

- Section 1 (`line 172`): for $\mu = \mathcal{N}(m, \sigma^2)$ with $m \neq 0$, the printed
  formula $\frac{2}{\sqrt{\pi}} \frac{\sigma}{|m|}$ differs by a factor of $2$ from the true value
  $\frac{1}{\sqrt{\pi}} \frac{\sigma}{|m|}$ (`gaussianReal_univGini_eq`,
  `erratum_gaussianReal_univGini_printed_ne`).
- Section 2.1 (`lines 325, 327, 355`): the covariance of $W\mathbf{X}$ is $W \Sigma W^T$ rather
  than $W^T \Sigma W$ (`erratum_whitening_transpose_convention`), and ZCA-cor whitening is
  $P^{-1/2} V^{-1/2} = G^T \Theta^{-1/2} G V^{-1/2}$ with $\Theta^{-1/2}$ rather than $\Theta$
  (`erratum_zcaCorr_formula_missing_inv_sqrt`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_19529

/-! ### 1. Univariate Coefficient of Variation and Gini Indices -/

/-- The univariate coefficient of variation `CV(μ) = σ / |m|` of a real probability measure `μ`. -/
@[expose, nolint defsWithUnderscore]
def univCV (μ : Measure ℝ) : ℝ :=
  Real.sqrt (Var[id; μ]) / |∫ x, x ∂μ|

/-- Unfolding lemma for `univCV`. -/
theorem univCV_def (μ : Measure ℝ) :
    univCV μ = Real.sqrt (Var[id; μ]) / |∫ x, x ∂μ| := rfl

/-- The univariate coefficient of variation is nonnegative. -/
theorem univCV_nonneg (μ : Measure ℝ) : 0 ≤ univCV μ :=
  div_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)

/-- The univariate Gini index `G(μ) = (2 * |m|)⁻¹ * ∫∫ |x - y| dμ(x) dμ(y)`. -/
@[expose, nolint defsWithUnderscore]
def univGini (μ : Measure ℝ) : ℝ :=
  (2 * |∫ x, x ∂μ|)⁻¹ * ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(μ.prod μ)

/-- Unfolding lemma for `univGini`. -/
theorem univGini_def (μ : Measure ℝ) :
    univGini μ = (2 * |∫ x, x ∂μ|)⁻¹ * ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(μ.prod μ) := rfl

/-- The squared univariate Gini index `G₂(μ) = √((2 m²)⁻¹ * ∫∫ (x - y)² dμ(x) dμ(y))`. -/
@[expose, nolint defsWithUnderscore]
def univGini2 (μ : Measure ℝ) : ℝ :=
  Real.sqrt ((2 * (∫ x, x ∂μ) ^ 2)⁻¹ * ∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂(μ.prod μ))

/-- Unfolding lemma for `univGini2`. -/
theorem univGini2_def (μ : Measure ℝ) :
    univGini2 μ =
      Real.sqrt ((2 * (∫ x, x ∂μ) ^ 2)⁻¹ * ∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂(μ.prod μ)) := rfl

/-- For any square-integrable probability measure on `ℝ` with nonzero mean, the squared univariate
Gini index equals the coefficient of variation: `univGini2 μ = univCV μ`. -/
theorem univGini2_eq_univCV {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (hm : ∫ x, x ∂μ ≠ 0) : univGini2 μ = univCV μ := by
  have hprod := TauCeti.integral_norm_sub_sq_prod (μ := μ) (f := id) hμ
  have hvar : Var[id; μ] = (∫ x, (x : ℝ) ^ 2 ∂μ) - (∫ x, x ∂μ) ^ 2 := by
    simpa [id_eq, Pi.pow_apply] using variance_eq_sub hμ
  have hsq_id : ∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂(μ.prod μ) =
      2 * Var[id; μ] := by
    have hnorm : (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) = fun z ↦ ‖id z.1 - id z.2‖ ^ 2 := by
      ext z; simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm, hprod, probReal_univ, one_mul, hvar]
    simp [Real.norm_eq_abs, sq_abs]
  rw [univGini2_def, hsq_id, univCV_def]
  have hpos : (2 * (∫ x, x ∂μ) ^ 2)⁻¹ * (2 * Var[id; μ]) = Var[id; μ] / (∫ x, x ∂μ) ^ 2 := by
    field_simp [hm]
  rw [hpos, Real.sqrt_div (variance_nonneg id μ), Real.sqrt_sq_eq_abs]

/-- The univariate coefficient of variation of `gaussianReal m v` is `√v / |m|`. -/
theorem gaussianReal_univCV_eq (m : ℝ) (v : ℝ≥0) :
    univCV (gaussianReal m v) = Real.sqrt (v : ℝ) / |m| := by
  rw [univCV_def, variance_id_gaussianReal, integral_id_gaussianReal]

/-- Exact Gini index of a real Gaussian distribution `N(m, v)` with nonzero mean `m ≠ 0`:
`univGini (gaussianReal m v) = (1 / √π) * (√v / |m|)`. -/
theorem gaussianReal_univGini_eq (m : ℝ) (v : ℝ≥0) (hm : m ≠ 0) :
    univGini (gaussianReal m v) = (1 / Real.sqrt Real.pi) * (Real.sqrt (v : ℝ) / |m|) := by
  let μ := gaussianReal m v
  have hdiff_map : (μ.prod μ).map (fun z : ℝ × ℝ ↦ z.1 - z.2) = gaussianReal 0 (2 * v) := by
    have hconv : (μ.prod μ).map (fun z : ℝ × ℝ ↦ z.1 + (-z.2)) =
        μ ∗ (μ.map fun y : ℝ ↦ -y) := by
      rw [Measure.conv]
      have hprod : (μ.prod μ).map (Prod.map id Neg.neg) =
          μ.prod (μ.map Neg.neg) := by
        simpa [Measure.map_id] using
          (Measure.map_prod_map μ μ measurable_id measurable_neg).symm
      change (μ.prod μ).map ((fun x : ℝ × ℝ ↦ x.1 + x.2) ∘ Prod.map id Neg.neg) = _
      rw [← Measure.map_map measurable_add (measurable_id.prodMap measurable_neg), hprod]
    have hneg : μ.map (fun y : ℝ ↦ -y) = gaussianReal (-m) v := by
      simpa [μ] using gaussianReal_map_neg (μ := m) (v := v)
    calc (μ.prod μ).map (fun z : ℝ × ℝ ↦ z.1 - z.2)
      _ = (μ.prod μ).map (fun z : ℝ × ℝ ↦ z.1 + (-z.2)) := by
          simp [sub_eq_add_neg]
      _ = μ ∗ (μ.map fun y : ℝ ↦ -y) := hconv
      _ = gaussianReal m v ∗ gaussianReal (-m) v := by rw [hneg]
      _ = gaussianReal (m + -m) (v + v) := by rw [gaussianReal_conv_gaussianReal]
      _ = gaussianReal 0 (2 * v) := by simp [two_mul]
  have hint : ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(μ.prod μ) =
      2 * Real.sqrt (v : ℝ) / Real.sqrt Real.pi := by
    have hmap : ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(μ.prod μ) =
        ∫ t : ℝ, |t| ∂((μ.prod μ).map (fun z : ℝ × ℝ ↦ z.1 - z.2)) := by
      rw [integral_map (by fun_prop) (by fun_prop)]
    rw [hmap, hdiff_map, integral_abs_gaussianReal (2 * v)]
    push_cast
    rw [show 2 * (2 * (v : ℝ)) / Real.pi = 4 * (v : ℝ) / Real.pi by ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [univGini_def, integral_id_gaussianReal, hint]
  have hm0 : |m| ≠ 0 := abs_ne_zero.mpr hm
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hm0, hpi]

/-- Erratum 1 counterexample (`arXiv:2411.19529`, Section 1): for `N(1, 1)`, the true Gini index is
`1 / √π`, which differs from the printed formula `(2 / √π) * CV`. -/
theorem erratum_gaussianReal_univGini_printed_ne :
    univGini (gaussianReal 1 1) ≠ (2 / Real.sqrt Real.pi) * univCV (gaussianReal 1 1) := by
  rw [gaussianReal_univGini_eq 1 1 one_ne_zero, gaussianReal_univCV_eq 1 1]
  simp only [NNReal.coe_one, Real.sqrt_one, abs_one, div_one, mul_one]
  intro h
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h12 : (1 : ℝ) = 2 := by
    have := congrArg (· * Real.sqrt Real.pi) h
    field_simp [hpi] at this
    linarith
  norm_num at h12

/-! ### 2. Multivariate Mean, Covariance, and Affine Transformations -/

section MultivariateHelpers

variable {ι κ : Type*}

/-- The mean vector `m = ∫ x, x dμ` of a measure on `EuclideanSpace ℝ ι`. -/
@[expose, nolint defsWithUnderscore]
def meanVec [Fintype ι] (μ : Measure (EuclideanSpace ℝ ι)) : EuclideanSpace ℝ ι :=
  ∫ x, x ∂μ

/-- Unfolding lemma for `meanVec`. -/
theorem meanVec_def [Fintype ι] (μ : Measure (EuclideanSpace ℝ ι)) :
    meanVec μ = ∫ x, x ∂μ := rfl

/-- Coordinatewise evaluation of `meanVec`. -/
theorem meanVec_apply [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} (hμ : Integrable id μ)
    (i : ι) : meanVec μ i = ∫ x, x i ∂μ := by
  rw [meanVec_def]
  exact eval_integral_piLp (q := 2) (fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hμ) i

/-- Pushing a measure forward along a linear matrix map transforms `meanVec` linearly. -/
theorem meanVec_map_linear [Fintype ι] [Fintype κ] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} (hμ : Integrable id μ) (A : Matrix κ ι ℝ) :
    meanVec (μ.map A.toEuclideanLin) = A.toEuclideanLin (meanVec μ) := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
    A.toEuclideanLin.toContinuousLinearMap
  have hL : (A.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) = L := rfl
  rw [meanVec_def, hL, show (fun x : EuclideanSpace ℝ κ ↦ x) = id from rfl,
    integral_map L.continuous.aemeasurable aestronglyMeasurable_id]
  simpa [L, meanVec_def] using L.integral_comp_comm hμ

/-- Translating a probability measure by `c` translates its mean vector by `c`. -/
theorem meanVec_map_add_const [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) (c : EuclideanSpace ℝ ι) :
    meanVec (μ.map (fun x ↦ x + c)) = meanVec μ + c := by
  rw [meanVec_def, integral_map (by fun_prop) (by fun_prop)]
  simpa [meanVec_def, integral_const, probReal_univ] using
    integral_add hμ (integrable_const c)

/-- Pushing a square-integrable probability measure forward along `A : Matrix κ ι ℝ` transforms its
covariance matrix by congruence `A * Σ * Aᵀ`. -/
theorem covMatrix_map_linear [Fintype ι] [Finite κ] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (A : Matrix κ ι ℝ) :
    TauCeti.covMatrix (μ.map A.toEuclideanLin) = A * TauCeti.covMatrix μ * Aᵀ := by
  let _ := Fintype.ofFinite κ
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
    A.toEuclideanLin.toContinuousLinearMap
  have hcoord : ∀ k : ι, MemLp (fun z : EuclideanSpace ℝ ι ↦ z k) 2 μ := fun k ↦ by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hμ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
  ext i j
  rw [TauCeti.covMatrix_apply]
  have hmap : cov[fun z : EuclideanSpace ℝ κ ↦ z i, fun z ↦ z j; μ.map A.toEuclideanLin] =
      cov[fun z : EuclideanSpace ℝ ι ↦ (A.toEuclideanLin z) i,
        fun z ↦ (A.toEuclideanLin z) j; μ] :=
    covariance_map (by fun_prop) (by fun_prop) L.continuous.aemeasurable
  rw [hmap]
  have hlin (r : κ) : (fun z : EuclideanSpace ℝ ι ↦ (A.toEuclideanLin z) r) =
      ∑ k : ι, fun z : EuclideanSpace ℝ ι ↦ A r k * z k := by
    ext z
    change (Matrix.toLpLin 2 2 A z).ofLp r = _
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hsum_mem (r : κ) : MemLp (∑ k : ι, fun z : EuclideanSpace ℝ ι ↦ A r k * z k) 2 μ := by
    rw [← hlin r]
    convert hμ.continuousLinearMap_comp (𝕜 := ℝ) ((EuclideanSpace.proj (𝕜 := ℝ) r).comp L) using 1
    ext z; rfl
  rw [hlin i, hlin j,
    covariance_sum_left (fun k ↦ (hcoord k).const_mul (A i k)) (hsum_mem j)]
  trans ∑ k : ι, ∑ l : ι, A i k * A j l * cov[fun z : EuclideanSpace ℝ ι ↦ z k, fun z ↦ z l; μ]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [covariance_sum_right (fun l ↦ (hcoord l).const_mul (A j l))
      ((hcoord k).const_mul (A i k))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
      TauCeti.covMatrix_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring

/-- Translating a square-integrable probability measure by a constant vector leaves `covMatrix`
unchanged. -/
theorem covMatrix_map_add_const [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (c : EuclideanSpace ℝ ι) :
    TauCeti.covMatrix (μ.map (fun x ↦ x + c)) = TauCeti.covMatrix μ := by
  ext i j
  rw [TauCeti.covMatrix_apply, TauCeti.covMatrix_apply,
    covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, PiLp.add_apply]
  have hi : Integrable (fun z : EuclideanSpace ℝ ι ↦ z i) μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hμ.integrable one_le_two)
  have hj : Integrable (fun z : EuclideanSpace ℝ ι ↦ z j) μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp (hμ.integrable one_le_two)
  rw [covariance_add_const_left hi (c i), covariance_add_const_right hj (c j)]

/-- Congruence by an invertible square matrix preserves positive definiteness. -/
theorem posDef_congruence [Fintype ι] [DecidableEq ι] {S A : Matrix ι ι ℝ}
    (hS : S.PosDef) (hA : IsUnit A.det) : (A * S * Aᵀ).PosDef := by
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hA
  have hform : A * S * Aᵀ = A * S * star A := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hform]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hu (x := S)).mpr hS

/-- Expresses the Mahalanobis quadratic form `mahalanobisForm S x` as `‖W x‖²` for any whitening
matrix `W` of a positive-definite matrix `S`. -/
theorem mahalanobisForm_eq_norm_sq_whitening [Fintype ι] [DecidableEq ι]
    {S W : Matrix ι ι ℝ} (hS : S.PosDef) (hW : Matrix.IsWhiteningMatrix S W)
    (x : EuclideanSpace ℝ ι) :
    mahalanobisForm S x = ‖W.toEuclideanLin x‖ ^ 2 := by
  have hWtW : Wᵀ * W = S⁻¹ := (hS.isWhiteningMatrix_iff_transpose_mul_self_eq_inv).mp hW
  rw [← real_inner_self_eq_norm_sq]
  have h := Matrix.inner_toEuclideanLin_toEuclideanLin (𝕜 := ℝ) W (1 : Matrix ι ι ℝ) x
  have h1 : (1 : Matrix ι ι ℝ).toEuclideanLin (W.toEuclideanLin x) = W.toEuclideanLin x := by simp
  rw [h1, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hWtW] at h
  rw [h, mahalanobisForm_def]

/-- Congruence invariance of the Mahalanobis quadratic form: for invertible `A`,
`mahalanobisForm (A * S * Aᵀ) (A x) = mahalanobisForm S x`. -/
theorem mahalanobisForm_map_linear [Fintype ι] [DecidableEq ι] {S A : Matrix ι ι ℝ}
    (hA : IsUnit A.det) (x : EuclideanSpace ℝ ι) :
    mahalanobisForm (A * S * Aᵀ) (A.toEuclideanLin x) = mahalanobisForm S x := by
  have hAt : IsUnit Aᵀ.det := by simpa [Matrix.det_transpose] using hA
  have hinv : (A * S * Aᵀ)⁻¹ = (Aᵀ)⁻¹ * S⁻¹ * A⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  rw [mahalanobisForm_def, Matrix.inner_toEuclideanLin_toEuclideanLin,
    Matrix.conjTranspose_eq_transpose_of_trivial, hinv]
  have hcancel : Aᵀ * ((Aᵀ)⁻¹ * S⁻¹ * A⁻¹) * A = S⁻¹ := by
    calc Aᵀ * ((Aᵀ)⁻¹ * S⁻¹ * A⁻¹) * A
      _ = (Aᵀ * (Aᵀ)⁻¹) * S⁻¹ * (A⁻¹ * A) := by simp [Matrix.mul_assoc]
      _ = 1 * S⁻¹ * 1 := by
          rw [Matrix.mul_nonsing_inv _ hAt, Matrix.nonsing_inv_mul _ hA]
      _ = S⁻¹ := by simp
  rw [hcancel, mahalanobisForm_def]

end MultivariateHelpers

/-! ### 3. Whitening Conventions, Errata Counterexamples, and ZCA-cor Scale Stability -/

section WhiteningErrataAndScaleStability

/-- Erratum 2(a) counterexample (`arXiv:2411.19529`, Section 2.1): a whitening matrix `W` satisfies
`W * S * Wᵀ = 1` and `Wᵀ * W = S⁻¹`, whereas `Wᵀ * S * W` need not equal `1`. -/
theorem erratum_whitening_transpose_convention :
    ∃ S W : Matrix (Fin 2) (Fin 2) ℝ,
      S.PosDef ∧ Matrix.IsWhiteningMatrix S W ∧ Wᵀ * W = S⁻¹ ∧ Wᵀ * S * W ≠ 1 := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, (2 : ℝ)⁻¹], ![1, 0]]
  have hS : S.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hW : Matrix.IsWhiteningMatrix S W := by
    rw [Matrix.isWhiteningMatrix_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, W, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    norm_num
  have hWtW : Wᵀ * W = S⁻¹ := (hS.isWhiteningMatrix_iff_transpose_mul_self_eq_inv).mp hW
  have hne : Wᵀ * S * W ≠ 1 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [S, W, Matrix.mul_apply] at h00
  exact ⟨S, W, hS, hW, hWtW, hne⟩

/-- Erratum 2(b) counterexample (`arXiv:2411.19529`, Section 2.1): omitting the inverse square root
on the correlation eigenvalue matrix `Θ` in `Gᵀ * Θ * G * V⁻¹/²` disagrees with `zcaCorrWhiten S`
for every orthogonal eigendecomposition `P = Gᵀ * Θ * G`. -/
theorem erratum_zcaCorr_formula_missing_inv_sqrt :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 2], ![2, 2]]
    S.PosDef ∧ ∀ G Θ : Matrix (Fin 2) (Fin 2) ℝ,
      G ∈ Matrix.orthogonalGroup (Fin 2) ℝ → (∀ i j, i ≠ j → Θ i j = 0) →
      Matrix.covToCorr S = Gᵀ * Θ * G →
      Gᵀ * Θ * G * Matrix.varDiagInvSqrt S ≠ Matrix.zcaCorrWhiten S := by
  intro S
  have hS : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, S, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        push Not at h
        rcases h with ⟨h0, h1⟩
        exact hx (funext fun i ↦ by fin_cases i <;> assumption)
      have hsq : x 0 * (4 * x 0 + 2 * x 1) + x 1 * (2 * x 0 + 2 * x 1) =
          (2 * x 0 + x 1) ^ 2 + (x 1) ^ 2 := by ring
      rw [hsq]
      rcases hne with h0 | h1
      · by_cases hx1 : x 1 = 0
        · rw [hx1]
          simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          positivity
        · positivity
      · positivity
  refine ⟨hS, fun G _ _ _ hP hEq ↦ ?_⟩
  have hV : Matrix.varDiagInvSqrt S = Matrix.diagonal ![(2 : ℝ)⁻¹, (Real.sqrt 2)⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Real.sqrt_eq_iff_mul_self_eq]; norm_num
  have hPdet : (Matrix.covToCorr S).det = 1 / 2 := by
    rw [Matrix.covToCorr_def, hV, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Fin.prod_univ_two]
    have hSdet : S.det = 4 := by
      simp [Matrix.det_fin_two, S]
      norm_num
    rw [hSdet]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsq2 : (Real.sqrt 2)⁻¹ * (4 * (Real.sqrt 2)⁻¹) = 2 := by
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
      linarith [h2]
    calc (2 : ℝ)⁻¹ * (Real.sqrt 2)⁻¹ * 4 * ((2 : ℝ)⁻¹ * (Real.sqrt 2)⁻¹)
      _ = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ * ((Real.sqrt 2)⁻¹ * (4 * (Real.sqrt 2)⁻¹)) := by ring
      _ = 1 / 2 := by rw [hsq2]; norm_num
  have hZdet : (Matrix.zcaCorrWhiten S).det * (Matrix.zcaCorrWhiten S).det =
      ((Matrix.covToCorr S).det)⁻¹ * (Matrix.varDiagInvSqrt S).det ^ 2 := by
    rw [Matrix.zcaCorrWhiten_def, Matrix.det_mul]
    have hPP : Matrix.posDefInvSqrt (Matrix.covToCorr S) *
        Matrix.posDefInvSqrt (Matrix.covToCorr S) = (Matrix.covToCorr S)⁻¹ :=
      hS.posDef_covToCorr.posDefInvSqrt_mul_self
    have hdet2 := congrArg Matrix.det hPP
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at hdet2
    rw [← hdet2]
    ring
  have hPrintedDet := congrArg Matrix.det hEq
  rw [← hP, Matrix.det_mul] at hPrintedDet
  have hDetSq := congrArg (fun t : ℝ ↦ t * t) hPrintedDet
  have hVdet : (Matrix.varDiagInvSqrt S).det ≠ 0 :=
    hS.posDef_varDiagInvSqrt.det_pos.ne'
  have hbad : (Matrix.covToCorr S).det ^ 2 = ((Matrix.covToCorr S).det)⁻¹ := by
    calc (Matrix.covToCorr S).det ^ 2
      _ = ((Matrix.covToCorr S).det * (Matrix.varDiagInvSqrt S).det *
            ((Matrix.covToCorr S).det * (Matrix.varDiagInvSqrt S).det)) /
            (Matrix.varDiagInvSqrt S).det ^ 2 := by field_simp [hVdet]
      _ = ((Matrix.zcaCorrWhiten S).det * (Matrix.zcaCorrWhiten S).det) /
            (Matrix.varDiagInvSqrt S).det ^ 2 := by rw [hDetSq]
      _ = ((Matrix.covToCorr S).det)⁻¹ := by rw [hZdet]; field_simp [hVdet]
  rw [hPdet] at hbad
  norm_num at hbad

/-- Positive diagonal rescaling leaves the correlation matrix `covToCorr` invariant:
`covToCorr (diag(q) * S * diag(q)ᵀ) = covToCorr S` whenever `S` is positive definite and
`∀ i, 0 < q i`. -/
theorem covToCorr_diagonal_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    Matrix.covToCorr (Matrix.diagonal q * S * (Matrix.diagonal q)ᵀ) = Matrix.covToCorr S := by
  ext i j
  have hdiag (k : ι) : (Matrix.diagonal q * S * (Matrix.diagonal q)ᵀ) k k = q k ^ 2 * S k k := by
    simp [sq]; ring
  have hsqrt (k : ι) : Real.sqrt (q k ^ 2 * S k k) = q k * Real.sqrt (S k k) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hq k).le]
  simp only [Matrix.covToCorr_apply, Matrix.diagonal_transpose,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hqi : q i ≠ 0 := (hq i).ne'
  have hqj : q j ≠ 0 := (hq j).ne'
  have hsi : Real.sqrt (S i i) ≠ 0 := (Real.sqrt_pos.mpr hS.diag_pos).ne'
  have hsj : Real.sqrt (S j j) ≠ 0 := (Real.sqrt_pos.mpr hS.diag_pos).ne'
  have hdi : Real.sqrt (q i * S i i * q i) = q i * Real.sqrt (S i i) := by
    rw [show q i * S i i * q i = q i ^ 2 * S i i by ring]; exact hsqrt i
  have hdj : Real.sqrt (q j * S j j * q j) = q j * Real.sqrt (S j j) := by
    rw [show q j * S j j * q j = q j ^ 2 * S j j by ring]; exact hsqrt j
  rw [hdi, hdj]
  field_simp [hqi, hqj, hsi, hsj]

/-- Scale stability of ZCA-cor whitening: for any positive-definite `S` and positive diagonal
rescaling `Q = diag(q)`, `zcaCorrWhiten (Q * S * Qᵀ) * Q = zcaCorrWhiten S`. -/
theorem zcaCorrWhiten_scale_stable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    Matrix.zcaCorrWhiten (Matrix.diagonal q * S * (Matrix.diagonal q)ᵀ) * Matrix.diagonal q =
      Matrix.zcaCorrWhiten S := by
  rw [Matrix.zcaCorrWhiten_def, Matrix.zcaCorrWhiten_def, covToCorr_diagonal_conj hS hq,
    Matrix.mul_assoc]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    have hdiag : (Matrix.diagonal q * S * (Matrix.diagonal q)ᵀ) i i = q i ^ 2 * S i i := by
      simp [sq]; ring
    have hsqrt : Real.sqrt (q i ^ 2 * S i i) = q i * Real.sqrt (S i i) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hq i).le]
    simp only [Matrix.varDiagInvSqrt_apply_same, Matrix.mul_diagonal, hdiag, hsqrt]
    have hqi : q i ≠ 0 := (hq i).ne'
    field_simp [hqi]
  · simp [Matrix.varDiagInvSqrt_apply_of_ne _ hij]

/-- Under positive diagonal rescaling `Q = diag(q)` of a random vector `X ~ μ`, the ZCA-cor
whitened vector `W_{μ^Q}^{ZCA}(Q x)` coincides identically with `W_μ^{ZCA} x`. -/
theorem zcaCorrWhiten_map_diagonal_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (hS : (TauCeti.covMatrix μ).PosDef) {q : ι → ℝ} (hq : ∀ i, 0 < q i)
    (x : EuclideanSpace ℝ ι) :
    (Matrix.zcaCorrWhiten
      (TauCeti.covMatrix (μ.map (Matrix.diagonal q).toEuclideanLin))).toEuclideanLin
        ((Matrix.diagonal q).toEuclideanLin x) =
      (Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin x := by
  rw [covMatrix_map_linear hμ (Matrix.diagonal q), ← LinearMap.comp_apply]
  change (Matrix.toLpLin 2 2 _ ∘ₗ Matrix.toLpLin 2 2 _) x = _
  rw [← Matrix.toLpLin_mul_same, zcaCorrWhiten_scale_stable hS hq]

end WhiteningErrataAndScaleStability

/-! ### 4. Independent Couplings, Block Matrices, and Diagonal Covariances -/

section ProductAndBlock

/-- Continuous linear isometric equivalence identifying `EuclideanSpace ℝ ι × EuclideanSpace ℝ κ`
with `EuclideanSpace ℝ (ι ⊕ κ)`. -/
@[expose, nolint defsWithUnderscore]
def sumProdEquiv (ι κ : Type*) :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) ≃L[ℝ] EuclideanSpace ℝ (ι ⊕ κ) where
  toFun p := WithLp.toLp 2 (Sum.elim p.1.ofLp p.2.ofLp)
  invFun z := (WithLp.toLp 2 (z.ofLp ∘ Sum.inl), WithLp.toLp 2 (z.ofLp ∘ Sum.inr))
  left_inv p := by
    ext i <;> simp
  right_inv z := by
    ext x
    cases x <;> simp
  map_add' p q := by
    ext x
    cases x <;> simp
  map_smul' c p := by
    ext x
    cases x <;> simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun x ↦ ?_)
    cases x with
    | inl i => exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst
    | inr j => exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd
  continuous_invFun := by
    refine Continuous.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ by fun_prop))
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ by fun_prop))

@[simp]
theorem sumProdEquiv_apply_inl {ι κ : Type*}
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) (i : ι) :
    sumProdEquiv ι κ p (Sum.inl i) = p.1 i := rfl

@[simp]
theorem sumProdEquiv_apply_inr {ι κ : Type*}
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) (j : κ) :
    sumProdEquiv ι κ p (Sum.inr j) = p.2 j := rfl

@[simp]
theorem sumProdEquiv_symm_fst_apply {ι κ : Type*}
    (z : EuclideanSpace ℝ (ι ⊕ κ)) (i : ι) :
    ((sumProdEquiv ι κ).symm z).1 i = z (Sum.inl i) := rfl

@[simp]
theorem sumProdEquiv_symm_snd_apply {ι κ : Type*}
    (z : EuclideanSpace ℝ (ι ⊕ κ)) (j : κ) :
    ((sumProdEquiv ι κ).symm z).2 j = z (Sum.inr j) := rfl

/-- The independent coupling `(X, Y)` on `EuclideanSpace ℝ (ι ⊕ κ)` of two independent random
vectors `X ~ μ` and `Y ~ ν`. -/
@[expose, nolint defsWithUnderscore]
def indepCoupling {ι κ : Type*}
    (μ : Measure (EuclideanSpace ℝ ι)) (ν : Measure (EuclideanSpace ℝ κ)) :
    Measure (EuclideanSpace ℝ (ι ⊕ κ)) :=
  (μ.prod ν).map (sumProdEquiv ι κ)

/-- Unfolding lemma for `indepCoupling`. -/
theorem indepCoupling_def {ι κ : Type*}
    (μ : Measure (EuclideanSpace ℝ ι)) (ν : Measure (EuclideanSpace ℝ κ)) :
    indepCoupling μ ν = (μ.prod ν).map (sumProdEquiv ι κ) := rfl

instance isProbabilityMeasure_indepCoupling {ι κ : Type*} [Finite ι] [Finite κ]
    (μ : Measure (EuclideanSpace ℝ ι)) (ν : Measure (EuclideanSpace ℝ κ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (indepCoupling μ ν) := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  exact ⟨by rw [indepCoupling_def, Measure.map_apply (sumProdEquiv ι κ).continuous.measurable
    MeasurableSet.univ]; simp⟩

/-- Integrating `f` against `indepCoupling μ ν` reduces to integrating `f ∘ sumProdEquiv ι κ`
against the product measure `μ.prod ν`. -/
theorem integral_indepCoupling {ι κ : Type*} [Finite ι] [Finite κ] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure (EuclideanSpace ℝ ι)) (ν : Measure (EuclideanSpace ℝ κ))
    {f : EuclideanSpace ℝ (ι ⊕ κ) → E} (hf : AEStronglyMeasurable f (indepCoupling μ ν)) :
    ∫ z, f z ∂(indepCoupling μ ν) = ∫ p, f (sumProdEquiv ι κ p) ∂(μ.prod ν) := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  rw [indepCoupling_def] at hf ⊢
  exact integral_map (sumProdEquiv ι κ).continuous.aemeasurable hf

/-- `indepCoupling μ ν` inherits `MemLp id p` whenever `μ` and `ν` do (`1 ≤ p`). -/
theorem memLp_indepCoupling {ι κ : Type*} [Fintype ι] [Fintype κ]
    {μ : Measure (EuclideanSpace ℝ ι)} {ν : Measure (EuclideanSpace ℝ κ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {p : ℝ≥0∞}
    (hμ : MemLp id p μ) (hν : MemLp id p ν) :
    MemLp id p (indepCoupling μ ν) := by
  rw [indepCoupling, memLp_map_measure_iff aestronglyMeasurable_id
    (sumProdEquiv ι κ).continuous.aemeasurable]
  let inlL : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (ι ⊕ κ) :=
    (sumProdEquiv ι κ).toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ))
  let inrL : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ (ι ⊕ κ) :=
    (sumProdEquiv ι κ).toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ))
  have h1 : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ inlL z.1) p (μ.prod ν) :=
    (hμ.comp_fst ν).continuousLinearMap_comp inlL
  have h2 : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ inrL z.2) p (μ.prod ν) :=
    (hν.comp_snd μ).continuousLinearMap_comp inrL
  have hsum : (id ∘ sumProdEquiv ι κ) = (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      inlL z.1 + inrL z.2) := by
    ext z x
    cases x <;> simp [inlL, inrL]
  rw [hsum]
  exact h1.add h2

/-- The mean vector of `indepCoupling μ ν` is `(meanVec μ, meanVec ν)` under `sumProdEquiv`. -/
theorem meanVec_indepCoupling {ι κ : Type*} [Fintype ι] [Fintype κ]
    {μ : Measure (EuclideanSpace ℝ ι)} {ν : Measure (EuclideanSpace ℝ κ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    meanVec (indepCoupling μ ν) = sumProdEquiv ι κ (meanVec μ, meanVec ν) := by
  let inlL : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (ι ⊕ κ) :=
    (sumProdEquiv ι κ).toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ))
  let inrL : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ (ι ⊕ κ) :=
    (sumProdEquiv ι κ).toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ))
  have hint : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      sumProdEquiv ι κ z) (μ.prod ν) := by
    have h1 : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ inlL z.1)
        (μ.prod ν) :=
      inlL.integrable_comp (hμ.comp_fst ν)
    have h2 : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ inrL z.2)
        (μ.prod ν) :=
      inrL.integrable_comp (hν.comp_snd μ)
    have hsum : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ sumProdEquiv ι κ z) =
        fun z ↦ inlL z.1 + inrL z.2 := by
      ext z x; cases x <;> simp [inlL, inrL]
    rw [hsum]
    exact h1.add h2
  have hmean : Integrable id (indepCoupling μ ν) := by
    rw [indepCoupling]
    exact (integrable_map_measure aestronglyMeasurable_id
      (sumProdEquiv ι κ).continuous.aemeasurable).mpr hint
  ext x
  rw [meanVec_apply hmean]
  rcases x with i | j
  · rw [sumProdEquiv_apply_inl, meanVec_apply hμ, indepCoupling,
      integral_map (sumProdEquiv ι κ).continuous.aemeasurable (by fun_prop)]
    simpa [sumProdEquiv_apply_inl] using
      integral_fun_fst (μ := μ) (ν := ν) (fun y : EuclideanSpace ℝ ι ↦ y i)
  · rw [sumProdEquiv_apply_inr, meanVec_apply hν, indepCoupling,
      integral_map (sumProdEquiv ι κ).continuous.aemeasurable (by fun_prop)]
    simpa [sumProdEquiv_apply_inr] using
      integral_fun_snd (μ := μ) (ν := ν) (fun y : EuclideanSpace ℝ κ ↦ y j)

/-- The covariance matrix of `indepCoupling μ ν` is the block-diagonal matrix
`Matrix.fromBlocks (covMatrix μ) 0 0 (covMatrix ν)`. -/
theorem covMatrix_indepCoupling {ι κ : Type*} [Fintype ι] [Fintype κ]
    {μ : Measure (EuclideanSpace ℝ ι)} {ν : Measure (EuclideanSpace ℝ κ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    TauCeti.covMatrix (indepCoupling μ ν) =
      Matrix.fromBlocks (TauCeti.covMatrix μ) 0 0 (TauCeti.covMatrix ν) := by
  have hμ_coord (i : ι) : MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) 2 μ := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hμ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hν_coord (j : κ) : MemLp (fun y : EuclideanSpace ℝ κ ↦ y j) 2 ν := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hν.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j)
  ext a b
  rw [TauCeti.covMatrix_apply, indepCoupling,
    covariance_map (by fun_prop) (by fun_prop) (sumProdEquiv ι κ).continuous.aemeasurable]
  rcases a with i | j <;> rcases b with i' | j'
  · simp only [Function.comp_def, sumProdEquiv_apply_inl, Matrix.fromBlocks_apply₁₁,
      TauCeti.covMatrix_apply, covariance]
    have hmean1 : ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ, z.1 i ∂(μ.prod ν) =
        ∫ x : EuclideanSpace ℝ ι, x i ∂μ := by
      simpa using integral_fun_fst (μ := μ) (ν := ν) (fun y : EuclideanSpace ℝ ι ↦ y i)
    have hmean2 : ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ, z.1 i' ∂(μ.prod ν) =
        ∫ x : EuclideanSpace ℝ ι, x i' ∂μ := by
      simpa using integral_fun_fst (μ := μ) (ν := ν) (fun y : EuclideanSpace ℝ ι ↦ y i')
    rw [hmean1, hmean2]
    simpa using integral_fun_fst (μ := μ) (ν := ν)
      (fun x : EuclideanSpace ℝ ι ↦ (x i - ∫ y, y i ∂μ) * (x i' - ∫ y, y i' ∂μ))
  · simp only [Function.comp_def, sumProdEquiv_apply_inl, sumProdEquiv_apply_inr,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    have hindep : IndepFun (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ z.1 i)
        (fun z ↦ z.2 j') (μ.prod ν) :=
      indepFun_prod (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
        (EuclideanSpace.proj (𝕜 := ℝ) j').continuous.measurable
    exact hindep.covariance_eq_zero ((hμ_coord i).comp_fst ν) ((hν_coord j').comp_snd μ)
  · simp only [Function.comp_def, sumProdEquiv_apply_inl, sumProdEquiv_apply_inr,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    have hindep : IndepFun (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ z.2 j)
        (fun z ↦ z.1 i') (μ.prod ν) :=
      (indepFun_prod (EuclideanSpace.proj (𝕜 := ℝ) i').continuous.measurable
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).symm
    exact hindep.covariance_eq_zero ((hν_coord j).comp_snd μ) ((hμ_coord i').comp_fst ν)
  · simp only [Function.comp_def, sumProdEquiv_apply_inr, Matrix.fromBlocks_apply₂₂,
      TauCeti.covMatrix_apply, covariance]
    have hmean1 : ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ, z.2 j ∂(μ.prod ν) =
        ∫ y : EuclideanSpace ℝ κ, y j ∂ν := by
      simpa using integral_fun_snd (μ := μ) (ν := ν) (fun y : EuclideanSpace ℝ κ ↦ y j)
    have hmean2 : ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ, z.2 j' ∂(μ.prod ν) =
        ∫ y : EuclideanSpace ℝ κ, y j' ∂ν := by
      simpa using integral_fun_snd (μ := μ) (ν := ν) (fun y : EuclideanSpace ℝ κ ↦ y j')
    rw [hmean1, hmean2]
    simpa using integral_fun_snd (μ := μ) (ν := ν)
      (fun y : EuclideanSpace ℝ κ ↦ (y j - ∫ z, z j ∂ν) * (y j' - ∫ z, z j' ∂ν))

/-- A block-diagonal real matrix `fromBlocks A 0 0 B` is positive definite iff both `A` and `B`
are positive definite. -/
theorem fromBlocks_zero_posDef_iff {ι κ : Type*} [Finite ι] [Finite κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} :
    (Matrix.fromBlocks A 0 0 B).PosDef ↔ A.PosDef ∧ B.PosDef := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  constructor
  · intro h
    exact ⟨h.submatrix Sum.inl_injective, h.submatrix Sum.inr_injective⟩
  · rintro ⟨hA, hB⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext a b
      rcases a with i | j <;> rcases b with i' | j'
      · exact (congrArg (fun M : Matrix ι ι ℝ ↦ M i' i) hA.isHermitian.eq).symm
      · simp
      · simp
      · exact (congrArg (fun M : Matrix κ κ ℝ ↦ M j' j) hB.isHermitian.eq).symm
    · have hquad : star x ⬝ᵥ (Matrix.fromBlocks A 0 0 B).mulVec x =
          star (x ∘ Sum.inl) ⬝ᵥ A.mulVec (x ∘ Sum.inl) +
          star (x ∘ Sum.inr) ⬝ᵥ B.mulVec (x ∘ Sum.inr) := by
        simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
      rw [hquad]
      have h0 : (x ∘ Sum.inl) ≠ 0 ∨ (x ∘ Sum.inr) ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext fun a ↦ by
          cases a with | inl i => exact congrFun h.1 i | inr j => exact congrFun h.2 j)
      rcases h0 with h1 | h2
      · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos h1)
          (hB.posSemidef.dotProduct_mulVec_nonneg _)
      · exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
          (hB.dotProduct_mulVec_pos h2)

/-- Inverse of an invertible block-diagonal matrix `fromBlocks A 0 0 B`. -/
theorem fromBlocks_zero_inv {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : IsUnit A.det) (hB : IsUnit B.det) :
    (Matrix.fromBlocks A 0 0 B)⁻¹ = Matrix.fromBlocks A⁻¹ 0 0 B⁻¹ := by
  have h1 : Matrix.fromBlocks A 0 0 B * Matrix.fromBlocks A⁻¹ 0 0 B⁻¹ = 1 := by
    simp [Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv _ hA, Matrix.mul_nonsing_inv _ hB,
      Matrix.fromBlocks_one (α := ℝ) (l := ι) (m := κ)]
  exact Matrix.inv_eq_right_inv h1

/-- Additivity of `mahalanobisForm` on a block-diagonal covariance matrix. -/
theorem mahalanobisForm_fromBlocks_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (hA : IsUnit A.det) (hB : IsUnit B.det)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    mahalanobisForm (Matrix.fromBlocks A 0 0 B) (sumProdEquiv ι κ (x, y)) =
      mahalanobisForm A x + mahalanobisForm B y := by
  rw [mahalanobisForm_def, fromBlocks_zero_inv hA hB, mahalanobisForm_def, mahalanobisForm_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sumProdEquiv_apply_inl,
    sumProdEquiv_apply_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add]

/-- Block-diagonal decomposition of ZCA-cor whitening: `zcaCorrWhiten (fromBlocks A 0 0 B) =
fromBlocks (zcaCorrWhiten A) 0 0 (zcaCorrWhiten B)` for positive-definite `A` and `B`. -/
theorem zcaCorrWhiten_fromBlocks_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    Matrix.zcaCorrWhiten (Matrix.fromBlocks A 0 0 B) =
      Matrix.fromBlocks (Matrix.zcaCorrWhiten A) 0 0 (Matrix.zcaCorrWhiten B) := by
  have hAB : (Matrix.fromBlocks A 0 0 B).PosDef := fromBlocks_zero_posDef_iff.mpr ⟨hA, hB⟩
  have hVinv : Matrix.varDiagInvSqrt (Matrix.fromBlocks A 0 0 B) =
      Matrix.fromBlocks (Matrix.varDiagInvSqrt A) 0 0 (Matrix.varDiagInvSqrt B) := by
    ext a b
    rcases a with i | j <;> rcases b with i' | j'
    · by_cases h : i = i'
      · subst h; simp
      · simp [h]
    · simp
    · simp
    · by_cases h : j = j'
      · subst h; simp
      · simp [h]
  have hP : Matrix.covToCorr (Matrix.fromBlocks A 0 0 B) =
      Matrix.fromBlocks (Matrix.covToCorr A) 0 0 (Matrix.covToCorr B) := by
    rw [Matrix.covToCorr_def, hVinv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.covToCorr_def]
  have hP_pos : (Matrix.covToCorr (Matrix.fromBlocks A 0 0 B)).PosDef := hAB.posDef_covToCorr
  have hPA : (Matrix.covToCorr A).PosDef := hA.posDef_covToCorr
  have hPB : (Matrix.covToCorr B).PosDef := hB.posDef_covToCorr
  have hPinv : Matrix.posDefInvSqrt (Matrix.covToCorr (Matrix.fromBlocks A 0 0 B)) =
      Matrix.fromBlocks (Matrix.posDefInvSqrt (Matrix.covToCorr A)) 0 0
        (Matrix.posDefInvSqrt (Matrix.covToCorr B)) := by
    symm
    refine (hP_pos.eq_posDefInvSqrt_iff ?_).mpr ?_
    · exact (fromBlocks_zero_posDef_iff.mpr ⟨hPA.posDef_posDefInvSqrt,
        hPB.posDef_posDefInvSqrt⟩).posSemidef
    · rw [Matrix.fromBlocks_multiply, hPA.posDefInvSqrt_mul_self, hPB.posDefInvSqrt_mul_self, hP,
        fromBlocks_zero_inv (isUnit_iff_ne_zero.mpr hPA.det_pos.ne')
          (isUnit_iff_ne_zero.mpr hPB.det_pos.ne')]
      simp
  rw [Matrix.zcaCorrWhiten_def, hPinv, hVinv, Matrix.fromBlocks_multiply]
  simp [Matrix.zcaCorrWhiten_def]

/-- A probability measure on `EuclideanSpace ℝ ι` with independent coordinates has a diagonal
covariance matrix `diag(Var[X_i])`. -/
theorem covMatrix_eq_diagonal_of_iIndepFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} (hμ : MemLp id 2 μ)
    (hindep : iIndepFun (fun i (x : EuclideanSpace ℝ ι) ↦ x i) μ) :
    TauCeti.covMatrix μ = Matrix.diagonal (fun i ↦ Var[fun x : EuclideanSpace ℝ ι ↦ x i; μ]) := by
  have hcoord (i : ι) : MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) 2 μ := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hμ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  ext i j
  rw [TauCeti.covMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp [covariance_self (hcoord i).aemeasurable]
  · simp [hij, (hindep.indepFun hij).covariance_eq_zero (hcoord i) (hcoord j)]

/-- For a positive-definite diagonal covariance matrix `diag(d)`, ZCA-cor whitening equals
`diag((√d_i)⁻¹)`. -/
theorem zcaCorrWhiten_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) :
    Matrix.zcaCorrWhiten (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) := by
  have hdiag : (Matrix.diagonal d).PosDef := Matrix.PosDef.diagonal hd
  have hP : Matrix.covToCorr (Matrix.diagonal d) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simpa using hdiag.covToCorr_apply_same i
    · simp [Matrix.covToCorr_apply, hij]
  have hP1 : Matrix.posDefInvSqrt (1 : Matrix ι ι ℝ) = 1 := by
    symm
    exact (Matrix.PosDef.one.eq_posDefInvSqrt_iff Matrix.PosSemidef.one).mpr (by simp)
  have hV : Matrix.varDiagInvSqrt (Matrix.diagonal d) =
      Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [Matrix.zcaCorrWhiten_def, hP, hP1, Matrix.one_mul, hV]

/-- Reindexing a positive-definite matrix along a coordinate equivalence `e : κ ≃ ι` commutes with
ZCA-cor whitening: `zcaCorrWhiten (S.submatrix e e) = (zcaCorrWhiten S).submatrix e e`. -/
theorem zcaCorrWhiten_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {S : Matrix ι ι ℝ} (hS : S.PosDef) (e : κ ≃ ι) :
    Matrix.zcaCorrWhiten (S.submatrix e e) = (Matrix.zcaCorrWhiten S).submatrix e e := by
  have hSe : (S.submatrix e e).PosDef := hS.submatrix e.injective
  have hPe : (Matrix.covToCorr (S.submatrix e e)) = (Matrix.covToCorr S).submatrix e e := by
    ext i j
    simp [Matrix.covToCorr_apply]
  have hVe : Matrix.varDiagInvSqrt (S.submatrix e e) =
      (Matrix.varDiagInvSqrt S).submatrix e e := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, e.injective.ne hij]
  have hP_pos : (Matrix.covToCorr S).PosDef := hS.posDef_covToCorr
  have hPe_pos : (Matrix.covToCorr (S.submatrix e e)).PosDef := hSe.posDef_covToCorr
  have hPinv : Matrix.posDefInvSqrt (Matrix.covToCorr (S.submatrix e e)) =
      (Matrix.posDefInvSqrt (Matrix.covToCorr S)).submatrix e e := by
    symm
    refine (hPe_pos.eq_posDefInvSqrt_iff ?_).mpr ?_
    · exact (hP_pos.posDef_posDefInvSqrt.submatrix e.injective).posSemidef
    · have hmul : ((Matrix.posDefInvSqrt (Matrix.covToCorr S)).submatrix e e) *
          ((Matrix.posDefInvSqrt (Matrix.covToCorr S)).submatrix e e) =
          ((Matrix.covToCorr S)⁻¹).submatrix e e := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.submatrix_apply]
        rw [Equiv.sum_comp e fun k ↦
          Matrix.posDefInvSqrt (Matrix.covToCorr S) (e i) k *
            Matrix.posDefInvSqrt (Matrix.covToCorr S) k (e j)]
        simpa [Matrix.mul_apply] using
          congrArg (fun M : Matrix ι ι ℝ ↦ M (e i) (e j)) hP_pos.posDefInvSqrt_mul_self
      have hinv : (Matrix.covToCorr (S.submatrix e e))⁻¹ =
          ((Matrix.covToCorr S)⁻¹).submatrix e e := by
        rw [hPe]
        refine Matrix.inv_eq_right_inv ?_
        ext i j
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
        rw [Equiv.sum_comp e fun k ↦
          Matrix.covToCorr S (e i) k * (Matrix.covToCorr S)⁻¹ k (e j)]
        have h1 : (Matrix.covToCorr S * (Matrix.covToCorr S)⁻¹) (e i) (e j) =
            if e i = e j then 1 else 0 := by
          rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP_pos.det_pos.ne')]
          simp [Matrix.one_apply]
        simpa [Matrix.mul_apply, e.injective.eq_iff] using h1
      rw [hmul, hinv]
  rw [Matrix.zcaCorrWhiten_def, hPinv, hVe]
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e fun k ↦
    Matrix.posDefInvSqrt (Matrix.covToCorr S) (e i) k * Matrix.varDiagInvSqrt S k (e j)

end ProductAndBlock

end Papers.arxiv_2411_19529
