module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongze Cai, Hansheng Jiang, Xiaocheng Li,
   "Out-of-distribution Robust Optimization", arXiv:2410.14899v1,
   https://arxiv.org/abs/2410.14899. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import Papers.arxiv_2410_14899.Defs

/-!
# Analytical Shift-Structure Example vs. Worst-Case Ball DRO

Bivariate Gaussian analytical comparison between shift-structure-aware Out-of-Distribution Robust
Optimization (OOD-RO) and worst-case Euclidean mean-ball Distributionally Robust Optimization
(DRO) under covariate shift and label shift, including exact conditional Value-at-Risk minimizers,
closed-form conservative probabilities, source-errata disproofs of the unscaled-radius
expressions, sharp repaired formulas, strict dominance, and opposite `s → +∞` limits.

## Main declarations

- `Papers.arxiv_2410_14899.toyCovMatrix`, `Papers.arxiv_2410_14899.toyTrainDist`,
  `Papers.arxiv_2410_14899.toyCovShiftDist`, `Papers.arxiv_2410_14899.toyLabShiftDist`:
  training, covariate-shifted, and label-shifted bivariate Gaussian distributions on
  `EuclideanSpace ℝ (Fin 2)`, together with exact Gaussian marginals, Cholesky disintegrations
  (`multivariateGaussian_toyCov_disintegrate_z`, `multivariateGaussian_toyCov_disintegrate_c`), and
  shift-structure verifications (`isCovariateShift_toyCovShift`, `isLabelShift_toyLabShift`).
- `Papers.arxiv_2410_14899.toyCondVaR`, `Papers.arxiv_2410_14899.toyOracleRule`,
  `Papers.arxiv_2410_14899.isMinOn_toyOracleRule`,
  `Papers.arxiv_2410_14899.oodConservativeProb_covShift_eq`,
  `Papers.arxiv_2410_14899.oodConservativeProb_labShift_eq`,
  `Papers.arxiv_2410_14899.tendsto_oodConservativeProb_atTop`: oracle conditional-VaR minimizer,
  exact equality of conservative probability under both covariate shift and label shift, and
  convergence to `0` as `s → +∞`.
- `Papers.arxiv_2410_14899.worstCaseMeanBall`, `Papers.arxiv_2410_14899.worstCaseDistBall`,
  `Papers.arxiv_2410_14899.upperBallVaR_eq`, `Papers.arxiv_2410_14899.lowerBallVaR_one_sub_eq`,
  `Papers.arxiv_2410_14899.isMinOn_toyWorstCaseRule`: worst-case Euclidean ball `B(R)`, exact
  minimal covering radii, conditional VaR extrema `z ± √2 R ± σ₂ Φ⁻¹(α)`, and DRO minimizer.
- `Papers.arxiv_2410_14899.worstCaseProb_covShift_eq`,
  `Papers.arxiv_2410_14899.worstCaseProb_covShift_at_radius`,
  `Papers.arxiv_2410_14899.worstCaseProb_labShift_at_radius`: sharp repaired closed-form
  conservative probabilities incorporating the `√2` Euclidean projection factor.
- `Papers.arxiv_2410_14899.worstCaseProb_ne_paperUnscaled_general`,
  `Papers.arxiv_2410_14899.worstCaseProb_ne_paperUnscaled_covShift`,
  `Papers.arxiv_2410_14899.worstCaseProb_ne_paperUnscaled_labShift`,
  `Papers.arxiv_2410_14899.exists_worstCaseProb_paper_counterexample`: disproof theorems
  and concrete non-vacuity witness (`σ₁ = 1`, `σ₂ = 1`, `α = 4 / 5`, `s = 1`) refuting the literal
  unscaled `R / σ₁` expressions.
- `Papers.arxiv_2410_14899.oodConservativeProb_lt_worstCase_covShift`,
  `Papers.arxiv_2410_14899.oodConservativeProb_lt_worstCase_labShift`,
  `Papers.arxiv_2410_14899.tendsto_worstCaseProb_covShift_atTop`,
  `Papers.arxiv_2410_14899.tendsto_worstCaseProb_labShift_atTop`: strict conservatism gap for all
  `s > 0` and convergence of worst-case ball conservative probabilities to `1` as `s → +∞`.

## Source correspondence

From `main.tex` (`arXiv:2410.14899v1`):
- Section 4 & Appendix C Gaussian laws (`main.tex:457-482, 738-783`): `toyCovMatrix`,
  `toyTrainDist`, `toyCovShiftDist`, `toyLabShiftDist`,
  `multivariateGaussian_toyCov_disintegrate_z`, `multivariateGaussian_toyCov_disintegrate_c`,
  `isCovariateShift_toyCovShift`, `isLabelShift_toyLabShift`.
- Section 4 & Appendix C Oracle OOD-RO solution (`main.tex:483-499, 785-819`):
  `toyOracleRule`, `isMinOn_toyOracleRule`, `oodConservativeProb_covShift_eq`,
  `oodConservativeProb_labShift_eq`, `tendsto_oodConservativeProb_atTop`.
- Section 4 & Appendix C Worst-Case Ball DRO (`main.tex:501-559, 821-857`): `worstCaseMeanBall`,
  `worstCaseDistBall`,
  `mem_worstCaseMeanBall_covShift_iff`, `mem_worstCaseMeanBall_labShift_iff`, `upperBallVaR`,
  `lowerBallVaR`, `toyWorstCaseRule`, `isMinOn_toyWorstCaseRule`, `worstCaseProb_covShift_eq`,
  `worstCaseProb_covShift_at_radius`, `worstCaseProb_labShift_at_radius`,
  `oodConservativeProb_lt_worstCase_covShift`, `oodConservativeProb_lt_worstCase_labShift`,
  `tendsto_worstCaseProb_covShift_atTop`, `tendsto_worstCaseProb_labShift_atTop`.

## Formalization Notes

In `main.tex:537-538`, `main.tex:842-844`, and `main.tex:849-851`, the closed-form conservative
probabilities for the worst-case Euclidean ball `B(R) = {N(r, Σ) : ‖r‖₂ ≤ R}` write `± R / σ₁`
instead of `± √2 R / σ₁`. Because the conditional mean of `c | z` under `(c, z) ~ N((r₀, r₁), Σ)`
is `z + (r₀ - r₁)` and `sup_{‖r‖₂ ≤ R} (r₀ - r₁) = √2 R` (attained at `r = (R / √2, -R / √2)`),
the `√2` factor is required; see `worstCaseProb_ne_paperUnscaled_general`,
`worstCaseProb_ne_paperUnscaled_covShift`, `worstCaseProb_ne_paperUnscaled_labShift`,
`exists_worstCaseProb_paper_counterexample`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_14899

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix MatrixOrder RealInnerProductSpace

/-! ### 1. Standard Normal CDF and Quantile Helpers -/

section StandardNormal

/-- Standard normal cumulative distribution function `Φ(t) = cdf (gaussianReal 0 1) t`. -/
noncomputable def stdNormalCDF (t : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) t

lemma stdNormalCDF_def (t : ℝ) :
    stdNormalCDF t = cdf (gaussianReal 0 1) t := by rfl

/-- Standard normal `α`-quantile `Φ⁻¹(α) = (gaussianReal 0 1).quantile α`. -/
noncomputable def stdNormalQuantile (α : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile α

lemma stdNormalQuantile_def (α : ℝ) :
    stdNormalQuantile α = (gaussianReal 0 1).quantile α := by rfl

/-- Strict monotonicity of `stdNormalCDF`. -/
theorem strictMono_stdNormalCDF : StrictMono stdNormalCDF :=
  strictMono_cdf_gaussianReal 0 one_ne_zero

/-- Symmetry `Φ(-t) = 1 - Φ(t)` of the standard normal CDF. -/
theorem stdNormalCDF_neg (t : ℝ) : stdNormalCDF (-t) = 1 - stdNormalCDF t :=
  cdf_gaussianReal_zero_one_neg t

/-- Limits `lim_{t → -∞} Φ(t) = 0` and `lim_{t → +∞} Φ(t) = 1`. -/
theorem tendsto_stdNormalCDF_atBot_atTop :
    Tendsto stdNormalCDF atBot (𝓝 0) ∧ Tendsto stdNormalCDF atTop (𝓝 1) :=
  ⟨tendsto_cdf_atBot (gaussianReal 0 1), tendsto_cdf_atTop (gaussianReal 0 1)⟩

/-- Antisymmetry `Φ⁻¹(1 - α) = -Φ⁻¹(α)` for `α ∈ (0, 1)`. -/
theorem stdNormalQuantile_one_sub {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    stdNormalQuantile (1 - α) = -stdNormalQuantile α := by
  have h1α : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  rw [stdNormalQuantile_def, stdNormalQuantile_def,
    quantile_gaussianReal_zero_one h1α, quantile_gaussianReal_zero_one hα]
  have hArg : 2 * (1 - α) - 1 = -(2 * α - 1) := by ring
  rw [hArg, Real.erfInv_neg, mul_neg]

/-- Strict positivity `0 < Φ⁻¹(α)` for `α ∈ (1 / 2, 1)`. -/
theorem stdNormalQuantile_pos {α : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1) :
    0 < stdNormalQuantile α := by
  have hα : α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hα_hi⟩
  rw [stdNormalQuantile_def, quantile_gaussianReal_zero_one hα]
  have herf : 0 < Real.erfInv (2 * α - 1) :=
    Real.erfInv_pos_iff.mpr ⟨by linarith, by linarith⟩
  exact mul_pos (Real.sqrt_pos.mpr zero_lt_two) herf

end StandardNormal

/-! ### 2. Bivariate Gaussian Distributions, Marginals, and Shift Disintegrations -/

section BivariateGaussianSetup

/-- Joint covariance matrix `Σ = [[σ₁² + σ₂², σ₁²], [σ₁², σ₁²]]` of `(c, z)` when `c = z + ε` with
independent `z ~ N(0, σ₁²)` and `ε ~ N(0, σ₂²)`. -/
def toyCovMatrix (σ₁ σ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![σ₁ ^ 2 + σ₂ ^ 2, σ₁ ^ 2; σ₁ ^ 2, σ₁ ^ 2]

lemma toyCovMatrix_def (σ₁ σ₂ : ℝ) :
    toyCovMatrix σ₁ σ₂ = !![σ₁ ^ 2 + σ₂ ^ 2, σ₁ ^ 2; σ₁ ^ 2, σ₁ ^ 2] := by rfl

/-- Vector constructor `(r₀, r₁) ∈ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def toyMeanVec (r₀ r₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r₀, r₁]

lemma toyMeanVec_apply_zero (r₀ r₁ : ℝ) : toyMeanVec r₀ r₁ 0 = r₀ := by rfl

lemma toyMeanVec_apply_one (r₀ r₁ : ℝ) : toyMeanVec r₀ r₁ 1 = r₁ := by rfl

/-- Squared Euclidean norm `‖toyMeanVec r₀ r₁‖ ^ 2 = r₀ ^ 2 + r₁ ^ 2`. -/
theorem norm_sq_toyMeanVec (r₀ r₁ : ℝ) :
    ‖toyMeanVec r₀ r₁‖ ^ 2 = r₀ ^ 2 + r₁ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

/-- Positive semidefiniteness of `toyCovMatrix σ₁ σ₂` for all `σ₁, σ₂ : ℝ`. -/
theorem posSemidef_toyCovMatrix (σ₁ σ₂ : ℝ) : (toyCovMatrix σ₁ σ₂).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [toyCovMatrix_def]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, toyCovMatrix_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hSq : v 0 * ((σ₁ ^ 2 + σ₂ ^ 2) * v 0 + σ₁ ^ 2 * v 1) +
        v 1 * (σ₁ ^ 2 * v 0 + σ₁ ^ 2 * v 1) =
        (v 0 + v 1) ^ 2 * σ₁ ^ 2 + v 0 ^ 2 * σ₂ ^ 2 := by ring
    rw [hSq]
    positivity

/-- Training joint distribution `P = N((0, 0), Σ)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def toyTrainDist (σ₁ σ₂ : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  multivariateGaussian 0 (toyCovMatrix σ₁ σ₂)

lemma toyTrainDist_def (σ₁ σ₂ : ℝ) :
    toyTrainDist σ₁ σ₂ = multivariateGaussian 0 (toyCovMatrix σ₁ σ₂) := by rfl

/-- Covariate-shifted test joint distribution `Q^cov = N((s, s), Σ)`. -/
noncomputable def toyCovShiftDist (σ₁ σ₂ s : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  multivariateGaussian (toyMeanVec s s) (toyCovMatrix σ₁ σ₂)

lemma toyCovShiftDist_def (σ₁ σ₂ s : ℝ) :
    toyCovShiftDist σ₁ σ₂ s = multivariateGaussian (toyMeanVec s s) (toyCovMatrix σ₁ σ₂) := by rfl

/-- Label-shifted test joint distribution `Q^lab = N((s, σ₁² s / (σ₁² + σ₂²)), Σ)`. -/
noncomputable def toyLabShiftDist (σ₁ σ₂ s : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  multivariateGaussian (toyMeanVec s (σ₁ ^ 2 * s / (σ₁ ^ 2 + σ₂ ^ 2))) (toyCovMatrix σ₁ σ₂)

lemma toyLabShiftDist_def (σ₁ σ₂ s : ℝ) :
    toyLabShiftDist σ₁ σ₂ s =
      multivariateGaussian (toyMeanVec s (σ₁ ^ 2 * s / (σ₁ ^ 2 + σ₂ ^ 2)))
        (toyCovMatrix σ₁ σ₂) := by rfl

/-- Exact univariate Gaussian marginals `(x ↦ x 0)` and `(x ↦ x 1)` of any
`multivariateGaussian r (toyCovMatrix σ₁ σ₂)`. -/
theorem multivariateGaussian_toyCov_marginals (r : EuclideanSpace ℝ (Fin 2)) (σ₁ σ₂ : ℝ) :
    (multivariateGaussian r (toyCovMatrix σ₁ σ₂)).map (fun x ↦ x 0) =
      gaussianReal (r 0) (σ₁ ^ 2 + σ₂ ^ 2).toNNReal ∧
    (multivariateGaussian r (toyCovMatrix σ₁ σ₂)).map (fun x ↦ x 1) =
      gaussianReal (r 1) (σ₁ ^ 2).toNNReal := by
  have h0 := (measurePreserving_eval_multivariateGaussian
    (μ := r) (posSemidef_toyCovMatrix σ₁ σ₂) (i := 0)).map_eq
  have h1 := (measurePreserving_eval_multivariateGaussian
    (μ := r) (posSemidef_toyCovMatrix σ₁ σ₂) (i := 1)).map_eq
  exact ⟨by simpa [toyCovMatrix_def] using h0, by simpa [toyCovMatrix_def] using h1⟩

/-- Conditional Gaussian Markov kernel `c | z ~ N(z + (r₀ - r₁), σ₂²)` for
`(c, z) ~ N(r, toyCovMatrix σ₁ σ₂)`. -/
noncomputable def toyCGivenZKernel (r : EuclideanSpace ℝ (Fin 2)) (σ₂ : ℝ) : Kernel ℝ ℝ where
  toFun z := gaussianReal (z + (r 0 - r 1)) (σ₂ ^ 2).toNNReal
  measurable' :=
    measurable_gaussianReal.comp
      ((measurable_id.add_const (r 0 - r 1)).prodMk
        (measurable_const (a := (σ₂ ^ 2).toNNReal)))

lemma toyCGivenZKernel_apply (r : EuclideanSpace ℝ (Fin 2)) (σ₂ z : ℝ) :
    toyCGivenZKernel r σ₂ z = gaussianReal (z + (r 0 - r 1)) (σ₂ ^ 2).toNNReal := by rfl

instance isMarkovKernel_toyCGivenZKernel (r : EuclideanSpace ℝ (Fin 2)) (σ₂ : ℝ) :
    IsMarkovKernel (toyCGivenZKernel r σ₂) :=
  ⟨fun z ↦ by rw [toyCGivenZKernel_apply]; infer_instance⟩

/-- Conditional Gaussian Markov kernel `z | c ~ N(σ₁² c / (σ₁² + σ₂²), σ₁² σ₂² / (σ₁² + σ₂²))`
shared by the training distribution and the label-shifted test distribution. -/
noncomputable def toyZGivenCKernel (σ₁ σ₂ : ℝ) : Kernel ℝ ℝ where
  toFun c := gaussianReal (σ₁ ^ 2 * c / (σ₁ ^ 2 + σ₂ ^ 2))
    (σ₁ ^ 2 * σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2)).toNNReal
  measurable' :=
    measurable_gaussianReal.comp
      (((measurable_id.const_mul (σ₁ ^ 2)).div_const (σ₁ ^ 2 + σ₂ ^ 2)).prodMk
        (measurable_const (a := (σ₁ ^ 2 * σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2)).toNNReal)))

lemma toyZGivenCKernel_apply (σ₁ σ₂ c : ℝ) :
    toyZGivenCKernel σ₁ σ₂ c =
      gaussianReal (σ₁ ^ 2 * c / (σ₁ ^ 2 + σ₂ ^ 2))
        (σ₁ ^ 2 * σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2)).toNNReal := by rfl

instance isMarkovKernel_toyZGivenCKernel (σ₁ σ₂ : ℝ) :
    IsMarkovKernel (toyZGivenCKernel σ₁ σ₂) :=
  ⟨fun c ↦ by rw [toyZGivenCKernel_apply]; infer_instance⟩

private noncomputable def affineGaussianKernel (a m₂ : ℝ) (v₂ : ℝ≥0) : Kernel ℝ ℝ where
  toFun u := gaussianReal (a * u + m₂) v₂
  measurable' :=
    measurable_gaussianReal.comp
      (((measurable_id.const_mul a).add_const m₂).prodMk (measurable_const (a := v₂)))

private lemma affineGaussianKernel_apply (a m₂ : ℝ) (v₂ : ℝ≥0) (u : ℝ) :
    affineGaussianKernel a m₂ v₂ u = gaussianReal (a * u + m₂) v₂ := by rfl

private instance isMarkovKernel_affineGaussianKernel (a m₂ : ℝ) (v₂ : ℝ≥0) :
    IsMarkovKernel (affineGaussianKernel a m₂ v₂) :=
  ⟨fun u ↦ by rw [affineGaussianKernel_apply]; infer_instance⟩

private lemma prod_gaussianReal_map_affine (m₁ m₂ a : ℝ) (v₁ v₂ : ℝ≥0) :
    ((gaussianReal m₁ v₁).prod (gaussianReal m₂ v₂)).map (fun p : ℝ × ℝ ↦ (p.1, a * p.1 + p.2)) =
      gaussianReal m₁ v₁ ⊗ₘ affineGaussianKernel a m₂ v₂ := by
  ext S hS
  rw [Measure.map_apply (by fun_prop) hS, Measure.compProd_apply hS,
    Measure.prod_apply (hS.preimage (by fun_prop))]
  refine lintegral_congr fun u ↦ ?_
  rw [affineGaussianKernel_apply]
  have hShift : gaussianReal (a * u + m₂) v₂ = (gaussianReal m₂ v₂).map (a * u + ·) := by
    rw [gaussianReal_map_const_add, add_comm]
  rw [hShift, Measure.map_apply (by fun_prop) (measurable_prodMk_left hS)]
  rfl

/-- Exact disintegration `(x ↦ (x 1, x 0))_* N(r, toyCovMatrix σ₁ σ₂) =
N(r₁, σ₁²) ⊗ₘ toyCGivenZKernel r σ₂` into the `z`-marginal and the `c | z` Gaussian kernel. -/
theorem multivariateGaussian_toyCov_disintegrate_z (r : EuclideanSpace ℝ (Fin 2)) (σ₁ σ₂ : ℝ) :
    (multivariateGaussian r (toyCovMatrix σ₁ σ₂)).map (fun x ↦ (x 1, x 0)) =
      gaussianReal (r 1) (σ₁ ^ 2).toNNReal ⊗ₘ toyCGivenZKernel r σ₂ := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := !![σ₁, σ₂; σ₁, 0]
  have hLL : L * (1 : Matrix (Fin 2) (Fin 2) ℝ) * L.transpose = toyCovMatrix σ₁ σ₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, toyCovMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hAff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
    Matrix.PosSemidef.one L r
  simp only [map_zero, zero_add, hLL] at hAff
  rw [← hAff, multivariateGaussian_one_eq_map_pi]
  simp only [WithLp.ofLp_zero, Pi.zero_apply]
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hPiEq : (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (MeasurableEquiv.finTwoArrow (α := ℝ)).symm :=
    (measurePreserving_finTwoArrow (gaussianReal 0 1)).symm.map_eq.symm
  rw [hPiEq, Measure.map_map (by fun_prop) (by fun_prop)]
  have hDecomp : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      ((((fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1, x 0)) ∘
        fun x ↦ L.toEuclideanLin x + r) ∘ WithLp.toLp 2) ∘
        (MeasurableEquiv.finTwoArrow (α := ℝ)).symm) =
      (((gaussianReal 0 1).map (fun u ↦ r 1 + σ₁ * u)).prod
        ((gaussianReal 0 1).map (fun v ↦ (r 0 - r 1) + σ₂ * v))).map
        (fun p : ℝ × ℝ ↦ (p.1, 1 * p.1 + p.2)) := by
    rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext ⟨u₀, u₁⟩
    · simp [L, MeasurableEquiv.finTwoArrow]
      ring
    · simp [L, MeasurableEquiv.finTwoArrow]
      ring
  rw [hDecomp, gaussianReal_map_const_add_const_mul, gaussianReal_map_const_add_const_mul,
    prod_gaussianReal_map_affine]
  simp only [mul_zero, add_zero, mul_one]
  congr 1
  · congr 1
    apply NNReal.coe_injective
    simp [Real.coe_toNNReal _ (sq_nonneg σ₁)]
  · ext z : 1
    rw [affineGaussianKernel_apply, one_mul, toyCGivenZKernel_apply]
    congr 1
    apply NNReal.coe_injective
    simp [Real.coe_toNNReal _ (sq_nonneg σ₂)]

/-- Exact disintegration `(x ↦ (x 0, x 1))_* N(r, toyCovMatrix σ₁ σ₂) =
N(r₀, σ₁² + σ₂²) ⊗ₘ toyZGivenCKernel σ₁ σ₂` whenever `r₁ = σ₁² r₀ / (σ₁² + σ₂²)` and
`σ₁² + σ₂² > 0`. -/
theorem multivariateGaussian_toyCov_disintegrate_c {r : EuclideanSpace ℝ (Fin 2)} {σ₁ σ₂ : ℝ}
    (hτ_pos : 0 < σ₁ ^ 2 + σ₂ ^ 2) (hr : r 1 = σ₁ ^ 2 * r 0 / (σ₁ ^ 2 + σ₂ ^ 2)) :
    (multivariateGaussian r (toyCovMatrix σ₁ σ₂)).map (fun x ↦ (x 0, x 1)) =
      gaussianReal (r 0) (σ₁ ^ 2 + σ₂ ^ 2).toNNReal ⊗ₘ toyZGivenCKernel σ₁ σ₂ := by
  let τ : ℝ := √(σ₁ ^ 2 + σ₂ ^ 2)
  have hτ0 : 0 < τ := Real.sqrt_pos.mpr hτ_pos
  have hτ2 : τ ^ 2 = σ₁ ^ 2 + σ₂ ^ 2 := Real.sq_sqrt hτ_pos.le
  let L : Matrix (Fin 2) (Fin 2) ℝ := !![τ, 0; σ₁ ^ 2 / τ, σ₁ * σ₂ / τ]
  have hLL : L * (1 : Matrix (Fin 2) (Fin 2) ℝ) * L.transpose = toyCovMatrix σ₁ σ₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, toyCovMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hτ2
    · field_simp [hτ0.ne']
    · field_simp [hτ0.ne']
    · field_simp [hτ0.ne']
      linear_combination σ₁ ^ 2 * hτ2.symm
  have hAff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
    Matrix.PosSemidef.one L r
  simp only [map_zero, zero_add, hLL] at hAff
  rw [← hAff, multivariateGaussian_one_eq_map_pi]
  simp only [WithLp.ofLp_zero, Pi.zero_apply]
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hPiEq : (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (MeasurableEquiv.finTwoArrow (α := ℝ)).symm :=
    (measurePreserving_finTwoArrow (gaussianReal 0 1)).symm.map_eq.symm
  rw [hPiEq, Measure.map_map (by fun_prop) (by fun_prop)]
  let a : ℝ := σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2)
  have h1 : r 1 = a * r 0 := by
    dsimp only [a]
    rw [hr]
    ring
  have h2 : σ₁ ^ 2 / τ = a * τ := by
    dsimp only [a]
    rw [← hτ2]
    field_simp [hτ0.ne']
  have hDecomp : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      ((((fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) ∘
        fun x ↦ L.toEuclideanLin x + r) ∘ WithLp.toLp 2) ∘
        (MeasurableEquiv.finTwoArrow (α := ℝ)).symm) =
      (((gaussianReal 0 1).map (fun u ↦ r 0 + τ * u)).prod
        ((gaussianReal 0 1).map (fun v ↦ 0 + (σ₁ * σ₂ / τ) * v))).map
        (fun p : ℝ × ℝ ↦ (p.1, a * p.1 + p.2)) := by
    rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext ⟨u₀, u₁⟩
    · simp [L, MeasurableEquiv.finTwoArrow]
      ring
    · simp [L, MeasurableEquiv.finTwoArrow, h1, h2]
      ring
  rw [hDecomp, gaussianReal_map_const_add_const_mul, gaussianReal_map_const_add_const_mul,
    prod_gaussianReal_map_affine]
  simp only [mul_zero, add_zero, mul_one]
  congr 1
  · congr 1
    apply NNReal.coe_injective
    simp [Real.coe_toNNReal _ hτ_pos.le, hτ2]
  · ext c : 1
    rw [affineGaussianKernel_apply, add_zero, toyZGivenCKernel_apply]
    dsimp only [a]
    congr 1
    · ring
    · apply NNReal.coe_injective
      have hnn : 0 ≤ σ₁ ^ 2 * σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) := by positivity
      simp only [NNReal.coe_mk, Real.coe_toNNReal _ hnn]
      rw [div_pow, hτ2]
      ring

/-- Verification that `(toyTrainDist σ₁ σ₂, toyCovShiftDist σ₁ σ₂ s)` satisfies `IsCovariateShift`
via the shared conditional kernel `toyCGivenZKernel 0 σ₂`. -/
theorem isCovariateShift_toyCovShift (σ₁ σ₂ s : ℝ) :
    IsCovariateShift
      ((toyTrainDist σ₁ σ₂).map fun x ↦ (x 0, x 1))
      ((toyCovShiftDist σ₁ σ₂ s).map fun x ↦ (x 0, x 1)) := by
  rw [isCovariateShift_def]
  refine ⟨toyCGivenZKernel 0 σ₂, inferInstance, ?_⟩
  rw [toyTrainDist_def, toyCovShiftDist_def]
  have hSwapMap : ∀ r : EuclideanSpace ℝ (Fin 2),
      (multivariateGaussian r (toyCovMatrix σ₁ σ₂)).map (fun x ↦ (x 0, x 1)) =
        ((multivariateGaussian r (toyCovMatrix σ₁ σ₂)).map (fun x ↦ (x 1, x 0))).map Prod.swap := by
    intro r
    rw [Measure.map_map measurable_swap (by fun_prop)]
    rfl
  have hKernEq : toyCGivenZKernel (toyMeanVec s s) σ₂ = toyCGivenZKernel 0 σ₂ := by
    ext z : 1
    simp [toyCGivenZKernel_apply, toyMeanVec_apply_zero, toyMeanVec_apply_one]
  have hMarg0 := (multivariateGaussian_toyCov_marginals 0 σ₁ σ₂).2
  have hMargS := (multivariateGaussian_toyCov_marginals (toyMeanVec s s) σ₁ σ₂).2
  have hSnd : ∀ r : EuclideanSpace ℝ (Fin 2),
      ((multivariateGaussian r (toyCovMatrix σ₁ σ₂)).map (fun x ↦ (x 0, x 1))).map Prod.snd =
        (multivariateGaussian r (toyCovMatrix σ₁ σ₂)).map (fun x ↦ x 1) := by
    intro r
    rw [Measure.map_map measurable_snd (by fun_prop)]
    rfl
  rw [hSnd 0, hSnd (toyMeanVec s s), hMarg0, hMargS, hSwapMap 0, hSwapMap (toyMeanVec s s),
    multivariateGaussian_toyCov_disintegrate_z 0 σ₁ σ₂,
    multivariateGaussian_toyCov_disintegrate_z (toyMeanVec s s) σ₁ σ₂, hKernEq]
  exact ⟨rfl, rfl⟩

/-- Verification that `(toyTrainDist σ₁ σ₂, toyLabShiftDist σ₁ σ₂ s)` satisfies `IsLabelShift`
via the shared conditional kernel `toyZGivenCKernel σ₁ σ₂` when `σ₁² + σ₂² > 0`. -/
theorem isLabelShift_toyLabShift {σ₁ σ₂ : ℝ} (hτ_pos : 0 < σ₁ ^ 2 + σ₂ ^ 2) (s : ℝ) :
    IsLabelShift
      ((toyTrainDist σ₁ σ₂).map fun x ↦ (x 0, x 1))
      ((toyLabShiftDist σ₁ σ₂ s).map fun x ↦ (x 0, x 1)) := by
  rw [isLabelShift_def]
  refine ⟨toyZGivenCKernel σ₁ σ₂, inferInstance, ?_⟩
  rw [toyTrainDist_def, toyLabShiftDist_def]
  let rLab := toyMeanVec s (σ₁ ^ 2 * s / (σ₁ ^ 2 + σ₂ ^ 2))
  have hFst : ∀ r : EuclideanSpace ℝ (Fin 2),
      ((multivariateGaussian r (toyCovMatrix σ₁ σ₂)).map (fun x ↦ (x 0, x 1))).map Prod.fst =
        (multivariateGaussian r (toyCovMatrix σ₁ σ₂)).map (fun x ↦ x 0) := by
    intro r
    rw [Measure.map_map measurable_fst (by fun_prop)]
    rfl
  rw [hFst 0, hFst rLab,
    (multivariateGaussian_toyCov_marginals 0 σ₁ σ₂).1,
    (multivariateGaussian_toyCov_marginals rLab σ₁ σ₂).1,
    multivariateGaussian_toyCov_disintegrate_c hτ_pos (by simp),
    multivariateGaussian_toyCov_disintegrate_c (r := rLab) hτ_pos (by rfl)]
  exact ⟨rfl, rfl⟩

end BivariateGaussianSetup

/-! ### 3. Oracle Conditional VaR Decision Rule and OOD-RO Conservative Probability -/

section OracleSolution

/-- Conditional Value-at-Risk `VaR_α^Q(c · x | z)` of `c · x` given `z` under
`(c, z) ~ N(r, toyCovMatrix σ₁ σ₂)`. -/
noncomputable def toyCondVaR (α : ℝ) (r : EuclideanSpace ℝ (Fin 2)) (σ₂ z x : ℝ) : ℝ :=
  ProbabilityTheory.valueAtRisk ((toyCGivenZKernel r σ₂ z).map (· * x)) α

lemma toyCondVaR_def (α : ℝ) (r : EuclideanSpace ℝ (Fin 2)) (σ₂ z x : ℝ) :
    toyCondVaR α r σ₂ z x =
      ProbabilityTheory.valueAtRisk ((toyCGivenZKernel r σ₂ z).map (· * x)) α := by rfl

/-- Closed-form identity `VaR_α^Q(c · x | z) = x (z + (r₀ - r₁)) + |x| σ₂ Φ⁻¹(α)` for `α ∈ (0, 1)`
and `σ₂ ≥ 0`. -/
theorem toyCondVaR_eq {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (r : EuclideanSpace ℝ (Fin 2))
    {σ₂ : ℝ} (hσ₂ : 0 ≤ σ₂) (z x : ℝ) :
    toyCondVaR α r σ₂ z x =
      x * (z + (r 0 - r 1)) + |x| * σ₂ * stdNormalQuantile α := by
  rw [toyCondVaR_def, ProbabilityTheory.valueAtRisk_apply, toyCGivenZKernel_apply,
    gaussianReal_map_mul_const, quantile_gaussianReal_eq_add_mul _ _ hα, ← stdNormalQuantile_def]
  have hSqrt : √((NNReal.mk (x ^ 2) (sq_nonneg x) * (σ₂ ^ 2).toNNReal : ℝ≥0) : ℝ) =
      |x| * σ₂ := by
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (sq_nonneg σ₂)]
    rw [Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq_eq_abs, Real.sqrt_sq hσ₂]
  rw [hSqrt]

/-- Oracle piecewise decision rule `x*(z) ∈ {-1, 0, 1}` minimizing `toyCondVaR α r σ₂ z` over
`x ∈ [-1, 1]`. -/
noncomputable def toyOracleRule (α : ℝ) (r : EuclideanSpace ℝ (Fin 2)) (σ₂ z : ℝ) : ℝ :=
  if toyCondVaR α r σ₂ z 1 ≤ 0 then 1
  else if 0 ≤ toyCondVaR (1 - α) r σ₂ z 1 then -1
  else 0

lemma toyOracleRule_def (α : ℝ) (r : EuclideanSpace ℝ (Fin 2)) (σ₂ z : ℝ) :
    toyOracleRule α r σ₂ z =
      if toyCondVaR α r σ₂ z 1 ≤ 0 then 1
      else if 0 ≤ toyCondVaR (1 - α) r σ₂ z 1 then -1
      else 0 := by rfl

private lemma piecewise_abs_min_on_Icc {m b : ℝ} (hb : 0 < b) :
    let xStar : ℝ := if m + b ≤ 0 then 1 else if 0 ≤ m - b then -1 else 0
    xStar ∈ Icc (-1 : ℝ) 1 ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, xStar * m + |xStar| * b ≤ x * m + |x| * b := by
  intro xStar
  have hMem : xStar ∈ Icc (-1 : ℝ) 1 := by
    dsimp only [xStar]
    split_ifs <;> constructor <;> norm_num
  refine ⟨hMem, fun x hx ↦ ?_⟩
  rcases hx with ⟨hx_lo, hx_hi⟩
  dsimp only [xStar]
  split_ifs with h1 h2
  · rw [abs_one, one_mul, one_mul]
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0]
      nlinarith
    · rw [abs_of_nonpos hx0]
      nlinarith
  · rw [abs_neg, abs_one, one_mul]
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0]
      nlinarith
    · rw [abs_of_nonpos hx0]
      nlinarith
  · push Not at h1 h2
    simp only [zero_mul, abs_zero, add_zero]
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0]
      nlinarith
    · rw [abs_of_nonpos hx0]
      nlinarith

/-- Optimality of `toyOracleRule` for `min_{x ∈ [-1, 1]} VaR_α^Q(c · x | z)` when `1 / 2 < α < 1`
and `0 < σ₂`. -/
theorem isMinOn_toyOracleRule {α : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (r : EuclideanSpace ℝ (Fin 2)) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (z : ℝ) :
    toyOracleRule α r σ₂ z ∈ Icc (-1 : ℝ) 1 ∧
      IsMinOn (toyCondVaR α r σ₂ z) (Icc (-1 : ℝ) 1) (toyOracleRule α r σ₂ z) := by
  have hα : α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hα_hi⟩
  have h1α : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hq_pos : 0 < σ₂ * stdNormalQuantile α :=
    mul_pos hσ₂ (stdNormalQuantile_pos hα_lo hα_hi)
  have hV1 : toyCondVaR α r σ₂ z 1 = (z + (r 0 - r 1)) + σ₂ * stdNormalQuantile α := by
    rw [toyCondVaR_eq hα r hσ₂.le z 1]; simp
  have hV2 : toyCondVaR (1 - α) r σ₂ z 1 = (z + (r 0 - r 1)) - σ₂ * stdNormalQuantile α := by
    rw [toyCondVaR_eq h1α r hσ₂.le z 1, stdNormalQuantile_one_sub hα]
    simp; ring
  have hRuleEq : toyOracleRule α r σ₂ z =
      if (z + (r 0 - r 1)) + σ₂ * stdNormalQuantile α ≤ 0 then 1
      else if 0 ≤ (z + (r 0 - r 1)) - σ₂ * stdNormalQuantile α then -1
      else 0 := by
    rw [toyOracleRule_def, hV1, hV2]
  obtain ⟨hMem, hMin⟩ := piecewise_abs_min_on_Icc (m := z + (r 0 - r 1)) hq_pos
  rw [hRuleEq]
  refine ⟨hMem, fun x hx ↦ ?_⟩
  change _ ≤ toyCondVaR α r σ₂ z x
  rw [toyCondVaR_eq hα r hσ₂.le z _, toyCondVaR_eq hα r hσ₂.le z x]
  simpa [mul_assoc] using hMin x hx

private lemma gaussian_conservative_interval_prob {μ_z δ σ₁ B : ℝ}
    (hσ₁ : 0 < σ₁) (hB : 0 < B) :
    let μ := gaussianReal μ_z (σ₁ ^ 2).toNNReal
    μ.real {z : ℝ | ¬ ((z + δ) + B ≤ 0) ∧ ¬ (0 ≤ (z + δ) - B)} =
      stdNormalCDF ((B - (μ_z + δ)) / σ₁) - stdNormalCDF ((-B - (μ_z + δ)) / σ₁) ∧
    μ.real {z : ℝ | (z + δ) - B ≤ 0 ∧ 0 ≤ (z + δ) + B} =
      stdNormalCDF ((B - (μ_z + δ)) / σ₁) - stdNormalCDF ((-B - (μ_z + δ)) / σ₁) := by
  intro μ
  have hv : (σ₁ ^ 2).toNNReal ≠ 0 := by
    intro h
    have h0 : ((σ₁ ^ 2).toNNReal : ℝ) = 0 := congrArg NNReal.toReal h
    rw [Real.coe_toNNReal _ (sq_nonneg σ₁)] at h0
    nlinarith
  have hSqrt : √(((σ₁ ^ 2).toNNReal : ℝ≥0) : ℝ) = σ₁ := by
    rw [Real.coe_toNNReal _ (sq_nonneg σ₁), Real.sqrt_sq hσ₁.le]
  let l : ℝ := -B - δ
  let u : ℝ := B - δ
  have hlu : l ≤ u := by dsimp [l, u]; linarith
  have hOpenEq : {z : ℝ | ¬ ((z + δ) + B ≤ 0) ∧ ¬ (0 ≤ (z + δ) - B)} = Ioo l u := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, not_le, l, u]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hClosedEq : {z : ℝ | (z + δ) - B ≤ 0 ∧ 0 ≤ (z + δ) + B} = Icc l u := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, l, u]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have h1 := measureReal_gaussianReal_eq_cdf_zero_one μ_z hv hlu
    (Subset.refl (Ioo l u)) Ioo_subset_Icc_self
  have h2 := measureReal_gaussianReal_eq_cdf_zero_one μ_z hv hlu
    Ioo_subset_Icc_self (Subset.refl (Icc l u))
  rw [hOpenEq, hClosedEq]
  dsimp only [μ]
  rw [h1, h2, hSqrt, ← stdNormalCDF_def, ← stdNormalCDF_def]
  have hArgU : (u - μ_z) / σ₁ = (B - (μ_z + δ)) / σ₁ := by dsimp [u]; ring
  have hArgL : (l - μ_z) / σ₁ = (-B - (μ_z + δ)) / σ₁ := by dsimp [l]; ring
  rw [hArgU, hArgL]
  exact ⟨rfl, rfl⟩

/-- Exact conservative probability `ℙ_{z ~ Q^cov_z}(x*(z) = 0) =
Φ((σ₂ / σ₁) Φ⁻¹(α) - s / σ₁) - Φ(-(σ₂ / σ₁) Φ⁻¹(α) - s / σ₁)` under covariate shift. -/
theorem oodConservativeProb_covShift_eq {α σ₁ σ₂ : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (s : ℝ) :
    let Qz := (toyCovShiftDist σ₁ σ₂ s).map (fun x ↦ x 1)
    let rCov := toyMeanVec s s
    Qz.real {z | toyOracleRule α rCov σ₂ z = 0} =
      stdNormalCDF ((σ₂ / σ₁) * stdNormalQuantile α - s / σ₁) -
        stdNormalCDF (-(σ₂ / σ₁) * stdNormalQuantile α - s / σ₁) ∧
    Qz.real {z | toyCondVaR (1 - α) rCov σ₂ z 1 ≤ 0 ∧ 0 ≤ toyCondVaR α rCov σ₂ z 1} =
      stdNormalCDF ((σ₂ / σ₁) * stdNormalQuantile α - s / σ₁) -
        stdNormalCDF (-(σ₂ / σ₁) * stdNormalQuantile α - s / σ₁) := by
  intro Qz rCov
  have hα : α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hα_hi⟩
  have h1α : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hQz : Qz = gaussianReal s (σ₁ ^ 2).toNNReal := by
    dsimp only [Qz]
    rw [toyCovShiftDist_def, (multivariateGaussian_toyCov_marginals rCov σ₁ σ₂).2]
    rfl
  have hV1 : ∀ z, toyCondVaR α rCov σ₂ z 1 = (z + 0) + σ₂ * stdNormalQuantile α := fun z ↦ by
    rw [toyCondVaR_eq hα rCov hσ₂.le z 1]
    simp [rCov, toyMeanVec_apply_zero, toyMeanVec_apply_one]
  have hV2 : ∀ z, toyCondVaR (1 - α) rCov σ₂ z 1 =
      (z + 0) - σ₂ * stdNormalQuantile α := fun z ↦ by
    rw [toyCondVaR_eq h1α rCov hσ₂.le z 1, stdNormalQuantile_one_sub hα]
    simp [rCov, toyMeanVec_apply_zero, toyMeanVec_apply_one]
    ring
  have hSetOpen : {z | toyOracleRule α rCov σ₂ z = 0} =
      {z | ¬ ((z + 0) + σ₂ * stdNormalQuantile α ≤ 0) ∧
        ¬ (0 ≤ (z + 0) - σ₂ * stdNormalQuantile α)} := by
    ext z
    simp only [Set.mem_ofPred_eq, toyOracleRule_def, hV1 z, hV2 z]
    constructor
    · intro h
      split_ifs at h with c1 c2
      · norm_num at h
      · norm_num at h
      · exact ⟨c1, c2⟩
    · rintro ⟨c1, c2⟩
      split_ifs; rfl
  have hSetClosed : {z | toyCondVaR (1 - α) rCov σ₂ z 1 ≤ 0 ∧ 0 ≤ toyCondVaR α rCov σ₂ z 1} =
      {z | (z + 0) - σ₂ * stdNormalQuantile α ≤ 0 ∧
        0 ≤ (z + 0) + σ₂ * stdNormalQuantile α} := by
    ext z; simp [hV1 z, hV2 z]
  have hB : 0 < σ₂ * stdNormalQuantile α := mul_pos hσ₂ (stdNormalQuantile_pos hα_lo hα_hi)
  obtain ⟨hOpen, hClosed⟩ :=
    gaussian_conservative_interval_prob (μ_z := s) (δ := 0) hσ₁ hB
  rw [hQz, hSetOpen, hSetClosed, hOpen, hClosed]
  have hA1 : (σ₂ * stdNormalQuantile α - (s + 0)) / σ₁ =
      (σ₂ / σ₁) * stdNormalQuantile α - s / σ₁ := by ring
  have hA2 : (-(σ₂ * stdNormalQuantile α) - (s + 0)) / σ₁ =
      -(σ₂ / σ₁) * stdNormalQuantile α - s / σ₁ := by ring
  rw [hA1, hA2]
  exact ⟨rfl, rfl⟩

/-- Exact conservative probability `ℙ_{z ~ Q^lab_z}(x*(z) = 0) =
Φ((σ₂ / σ₁) Φ⁻¹(α) - s / σ₁) - Φ(-(σ₂ / σ₁) Φ⁻¹(α) - s / σ₁)` under label shift, coinciding
identically with the covariate-shift formula. -/
theorem oodConservativeProb_labShift_eq {α σ₁ σ₂ : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (s : ℝ) :
    let Qz := (toyLabShiftDist σ₁ σ₂ s).map (fun x ↦ x 1)
    let rLab := toyMeanVec s (σ₁ ^ 2 * s / (σ₁ ^ 2 + σ₂ ^ 2))
    Qz.real {z | toyOracleRule α rLab σ₂ z = 0} =
      stdNormalCDF ((σ₂ / σ₁) * stdNormalQuantile α - s / σ₁) -
        stdNormalCDF (-(σ₂ / σ₁) * stdNormalQuantile α - s / σ₁) ∧
    Qz.real {z | toyCondVaR (1 - α) rLab σ₂ z 1 ≤ 0 ∧ 0 ≤ toyCondVaR α rLab σ₂ z 1} =
      stdNormalCDF ((σ₂ / σ₁) * stdNormalQuantile α - s / σ₁) -
        stdNormalCDF (-(σ₂ / σ₁) * stdNormalQuantile α - s / σ₁) := by
  intro Qz rLab
  have hτ : σ₁ ^ 2 + σ₂ ^ 2 ≠ 0 := by positivity
  have hα : α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hα_hi⟩
  have h1α : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let μ_z : ℝ := σ₁ ^ 2 * s / (σ₁ ^ 2 + σ₂ ^ 2)
  let δ : ℝ := rLab 0 - rLab 1
  have hSumEq : μ_z + δ = s := by
    simp only [μ_z, δ, rLab, toyMeanVec_apply_zero, toyMeanVec_apply_one]
    field_simp [hτ]
    ring
  have hQz : Qz = gaussianReal μ_z (σ₁ ^ 2).toNNReal := by
    dsimp only [Qz]
    rw [toyLabShiftDist_def, (multivariateGaussian_toyCov_marginals rLab σ₁ σ₂).2]
    rfl
  have hV1 : ∀ z, toyCondVaR α rLab σ₂ z 1 = (z + δ) + σ₂ * stdNormalQuantile α := fun z ↦ by
    rw [toyCondVaR_eq hα rLab hσ₂.le z 1]
    simp [δ]
  have hV2 : ∀ z, toyCondVaR (1 - α) rLab σ₂ z 1 =
      (z + δ) - σ₂ * stdNormalQuantile α := fun z ↦ by
    rw [toyCondVaR_eq h1α rLab hσ₂.le z 1, stdNormalQuantile_one_sub hα]
    simp [δ]
    ring
  have hSetOpen : {z | toyOracleRule α rLab σ₂ z = 0} =
      {z | ¬ ((z + δ) + σ₂ * stdNormalQuantile α ≤ 0) ∧
        ¬ (0 ≤ (z + δ) - σ₂ * stdNormalQuantile α)} := by
    ext z
    simp only [Set.mem_ofPred_eq, toyOracleRule_def, hV1 z, hV2 z]
    constructor
    · intro h
      split_ifs at h with c1 c2
      · norm_num at h
      · norm_num at h
      · exact ⟨c1, c2⟩
    · rintro ⟨c1, c2⟩
      split_ifs; rfl
  have hSetClosed : {z | toyCondVaR (1 - α) rLab σ₂ z 1 ≤ 0 ∧ 0 ≤ toyCondVaR α rLab σ₂ z 1} =
      {z | (z + δ) - σ₂ * stdNormalQuantile α ≤ 0 ∧
        0 ≤ (z + δ) + σ₂ * stdNormalQuantile α} := by
    ext z; simp [hV1 z, hV2 z]
  have hB : 0 < σ₂ * stdNormalQuantile α := mul_pos hσ₂ (stdNormalQuantile_pos hα_lo hα_hi)
  obtain ⟨hOpen, hClosed⟩ :=
    gaussian_conservative_interval_prob (μ_z := μ_z) (δ := δ) hσ₁ hB
  rw [hQz, hSetOpen, hSetClosed, hOpen, hClosed, hSumEq]
  have hA1 : (σ₂ * stdNormalQuantile α - s) / σ₁ =
      (σ₂ / σ₁) * stdNormalQuantile α - s / σ₁ := by ring
  have hA2 : (-(σ₂ * stdNormalQuantile α) - s) / σ₁ =
      -(σ₂ / σ₁) * stdNormalQuantile α - s / σ₁ := by ring
  rw [hA1, hA2]
  exact ⟨rfl, rfl⟩

/-- As the shift magnitude `s → +∞`, the OOD-RO conservative probability converges to `0`. -/
theorem tendsto_oodConservativeProb_atTop {α σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) :
    Tendsto
      (fun s : ℝ ↦
        stdNormalCDF ((σ₂ / σ₁) * stdNormalQuantile α - s / σ₁) -
          stdNormalCDF (-(σ₂ / σ₁) * stdNormalQuantile α - s / σ₁))
      atTop (𝓝 0) := by
  have hLin : ∀ c : ℝ, Tendsto (fun s : ℝ ↦ c - s / σ₁) atTop atBot := fun c ↦ by
    have hDiv : Tendsto (fun s : ℝ ↦ s / σ₁) atTop atTop := tendsto_id.atTop_div_const hσ₁
    simpa [sub_eq_add_neg] using
      tendsto_atBot_add_const_left atTop c (tendsto_neg_atTop_atBot.comp hDiv)
  have hBot := tendsto_stdNormalCDF_atBot_atTop.1
  simpa using (hBot.comp (hLin _)).sub (hBot.comp (hLin _))

end OracleSolution

/-! ### 4. Worst-Case Ball DRO, Case 1 Disproofs, and Repaired Closed Forms -/

section WorstCaseBallDRO

/-- Closed Euclidean ball `{r ∈ ℝ² : ‖r‖₂ ≤ R}` of shift mean vectors. -/
def worstCaseMeanBall (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {r | ‖r‖ ≤ R}

lemma mem_worstCaseMeanBall_iff {R : ℝ} {r : EuclideanSpace ℝ (Fin 2)} :
    r ∈ worstCaseMeanBall R ↔ ‖r‖ ≤ R := by rfl

/-- Worst-case distribution ball `B(R) = {N(r, toyCovMatrix σ₁ σ₂) : ‖r‖₂ ≤ R}`. -/
def worstCaseDistBall (σ₁ σ₂ R : ℝ) : Set (Measure (EuclideanSpace ℝ (Fin 2))) :=
  {Q | ∃ r ∈ worstCaseMeanBall R, Q = multivariateGaussian r (toyCovMatrix σ₁ σ₂)}

lemma mem_worstCaseDistBall_iff {σ₁ σ₂ R : ℝ} {Q : Measure (EuclideanSpace ℝ (Fin 2))} :
    Q ∈ worstCaseDistBall σ₁ σ₂ R ↔
      ∃ r ∈ worstCaseMeanBall R, Q = multivariateGaussian r (toyCovMatrix σ₁ σ₂) := by rfl

/-- Exact covering-radius threshold for covariate shift: for `s ≥ 0`, `toyMeanVec s s` lies in
`worstCaseMeanBall R` iff `√2 * s ≤ R`. -/
theorem mem_worstCaseMeanBall_covShift_iff {s R : ℝ} (hs : 0 ≤ s) :
    toyMeanVec s s ∈ worstCaseMeanBall R ↔ √2 * s ≤ R := by
  rw [mem_worstCaseMeanBall_iff]
  have hNorm : ‖toyMeanVec s s‖ = √2 * s := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_toyMeanVec,
      show s ^ 2 + s ^ 2 = 2 * s ^ 2 by ring, Real.sqrt_mul zero_le_two, Real.sqrt_sq hs]
  rw [hNorm]

/-- Exact covering-radius threshold for label shift: for `s ≥ 0` and `σ₁² + σ₂² > 0`,
`toyMeanVec s (σ₁² s / (σ₁² + σ₂²))` lies in `worstCaseMeanBall R` iff
`√(1 + σ₁⁴ / (σ₁² + σ₂²)²) * s ≤ R`. -/
theorem mem_worstCaseMeanBall_labShift_iff {σ₁ σ₂ s R : ℝ} (hτ : 0 < σ₁ ^ 2 + σ₂ ^ 2)
    (hs : 0 ≤ s) :
    toyMeanVec s (σ₁ ^ 2 * s / (σ₁ ^ 2 + σ₂ ^ 2)) ∈ worstCaseMeanBall R ↔
      √(1 + σ₁ ^ 4 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) * s ≤ R := by
  rw [mem_worstCaseMeanBall_iff]
  have hNorm : ‖toyMeanVec s (σ₁ ^ 2 * s / (σ₁ ^ 2 + σ₂ ^ 2))‖ =
      √(1 + σ₁ ^ 4 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) * s := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_toyMeanVec]
    have hFactor : s ^ 2 + (σ₁ ^ 2 * s / (σ₁ ^ 2 + σ₂ ^ 2)) ^ 2 =
        (1 + σ₁ ^ 4 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) * s ^ 2 := by
      field_simp [hτ.ne']
    rw [hFactor, Real.sqrt_mul (by positivity), Real.sqrt_sq hs]
  rw [hNorm]

/-- Worst-case upper conditional VaR
`VaR̄_α(c | z) = sup_{r ∈ worstCaseMeanBall R} VaR_α(c | z)`. -/
noncomputable def upperBallVaR (α σ₂ R z : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ r ∈ worstCaseMeanBall R, v = toyCondVaR α r σ₂ z 1}

lemma upperBallVaR_def (α σ₂ R z : ℝ) :
    upperBallVaR α σ₂ R z =
      sSup {v : ℝ | ∃ r ∈ worstCaseMeanBall R, v = toyCondVaR α r σ₂ z 1} := by rfl

/-- Best-case lower conditional VaR `VaR̲_α(c | z) = inf_{r ∈ worstCaseMeanBall R} VaR_α(c | z)`. -/
noncomputable def lowerBallVaR (α σ₂ R z : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ r ∈ worstCaseMeanBall R, v = toyCondVaR α r σ₂ z 1}

lemma lowerBallVaR_def (α σ₂ R z : ℝ) :
    lowerBallVaR α σ₂ R z =
      sInf {v : ℝ | ∃ r ∈ worstCaseMeanBall R, v = toyCondVaR α r σ₂ z 1} := by rfl

private lemma abs_coord_diff_le_sqrt_two_mul_norm (r : EuclideanSpace ℝ (Fin 2)) :
    |r 0 - r 1| ≤ √2 * ‖r‖ := by
  have hSq : (r 0 - r 1) ^ 2 ≤ 2 * ‖r‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hNonneg : 0 ≤ (r 0 + r 1) ^ 2 := sq_nonneg _
    nlinarith
  have hSqrt := Real.sqrt_le_sqrt hSq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg r)] at hSqrt

private lemma exists_extremal_coord_diff {R : ℝ} (hR : 0 ≤ R) :
    (∃ r ∈ worstCaseMeanBall R, r 0 - r 1 = √2 * R) ∧
      (∃ r ∈ worstCaseMeanBall R, r 0 - r 1 = -(√2 * R)) := by
  have h2 : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have h2sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  constructor
  · refine ⟨toyMeanVec (R / √2) (-(R / √2)), ?_, ?_⟩
    · rw [mem_worstCaseMeanBall_iff, ← Real.sqrt_sq (norm_nonneg _), norm_sq_toyMeanVec]
      have hSqEq : (R / √2) ^ 2 + (-(R / √2)) ^ 2 = R ^ 2 := by
        calc (R / √2) ^ 2 + (-(R / √2)) ^ 2
            = 2 * (R ^ 2 / √2 ^ 2) := by ring
          _ = R ^ 2 := by rw [h2sq]; ring
      rw [hSqEq, Real.sqrt_sq hR]
    · simp only [toyMeanVec_apply_zero, toyMeanVec_apply_one]
      field_simp [h2]
      linear_combination -R * h2sq
  · refine ⟨toyMeanVec (-(R / √2)) (R / √2), ?_, ?_⟩
    · rw [mem_worstCaseMeanBall_iff, ← Real.sqrt_sq (norm_nonneg _), norm_sq_toyMeanVec]
      have hSqEq : (-(R / √2)) ^ 2 + (R / √2) ^ 2 = R ^ 2 := by
        calc (-(R / √2)) ^ 2 + (R / √2) ^ 2
            = 2 * (R ^ 2 / √2 ^ 2) := by ring
          _ = R ^ 2 := by rw [h2sq]; ring
      rw [hSqEq, Real.sqrt_sq hR]
    · simp only [toyMeanVec_apply_zero, toyMeanVec_apply_one]
      field_simp [h2]
      linear_combination R * h2sq

/-- Exact evaluation `VaR̄_α(c | z) = z + √2 R + σ₂ Φ⁻¹(α)` over `worstCaseMeanBall R`. -/
theorem upperBallVaR_eq {α σ₂ R : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hσ₂ : 0 ≤ σ₂) (hR : 0 ≤ R)
    (z : ℝ) :
    upperBallVaR α σ₂ R z = z + √2 * R + σ₂ * stdNormalQuantile α := by
  rw [upperBallVaR_def]
  obtain ⟨⟨rPlus, hrPlus, hDiffPlus⟩, _⟩ := exists_extremal_coord_diff hR
  have hAttain : z + √2 * R + σ₂ * stdNormalQuantile α ∈
      {v : ℝ | ∃ r ∈ worstCaseMeanBall R, v = toyCondVaR α r σ₂ z 1} := by
    refine ⟨rPlus, hrPlus, ?_⟩
    rw [toyCondVaR_eq hα rPlus hσ₂ z 1, hDiffPlus]
    simp
  have hUpper : ∀ v ∈ {v : ℝ | ∃ r ∈ worstCaseMeanBall R, v = toyCondVaR α r σ₂ z 1},
      v ≤ z + √2 * R + σ₂ * stdNormalQuantile α := by
    rintro _ ⟨r, hr, rfl⟩
    rw [toyCondVaR_eq hα r hσ₂ z 1]
    have h1 := (abs_le.mp (abs_coord_diff_le_sqrt_two_mul_norm r)).2
    have h2 : √2 * ‖r‖ ≤ √2 * R :=
      mul_le_mul_of_nonneg_left (mem_worstCaseMeanBall_iff.mp hr) (Real.sqrt_nonneg 2)
    simp only [abs_one, one_mul]
    linarith
  exact le_antisymm (csSup_le ⟨_, hAttain⟩ hUpper) (le_csSup ⟨_, hUpper⟩ hAttain)

/-- Exact evaluation `VaR̲_{1 - α}(c | z) = z - √2 R - σ₂ Φ⁻¹(α)` over `worstCaseMeanBall R`. -/
theorem lowerBallVaR_one_sub_eq {α σ₂ R : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hσ₂ : 0 ≤ σ₂)
    (hR : 0 ≤ R) (z : ℝ) :
    lowerBallVaR (1 - α) σ₂ R z = z - √2 * R - σ₂ * stdNormalQuantile α := by
  have h1α : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  rw [lowerBallVaR_def]
  obtain ⟨_, ⟨rMinus, hrMinus, hDiffMinus⟩⟩ := exists_extremal_coord_diff hR
  have hAttain : z - √2 * R - σ₂ * stdNormalQuantile α ∈
      {v : ℝ | ∃ r ∈ worstCaseMeanBall R, v = toyCondVaR (1 - α) r σ₂ z 1} := by
    refine ⟨rMinus, hrMinus, ?_⟩
    rw [toyCondVaR_eq h1α rMinus hσ₂ z 1, stdNormalQuantile_one_sub hα, hDiffMinus]
    simp; ring
  have hLower : ∀ v ∈ {v : ℝ | ∃ r ∈ worstCaseMeanBall R, v = toyCondVaR (1 - α) r σ₂ z 1},
      z - √2 * R - σ₂ * stdNormalQuantile α ≤ v := by
    rintro _ ⟨r, hr, rfl⟩
    rw [toyCondVaR_eq h1α r hσ₂ z 1, stdNormalQuantile_one_sub hα]
    have h1 := (abs_le.mp (abs_coord_diff_le_sqrt_two_mul_norm r)).1
    have h2 : √2 * ‖r‖ ≤ √2 * R :=
      mul_le_mul_of_nonneg_left (mem_worstCaseMeanBall_iff.mp hr) (Real.sqrt_nonneg 2)
    simp only [abs_one, one_mul, mul_neg]
    linarith
  exact le_antisymm (csInf_le ⟨_, hLower⟩ hAttain) (le_csInf ⟨_, hAttain⟩ hLower)

/-- Worst-case DRO objective `max_{r ∈ worstCaseMeanBall R} VaR_α(c · x | z)` for `x ∈ [-1, 1]`. -/
noncomputable def worstCaseDROObj (α σ₂ R z x : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ r ∈ worstCaseMeanBall R, v = toyCondVaR α r σ₂ z x}

lemma worstCaseDROObj_def (α σ₂ R z x : ℝ) :
    worstCaseDROObj α σ₂ R z x =
      sSup {v : ℝ | ∃ r ∈ worstCaseMeanBall R, v = toyCondVaR α r σ₂ z x} := by rfl

/-- Closed-form identity `worstCaseDROObj α σ₂ R z x = x * z + |x| * (√2 * R + σ₂ * Φ⁻¹(α))`. -/
theorem worstCaseDROObj_eq {α σ₂ R : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hσ₂ : 0 ≤ σ₂) (hR : 0 ≤ R)
    (z x : ℝ) :
    worstCaseDROObj α σ₂ R z x =
      x * z + |x| * (√2 * R + σ₂ * stdNormalQuantile α) := by
  rw [worstCaseDROObj_def]
  obtain ⟨⟨rPlus, hrPlus, hDiffPlus⟩, ⟨rMinus, hrMinus, hDiffMinus⟩⟩ :=
    exists_extremal_coord_diff hR
  have hUpper : ∀ v ∈ {v : ℝ | ∃ r ∈ worstCaseMeanBall R, v = toyCondVaR α r σ₂ z x},
      v ≤ x * z + |x| * (√2 * R + σ₂ * stdNormalQuantile α) := by
    rintro _ ⟨r, hr, rfl⟩
    rw [toyCondVaR_eq hα r hσ₂ z x]
    have hProd : x * (r 0 - r 1) ≤ |x| * (√2 * R) := by
      calc x * (r 0 - r 1)
          ≤ |x * (r 0 - r 1)| := le_abs_self _
        _ = |x| * |r 0 - r 1| := abs_mul x _
        _ ≤ |x| * (√2 * ‖r‖) :=
            mul_le_mul_of_nonneg_left (abs_coord_diff_le_sqrt_two_mul_norm r) (abs_nonneg x)
        _ ≤ |x| * (√2 * R) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mem_worstCaseMeanBall_iff.mp hr) (Real.sqrt_nonneg 2))
              (abs_nonneg x)
    linarith
  have hAttain : x * z + |x| * (√2 * R + σ₂ * stdNormalQuantile α) ∈
      {v : ℝ | ∃ r ∈ worstCaseMeanBall R, v = toyCondVaR α r σ₂ z x} := by
    rcases le_total 0 x with hx0 | hx0
    · refine ⟨rPlus, hrPlus, ?_⟩
      rw [toyCondVaR_eq hα rPlus hσ₂ z x, hDiffPlus, abs_of_nonneg hx0]
      ring
    · refine ⟨rMinus, hrMinus, ?_⟩
      rw [toyCondVaR_eq hα rMinus hσ₂ z x, hDiffMinus, abs_of_nonpos hx0]
      ring
  exact le_antisymm (csSup_le ⟨_, hAttain⟩ hUpper) (le_csSup ⟨_, hUpper⟩ hAttain)

/-- Worst-case ball DRO decision rule `x*_DRO(z) ∈ {-1, 0, 1}` defined from `upperBallVaR` and
`lowerBallVaR`. -/
noncomputable def toyWorstCaseRule (α σ₂ R z : ℝ) : ℝ :=
  if upperBallVaR α σ₂ R z ≤ 0 then 1
  else if 0 ≤ lowerBallVaR (1 - α) σ₂ R z then -1
  else 0

lemma toyWorstCaseRule_def (α σ₂ R z : ℝ) :
    toyWorstCaseRule α σ₂ R z =
      if upperBallVaR α σ₂ R z ≤ 0 then 1
      else if 0 ≤ lowerBallVaR (1 - α) σ₂ R z then -1
      else 0 := by rfl

/-- Optimality of `toyWorstCaseRule` for `min_{x ∈ [-1, 1]} worstCaseDROObj α σ₂ R z x`. -/
theorem isMinOn_toyWorstCaseRule {α σ₂ R : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (hσ₂ : 0 < σ₂) (hR : 0 ≤ R) (z : ℝ) :
    toyWorstCaseRule α σ₂ R z ∈ Icc (-1 : ℝ) 1 ∧
      IsMinOn (worstCaseDROObj α σ₂ R z) (Icc (-1 : ℝ) 1) (toyWorstCaseRule α σ₂ R z) := by
  have hα : α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hα_hi⟩
  have hb : 0 < √2 * R + σ₂ * stdNormalQuantile α :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Real.sqrt_nonneg 2) hR)
      (mul_pos hσ₂ (stdNormalQuantile_pos hα_lo hα_hi))
  have hRuleEq : toyWorstCaseRule α σ₂ R z =
      if z + (√2 * R + σ₂ * stdNormalQuantile α) ≤ 0 then 1
      else if 0 ≤ z - (√2 * R + σ₂ * stdNormalQuantile α) then -1
      else 0 := by
    rw [toyWorstCaseRule_def, upperBallVaR_eq hα hσ₂.le hR z,
      lowerBallVaR_one_sub_eq hα hσ₂.le hR z]
    congr 1
    · exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · congr 1
      exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  obtain ⟨hMem, hMin⟩ := piecewise_abs_min_on_Icc (m := z) hb
  rw [hRuleEq]
  refine ⟨hMem, fun x hx ↦ ?_⟩
  change _ ≤ worstCaseDROObj α σ₂ R z x
  rw [worstCaseDROObj_eq hα hσ₂.le hR z _, worstCaseDROObj_eq hα hσ₂.le hR z x]
  exact hMin x hx

/-- Sharp repaired closed-form conservative probability for worst-case ball `B(R)` under general
Gaussian covariate marginal `z ~ N(μ_z, σ₁²)` (`1 / 2 < α < 1`, `0 < σ₁`, `0 < σ₂`, `0 ≤ R`). -/
theorem worstCaseProb_general_eq {α σ₁ σ₂ R : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hR : 0 ≤ R) (μ_z : ℝ) :
    let Qz := gaussianReal μ_z (σ₁ ^ 2).toNNReal
    Qz.real {z | toyWorstCaseRule α σ₂ R z = 0} =
      stdNormalCDF ((σ₂ / σ₁) * stdNormalQuantile α + √2 * R / σ₁ - μ_z / σ₁) -
        stdNormalCDF (-(σ₂ / σ₁) * stdNormalQuantile α - √2 * R / σ₁ - μ_z / σ₁) ∧
    Qz.real {z | lowerBallVaR (1 - α) σ₂ R z ≤ 0 ∧ 0 ≤ upperBallVaR α σ₂ R z} =
      stdNormalCDF ((σ₂ / σ₁) * stdNormalQuantile α + √2 * R / σ₁ - μ_z / σ₁) -
        stdNormalCDF (-(σ₂ / σ₁) * stdNormalQuantile α - √2 * R / σ₁ - μ_z / σ₁) := by
  intro Qz
  have hα : α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hα_hi⟩
  let B : ℝ := √2 * R + σ₂ * stdNormalQuantile α
  have hB : 0 < B :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Real.sqrt_nonneg 2) hR)
      (mul_pos hσ₂ (stdNormalQuantile_pos hα_lo hα_hi))
  have hSetOpen : {z | toyWorstCaseRule α σ₂ R z = 0} =
      {z | ¬ ((z + 0) + B ≤ 0) ∧ ¬ (0 ≤ (z + 0) - B)} := by
    ext z
    simp only [Set.mem_ofPred_eq, toyWorstCaseRule_def,
      upperBallVaR_eq hα hσ₂.le hR z, lowerBallVaR_one_sub_eq hα hσ₂.le hR z]
    have hU : z + √2 * R + σ₂ * stdNormalQuantile α = (z + 0) + B := by dsimp [B]; ring
    have hL : z - √2 * R - σ₂ * stdNormalQuantile α = (z + 0) - B := by dsimp [B]; ring
    rw [hU, hL]
    constructor
    · intro h
      split_ifs at h with c1 c2
      · norm_num at h
      · norm_num at h
      · exact ⟨c1, c2⟩
    · rintro ⟨c1, c2⟩
      split_ifs; rfl
  have hSetClosed : {z | lowerBallVaR (1 - α) σ₂ R z ≤ 0 ∧ 0 ≤ upperBallVaR α σ₂ R z} =
      {z | (z + 0) - B ≤ 0 ∧ 0 ≤ (z + 0) + B} := by
    ext z
    simp only [Set.mem_ofPred_eq, upperBallVaR_eq hα hσ₂.le hR z,
      lowerBallVaR_one_sub_eq hα hσ₂.le hR z]
    constructor <;> intro ⟨h1, h2⟩ <;> dsimp [B] at * <;> constructor <;> linarith
  obtain ⟨hOpen, hClosed⟩ :=
    gaussian_conservative_interval_prob (μ_z := μ_z) (δ := 0) hσ₁ hB
  dsimp only [Qz]
  rw [hSetOpen, hSetClosed, hOpen, hClosed]
  have hA1 : (B - (μ_z + 0)) / σ₁ =
      (σ₂ / σ₁) * stdNormalQuantile α + √2 * R / σ₁ - μ_z / σ₁ := by dsimp [B]; ring
  have hA2 : (-B - (μ_z + 0)) / σ₁ =
      -(σ₂ / σ₁) * stdNormalQuantile α - √2 * R / σ₁ - μ_z / σ₁ := by dsimp [B]; ring
  rw [hA1, hA2]
  exact ⟨rfl, rfl⟩

/-- Sharp repaired closed-form conservative probability under `z ~ Q^cov_z = N(s, σ₁²)` for any
radius `R ≥ 0` (incorporating the exact `√2 * R / σ₁` term). -/
theorem worstCaseProb_covShift_eq {α σ₁ σ₂ R : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hR : 0 ≤ R) (s : ℝ) :
    ((toyCovShiftDist σ₁ σ₂ s).map (fun x ↦ x 1)).real {z | toyWorstCaseRule α σ₂ R z = 0} =
      stdNormalCDF ((σ₂ / σ₁) * stdNormalQuantile α + √2 * R / σ₁ - s / σ₁) -
        stdNormalCDF (-(σ₂ / σ₁) * stdNormalQuantile α - √2 * R / σ₁ - s / σ₁) := by
  rw [toyCovShiftDist_def,
    (multivariateGaussian_toyCov_marginals (toyMeanVec s s) σ₁ σ₂).2, toyMeanVec_apply_one]
  exact (worstCaseProb_general_eq hα_lo hα_hi hσ₁ hσ₂ hR s).1

/-- Sharp repaired closed-form conservative probability at the covariate-shift covering radius
`R = √2 * s` (`s ≥ 0`), where `√2 * R = 2 * s`. -/
theorem worstCaseProb_covShift_at_radius {α σ₁ σ₂ s : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hs : 0 ≤ s) :
    ((toyCovShiftDist σ₁ σ₂ s).map (fun x ↦ x 1)).real
        {z | toyWorstCaseRule α σ₂ (√2 * s) z = 0} =
      stdNormalCDF ((σ₂ / σ₁) * stdNormalQuantile α + 2 * s / σ₁ - s / σ₁) -
        stdNormalCDF (-(σ₂ / σ₁) * stdNormalQuantile α - 2 * s / σ₁ - s / σ₁) := by
  have hR : 0 ≤ √2 * s := mul_nonneg (Real.sqrt_nonneg 2) hs
  rw [worstCaseProb_covShift_eq hα_lo hα_hi hσ₁ hσ₂ hR s]
  have h2 : √2 * (√2 * s) = 2 * s := by
    rw [← mul_assoc, Real.mul_self_sqrt zero_le_two]
  rw [h2]

/-- Sharp repaired closed-form conservative probability at the label-shift covering radius
`R = √(1 + σ₁⁴ / (σ₁² + σ₂²)²) * s` (`s ≥ 0`). -/
theorem worstCaseProb_labShift_at_radius {α σ₁ σ₂ s : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hs : 0 ≤ s) :
    let RLab := √(1 + σ₁ ^ 4 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) * s
    ((toyLabShiftDist σ₁ σ₂ s).map (fun x ↦ x 1)).real
        {z | toyWorstCaseRule α σ₂ RLab z = 0} =
      stdNormalCDF
          ((σ₂ / σ₁) * stdNormalQuantile α +
            √2 * √(1 / σ₁ ^ 2 + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) * s -
            σ₁ * s / (σ₁ ^ 2 + σ₂ ^ 2)) -
        stdNormalCDF
          (-(σ₂ / σ₁) * stdNormalQuantile α -
            √2 * √(1 / σ₁ ^ 2 + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) * s -
            σ₁ * s / (σ₁ ^ 2 + σ₂ ^ 2)) := by
  intro RLab
  have hR : 0 ≤ RLab := mul_nonneg (Real.sqrt_nonneg _) hs
  rw [toyLabShiftDist_def,
    (multivariateGaussian_toyCov_marginals
      (toyMeanVec s (σ₁ ^ 2 * s / (σ₁ ^ 2 + σ₂ ^ 2))) σ₁ σ₂).2,
    toyMeanVec_apply_one,
    (worstCaseProb_general_eq hα_lo hα_hi hσ₁ hσ₂ hR (σ₁ ^ 2 * s / (σ₁ ^ 2 + σ₂ ^ 2))).1]
  have hRad : RLab / σ₁ = √(1 / σ₁ ^ 2 + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) * s := by
    dsimp [RLab]
    have hInside : 1 / σ₁ ^ 2 + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2 =
        (1 + σ₁ ^ 4 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) / σ₁ ^ 2 := by
      field_simp [hσ₁.ne']
    rw [hInside, Real.sqrt_div (by positivity), Real.sqrt_sq hσ₁.le]
    ring
  have hMean : (σ₁ ^ 2 * s / (σ₁ ^ 2 + σ₂ ^ 2)) / σ₁ = σ₁ * s / (σ₁ ^ 2 + σ₂ ^ 2) := by
    field_simp [hσ₁.ne']
  have h1 : √2 * RLab / σ₁ = √2 * (RLab / σ₁) := by ring
  rw [h1, hRad, hMean]
  ring_nf

/-! ### 5. Source-Errata Disproofs and Qualitative Comparison Theorems -/

private lemma cdf_diff_strictMono_width {a c u₁ u₂ : ℝ} (hu : u₁ < u₂) :
    stdNormalCDF (a + u₁ - c) - stdNormalCDF (-a - u₁ - c) <
      stdNormalCDF (a + u₂ - c) - stdNormalCDF (-a - u₂ - c) := by
  have hUpper : stdNormalCDF (a + u₁ - c) < stdNormalCDF (a + u₂ - c) :=
    strictMono_stdNormalCDF (by linarith)
  have hLower : stdNormalCDF (-a - u₂ - c) < stdNormalCDF (-a - u₁ - c) :=
    strictMono_stdNormalCDF (by linarith)
  linarith

private lemma one_lt_sqrt_two : (1 : ℝ) < √2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one one_lt_two

/-- Disproof of the unscaled general-`R` worst-case formula: for every `α ∈ (1 / 2, 1)`,
`σ₁ > 0`, `σ₂ > 0`, and `R > 0`, the true conservative probability strictly exceeds (and hence is
not equal to) the unscaled `R / σ₁` expression. -/
theorem worstCaseProb_ne_paperUnscaled_general {α σ₁ σ₂ R : ℝ} (hα_lo : 1 / 2 < α)
    (hα_hi : α < 1) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hR : 0 < R) (s : ℝ) :
    ((toyCovShiftDist σ₁ σ₂ s).map (fun x ↦ x 1)).real {z | toyWorstCaseRule α σ₂ R z = 0} ≠
      stdNormalCDF ((σ₂ / σ₁) * stdNormalQuantile α + R / σ₁ - s / σ₁) -
        stdNormalCDF (-(σ₂ / σ₁) * stdNormalQuantile α - R / σ₁ - s / σ₁) := by
  rw [worstCaseProb_covShift_eq hα_lo hα_hi hσ₁ hσ₂ hR.le s]
  have hLt : R / σ₁ < √2 * R / σ₁ := by
    have hPos : 0 < R / σ₁ := div_pos hR hσ₁
    calc R / σ₁ = 1 * (R / σ₁) := (one_mul _).symm
      _ < √2 * (R / σ₁) := mul_lt_mul_of_pos_right one_lt_sqrt_two hPos
      _ = √2 * R / σ₁ := by ring
  have hMain := cdf_diff_strictMono_width
    (a := (σ₂ / σ₁) * stdNormalQuantile α) (c := s / σ₁) hLt
  rw [← neg_mul] at hMain
  exact hMain.ne'

/-- Disproof of the unscaled covariate-shift covering-radius expression: for every
`α ∈ (1 / 2, 1)`, `σ₁ > 0`, `σ₂ > 0`, and `s > 0`, at `R = √2 * s` the true conservative
probability strictly exceeds (and hence is not equal to) the `√2 * s / σ₁` expression. -/
theorem worstCaseProb_ne_paperUnscaled_covShift {α σ₁ σ₂ s : ℝ} (hα_lo : 1 / 2 < α)
    (hα_hi : α < 1) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hs : 0 < s) :
    ((toyCovShiftDist σ₁ σ₂ s).map (fun x ↦ x 1)).real
        {z | toyWorstCaseRule α σ₂ (√2 * s) z = 0} ≠
      stdNormalCDF ((σ₂ / σ₁) * stdNormalQuantile α + √2 * s / σ₁ - s / σ₁) -
        stdNormalCDF (-(σ₂ / σ₁) * stdNormalQuantile α - √2 * s / σ₁ - s / σ₁) :=
  worstCaseProb_ne_paperUnscaled_general hα_lo hα_hi hσ₁ hσ₂
    (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hs) s

/-- Disproof of the unscaled label-shift covering-radius expression: for every
`α ∈ (1 / 2, 1)`, `σ₁ > 0`, `σ₂ > 0`, and `s > 0`, at
`R = √(1 + σ₁⁴ / (σ₁² + σ₂²)²) * s` the true conservative probability strictly exceeds (and hence
is not equal to) the unscaled `√(1 / σ₁² + σ₁² / (σ₁² + σ₂²)²) * s` expression. -/
theorem worstCaseProb_ne_paperUnscaled_labShift {α σ₁ σ₂ s : ℝ} (hα_lo : 1 / 2 < α)
    (hα_hi : α < 1) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hs : 0 < s) :
    let RLab := √(1 + σ₁ ^ 4 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) * s
    ((toyLabShiftDist σ₁ σ₂ s).map (fun x ↦ x 1)).real
        {z | toyWorstCaseRule α σ₂ RLab z = 0} ≠
      stdNormalCDF
          ((σ₂ / σ₁) * stdNormalQuantile α +
            √(1 / σ₁ ^ 2 + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) * s -
            σ₁ * s / (σ₁ ^ 2 + σ₂ ^ 2)) -
        stdNormalCDF
          (-(σ₂ / σ₁) * stdNormalQuantile α -
            √(1 / σ₁ ^ 2 + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) * s -
            σ₁ * s / (σ₁ ^ 2 + σ₂ ^ 2)) := by
  intro RLab
  rw [worstCaseProb_labShift_at_radius hα_lo hα_hi hσ₁ hσ₂ hs.le]
  let w : ℝ := √(1 / σ₁ ^ 2 + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) * s
  have hw_pos : 0 < w := mul_pos (Real.sqrt_pos.mpr (by positivity)) hs
  have hLt : w < √2 * w := by
    calc w = 1 * w := (one_mul w).symm
      _ < √2 * w := mul_lt_mul_of_pos_right one_lt_sqrt_two hw_pos
  have hMain := cdf_diff_strictMono_width
    (a := (σ₂ / σ₁) * stdNormalQuantile α) (c := σ₁ * s / (σ₁ ^ 2 + σ₂ ^ 2)) hLt
  have hAssoc : √2 * w = √2 * √(1 / σ₁ ^ 2 + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) * s := by
    dsimp [w]; ring
  rw [hAssoc, ← neg_mul] at hMain
  dsimp only [w] at hMain
  exact hMain.ne'

/-- Concrete non-vacuity counterexample witness (`σ₁ = 1`, `σ₂ = 1`, `α = 4 / 5`, `s = 1`)
simultaneously refuting both unscaled covering-radius expressions. -/
theorem exists_worstCaseProb_paper_counterexample :
    ∃ (α σ₁ σ₂ s : ℝ), 1 / 2 < α ∧ α < 1 ∧ 0 < σ₁ ∧ 0 < σ₂ ∧ 0 < s ∧
      ((toyCovShiftDist σ₁ σ₂ s).map (fun x ↦ x 1)).real
          {z | toyWorstCaseRule α σ₂ (√2 * s) z = 0} ≠
        stdNormalCDF ((σ₂ / σ₁) * stdNormalQuantile α + √2 * s / σ₁ - s / σ₁) -
          stdNormalCDF (-(σ₂ / σ₁) * stdNormalQuantile α - √2 * s / σ₁ - s / σ₁) ∧
      ((toyLabShiftDist σ₁ σ₂ s).map (fun x ↦ x 1)).real
          {z | toyWorstCaseRule α σ₂ (√(1 + σ₁ ^ 4 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) * s) z = 0} ≠
        stdNormalCDF
            ((σ₂ / σ₁) * stdNormalQuantile α +
              √(1 / σ₁ ^ 2 + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) * s -
              σ₁ * s / (σ₁ ^ 2 + σ₂ ^ 2)) -
          stdNormalCDF
            (-(σ₂ / σ₁) * stdNormalQuantile α -
              √(1 / σ₁ ^ 2 + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) * s -
              σ₁ * s / (σ₁ ^ 2 + σ₂ ^ 2)) :=
  ⟨4 / 5, 1, 1, 1, by norm_num, by norm_num, one_pos, one_pos, one_pos,
    worstCaseProb_ne_paperUnscaled_covShift (by norm_num) (by norm_num) one_pos one_pos one_pos,
    worstCaseProb_ne_paperUnscaled_labShift (by norm_num) (by norm_num) one_pos one_pos one_pos⟩

/-- Strict conservatism reduction under covariate shift: for every `s > 0`, OOD-RO has strictly
smaller conservative probability `ℙ(x* = 0)` than worst-case ball DRO at `R = √2 * s`. -/
theorem oodConservativeProb_lt_worstCase_covShift {α σ₁ σ₂ s : ℝ} (hα_lo : 1 / 2 < α)
    (hα_hi : α < 1) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hs : 0 < s) :
    ((toyCovShiftDist σ₁ σ₂ s).map (fun x ↦ x 1)).real
        {z | toyOracleRule α (toyMeanVec s s) σ₂ z = 0} <
      ((toyCovShiftDist σ₁ σ₂ s).map (fun x ↦ x 1)).real
        {z | toyWorstCaseRule α σ₂ (√2 * s) z = 0} := by
  rw [(oodConservativeProb_covShift_eq hα_lo hα_hi hσ₁ hσ₂ s).1,
    worstCaseProb_covShift_at_radius hα_lo hα_hi hσ₁ hσ₂ hs.le]
  have hPos : (0 : ℝ) < 2 * s / σ₁ := by positivity
  simpa using cdf_diff_strictMono_width
    (a := (σ₂ / σ₁) * stdNormalQuantile α) (c := s / σ₁) hPos

/-- Strict conservatism reduction under label shift: for every `s > 0`, OOD-RO has strictly smaller
conservative probability `ℙ(x* = 0)` than worst-case ball DRO at the minimal covering radius. -/
theorem oodConservativeProb_lt_worstCase_labShift {α σ₁ σ₂ s : ℝ} (hα_lo : 1 / 2 < α)
    (hα_hi : α < 1) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hs : 0 < s) :
    let rLab := toyMeanVec s (σ₁ ^ 2 * s / (σ₁ ^ 2 + σ₂ ^ 2))
    let RLab := √(1 + σ₁ ^ 4 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) * s
    ((toyLabShiftDist σ₁ σ₂ s).map (fun x ↦ x 1)).real
        {z | toyOracleRule α rLab σ₂ z = 0} <
      ((toyLabShiftDist σ₁ σ₂ s).map (fun x ↦ x 1)).real
        {z | toyWorstCaseRule α σ₂ RLab z = 0} := by
  intro rLab RLab
  rw [(oodConservativeProb_labShift_eq hα_lo hα_hi hσ₁ hσ₂ s).1,
    worstCaseProb_labShift_at_radius hα_lo hα_hi hσ₁ hσ₂ hs.le]
  let A : ℝ := (σ₂ / σ₁) * stdNormalQuantile α
  let K : ℝ := √2 * √(1 / σ₁ ^ 2 + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2)
  have hK_gt : 1 / σ₁ < K := by
    have h1 : 1 / σ₁ = √(1 / σ₁ ^ 2) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hσ₁.le]
    have h2 : √(1 / σ₁ ^ 2) ≤ √(1 / σ₁ ^ 2 + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    have hPos : 0 < √(1 / σ₁ ^ 2 + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    calc 1 / σ₁ ≤ √(1 / σ₁ ^ 2 + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) := h1.trans_le h2
      _ = 1 * √(1 / σ₁ ^ 2 + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) := (one_mul _).symm
      _ < √2 * √(1 / σ₁ ^ 2 + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) :=
          mul_lt_mul_of_pos_right one_lt_sqrt_two hPos
  have hFrac_lt : σ₁ / (σ₁ ^ 2 + σ₂ ^ 2) < 1 / σ₁ := by
    rw [div_lt_div_iff₀ (by positivity) hσ₁]
    nlinarith
  have hInvPos : 0 < 1 / σ₁ := by positivity
  have hUpperArg : A - s / σ₁ < A + K * s - σ₁ * s / (σ₁ ^ 2 + σ₂ ^ 2) := by
    have hCoeff : 0 < K + (1 / σ₁ - σ₁ / (σ₁ ^ 2 + σ₂ ^ 2)) := by linarith
    have hProd : 0 < (K + (1 / σ₁ - σ₁ / (σ₁ ^ 2 + σ₂ ^ 2))) * s := mul_pos hCoeff hs
    have hEq : (A + K * s - σ₁ * s / (σ₁ ^ 2 + σ₂ ^ 2)) - (A - s / σ₁) =
        (K + (1 / σ₁ - σ₁ / (σ₁ ^ 2 + σ₂ ^ 2))) * s := by ring
    linarith
  have hLowerArg : -A - K * s - σ₁ * s / (σ₁ ^ 2 + σ₂ ^ 2) < -A - s / σ₁ := by
    have hCoeff : 0 < K - 1 / σ₁ + σ₁ / (σ₁ ^ 2 + σ₂ ^ 2) := by
      have hnn : 0 ≤ σ₁ / (σ₁ ^ 2 + σ₂ ^ 2) := by positivity
      linarith
    have hProd : 0 < (K - 1 / σ₁ + σ₁ / (σ₁ ^ 2 + σ₂ ^ 2)) * s := mul_pos hCoeff hs
    have hEq : (-A - s / σ₁) - (-A - K * s - σ₁ * s / (σ₁ ^ 2 + σ₂ ^ 2)) =
        (K - 1 / σ₁ + σ₁ / (σ₁ ^ 2 + σ₂ ^ 2)) * s := by ring
    linarith
  have hU := strictMono_stdNormalCDF hUpperArg
  have hL := strictMono_stdNormalCDF hLowerArg
  dsimp only [A, K] at hU hL
  rw [← neg_mul] at hL
  linarith

/-- As `s → +∞`, the worst-case ball conservative probability under covariate shift (`R = √2 * s`)
converges to `1`. -/
theorem tendsto_worstCaseProb_covShift_atTop {α σ₁ σ₂ : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    Tendsto
      (fun s : ℝ ↦
        ((toyCovShiftDist σ₁ σ₂ s).map (fun x ↦ x 1)).real
          {z | toyWorstCaseRule α σ₂ (√2 * s) z = 0})
      atTop (𝓝 1) := by
  let A : ℝ := (σ₂ / σ₁) * stdNormalQuantile α
  have hTopArg : Tendsto (fun s : ℝ ↦ A + s / σ₁) atTop atTop :=
    tendsto_atTop_add_const_left atTop A (tendsto_id.atTop_div_const hσ₁)
  have hBotArg : Tendsto (fun s : ℝ ↦ -A - 3 * s / σ₁) atTop atBot := by
    have h3 : Tendsto (fun s : ℝ ↦ (3 / σ₁) * s) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) tendsto_id
    have hEq : (fun s : ℝ ↦ -A - 3 * s / σ₁) = fun s : ℝ ↦ -A + -((3 / σ₁) * s) := by
      ext s; ring
    rw [hEq]
    exact tendsto_atBot_add_const_left atTop (-A) (tendsto_neg_atTop_atBot.comp h3)
  obtain ⟨hBot, hTop⟩ := tendsto_stdNormalCDF_atBot_atTop
  have hLim : Tendsto
      (fun s : ℝ ↦ stdNormalCDF (A + s / σ₁) - stdNormalCDF (-A - 3 * s / σ₁))
      atTop (𝓝 1) := by
    simpa using (hTop.comp hTopArg).sub (hBot.comp hBotArg)
  refine hLim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  rw [worstCaseProb_covShift_at_radius hα_lo hα_hi hσ₁ hσ₂ hs]
  dsimp only [A]
  have h1 : (σ₂ / σ₁) * stdNormalQuantile α + s / σ₁ =
      (σ₂ / σ₁) * stdNormalQuantile α + 2 * s / σ₁ - s / σ₁ := by ring
  have h2 : -((σ₂ / σ₁) * stdNormalQuantile α) - 3 * s / σ₁ =
      -(σ₂ / σ₁) * stdNormalQuantile α - 2 * s / σ₁ - s / σ₁ := by ring
  rw [h1, h2]

/-- As `s → +∞`, the worst-case ball conservative probability under label shift
(`R = √(1 + σ₁⁴ / (σ₁² + σ₂²)²) * s`) also converges to `1`. -/
theorem tendsto_worstCaseProb_labShift_atTop {α σ₁ σ₂ : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    Tendsto
      (fun s : ℝ ↦
        ((toyLabShiftDist σ₁ σ₂ s).map (fun x ↦ x 1)).real
          {z | toyWorstCaseRule α σ₂ (√(1 + σ₁ ^ 4 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) * s) z = 0})
      atTop (𝓝 1) := by
  let A : ℝ := (σ₂ / σ₁) * stdNormalQuantile α
  let K : ℝ := √2 * √(1 / σ₁ ^ 2 + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2)
  let c : ℝ := σ₁ / (σ₁ ^ 2 + σ₂ ^ 2)
  have hK_gt_c : c < K := by
    have h1 : 1 / σ₁ = √(1 / σ₁ ^ 2) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hσ₁.le]
    have h2 : √(1 / σ₁ ^ 2) ≤ √(1 / σ₁ ^ 2 + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    have hPos : 0 < √(1 / σ₁ ^ 2 + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    have hFrac : c < 1 / σ₁ := by
      dsimp [c]
      rw [div_lt_div_iff₀ (by positivity) hσ₁]
      nlinarith
    calc c < 1 / σ₁ := hFrac
      _ ≤ √(1 / σ₁ ^ 2 + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) := h1.trans_le h2
      _ = 1 * √(1 / σ₁ ^ 2 + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) := (one_mul _).symm
      _ < K := mul_lt_mul_of_pos_right one_lt_sqrt_two hPos
  have hSlopePos : 0 < K - c := sub_pos.mpr hK_gt_c
  have hSlopeNeg : 0 < K + c := by
    have hc0 : 0 < c := by dsimp [c]; positivity
    linarith
  have hTopArg : Tendsto (fun s : ℝ ↦ A + (K - c) * s) atTop atTop :=
    tendsto_atTop_add_const_left atTop A (Filter.Tendsto.const_mul_atTop hSlopePos tendsto_id)
  have hBotArg : Tendsto (fun s : ℝ ↦ -A + -((K + c) * s)) atTop atBot :=
    tendsto_atBot_add_const_left atTop (-A)
      (tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hSlopeNeg tendsto_id))
  obtain ⟨hBot, hTop⟩ := tendsto_stdNormalCDF_atBot_atTop
  have hLim : Tendsto
      (fun s : ℝ ↦ stdNormalCDF (A + (K - c) * s) - stdNormalCDF (-A + -((K + c) * s)))
      atTop (𝓝 1) := by
    simpa using (hTop.comp hTopArg).sub (hBot.comp hBotArg)
  refine hLim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  rw [worstCaseProb_labShift_at_radius hα_lo hα_hi hσ₁ hσ₂ hs]
  dsimp only [A, K, c]
  have h1 : (σ₂ / σ₁) * stdNormalQuantile α +
      (√2 * √(1 / σ₁ ^ 2 + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) - σ₁ / (σ₁ ^ 2 + σ₂ ^ 2)) * s =
      (σ₂ / σ₁) * stdNormalQuantile α +
        √2 * √(1 / σ₁ ^ 2 + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) * s -
        σ₁ * s / (σ₁ ^ 2 + σ₂ ^ 2) := by ring
  have h2 : -((σ₂ / σ₁) * stdNormalQuantile α) +
      -((√2 * √(1 / σ₁ ^ 2 + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) + σ₁ / (σ₁ ^ 2 + σ₂ ^ 2)) * s) =
      -(σ₂ / σ₁) * stdNormalQuantile α -
        √2 * √(1 / σ₁ ^ 2 + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ^ 2) * s -
        σ₁ * s / (σ₁ ^ 2 + σ₂ ^ 2) := by ring
  rw [h1, h2]

end WorstCaseBallDRO

end Papers.arxiv_2410_14899
