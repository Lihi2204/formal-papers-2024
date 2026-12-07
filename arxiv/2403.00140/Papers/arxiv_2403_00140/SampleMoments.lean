module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Arsenteva, Mohamed Amine Benadjaoud,
   Hervé Cardot, "Bootstrap inference for linear regression between variables that are never
   jointly observed: application in in vivo experiments", arXiv:2403.00140 (v4),
   https://arxiv.org/abs/2403.00140. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Resampling.BootstrapPercentile
public import Papers.arxiv_2403_00140.Identification

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Sample Moment Convergence, Pooled Decompositions, and Joint Asymptotic Normality

This module establishes measurability and continuity of empirical estimators, finite-sample
identities and pooled variance/covariance decompositions, strong and weak laws of large numbers as
`minSampleSize → ∞`, and the joint multivariate central limit theorem for
two-cohort stratified group means in Polina Arsenteva, Mohamed Amine Benadjaoud, and Hervé Cardot,
*"Bootstrap inference for linear regression between variables that are never jointly observed:
application in in vivo experiments"*, `arXiv:2403.00140v4`, under standard Lean axioms.

## Main declarations

- Measurability and continuity: `measurable_prefixX`, `measurable_prefixY`,
  `measurable_sampleGroupMeanX`, `measurable_sampleGroupMeanY`, `measurable_sampleGroupVarY`,
  `measurable_sampleGroupStdY`, `measurable_sampleGroupCovX`, `measurable_pooledSampleMeanX`,
  `measurable_pooledSampleMeanY`, `measurable_pooledSampleVarY`, `measurable_pooledSampleCovX`,
  `measurable_augDesignMatrix`, `measurable_weightedGram`, `measurable_momentMap`,
  `measurable_momentBetaEst`, `measurable_momentSigmaSqEst`, `continuous_otLoss`,
  `continuous_otEmpiricalLoss`, `measurable_otEmpiricalLoss` (and `*_prefix` compositions).
- Finite-sample identities and pooled decompositions: `sampleGroupMeanX_eq_finiteMean`,
  `sampleGroupMeanY_eq_finiteMean`, `sampleGroupCovX_eq_covMatrix_empiricalFiniteMeasure`,
  `posSemidef_sampleGroupCovX`, `quadFormSymm_sampleGroupCovX_nonneg`,
  `sampleGroupVarY_eq_sq_sub`, `sampleGroupVarY_nonneg`, `cohortWeights`,
  `pooledSampleMeanY_eq_sum_cohortWeights`, `pooledSampleMeanX_eq_sum_cohortWeights`,
  `pooledSampleVarY_eq_sum_cohortWeights`, `pooledSampleCovX_eq_sum_cohortWeights`,
  `weightedPopVarY`, `weightedPopCovX`, `sigmaSqFromMoments_weightedPop`.
- Consistency as `minSampleSize → ∞`: `minSampleSize_le_nx`, `minSampleSize_le_ny`,
  `tendsto_of_tendsto_minSampleSize`, `integrable_Y`, `ae_tendsto_sampleGroupMeanX`,
  `tendstoInMeasure_sampleGroupMeanX`, `ae_tendsto_sampleGroupMeanY`,
  `tendstoInMeasure_sampleGroupMeanY`, `ae_tendsto_sampleGroupVarY`,
  `tendstoInMeasure_sampleGroupVarY`, `ae_tendsto_sampleGroupStdY`,
  `tendstoInMeasure_sampleGroupStdY`, `ae_tendsto_sampleGroupCovX`,
  `tendstoInMeasure_sampleGroupCovX`.
- Joint asymptotic normality: `packGroupMeans`, `packGroupMeansCLE`, `jointMeanCovMatrix`,
  `posSemidef_jointMeanCovMatrix`,
  `tendstoInDistribution_twoCohort_groupStat_multivariateGaussian`,
  `sample_groupMeans_tendstoInDistribution_multivariateGaussian`.

## Source correspondence

Source: `Vivo_LR_11-24.tex` (`arXiv:2403.00140v4`).

- `Vivo_LR_11-24.tex:185-248`: empirical moment identities, pooled decompositions, and
  consistency of within-group moments as $n_{\min} \to \infty$.
- `\label{prop:asn1}` (`Vivo_LR_11-24.tex:637-646`):
  `sample_groupMeans_tendstoInDistribution_multivariateGaussian`.

## Formalization Notes

None in this module; consistency and asymptotic normality consequences downstream are documented
in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_00140

open Filter Function MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal

private lemma quadFormSymm_eq_sum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    quadFormSymm A v = ∑ r : Fin d, ∑ c : Fin d, v r * v c * A r c := by
  rw [quadFormSymm_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, ← Matrix.toEuclideanCLM_apply,
    Matrix.toEuclideanCLM_apply_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

private lemma measurable_euclid_coord {ι : Type*} [Finite ι] (a : ι) :
    Measurable (fun z : EuclideanSpace ℝ ι ↦ z a) :=
  (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable

section MeasurabilityAndContinuity

private lemma measurable_sample_coord {d K : ℕ} {n : Fin K → ℕ} (k : Fin K) (i : Fin (n k))
    (r : Fin d) :
    Measurable (fun x : (k : Fin K) → Fin (n k) → EuclideanSpace ℝ (Fin d) ↦ x k i r) :=
  (measurable_euclid_coord r).comp ((measurable_pi_apply i).comp (measurable_pi_apply k))

/-- Finite-sample covariate prefixes `prefixX Xs nx` are measurable when each `Xs k i` is. -/
theorem measurable_prefixX {Ωs : Type*} [MeasurableSpace Ωs] {d K : ℕ}
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ k i, Measurable (Xs k i))
    (nx : Fin K → ℕ) : Measurable (prefixX Xs nx) := by
  rw [prefixX_def]; exact measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun i ↦ hX_meas _ _

/-- Finite-sample response prefixes `prefixY Ys ny` are measurable when each `Ys k i` is. -/
theorem measurable_prefixY {Ωs : Type*} [MeasurableSpace Ωs] {K : ℕ}
    {Ys : Fin K → ℕ → Ωs → ℝ} (hY_meas : ∀ k i, Measurable (Ys k i)) (ny : Fin K → ℕ) :
    Measurable (prefixY Ys ny) := by
  rw [prefixY_def]; exact measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun i ↦ hY_meas _ _

/-- `sampleGroupMeanX` is measurable as a function of the finite covariate sample. -/
theorem measurable_sampleGroupMeanX {d K : ℕ} {nx : Fin K → ℕ} :
    Measurable (sampleGroupMeanX (d := d) (K := K) (nx := nx)) := by
  rw [show sampleGroupMeanX (d := d) (K := K) (nx := nx) =
      fun x k ↦ (nx k : ℝ)⁻¹ • ∑ i : Fin (nx k), x k i from funext sampleGroupMeanX_def]
  exact measurable_pi_iff.mpr fun k ↦ (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_pi_apply i).comp (measurable_pi_apply k)).const_smul ((nx k : ℝ)⁻¹)

/-- Composing `sampleGroupMeanX` with `prefixX` is measurable. -/
theorem measurable_sampleGroupMeanX_prefix {Ωs : Type*} [MeasurableSpace Ωs] {d K : ℕ}
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ k i, Measurable (Xs k i))
    (nx : Fin K → ℕ) : Measurable (fun ω ↦ sampleGroupMeanX (prefixX Xs nx ω)) :=
  measurable_sampleGroupMeanX.comp (measurable_prefixX hX_meas nx)

/-- `sampleGroupMeanY` is measurable as a function of the finite response sample. -/
theorem measurable_sampleGroupMeanY {K : ℕ} {ny : Fin K → ℕ} :
    Measurable (sampleGroupMeanY (K := K) (ny := ny)) := by
  rw [show sampleGroupMeanY (K := K) (ny := ny) =
      fun y k ↦ (ny k : ℝ)⁻¹ * ∑ i : Fin (ny k), y k i from funext sampleGroupMeanY_def]
  exact measurable_pi_iff.mpr fun k ↦ (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_pi_apply i).comp (measurable_pi_apply k)).const_mul ((ny k : ℝ)⁻¹)

/-- Composing `sampleGroupMeanY` with `prefixY` is measurable. -/
theorem measurable_sampleGroupMeanY_prefix {Ωs : Type*} [MeasurableSpace Ωs] {K : ℕ}
    {Ys : Fin K → ℕ → Ωs → ℝ} (hY_meas : ∀ k i, Measurable (Ys k i)) (ny : Fin K → ℕ) :
    Measurable (fun ω ↦ sampleGroupMeanY (prefixY Ys ny ω)) :=
  measurable_sampleGroupMeanY.comp (measurable_prefixY hY_meas ny)

/-- `sampleGroupVarY` is measurable as a function of the finite response sample. -/
theorem measurable_sampleGroupVarY {K : ℕ} {ny : Fin K → ℕ} :
    Measurable (sampleGroupVarY (K := K) (ny := ny)) := by
  rw [show sampleGroupVarY (K := K) (ny := ny) = fun y k ↦
      (ny k : ℝ)⁻¹ * (∑ i : Fin (ny k), y k i ^ 2) - sampleGroupMeanY y k ^ 2 from
    funext sampleGroupVarY_def]
  exact measurable_pi_iff.mpr fun k ↦ ((Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).comp (measurable_pi_apply k)).pow_const 2).const_mul
    ((ny k : ℝ)⁻¹)).sub (((measurable_pi_apply k).comp measurable_sampleGroupMeanY).pow_const 2)

/-- Composing `sampleGroupVarY` with `prefixY` is measurable. -/
theorem measurable_sampleGroupVarY_prefix {Ωs : Type*} [MeasurableSpace Ωs] {K : ℕ}
    {Ys : Fin K → ℕ → Ωs → ℝ} (hY_meas : ∀ k i, Measurable (Ys k i)) (ny : Fin K → ℕ) :
    Measurable (fun ω ↦ sampleGroupVarY (prefixY Ys ny ω)) :=
  measurable_sampleGroupVarY.comp (measurable_prefixY hY_meas ny)

/-- `sampleGroupStdY` is measurable as a function of the finite response sample. -/
theorem measurable_sampleGroupStdY {K : ℕ} {ny : Fin K → ℕ} :
    Measurable (sampleGroupStdY (K := K) (ny := ny)) := by
  rw [show sampleGroupStdY (K := K) (ny := ny) = fun y k ↦ √(sampleGroupVarY y k) from
    funext sampleGroupStdY_def]
  exact measurable_pi_iff.mpr fun k ↦
    ((measurable_pi_apply k).comp measurable_sampleGroupVarY).sqrt

/-- Composing `sampleGroupStdY` with `prefixY` is measurable. -/
theorem measurable_sampleGroupStdY_prefix {Ωs : Type*} [MeasurableSpace Ωs] {K : ℕ}
    {Ys : Fin K → ℕ → Ωs → ℝ} (hY_meas : ∀ k i, Measurable (Ys k i)) (ny : Fin K → ℕ) :
    Measurable (fun ω ↦ sampleGroupStdY (prefixY Ys ny ω)) :=
  measurable_sampleGroupStdY.comp (measurable_prefixY hY_meas ny)

/-- `sampleGroupCovX` is measurable as a function of the finite covariate sample. -/
theorem measurable_sampleGroupCovX {d K : ℕ} {nx : Fin K → ℕ} :
    Measurable (sampleGroupCovX (d := d) (K := K) (nx := nx)) := by
  rw [show sampleGroupCovX (d := d) (K := K) (nx := nx) = fun x k ↦ Matrix.of fun r c ↦
      (nx k : ℝ)⁻¹ * (∑ i : Fin (nx k), x k i r * x k i c) -
        sampleGroupMeanX x k r * sampleGroupMeanX x k c from funext sampleGroupCovX_def]
  refine measurable_pi_iff.mpr fun k ↦ Matrix.measurable_iff.mpr fun r c ↦ ?_
  have hm (a : Fin d) :
      Measurable fun x : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d) ↦
        sampleGroupMeanX x k a :=
    (measurable_euclid_coord a).comp ((measurable_pi_apply k).comp measurable_sampleGroupMeanX)
  exact ((Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_sample_coord k i r).mul
    (measurable_sample_coord k i c)).const_mul ((nx k : ℝ)⁻¹)).sub ((hm r).mul (hm c))

/-- Composing `sampleGroupCovX` with `prefixX` is measurable. -/
theorem measurable_sampleGroupCovX_prefix {Ωs : Type*} [MeasurableSpace Ωs] {d K : ℕ}
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ k i, Measurable (Xs k i))
    (nx : Fin K → ℕ) : Measurable (fun ω ↦ sampleGroupCovX (prefixX Xs nx ω)) :=
  measurable_sampleGroupCovX.comp (measurable_prefixX hX_meas nx)

/-- `pooledSampleMeanY` is measurable as a function of the finite response sample. -/
theorem measurable_pooledSampleMeanY {K : ℕ} {ny : Fin K → ℕ} :
    Measurable (pooledSampleMeanY (K := K) (ny := ny)) := by
  rw [show pooledSampleMeanY (K := K) (ny := ny) = fun y ↦
      (totalObs ny : ℝ)⁻¹ * ∑ k : Fin K, (ny k : ℝ) * sampleGroupMeanY y k from
    funext pooledSampleMeanY_def]
  exact (Finset.measurable_sum Finset.univ fun k _ ↦
    ((measurable_pi_apply k).comp measurable_sampleGroupMeanY).const_mul (ny k : ℝ)).const_mul _

/-- Composing `pooledSampleMeanY` with `prefixY` is measurable. -/
theorem measurable_pooledSampleMeanY_prefix {Ωs : Type*} [MeasurableSpace Ωs] {K : ℕ}
    {Ys : Fin K → ℕ → Ωs → ℝ} (hY_meas : ∀ k i, Measurable (Ys k i)) (ny : Fin K → ℕ) :
    Measurable (fun ω ↦ pooledSampleMeanY (prefixY Ys ny ω)) :=
  measurable_pooledSampleMeanY.comp (measurable_prefixY hY_meas ny)

/-- `pooledSampleMeanX` is measurable as a function of the finite covariate sample. -/
theorem measurable_pooledSampleMeanX {d K : ℕ} {nx : Fin K → ℕ} :
    Measurable (pooledSampleMeanX (d := d) (K := K) (nx := nx)) := by
  rw [show pooledSampleMeanX (d := d) (K := K) (nx := nx) = fun x ↦
      (totalObs nx : ℝ)⁻¹ • ∑ k : Fin K, (nx k : ℝ) • sampleGroupMeanX x k from
    funext pooledSampleMeanX_def]
  exact (Finset.measurable_sum Finset.univ fun k _ ↦
    ((measurable_pi_apply k).comp measurable_sampleGroupMeanX).const_smul (nx k : ℝ)).const_smul
    ((totalObs nx : ℝ)⁻¹)

/-- Composing `pooledSampleMeanX` with `prefixX` is measurable. -/
theorem measurable_pooledSampleMeanX_prefix {Ωs : Type*} [MeasurableSpace Ωs] {d K : ℕ}
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ k i, Measurable (Xs k i))
    (nx : Fin K → ℕ) : Measurable (fun ω ↦ pooledSampleMeanX (prefixX Xs nx ω)) :=
  measurable_pooledSampleMeanX.comp (measurable_prefixX hX_meas nx)

/-- `pooledSampleVarY` is measurable as a function of the finite response sample. -/
theorem measurable_pooledSampleVarY {K : ℕ} {ny : Fin K → ℕ} :
    Measurable (pooledSampleVarY (K := K) (ny := ny)) := by
  rw [show pooledSampleVarY (K := K) (ny := ny) = fun y ↦
      (totalObs ny : ℝ)⁻¹ * (∑ k : Fin K, ∑ i : Fin (ny k), y k i ^ 2) -
        pooledSampleMeanY y ^ 2 from funext pooledSampleVarY_def]
  exact ((Finset.measurable_sum Finset.univ fun k _ ↦ Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).comp (measurable_pi_apply k)).pow_const 2).const_mul _).sub
    (measurable_pooledSampleMeanY.pow_const 2)

/-- Composing `pooledSampleVarY` with `prefixY` is measurable. -/
theorem measurable_pooledSampleVarY_prefix {Ωs : Type*} [MeasurableSpace Ωs] {K : ℕ}
    {Ys : Fin K → ℕ → Ωs → ℝ} (hY_meas : ∀ k i, Measurable (Ys k i)) (ny : Fin K → ℕ) :
    Measurable (fun ω ↦ pooledSampleVarY (prefixY Ys ny ω)) :=
  measurable_pooledSampleVarY.comp (measurable_prefixY hY_meas ny)

/-- `pooledSampleCovX` is measurable as a function of the finite covariate sample. -/
theorem measurable_pooledSampleCovX {d K : ℕ} {nx : Fin K → ℕ} :
    Measurable (pooledSampleCovX (d := d) (K := K) (nx := nx)) := by
  rw [show pooledSampleCovX (d := d) (K := K) (nx := nx) = fun x ↦ Matrix.of fun r c ↦
      (totalObs nx : ℝ)⁻¹ * (∑ k : Fin K, ∑ i : Fin (nx k), x k i r * x k i c) -
        pooledSampleMeanX x r * pooledSampleMeanX x c from funext pooledSampleCovX_def]
  refine Matrix.measurable_iff.mpr fun r c ↦ ?_
  exact ((Finset.measurable_sum Finset.univ fun k _ ↦ Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_sample_coord k i r).mul (measurable_sample_coord k i c)).const_mul _).sub
    (((measurable_euclid_coord r).comp measurable_pooledSampleMeanX).mul
      ((measurable_euclid_coord c).comp measurable_pooledSampleMeanX))

/-- Composing `pooledSampleCovX` with `prefixX` is measurable. -/
theorem measurable_pooledSampleCovX_prefix {Ωs : Type*} [MeasurableSpace Ωs] {d K : ℕ}
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ k i, Measurable (Xs k i))
    (nx : Fin K → ℕ) : Measurable (fun ω ↦ pooledSampleCovX (prefixX Xs nx ω)) :=
  measurable_pooledSampleCovX.comp (measurable_prefixX hX_meas nx)

/-- The augmented design matrix `augDesignMatrix` is measurable in the group means `μX`. -/
theorem measurable_augDesignMatrix {d K : ℕ} :
    Measurable (augDesignMatrix (d := d) (K := K)) := by
  refine Matrix.measurable_iff.mpr fun k j ↦ Fin.cases ?_ (fun i ↦ ?_) j
  · simp only [augDesignMatrix_apply_zero]; exact measurable_const
  · simp only [augDesignMatrix_apply_succ]
    exact (measurable_euclid_coord i).comp (measurable_pi_apply k)

/-- The weighted Gram matrix `weightedGram w` is measurable in `μX`. -/
theorem measurable_weightedGram {d K : ℕ} (w : Fin K → ℝ) :
    Measurable (weightedGram w (d := d) (K := K)) := by
  rw [show weightedGram w (d := d) (K := K) =
      fun μX ↦ (augDesignMatrix μX)ᵀ * Matrix.diagonal w * augDesignMatrix μX from
    funext (weightedGram_def w)]
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ (Finset.measurable_sum Finset.univ fun l _ ↦
    ?_).mul ((measurable_pi_apply j).comp
      ((measurable_pi_apply k).comp measurable_augDesignMatrix))
  split_ifs
  · exact ((measurable_pi_apply i).comp
      ((measurable_pi_apply l).comp measurable_augDesignMatrix)).mul measurable_const
  · simp only [mul_zero]; exact measurable_const

/-- The weighted moment map `momentMap w` is measurable on
`(Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ)`. -/
theorem measurable_momentMap {d K : ℕ} (w : Fin K → ℝ) :
    Measurable (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦
      momentMap w p.1 p.2) := by
  simp_rw [momentMap_def]
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_)
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.measurable_sum Finset.univ fun j _ ↦
    (((TauCeti.measurable_matrix_inv.comp (measurable_weightedGram w)).comp
      measurable_fst).eval_matrix).mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
  have hdiag : Measurable (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦
      (Matrix.diagonal w *ᵥ p.2) k) := by
    simp only [Matrix.mulVec_diagonal]
    exact measurable_const.mul ((measurable_pi_apply k).comp measurable_snd)
  exact ((measurable_augDesignMatrix.comp measurable_fst).eval_matrix).mul hdiag

/-- `momentBetaEst w` is measurable as a function of `(xSample, ySample)`. -/
theorem measurable_momentBetaEst {d K : ℕ} {nx ny : Fin K → ℕ} (w : Fin K → ℝ) :
    Measurable (fun p : ((k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) ×
        ((k : Fin K) → Fin (ny k) → ℝ) ↦ momentBetaEst w p.1 p.2) := by
  simp_rw [momentBetaEst_def]
  exact (measurable_momentMap w).comp ((measurable_sampleGroupMeanX.comp measurable_fst).prodMk
    (measurable_sampleGroupMeanY.comp measurable_snd))

/-- Composing `momentBetaEst w` with `(prefixX Xs nx ω, prefixY Ys ny ω)` is measurable. -/
theorem measurable_momentBetaEst_prefix {Ωs : Type*} [MeasurableSpace Ωs] {d K : ℕ}
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hX_meas : ∀ k i, Measurable (Xs k i)) (hY_meas : ∀ k i, Measurable (Ys k i))
    (w : Fin K → ℝ) (nx ny : Fin K → ℕ) :
    Measurable (fun ω ↦ momentBetaEst w (prefixX Xs nx ω) (prefixY Ys ny ω)) :=
  (measurable_momentBetaEst w).comp
    ((measurable_prefixX hX_meas nx).prodMk (measurable_prefixY hY_meas ny))

/-- `momentSigmaSqEst w` is measurable as a function of `(xSample, ySample)`. -/
theorem measurable_momentSigmaSqEst {d K : ℕ} {nx ny : Fin K → ℕ} (w : Fin K → ℝ) :
    Measurable (fun p : ((k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) ×
        ((k : Fin K) → Fin (ny k) → ℝ) ↦ momentSigmaSqEst w p.1 p.2) := by
  let DX := (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)
  let DY := (k : Fin K) → Fin (ny k) → ℝ
  simp_rw [momentSigmaSqEst_def, sigmaSqFromMoments_apply, quadFormSymm_eq_sum]
  have hsl (a : Fin d) : Measurable fun p : DX × DY ↦ slopeVec (momentBetaEst w p.1 p.2) a := by
    simp only [slopeVec_apply]
    exact (measurable_euclid_coord a.succ).comp (measurable_momentBetaEst w)
  exact (measurable_pooledSampleVarY.comp measurable_snd).sub
    (Finset.measurable_sum Finset.univ fun r _ ↦ Finset.measurable_sum Finset.univ fun c _ ↦
      ((hsl r).mul (hsl c)).mul ((measurable_pooledSampleCovX.comp measurable_fst).eval_matrix))

/-- Composing `momentSigmaSqEst w` with `(prefixX Xs nx ω, prefixY Ys ny ω)` is measurable. -/
theorem measurable_momentSigmaSqEst_prefix {Ωs : Type*} [MeasurableSpace Ωs] {d K : ℕ}
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hX_meas : ∀ k i, Measurable (Xs k i)) (hY_meas : ∀ k i, Measurable (Ys k i))
    (w : Fin K → ℝ) (nx ny : Fin K → ℕ) :
    Measurable (fun ω ↦ momentSigmaSqEst w (prefixX Xs nx ω) (prefixY Ys ny ω)) :=
  (measurable_momentSigmaSqEst w).comp
    ((measurable_prefixX hX_meas nx).prodMk (measurable_prefixY hY_meas ny))

/-- The optimal-transport loss `otLoss π μX μY σY ΓX` is continuous in `θ`. -/
theorem continuous_otLoss {d K : ℕ} (π : Fin K → ℝ) (μX : Fin K → EuclideanSpace ℝ (Fin d))
    (μY σY : Fin K → ℝ) (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) :
    Continuous (otLoss π μX μY σY ΓX) := by
  rw [otLoss_def]
  have hpb : Continuous (paramBeta (d := d)) := by
    rw [show paramBeta (d := d) = fun θ ↦ WithLp.toLp 2 fun i : Fin (d + 1) ↦ θ i.castSucc from
      funext paramBeta_def]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).continuous)
  have hsl : Continuous (slopeVec (d := d)) := by
    rw [show slopeVec (d := d) = fun γ ↦ WithLp.toLp 2 fun j : Fin d ↦ γ j.succ from
      funext slopeVec_def]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j.succ).continuous)
  have hps : Continuous (paramSigmaSq (d := d)) := by
    rw [show paramSigmaSq (d := d) = fun θ ↦ θ (Fin.last (d + 1)) from funext paramSigmaSq_def]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last (d + 1))).continuous
  refine continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul ?_
  have hq : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ quadFormSymm (ΓX k) v := by
    rw [quadFormSymm_def]
    exact continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) (ΓX k)).continuous
  exact (((continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp hpb)).sub
      ((hsl.comp hpb).inner continuous_const)).pow 2).add
    ((continuous_const.sub ((hq.comp (hsl.comp hpb)).add hps).sqrt).pow 2)

/-- The empirical optimal-transport loss `otEmpiricalLoss π xSample ySample` is continuous
in `θ`. -/
theorem continuous_otEmpiricalLoss {d K : ℕ} {nx ny : Fin K → ℕ} (π : Fin K → ℝ)
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) :
    Continuous (otEmpiricalLoss π xSample ySample) := by
  rw [otEmpiricalLoss_def]; exact continuous_otLoss π _ _ _ _

/-- For fixed `θ`, `otEmpiricalLoss π p.1 p.2 θ` is measurable in `(xSample, ySample)`. -/
theorem measurable_otEmpiricalLoss {d K : ℕ} {nx ny : Fin K → ℕ} (π : Fin K → ℝ)
    (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    Measurable (fun p : ((k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) ×
        ((k : Fin K) → Fin (ny k) → ℝ) ↦ otEmpiricalLoss π p.1 p.2 θ) := by
  let DX := (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)
  let DY := (k : Fin K) → Fin (ny k) → ℝ
  simp_rw [otEmpiricalLoss_apply, otLoss_apply, quadFormSymm_eq_sum]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.const_mul ?_ (π k)
  have hq : Measurable (fun p : DX × DY ↦ ∑ r : Fin d, ∑ c : Fin d,
      slopeVec (paramBeta θ) r * slopeVec (paramBeta θ) c * sampleGroupCovX p.1 k r c) :=
    Finset.measurable_sum Finset.univ fun r _ ↦ Finset.measurable_sum Finset.univ fun c _ ↦
      ((measurable_pi_apply c).comp ((measurable_pi_apply r).comp
        ((measurable_pi_apply k).comp
          (measurable_sampleGroupCovX.comp measurable_fst)))).const_mul _
  have hmY : Measurable fun p : DX × DY ↦ sampleGroupMeanY p.2 k :=
    (measurable_pi_apply k).comp (measurable_sampleGroupMeanY.comp measurable_snd)
  have hmX : Measurable fun p : DX × DY ↦ sampleGroupMeanX p.1 k :=
    (measurable_pi_apply k).comp (measurable_sampleGroupMeanX.comp measurable_fst)
  have hsY : Measurable fun p : DX × DY ↦ sampleGroupStdY p.2 k :=
    (measurable_pi_apply k).comp (measurable_sampleGroupStdY.comp measurable_snd)
  exact (((hmY.sub_const _).sub ((continuous_const.inner continuous_id).measurable.comp
    hmX)).pow_const 2).add ((hsY.sub (hq.add_const _).sqrt).pow_const 2)

/-- Composing `otEmpiricalLoss π · · θ` with `(prefixX Xs nx ω, prefixY Ys ny ω)` is
measurable. -/
theorem measurable_otEmpiricalLoss_prefix {Ωs : Type*} [MeasurableSpace Ωs] {d K : ℕ}
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hX_meas : ∀ k i, Measurable (Xs k i)) (hY_meas : ∀ k i, Measurable (Ys k i))
    (π : Fin K → ℝ) (nx ny : Fin K → ℕ) (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    Measurable (fun ω ↦ otEmpiricalLoss π (prefixX Xs nx ω) (prefixY Ys ny ω) θ) :=
  (measurable_otEmpiricalLoss π θ).comp
    ((measurable_prefixX hX_meas nx).prodMk (measurable_prefixY hY_meas ny))

end MeasurabilityAndContinuity

section FiniteSampleIdentitiesAndPooledDecompositions

/-- Within-group covariate sample mean agrees with `TauCeti.finiteMean ℝ`. -/
theorem sampleGroupMeanX_eq_finiteMean {d K : ℕ} {nx : Fin K → ℕ}
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    sampleGroupMeanX xSample k = TauCeti.finiteMean ℝ (xSample k) := by
  rw [sampleGroupMeanX_apply, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]

/-- Within-group response sample mean agrees with `TauCeti.finiteMean ℝ`. -/
theorem sampleGroupMeanY_eq_finiteMean {K : ℕ} {ny : Fin K → ℕ}
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) (k : Fin K) :
    sampleGroupMeanY ySample k = TauCeti.finiteMean ℝ (ySample k) := by
  rw [sampleGroupMeanY_apply, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]

/-- Within-group empirical covariance matrix agrees with
`TauCeti.covMatrix (TauCeti.Probability.empiricalFiniteMeasure (xSample k))` for every sample size
`nx k : ℕ` (including zero). -/
theorem sampleGroupCovX_eq_covMatrix_empiricalFiniteMeasure {d K : ℕ} {nx : Fin K → ℕ}
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    sampleGroupCovX xSample k =
      TauCeti.covMatrix
        (TauCeti.Probability.empiricalFiniteMeasure (xSample k) :
          Measure (EuclideanSpace ℝ (Fin d))) := by
  ext r c
  rw [sampleGroupCovX_apply, covMatrix_empiricalFiniteMeasure_apply, Fintype.card_fin,
    sampleGroupMeanX_eq_finiteMean]
  rcases Nat.eq_zero_or_pos (nx k) with hn0 | hn_pos
  · have : IsEmpty (Fin (nx k)) := ⟨fun i ↦ by have hi := i.isLt; omega⟩
    simp [hn0, Finset.univ_eq_empty]
  · have hn : (nx k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hsum : ∑ i : Fin (nx k), (xSample k i r - TauCeti.finiteMean ℝ (xSample k) r) *
          (xSample k i c - TauCeti.finiteMean ℝ (xSample k) c) =
        (∑ i : Fin (nx k), xSample k i r * xSample k i c) -
          TauCeti.finiteMean ℝ (xSample k) c * (∑ i : Fin (nx k), xSample k i r) -
          TauCeti.finiteMean ℝ (xSample k) r * (∑ i : Fin (nx k), xSample k i c) +
          (nx k : ℝ) *
            (TauCeti.finiteMean ℝ (xSample k) r * TauCeti.finiteMean ℝ (xSample k) c) := by
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hxc (a : Fin d) : ∑ i : Fin (nx k), xSample k i a =
        (nx k : ℝ) * TauCeti.finiteMean ℝ (xSample k) a := by
      rw [finiteMean_apply, Fintype.card_fin, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    rw [hsum, hxc r, hxc c]; field_simp [hn]; ring

/-- Within-group empirical covariance matrix `sampleGroupCovX xSample k` is positive semidefinite
for every sample size `nx k : ℕ`. -/
theorem posSemidef_sampleGroupCovX {d K : ℕ} {nx : Fin K → ℕ}
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    (sampleGroupCovX xSample k).PosSemidef := by
  rw [sampleGroupCovX_eq_covMatrix_empiricalFiniteMeasure]
  exact posSemidef_covMatrix_empiricalFiniteMeasure (xSample k)

/-- The quadratic form of `sampleGroupCovX xSample k` is always nonnegative. -/
theorem quadFormSymm_sampleGroupCovX_nonneg {d K : ℕ} {nx : Fin K → ℕ}
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) (k : Fin K)
    (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ quadFormSymm (sampleGroupCovX xSample k) v := by
  rw [quadFormSymm_eq_sum]
  have hdot : (∑ r : Fin d, ∑ c : Fin d, v r * v c * sampleGroupCovX xSample k r c) =
      v.ofLp ⬝ᵥ (sampleGroupCovX xSample k *ᵥ v.ofLp) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hdot]; simpa only [star_trivial] using
    (posSemidef_sampleGroupCovX xSample k).dotProduct_mulVec_nonneg v.ofLp

/-- Centered squared-deviation formula for `sampleGroupVarY`. -/
theorem sampleGroupVarY_eq_sq_sub {K : ℕ} {ny : Fin K → ℕ}
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) (k : Fin K) :
    sampleGroupVarY ySample k =
      (ny k : ℝ)⁻¹ * ∑ i : Fin (ny k), (ySample k i - sampleGroupMeanY ySample k) ^ 2 := by
  rw [sampleGroupVarY_apply]
  rcases Nat.eq_zero_or_pos (ny k) with hn0 | hn_pos
  · simp [hn0, sampleGroupMeanY_apply]
  · have hn : (ny k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hsum : ∑ i : Fin (ny k), (ySample k i - sampleGroupMeanY ySample k) ^ 2 =
        (∑ i : Fin (ny k), (ySample k i) ^ 2) - 2 * sampleGroupMeanY ySample k *
          (∑ i : Fin (ny k), ySample k i) + (ny k : ℝ) * (sampleGroupMeanY ySample k) ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hy : ∑ i : Fin (ny k), ySample k i = (ny k : ℝ) * sampleGroupMeanY ySample k := by
      rw [sampleGroupMeanY_apply, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    rw [hsum, hy]; field_simp [hn]; ring

/-- Within-group empirical response variance `sampleGroupVarY ySample k` is always nonnegative. -/
theorem sampleGroupVarY_nonneg {K : ℕ} {ny : Fin K → ℕ}
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) (k : Fin K) : 0 ≤ sampleGroupVarY ySample k := by
  rw [sampleGroupVarY_eq_sq_sub]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Empirical cohort proportion weights `n k / totalObs n`. -/
noncomputable def cohortWeights {K : ℕ} (n : Fin K → ℕ) (k : Fin K) : ℝ :=
  (n k : ℝ) / (totalObs n : ℝ)

/-- Defining formula for `cohortWeights`. -/
lemma cohortWeights_def {K : ℕ} (n : Fin K → ℕ) :
    cohortWeights n = fun k ↦ (n k : ℝ) / (totalObs n : ℝ) := by rfl

/-- Evaluation formula for `cohortWeights`. -/
@[simp]
lemma cohortWeights_apply {K : ℕ} (n : Fin K → ℕ) (k : Fin K) :
    cohortWeights n k = (n k : ℝ) / (totalObs n : ℝ) := by rfl

/-- Cohort proportion weights are nonnegative. -/
theorem cohortWeights_nonneg {K : ℕ} (n : Fin K → ℕ) (k : Fin K) : 0 ≤ cohortWeights n k := by
  rw [cohortWeights_apply]; positivity

/-- Cohort proportion weights sum to `1` whenever `0 < totalObs n`. -/
theorem sum_cohortWeights_eq_one {K : ℕ} {n : Fin K → ℕ} (hpos : 0 < totalObs n) :
    ∑ k : Fin K, cohortWeights n k = 1 := by
  simp only [cohortWeights_apply, ← Finset.sum_div, ← Nat.cast_sum, ← totalObs_apply]
  exact div_self (Nat.cast_ne_zero.mpr hpos.ne')

/-- Total pooled response mean as the cohort-weighted average of within-group means. -/
theorem pooledSampleMeanY_eq_sum_cohortWeights {K : ℕ} {ny : Fin K → ℕ}
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) :
    pooledSampleMeanY ySample = ∑ k : Fin K, cohortWeights ny k * sampleGroupMeanY ySample k := by
  rw [pooledSampleMeanY_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [cohortWeights_apply]; ring

/-- Total pooled covariate mean as the cohort-weighted average of within-group means. -/
theorem pooledSampleMeanX_eq_sum_cohortWeights {d K : ℕ} {nx : Fin K → ℕ}
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) :
    pooledSampleMeanX xSample = ∑ k : Fin K, cohortWeights nx k • sampleGroupMeanX xSample k := by
  rw [pooledSampleMeanX_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [cohortWeights_apply, smul_smul, div_eq_inv_mul]

/-- Exact within-group plus between-group variance decomposition for `pooledSampleVarY`. -/
theorem pooledSampleVarY_eq_sum_cohortWeights {K : ℕ} {ny : Fin K → ℕ} (hpos : 0 < totalObs ny)
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) :
    pooledSampleVarY ySample =
      (∑ k : Fin K, cohortWeights ny k * sampleGroupVarY ySample k) +
        ∑ k : Fin K, cohortWeights ny k *
          (sampleGroupMeanY ySample k - pooledSampleMeanY ySample) ^ 2 := by
  let μ := pooledSampleMeanY ySample
  have hN : (totalObs ny : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hk_eq (k : Fin K) : (ny k : ℝ) * sampleGroupVarY ySample k +
        (ny k : ℝ) * (sampleGroupMeanY ySample k - μ) ^ 2 = (∑ i : Fin (ny k), ySample k i ^ 2) -
        2 * μ * ((ny k : ℝ) * sampleGroupMeanY ySample k) + (ny k : ℝ) * μ ^ 2 := by
    rcases Nat.eq_zero_or_pos (ny k) with hn0 | hnk
    · simp [hn0]
    · rw [sampleGroupVarY_apply, mul_sub,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hnk.ne')]; ring
  have hsum : (∑ k : Fin K, cohortWeights ny k * sampleGroupVarY ySample k) +
      ∑ k : Fin K, cohortWeights ny k * (sampleGroupMeanY ySample k - μ) ^ 2 =
      (totalObs ny : ℝ)⁻¹ * ∑ k : Fin K, ((ny k : ℝ) * sampleGroupVarY ySample k +
        (ny k : ℝ) * (sampleGroupMeanY ySample k - μ) ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [cohortWeights_apply, div_eq_inv_mul]; ring
  rw [hsum]; simp_rw [hk_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← Nat.cast_sum, ← totalObs_apply, mul_add, mul_sub]
  have htot : (totalObs ny : ℝ)⁻¹ * ((totalObs ny : ℝ) * μ ^ 2) = μ ^ 2 :=
    inv_mul_cancel_left₀ hN _
  rw [pooledSampleVarY_def,
    show (totalObs ny : ℝ)⁻¹ * (2 * μ * ∑ k : Fin K, (ny k : ℝ) * sampleGroupMeanY ySample k) =
      2 * μ * pooledSampleMeanY ySample by rw [pooledSampleMeanY_def]; ring, htot]
  change (totalObs ny : ℝ)⁻¹ * ∑ k : Fin K, ∑ i : Fin (ny k), ySample k i ^ 2 - μ ^ 2 = _; ring

/-- Exact within-group plus between-group covariance decomposition for `pooledSampleCovX`. -/
theorem pooledSampleCovX_eq_sum_cohortWeights {d K : ℕ} {nx : Fin K → ℕ}
    (hpos : 0 < totalObs nx)
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) (r c : Fin d) :
    pooledSampleCovX xSample r c =
      (∑ k : Fin K, cohortWeights nx k * sampleGroupCovX xSample k r c) +
        ∑ k : Fin K, cohortWeights nx k *
          (sampleGroupMeanX xSample k r - pooledSampleMeanX xSample r) *
          (sampleGroupMeanX xSample k c - pooledSampleMeanX xSample c) := by
  let μ := pooledSampleMeanX xSample
  have hN : (totalObs nx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hk_eq (k : Fin K) : (nx k : ℝ) * sampleGroupCovX xSample k r c +
        (nx k : ℝ) * (sampleGroupMeanX xSample k r - μ r) *
          (sampleGroupMeanX xSample k c - μ c) =
        (∑ i : Fin (nx k), xSample k i r * xSample k i c) -
        μ c * ((nx k : ℝ) * sampleGroupMeanX xSample k r) -
        μ r * ((nx k : ℝ) * sampleGroupMeanX xSample k c) + (nx k : ℝ) * (μ r * μ c) := by
    rcases Nat.eq_zero_or_pos (nx k) with hn0 | hnk
    · simp [hn0]
    · rw [sampleGroupCovX_apply, mul_sub,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hnk.ne')]; ring
  have hsum : (∑ k : Fin K, cohortWeights nx k * sampleGroupCovX xSample k r c) +
      ∑ k : Fin K, cohortWeights nx k *
        (sampleGroupMeanX xSample k r - μ r) * (sampleGroupMeanX xSample k c - μ c) =
      (totalObs nx : ℝ)⁻¹ * ∑ k : Fin K, ((nx k : ℝ) * sampleGroupCovX xSample k r c +
        (nx k : ℝ) * (sampleGroupMeanX xSample k r - μ r) *
          (sampleGroupMeanX xSample k c - μ c)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [cohortWeights_apply, div_eq_inv_mul]; ring
  rw [hsum]; simp_rw [hk_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← Nat.cast_sum, ← totalObs_apply, mul_add, mul_sub]
  have hmean_coord (a : Fin d) :
      (totalObs nx : ℝ)⁻¹ * ∑ k : Fin K, (nx k : ℝ) * sampleGroupMeanX xSample k a = μ a := by
    rw [show μ = (totalObs nx : ℝ)⁻¹ • ∑ k : Fin K, (nx k : ℝ) • sampleGroupMeanX xSample k from
        pooledSampleMeanX_def xSample, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp [smul_eq_mul]
  have htot : (totalObs nx : ℝ)⁻¹ * ((totalObs nx : ℝ) * (μ r * μ c)) = μ r * μ c :=
    inv_mul_cancel_left₀ hN _
  rw [pooledSampleCovX_apply,
    show (totalObs nx : ℝ)⁻¹ * (μ c * ∑ k : Fin K, (nx k : ℝ) * sampleGroupMeanX xSample k r) =
      μ c * ((totalObs nx : ℝ)⁻¹ *
        ∑ k : Fin K, (nx k : ℝ) * sampleGroupMeanX xSample k r) by ring,
    show (totalObs nx : ℝ)⁻¹ * (μ r * ∑ k : Fin K, (nx k : ℝ) * sampleGroupMeanX xSample k c) =
      μ r * ((totalObs nx : ℝ)⁻¹ *
        ∑ k : Fin K, (nx k : ℝ) * sampleGroupMeanX xSample k c) by ring,
    hmean_coord r, hmean_coord c, htot]
  change (totalObs nx : ℝ)⁻¹ * ∑ k : Fin K, ∑ i : Fin (nx k), xSample k i r * xSample k i c -
      μ r * μ c = _; ring

/-- Weighted population variance formed from within-group variances `σYSq` and group means `μY`
under arbitrary weights `q : Fin K → ℝ`. -/
noncomputable def weightedPopVarY {K : ℕ} (q μY σYSq : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, q k * σYSq k) + ∑ k : Fin K, q k * (μY k - weightedMean1D q μY) ^ 2

/-- Defining formula for `weightedPopVarY`. -/
lemma weightedPopVarY_def {K : ℕ} (q μY σYSq : Fin K → ℝ) : weightedPopVarY q μY σYSq =
    (∑ k : Fin K, q k * σYSq k) + ∑ k : Fin K, q k * (μY k - weightedMean1D q μY) ^ 2 := by rfl

/-- Evaluation formula for `weightedPopVarY`. -/
@[simp]
lemma weightedPopVarY_apply {K : ℕ} (q μY σYSq : Fin K → ℝ) : weightedPopVarY q μY σYSq =
    (∑ k : Fin K, q k * σYSq k) + ∑ k : Fin K, q k * (μY k - weightedMean1D q μY) ^ 2 := by rfl

/-- Weighted population covariance matrix formed from within-group covariances `ΓX` and group
means `μX` under arbitrary weights `q : Fin K → ℝ`. -/
noncomputable def weightedPopCovX {d K : ℕ} (q : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r c ↦ (∑ k : Fin K, q k * ΓX k r c) +
    ∑ k : Fin K, q k * (μX k r - (∑ j : Fin K, q j • μX j) r) *
      (μX k c - (∑ j : Fin K, q j • μX j) c)

/-- Defining formula for `weightedPopCovX`. -/
lemma weightedPopCovX_def {d K : ℕ} (q : Fin K → ℝ) (μX : Fin K → EuclideanSpace ℝ (Fin d))
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) :
    weightedPopCovX q μX ΓX = Matrix.of fun r c ↦ (∑ k : Fin K, q k * ΓX k r c) +
      ∑ k : Fin K, q k * (μX k r - (∑ j : Fin K, q j • μX j) r) *
        (μX k c - (∑ j : Fin K, q j • μX j) c) := by rfl

/-- Entrywise evaluation formula for `weightedPopCovX`. -/
@[simp]
lemma weightedPopCovX_apply {d K : ℕ} (q : Fin K → ℝ) (μX : Fin K → EuclideanSpace ℝ (Fin d))
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) (r c : Fin d) :
    weightedPopCovX q μX ΓX r c = (∑ k : Fin K, q k * ΓX k r c) +
      ∑ k : Fin K, q k * (μX k r - (∑ j : Fin K, q j • μX j) r) *
        (μX k c - (∑ j : Fin K, q j • μX j) c) := by rfl

/-- `pooledSampleVarY` equals `weightedPopVarY` evaluated at `cohortWeights ny` whenever
`0 < totalObs ny`. -/
theorem pooledSampleVarY_eq_weightedPopVarY {K : ℕ} {ny : Fin K → ℕ} (hpos : 0 < totalObs ny)
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) :
    pooledSampleVarY ySample = weightedPopVarY (cohortWeights ny)
      (sampleGroupMeanY ySample) (sampleGroupVarY ySample) := by
  rw [pooledSampleVarY_eq_sum_cohortWeights hpos, weightedPopVarY_apply, weightedMean1D_apply,
    ← pooledSampleMeanY_eq_sum_cohortWeights]

/-- `pooledSampleCovX` equals `weightedPopCovX` evaluated at `cohortWeights nx` whenever
`0 < totalObs nx`. -/
theorem pooledSampleCovX_eq_weightedPopCovX {d K : ℕ} {nx : Fin K → ℕ} (hpos : 0 < totalObs nx)
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) :
    pooledSampleCovX xSample = weightedPopCovX (cohortWeights nx)
      (sampleGroupMeanX xSample) (sampleGroupCovX xSample) := by
  ext r c; rw [pooledSampleCovX_eq_sum_cohortWeights hpos, weightedPopCovX_apply,
    ← pooledSampleMeanX_eq_sum_cohortWeights]

/-- Deterministic weighted-population cancellation identity: for ANY weights `q : Fin K → ℝ`
summing to `1`, plugging `weightedPopVarY` and `weightedPopCovX` of the true conditional moments
into `sigmaSqFromMoments` cancels the between-group variance and recovers `Var[ε; P]`. -/
theorem sigmaSqFromMoments_weightedPop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P) {q : Fin K → ℝ}
    (hq : ∑ k : Fin K, q k = 1) :
    sigmaSqFromMoments (weightedPopVarY q (condMeanY P Y G) (condVarY P Y G))
        (weightedPopCovX q (condMeanX P X G) (condCovX P X G)) β = Var[ε; P] := by
  let μX := condMeanX P X G; let μY := condMeanY P Y G; let ΓX := condCovX P X G
  let μX_bar := ∑ j : Fin K, q j • μX j; let b := slopeVec β
  have hμY_eq (k : Fin K) : μY k = β 0 + ⟪b, μX k⟫_ℝ :=
    condMeanY_eq h (hX.integrable one_le_two) k
  have hmean_eq : weightedMean1D q μY = β 0 + ⟪b, μX_bar⟫_ℝ := by
    rw [weightedMean1D_apply]
    simp_rw [hμY_eq, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hq, one_mul,
      ← real_inner_smul_right, ← inner_sum]; rfl
  have hswap (f : Fin K → Fin d → Fin d → ℝ) :
      (∑ k : Fin K, ∑ r : Fin d, ∑ c : Fin d, b r * b c * f k r c) =
        ∑ r : Fin d, ∑ c : Fin d, b r * b c * ∑ k : Fin K, f k r c := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ ↦ (Finset.mul_sum _ _ _).symm
  have hwithin : ∑ k : Fin K, q k * condVarY P Y G k =
      Var[ε; P] + ∑ r : Fin d, ∑ c : Fin d, b r * b c * ∑ k : Fin K, q k * ΓX k r c := by
    have hterm (k : Fin K) : q k * condVarY P Y G k =
        q k * Var[ε; P] + ∑ r : Fin d, ∑ c : Fin d, b r * b c * (q k * ΓX k r c) := by
      rw [condVarY_eq h hX k, mul_add, quadFormSymm_eq_sum, Finset.mul_sum]
      simp_rw [Finset.mul_sum, mul_left_comm (q k)]; rfl
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hq, one_mul, hswap]
  have hbetween : ∑ k : Fin K, q k * (μY k - weightedMean1D q μY) ^ 2 =
      ∑ r : Fin d, ∑ c : Fin d,
        b r * b c * ∑ k : Fin K, q k * (μX k r - μX_bar r) * (μX k c - μX_bar c) := by
    have hterm (k : Fin K) : q k * (μY k - weightedMean1D q μY) ^ 2 = ∑ r : Fin d, ∑ c : Fin d,
        b r * b c * (q k * (μX k r - μX_bar r) * (μX k c - μX_bar c)) := by
      rw [show μY k - weightedMean1D q μY = ⟪b, μX k - μX_bar⟫_ℝ by
          rw [hμY_eq k, hmean_eq, inner_sub_right]; ring,
        PiLp.inner_apply, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    simp_rw [hterm, hswap]
  have hquad_pop : quadFormSymm (weightedPopCovX q μX ΓX) b =
      (∑ r : Fin d, ∑ c : Fin d, b r * b c * ∑ k : Fin K, q k * ΓX k r c) +
        ∑ r : Fin d, ∑ c : Fin d,
          b r * b c * ∑ k : Fin K, q k * (μX k r - μX_bar r) * (μX k c - μX_bar c) := by
    rw [quadFormSymm_eq_sum]
    simp_rw [weightedPopCovX_apply, mul_add, Finset.sum_add_distrib]; rfl
  rw [sigmaSqFromMoments_apply, weightedPopVarY_apply]
  change (∑ k : Fin K, q k * condVarY P Y G k) +
      ∑ k : Fin K, q k * (μY k - weightedMean1D q μY) ^ 2 -
      quadFormSymm (weightedPopCovX q μX ΓX) b = Var[ε; P]
  rw [hwithin, hbetween, hquad_pop]; ring

end FiniteSampleIdentitiesAndPooledDecompositions

section StrongAndWeakLawsOfLargeNumbers

private lemma prefixX_group {Ωs : Type*} {d K : ℕ}
    (Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)) (nx : Fin K → ℕ) (ω : Ωs) (k : Fin K) :
    prefixX Xs nx ω k = fun i ↦ Xs k i.1 ω := by ext i; rw [prefixX_apply]

private lemma prefixY_group {Ωs : Type*} {K : ℕ}
    (Ys : Fin K → ℕ → Ωs → ℝ) (ny : Fin K → ℕ) (ω : Ωs) (k : Fin K) :
    prefixY Ys ny ω k = fun i ↦ Ys k i.1 ω := by ext i; rw [prefixY_apply]

private lemma finiteMean_fin_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b : ℕ} (h : a = b) (f : ℕ → E) :
    TauCeti.finiteMean ℝ (fun i : Fin a ↦ f i.1) =
      TauCeti.finiteMean ℝ (fun i : Fin b ↦ f i.1) := by
  subst h; rfl

private lemma covMatrix_empiricalMeasureOfFintype_fin_eq {ι : Type*} {a b : ℕ}
    [ha : Nonempty (Fin a)] [hb : Nonempty (Fin b)] (h : a = b) (f : ℕ → EuclideanSpace ℝ ι) :
    TauCeti.covMatrix
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin a ↦ f i.1) :
          Measure (EuclideanSpace ℝ ι)) =
      TauCeti.covMatrix
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin b ↦ f i.1) :
          Measure (EuclideanSpace ℝ ι)) := by
  subst h; rw [Subsingleton.elim ha hb]

/-- `minSampleSize nx ny` bounds `nx k` from below for every `k : Fin K`. -/
theorem minSampleSize_le_nx {K : ℕ} [NeZero K] (nx ny : Fin K → ℕ) (k : Fin K) :
    minSampleSize nx ny ≤ nx k := by
  rw [minSampleSize_def]; exact (min_le_left _ _).trans (Finset.inf'_le nx (Finset.mem_univ k))

/-- `minSampleSize nx ny` bounds `ny k` from below for every `k : Fin K`. -/
theorem minSampleSize_le_ny {K : ℕ} [NeZero K] (nx ny : Fin K → ℕ) (k : Fin K) :
    minSampleSize nx ny ≤ ny k := by
  rw [minSampleSize_def]; exact (min_le_right _ _).trans (Finset.inf'_le ny (Finset.mem_univ k))

/-- Divergence of `minSampleSize (nx m) (ny m)` to `+∞` implies divergence of `nx m k` and
`ny m k` to `+∞` in every group `k : Fin K`. -/
theorem tendsto_of_tendsto_minSampleSize {K : ℕ} [NeZero K] {nx ny : ℕ → Fin K → ℕ}
    (hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop) :
    (∀ k : Fin K, Tendsto (fun m ↦ nx m k) atTop atTop) ∧
      (∀ k : Fin K, Tendsto (fun m ↦ ny m k) atTop atTop) :=
  ⟨fun k ↦ tendsto_atTop_mono (fun m ↦ minSampleSize_le_nx (nx m) (ny m) k) hmin,
    fun k ↦ tendsto_atTop_mono (fun m ↦ minSampleSize_le_ny (nx m) (ny m) k) hmin⟩

/-- Under a grouped linear regression model, integrability of `X` implies integrability of `Y`. -/
theorem integrable_Y {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K} {ε : Ω → ℝ}
    {β : EuclideanSpace ℝ (Fin (d + 1))} (h : IsGroupedLinearModel P X Y G ε β)
    (hX : Integrable X P) : Integrable Y P := by
  obtain ⟨_, _, _, _, hε_Lp, _, _, _, hY_model⟩ := isGroupedLinearModel_iff.mp h
  exact (((integrable_const (β 0)).add ((innerSL ℝ (slopeVec β)).integrable_comp hX)).add
    (hε_Lp.integrable one_le_two)).congr (Filter.Eventually.of_forall fun ω ↦ (hY_model ω).symm)

private lemma ae_tendsto_cohort_finiteMean {Ωs α E : Type*} [MeasurableSpace Ωs]
    [MeasurableSpace α] {Ps : Measure Ωs} {μ₀ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {Z : ℕ → Ωs → α} {f : α → E}
    (hz_meas : ∀ i, Measurable (Z i)) (hf_meas : Measurable f) (hindep : iIndepFun Z Ps)
    (hlaw : ∀ i, HasLaw (Z i) μ₀ Ps) (hf_int : Integrable f μ₀) {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) :
    ∀ᵐ ω ∂Ps, Tendsto (fun m ↦ TauCeti.finiteMean ℝ (fun i : Fin (n m) ↦ f (Z i.1 ω)))
      atTop (𝓝 (∫ z, f z ∂μ₀)) := by
  have hident (i : ℕ) : IdentDistrib (fun ω ↦ f (Z i ω)) (fun ω ↦ f (Z 0 ω)) Ps Ps :=
    ⟨(hf_meas.comp (hz_meas i)).aemeasurable, (hf_meas.comp (hz_meas 0)).aemeasurable, by
      change Ps.map (f ∘ Z i) = Ps.map (f ∘ Z 0)
      rw [← Measure.map_map hf_meas (hz_meas i), ← Measure.map_map hf_meas (hz_meas 0),
        (hlaw i).map_eq, (hlaw 0).map_eq]⟩
  filter_upwards [ae_tendsto_finiteMean
    ((integrable_map_measure hf_meas.aestronglyMeasurable (hlaw 0).aemeasurable).mp
      ((hlaw 0).map_eq ▸ hf_int))
    (fun i j hij ↦ (hindep.indepFun hij).comp hf_meas hf_meas) hident] with ω hω
  dsimp only [Function.comp_apply] at hω
  rw [← integral_map (hlaw 0).aemeasurable hf_meas.aestronglyMeasurable, (hlaw 0).map_eq] at hω
  refine (hω.comp ((tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun (m : ℕ) hm ↦ by omega⟩ :
    Tendsto (fun m : ℕ ↦ m - 1) atTop atTop).comp hn)).congr' ?_
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with m hm
  exact finiteMean_fin_eq (Nat.sub_add_cancel hm) (fun i ↦ f (Z i ω))

private lemma ae_tendsto_cond_id {Ω Ωs E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} {Ps : Measure Ωs} {K : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {Z : Ω → E} {G : Ω → Fin K}
    {Zs : Fin K → ℕ → Ωs → E} (hZ : Measurable Z) (hZ_int : Integrable Z P)
    (hG_pos : ∀ k, P (G ⁻¹' {k}) ≠ 0) (hZs_m : ∀ k i, Measurable (Zs k i))
    (hZs_i : ∀ k, iIndepFun (Zs k) Ps) (hZs_l : ∀ k i, HasLaw (Zs k i) ((P[|G ⁻¹' {k}]).map Z) Ps)
    {n : ℕ → Fin K → ℕ} (hn : ∀ k, Tendsto (fun m ↦ n m k) atTop atTop) :
    ∀ᵐ ω ∂Ps, ∀ k : Fin K,
      Tendsto (fun m ↦ TauCeti.finiteMean ℝ fun i : Fin (n m k) ↦ Zs k i.1 ω)
        atTop (𝓝 (∫ ω', Z ω' ∂(P[|G ⁻¹' {k}]))) := by
  rw [ae_all_iff]; intro k
  have hint_eq : ∫ z : E, z ∂((P[|G ⁻¹' {k}]).map Z) = ∫ ω', Z ω' ∂(P[|G ⁻¹' {k}]) :=
    integral_map hZ.aemeasurable aestronglyMeasurable_id
  filter_upwards [ae_tendsto_cohort_finiteMean (hZs_m k) measurable_id (hZs_i k) (hZs_l k)
    ((integrable_map_measure aestronglyMeasurable_id hZ.aemeasurable).mpr
      (hZ_int.restrict.smul_measure (ENNReal.inv_ne_top.mpr (hG_pos k)))) (hn k)] with ω hω
  simpa only [hint_eq, id_eq] using hω

/-- Strong consistency of `sampleGroupMeanX` along any cohort size sequence with
`minSampleSize → ∞`. -/
theorem ae_tendsto_sampleGroupMeanX {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} {Ps : Measure Ωs}
    {d K : ℕ} [NeZero K] {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : Integrable X P)
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {nx ny : ℕ → Fin K → ℕ}
    (hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop) :
    ∀ᵐ ω ∂Ps, Tendsto (fun m ↦ sampleGroupMeanX (prefixX Xs (nx m) ω))
      atTop (𝓝 (condMeanX P X G)) := by
  obtain ⟨hX_meas, _, _, _, _, _, _, hG_pos, _⟩ := isGroupedLinearModel_iff.mp h
  have hs := isTwoCohortSample_def P Ps X Y G Xs Ys ▸ hsamp
  filter_upwards [ae_tendsto_cond_id hX_meas hX hG_pos hs.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1
    (tendsto_of_tendsto_minSampleSize hmin).1] with ω hω
  exact tendsto_pi_nhds.mpr fun k ↦ by
    simpa only [sampleGroupMeanX_eq_finiteMean, prefixX_group, condMeanX_apply] using hω k

/-- Consistency in probability of `sampleGroupMeanX` along any cohort size sequence with
`minSampleSize → ∞`. -/
theorem tendstoInMeasure_sampleGroupMeanX {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} [NeZero K] {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : Integrable X P)
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {nx ny : ℕ → Fin K → ℕ}
    (hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop) :
    TendstoInMeasure Ps (fun m ω ↦ sampleGroupMeanX (prefixX Xs (nx m) ω))
      atTop (fun _ ↦ condMeanX P X G) :=
  tendstoInMeasure_of_tendsto_ae (fun m ↦ (measurable_sampleGroupMeanX_prefix
    (isTwoCohortSample_def P Ps X Y G Xs Ys ▸ hsamp).1 (nx m)).aestronglyMeasurable)
    (ae_tendsto_sampleGroupMeanX h hX hsamp hmin)

/-- Strong consistency of `sampleGroupMeanY` along any cohort size sequence with
`minSampleSize → ∞`. -/
theorem ae_tendsto_sampleGroupMeanY {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs}
    {d K : ℕ} [NeZero K] {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : Integrable X P)
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {nx ny : ℕ → Fin K → ℕ}
    (hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop) :
    ∀ᵐ ω ∂Ps, Tendsto (fun m ↦ sampleGroupMeanY (prefixY Ys (ny m) ω))
      atTop (𝓝 (condMeanY P Y G)) := by
  obtain ⟨_, hY_meas, _, _, _, _, _, hG_pos, _⟩ := isGroupedLinearModel_iff.mp h
  have hs := isTwoCohortSample_def P Ps X Y G Xs Ys ▸ hsamp
  filter_upwards [ae_tendsto_cond_id hY_meas (integrable_Y h hX) hG_pos hs.2.1 hs.2.2.2.2.2.2.1
    hs.2.2.2.2.2.2.2.2 (tendsto_of_tendsto_minSampleSize hmin).2] with ω hω
  exact tendsto_pi_nhds.mpr fun k ↦ by
    simpa only [sampleGroupMeanY_eq_finiteMean, prefixY_group, condMeanY_apply] using hω k

/-- Consistency in probability of `sampleGroupMeanY` along any cohort size sequence with
`minSampleSize → ∞`. -/
theorem tendstoInMeasure_sampleGroupMeanY {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} [NeZero K] {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : Integrable X P)
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {nx ny : ℕ → Fin K → ℕ}
    (hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop) :
    TendstoInMeasure Ps (fun m ω ↦ sampleGroupMeanY (prefixY Ys (ny m) ω))
      atTop (fun _ ↦ condMeanY P Y G) :=
  tendstoInMeasure_of_tendsto_ae (fun m ↦ (measurable_sampleGroupMeanY_prefix
    (isTwoCohortSample_def P Ps X Y G Xs Ys ▸ hsamp).2.1 (ny m)).aestronglyMeasurable)
    (ae_tendsto_sampleGroupMeanY h hX hsamp hmin)

/-- Strong consistency of `sampleGroupVarY` along any cohort size sequence with
`minSampleSize → ∞`. -/
theorem ae_tendsto_sampleGroupVarY {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs}
    {d K : ℕ} [NeZero K] {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {nx ny : ℕ → Fin K → ℕ}
    (hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop) :
    ∀ᵐ ω ∂Ps, Tendsto (fun m ↦ sampleGroupVarY (prefixY Ys (ny m) ω))
      atTop (𝓝 (condVarY P Y G)) := by
  obtain ⟨_, hY_meas, _, _, _, _, _, _, _⟩ := isGroupedLinearModel_iff.mp h
  have hs := isTwoCohortSample_def P Ps X Y G Xs Ys ▸ hsamp
  have hsq : ∀ᵐ ω ∂Ps, ∀ k : Fin K,
      Tendsto (fun m ↦ TauCeti.finiteMean ℝ (fun i : Fin (ny m k) ↦ (Ys k i.1 ω) ^ 2))
        atTop (𝓝 (∫ z : ℝ, z ^ 2 ∂((P[|G ⁻¹' {k}]).map Y))) := by
    rw [ae_all_iff]; intro k
    exact ae_tendsto_cohort_finiteMean (hs.2.1 k) (continuous_pow 2).measurable
      (hs.2.2.2.2.2.2.1 k) (hs.2.2.2.2.2.2.2.2 k)
      ((memLp_map_measure_iff aestronglyMeasurable_id hY_meas.aemeasurable).mpr
        (memLp_Y_cond h hX k)).integrable_sq ((tendsto_of_tendsto_minSampleSize hmin).2 k)
  filter_upwards [ae_tendsto_sampleGroupMeanY h (hX.integrable one_le_two) hsamp hmin, hsq] with
    ω hω_mean hω_sq
  refine tendsto_pi_nhds.mpr fun k ↦ ?_
  have hprob : IsProbabilityMeasure (P[|G ⁻¹' {k}]) := isProbabilityMeasure_cond_group h k
  rw [condVarY_apply, variance_eq_sub (memLp_Y_cond h hX k), ← condMeanY_apply (Y := Y)]
  dsimp only [Pi.pow_apply]
  rw [← integral_map hY_meas.aemeasurable (continuous_pow 2).measurable.aestronglyMeasurable]
  simp_rw [sampleGroupVarY_apply]
  exact ((hω_sq k).congr fun m ↦ by
      simp [TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul, prefixY_apply]).sub
    ((tendsto_pi_nhds.mp hω_mean k).pow 2)

/-- Consistency in probability of `sampleGroupVarY` along any cohort size sequence with
`minSampleSize → ∞`. -/
theorem tendstoInMeasure_sampleGroupVarY {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} [NeZero K] {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {nx ny : ℕ → Fin K → ℕ}
    (hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop) :
    TendstoInMeasure Ps (fun m ω ↦ sampleGroupVarY (prefixY Ys (ny m) ω))
      atTop (fun _ ↦ condVarY P Y G) :=
  tendstoInMeasure_of_tendsto_ae (fun m ↦ (measurable_sampleGroupVarY_prefix
    (isTwoCohortSample_def P Ps X Y G Xs Ys ▸ hsamp).2.1 (ny m)).aestronglyMeasurable)
    (ae_tendsto_sampleGroupVarY h hX hsamp hmin)

/-- Strong consistency of `sampleGroupStdY` along any cohort size sequence with
`minSampleSize → ∞`. -/
theorem ae_tendsto_sampleGroupStdY {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs}
    {d K : ℕ} [NeZero K] {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {nx ny : ℕ → Fin K → ℕ}
    (hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop) :
    ∀ᵐ ω ∂Ps, Tendsto (fun m ↦ sampleGroupStdY (prefixY Ys (ny m) ω))
      atTop (𝓝 (condStdY P Y G)) := by
  filter_upwards [ae_tendsto_sampleGroupVarY h hX hsamp hmin] with ω hω
  exact tendsto_pi_nhds.mpr fun k ↦ by
    rw [condStdY_apply]; simp_rw [sampleGroupStdY_apply]; exact (tendsto_pi_nhds.mp hω k).sqrt

/-- Consistency in probability of `sampleGroupStdY` along any cohort size sequence with
`minSampleSize → ∞`. -/
theorem tendstoInMeasure_sampleGroupStdY {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} [NeZero K] {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {nx ny : ℕ → Fin K → ℕ}
    (hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop) :
    TendstoInMeasure Ps (fun m ω ↦ sampleGroupStdY (prefixY Ys (ny m) ω))
      atTop (fun _ ↦ condStdY P Y G) :=
  tendstoInMeasure_of_tendsto_ae (fun m ↦ (measurable_sampleGroupStdY_prefix
    (isTwoCohortSample_def P Ps X Y G Xs Ys ▸ hsamp).2.1 (ny m)).aestronglyMeasurable)
    (ae_tendsto_sampleGroupStdY h hX hsamp hmin)

/-- Strong consistency of `sampleGroupCovX` along any cohort size sequence with
`minSampleSize → ∞`. -/
theorem ae_tendsto_sampleGroupCovX {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} [NeZero K] {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {nx ny : ℕ → Fin K → ℕ}
    (hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop) :
    ∀ᵐ ω ∂Ps, Tendsto (fun m ↦ sampleGroupCovX (prefixX Xs (nx m) ω))
      atTop (𝓝 (condCovX P X G)) := by
  obtain ⟨hX_meas, _, _, _, _, _, _, _, _⟩ := isGroupedLinearModel_iff.mp h
  have hnx := (tendsto_of_tendsto_minSampleSize hmin).1
  have hs := isTwoCohortSample_def P Ps X Y G Xs Ys ▸ hsamp
  have hae : ∀ᵐ ω ∂Ps, ∀ k : Fin K,
      Tendsto (fun m ↦ sampleGroupCovX (prefixX Xs (nx m) ω) k) atTop (𝓝 (condCovX P X G k)) := by
    rw [ae_all_iff]; intro k
    have hlaw := hs.2.2.2.2.2.2.2.1 k
    have hLp_Xs : MemLp (Xs k 0) 2 Ps :=
      (memLp_map_measure_iff aestronglyMeasurable_id (hlaw 0).aemeasurable).mp
        ((hlaw 0).map_eq ▸ (memLp_map_measure_iff aestronglyMeasurable_id
          hX_meas.aemeasurable).mpr (memLp_X_cond h hX k))
    filter_upwards [ae_tendsto_covMatrix_empiricalMeasureOfFintype hLp_Xs
      (fun i j hij ↦ (hs.2.2.2.2.2.1 k).indepFun hij)
      (fun i ↦ ⟨(hlaw i).aemeasurable, (hlaw 0).aemeasurable,
        (hlaw i).map_eq.trans (hlaw 0).map_eq.symm⟩)] with ω hω
    rw [condCovX_apply, ← (hlaw 0).map_eq]
    refine (hω.comp ((tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun (m : ℕ) hm ↦ by omega⟩ :
      Tendsto (fun m : ℕ ↦ m - 1) atTop atTop).comp (hnx k))).congr' ?_
    filter_upwards [(hnx k).eventually (eventually_ge_atTop 1)] with m hm
    rw [sampleGroupCovX_eq_covMatrix_empiricalFiniteMeasure, prefixX_group]
    have : Nonempty (Fin (nx m k)) := ⟨⟨0, hm⟩⟩
    have heq :
        (TauCeti.Probability.empiricalFiniteMeasure (fun i : Fin (nx m k) ↦ Xs k i.1 ω) :
          Measure (EuclideanSpace ℝ (Fin d))) =
        TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (nx m k) ↦ Xs k i.1 ω) := by
      rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure,
        TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
    rw [heq]
    exact covMatrix_empiricalMeasureOfFintype_fin_eq (Nat.sub_add_cancel hm)
      (fun i ↦ Xs k i ω)
  filter_upwards [hae] with ω hω; exact tendsto_pi_nhds.mpr hω

/-- Entrywise consistency in probability of `sampleGroupCovX` along any cohort size sequence with
`minSampleSize → ∞`. -/
theorem tendstoInMeasure_sampleGroupCovX {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} [NeZero K] {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {nx ny : ℕ → Fin K → ℕ}
    (hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop)
    (k : Fin K) (r c : Fin d) :
    TendstoInMeasure Ps (fun m ω ↦ sampleGroupCovX (prefixX Xs (nx m) ω) k r c)
      atTop (fun _ ↦ condCovX P X G k r c) :=
  tendstoInMeasure_of_tendsto_ae (fun m ↦ (((measurable_pi_apply k).comp
    (measurable_sampleGroupCovX_prefix (isTwoCohortSample_def P Ps X Y G Xs Ys ▸ hsamp).1
      (nx m))).eval_matrix).aestronglyMeasurable) (by
    filter_upwards [ae_tendsto_sampleGroupCovX h hX hsamp hmin] with ω hω
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hω k) r) c)

end StrongAndWeakLawsOfLargeNumbers

section TwoCohortAsymptoticNormality

private lemma isProbabilityMeasure_of_hasLaw_map {Ω Ωs α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ωs] [MeasurableSpace α] {P₀ : Measure Ω} {Ps : Measure Ωs}
    [IsProbabilityMeasure Ps] {Z : Ω → α} {Z₀ : Ωs → α} (hZ : Measurable Z)
    (hZ₀ : Measurable Z₀) (hlaw : HasLaw Z₀ (P₀.map Z) Ps) : IsProbabilityMeasure P₀ := ⟨by
  have h1 := congrArg (· Set.univ) hlaw.map_eq.symm
  rw [Measure.map_apply hZ MeasurableSet.univ, Measure.map_apply hZ₀ MeasurableSet.univ,
    Set.preimage_univ, Set.preimage_univ] at h1
  exact h1.trans measure_univ⟩

/-- Packs group covariate means `μX : Fin K → EuclideanSpace ℝ (Fin d)` and response means
`μY : Fin K → ℝ` into a single vector in `EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ Fin K)`. -/
noncomputable def packGroupMeans {d K : ℕ} (μX : Fin K → EuclideanSpace ℝ (Fin d))
    (μY : Fin K → ℝ) : EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ Fin K) :=
  WithLp.toLp 2 (Sum.elim (fun p : Σ _ : Fin K, Fin d ↦ μX p.1 p.2) μY)

/-- Defining formula for `packGroupMeans`. -/
lemma packGroupMeans_def {d K : ℕ} (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY : Fin K → ℝ) :
    packGroupMeans μX μY =
      WithLp.toLp 2 (Sum.elim (fun p : Σ _ : Fin K, Fin d ↦ μX p.1 p.2) μY) := by rfl

/-- Evaluation of `packGroupMeans` on the left block `Sum.inl ⟨k, j⟩`. -/
@[simp]
lemma packGroupMeans_inl {d K : ℕ} (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY : Fin K → ℝ)
    (p : Σ _ : Fin K, Fin d) : packGroupMeans μX μY (Sum.inl p) = μX p.1 p.2 := by rfl

/-- Evaluation of `packGroupMeans` on the right block `Sum.inr k`. -/
@[simp]
lemma packGroupMeans_inr {d K : ℕ} (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY : Fin K → ℝ)
    (k : Fin K) : packGroupMeans μX μY (Sum.inr k) = μY k := by rfl

/-- Additivity of `packGroupMeans`. -/
@[simp]
lemma packGroupMeans_add {d K : ℕ} (μX₁ μX₂ : Fin K → EuclideanSpace ℝ (Fin d))
    (μY₁ μY₂ : Fin K → ℝ) : packGroupMeans (μX₁ + μX₂) (μY₁ + μY₂) =
      packGroupMeans μX₁ μY₁ + packGroupMeans μX₂ μY₂ := by ext (⟨k, j⟩ | k) <;> simp

/-- Subtractivity of `packGroupMeans`. -/
@[simp]
lemma packGroupMeans_sub {d K : ℕ} (μX₁ μX₂ : Fin K → EuclideanSpace ℝ (Fin d))
    (μY₁ μY₂ : Fin K → ℝ) : packGroupMeans (μX₁ - μX₂) (μY₁ - μY₂) =
      packGroupMeans μX₁ μY₁ - packGroupMeans μX₂ μY₂ := by ext (⟨k, j⟩ | k) <;> simp

/-- Scalar homogeneity of `packGroupMeans`. -/
@[simp]
lemma packGroupMeans_smul {d K : ℕ} (c : ℝ) (μX : Fin K → EuclideanSpace ℝ (Fin d))
    (μY : Fin K → ℝ) : packGroupMeans (c • μX) (c • μY) = c • packGroupMeans μX μY := by
  ext (⟨k, j⟩ | k) <;> simp [smul_eq_mul]

/-- Continuity of `packGroupMeans` in the product `(μX, μY)`. -/
theorem continuous_packGroupMeans {d K : ℕ} :
    Continuous (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦
      packGroupMeans p.1 p.2) := by
  simp_rw [packGroupMeans_def]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s ↦ ?_)
  rcases s with ⟨k, j⟩ | k
  · exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      ((continuous_apply k).comp continuous_fst)
  · exact (continuous_apply k).comp continuous_snd

/-- Continuous linear equivalence between `(Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ)` and
`EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ Fin K)` induced by `packGroupMeans`. -/
noncomputable def packGroupMeansCLE (d K : ℕ) :
    ((Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ)) ≃L[ℝ]
      EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ Fin K) where
  toFun p := packGroupMeans p.1 p.2
  invFun z := (fun k ↦ WithLp.toLp 2 fun j ↦ z (Sum.inl ⟨k, j⟩), fun k ↦ z (Sum.inr k))
  left_inv p := by ext k j <;> simp
  right_inv z := by ext (⟨k, j⟩ | k) <;> simp
  map_add' p q := by ext (⟨k, j⟩ | k) <;> simp
  map_smul' c p := by ext (⟨k, j⟩ | k) <;> simp [smul_eq_mul]
  continuous_toFun := continuous_packGroupMeans
  continuous_invFun := Continuous.prodMk
    (continuous_pi fun k ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl ⟨k, j⟩ : (Σ _ : Fin K, Fin d) ⊕ Fin K)).continuous))
    (continuous_pi fun k ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr k : (Σ _ : Fin K, Fin d) ⊕ Fin K)).continuous)

/-- Forward evaluation of `packGroupMeansCLE`. -/
@[simp]
lemma packGroupMeansCLE_apply {d K : ℕ} (p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ)) :
    packGroupMeansCLE d K p = packGroupMeans p.1 p.2 := by rfl

/-- Inverse evaluation of `packGroupMeansCLE`. -/
@[simp]
lemma packGroupMeansCLE_symm_apply {d K : ℕ}
    (z : EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ Fin K)) :
    (packGroupMeansCLE d K).symm z =
      (fun k ↦ WithLp.toLp 2 fun j ↦ z (Sum.inl ⟨k, j⟩), fun k ↦ z (Sum.inr k)) := by rfl

/-- Joint asymptotic covariance matrix $\boldsymbol{\Gamma}_\mu$ of the packed group means
$(\widehat{\boldsymbol{\mu}}_X^1, \dots, \widehat{\boldsymbol{\mu}}_X^K,
\widehat{\mu}_Y^1, \dots, \widehat{\mu}_Y^K)$. -/
noncomputable def jointMeanCovMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d K : ℕ} (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K) :
    Matrix ((Σ _ : Fin K, Fin d) ⊕ Fin K) ((Σ _ : Fin K, Fin d) ⊕ Fin K) ℝ :=
  Matrix.fromBlocks (Matrix.blockDiagonal' (condCovX P X G)) 0 0
    (Matrix.diagonal (condVarY P Y G))

/-- Defining formula for `jointMeanCovMatrix`. -/
lemma jointMeanCovMatrix_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K) :
    jointMeanCovMatrix P X Y G = Matrix.fromBlocks
      (Matrix.blockDiagonal' (condCovX P X G)) 0 0 (Matrix.diagonal (condVarY P Y G)) := by rfl

/-- Upper-left block entry of `jointMeanCovMatrix`. -/
@[simp]
lemma jointMeanCovMatrix_inl_inl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K)
    (p q : Σ _ : Fin K, Fin d) :
    jointMeanCovMatrix P X Y G (Sum.inl p) (Sum.inl q) =
      if p.1 = q.1 then condCovX P X G p.1 p.2 q.2 else 0 := by
  rw [jointMeanCovMatrix_def, Matrix.fromBlocks_apply₁₁]
  rcases p with ⟨k₁, i₁⟩; rcases q with ⟨k₂, i₂⟩
  by_cases hk : k₁ = k₂
  · subst hk; simp [Matrix.blockDiagonal'_apply]
  · simp [Matrix.blockDiagonal'_apply, hk]

/-- Upper-right block entry of `jointMeanCovMatrix` vanishes. -/
@[simp]
lemma jointMeanCovMatrix_inl_inr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K)
    (p : Σ _ : Fin K, Fin d) (k : Fin K) :
    jointMeanCovMatrix P X Y G (Sum.inl p) (Sum.inr k) = 0 := by simp [jointMeanCovMatrix_def]

/-- Lower-left block entry of `jointMeanCovMatrix` vanishes. -/
@[simp]
lemma jointMeanCovMatrix_inr_inl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K)
    (k : Fin K) (p : Σ _ : Fin K, Fin d) :
    jointMeanCovMatrix P X Y G (Sum.inr k) (Sum.inl p) = 0 := by simp [jointMeanCovMatrix_def]

/-- Lower-right block entry of `jointMeanCovMatrix`. -/
@[simp]
lemma jointMeanCovMatrix_inr_inr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K) (k₁ k₂ : Fin K) :
    jointMeanCovMatrix P X Y G (Sum.inr k₁) (Sum.inr k₂) =
      if k₁ = k₂ then condVarY P Y G k₁ else 0 := by
  simp [jointMeanCovMatrix_def, Matrix.diagonal_apply]

/-- `jointMeanCovMatrix P X Y G` is positive semidefinite under a grouped linear regression model
with square-integrable covariates `X`. -/
theorem posSemidef_jointMeanCovMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P) :
    (jointMeanCovMatrix P X Y G).PosSemidef := by
  obtain ⟨hX_meas, _, _, _, _, _, _, _, _⟩ := isGroupedLinearModel_iff.mp h
  rw [jointMeanCovMatrix_def]
  refine posSemidef_fromBlocks_zero (posSemidef_blockDiagonal' fun k ↦ ?_)
    (Matrix.PosSemidef.diagonal fun k ↦ by rw [condVarY_apply]; exact variance_nonneg _ _)
  have hprob : IsProbabilityMeasure (P[|G ⁻¹' {k}]) := isProbabilityMeasure_cond_group h k
  rw [condCovX_apply]
  exact TauCeti.posSemidef_covMatrix _ ((memLp_map_measure_iff aestronglyMeasurable_id
    hX_meas.aemeasurable).mpr (memLp_X_cond h hX k))

private lemma measurable_seq_finiteMean {α ι : Type*} [MeasurableSpace α] [Finite ι]
    {f : α → EuclideanSpace ℝ ι} (hf : Measurable f) (n : ℕ) :
    Measurable (fun seq : ℕ → α ↦ TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ f (seq i.1))) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  simp_rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]
  exact (Finset.measurable_sum Finset.univ fun (i : Fin (n + 1)) _ ↦
    hf.comp (measurable_pi_apply i.1)).const_smul (((n + 1 : ℕ) : ℝ)⁻¹)

private lemma tendstoInDistribution_cohortStat_pi
    {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {Ps : Measure Ωs} [IsProbabilityMeasure Ps] {K : ℕ} {α ιZ : Type*}
    [MeasurableSpace α] [Fintype ιZ] [DecidableEq ιZ]
    {Z : Ω → α} {μZ : Fin K → Measure Ω} (hZ_meas : Measurable Z)
    {Zs : Fin K → ℕ → Ωs → α} (hZs_meas : ∀ k i, Measurable (Zs k i))
    (hZs_indep : ∀ k, iIndepFun (Zs k) Ps) (hZs_law : ∀ k i, HasLaw (Zs k i) ((μZ k).map Z) Ps)
    {fZ : Fin K → α → EuclideanSpace ℝ ιZ} (hfZ_meas : ∀ k, Measurable (fZ k))
    (hfZ_Lp : ∀ k, MemLp (fun ω ↦ fZ k (Z ω)) 2 (μZ k)) :
    TendstoInDistribution
      (fun (n : ℕ) (ωZ : Fin K → ℕ → α) ↦ WithLp.toLp 2 fun p : Σ _ : Fin K, ιZ ↦
        √(n + 1 : ℝ) *
          (TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ fZ p.1 (ωZ p.1 i.1)) p.2 -
            (∫ ω', fZ p.1 (Z ω') ∂(μZ p.1)) p.2))
      atTop (id : EuclideanSpace ℝ (Σ _ : Fin K, ιZ) → EuclideanSpace ℝ (Σ _ : Fin K, ιZ))
      (fun _ ↦ Measure.pi fun k ↦ Ps.map (fun ω i ↦ Zs k i ω))
      (multivariateGaussian 0 (Matrix.blockDiagonal' fun k ↦
        TauCeti.covMatrix ((μZ k).map fun ω ↦ fZ k (Z ω)))) := by
  have hprob_cond (k : Fin K) : IsProbabilityMeasure (μZ k) :=
    isProbabilityMeasure_of_hasLaw_map hZ_meas (hZs_meas k 0) (hZs_law k 0)
  let covf : Fin K → Matrix ιZ ιZ ℝ := fun k ↦ TauCeti.covMatrix ((μZ k).map fun ω ↦ fZ k (Z ω))
  let seqMeas (k : Fin K) : Measurable (fun (ω : Ωs) (i : ℕ) ↦ Zs k i ω) :=
    measurable_pi_iff.mpr (hZs_meas k)
  let μk (k : Fin K) : Measure (ℕ → α) := Ps.map (fun ω i ↦ Zs k i ω)
  have hprob_μk (k : Fin K) : IsProbabilityMeasure (μk k) :=
    (Measure.isProbabilityMeasure_map_iff (seqMeas k).aemeasurable).mpr inferInstance
  let S (k : Fin K) (n : ℕ) (seq : ℕ → α) : EuclideanSpace ℝ ιZ :=
    √(n + 1 : ℝ) • (TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ fZ k (seq i.1)) -
      ∫ ω', fZ k (Z ω') ∂(μZ k))
  have hS_meas (k : Fin K) (n : ℕ) : Measurable (S k n) :=
    ((measurable_seq_finiteMean (hfZ_meas k) n).sub_const _).const_smul (√(n + 1 : ℝ))
  have hclt (k : Fin K) :
      TendstoInDistribution (S k) atTop (id : EuclideanSpace ℝ ιZ → EuclideanSpace ℝ ιZ)
        (fun _ ↦ μk k) (multivariateGaussian 0 (covf k)) := by
    let W : ℕ → Ωs → EuclideanSpace ℝ ιZ := fun i ω ↦ fZ k (Zs k i ω)
    have hident (i : ℕ) : IdentDistrib (W i) (W 0) Ps Ps :=
      ⟨((hfZ_meas k).comp (hZs_meas k i)).aemeasurable,
        ((hfZ_meas k).comp (hZs_meas k 0)).aemeasurable, by
        change Ps.map (fZ k ∘ Zs k i) = Ps.map (fZ k ∘ Zs k 0)
        rw [← Measure.map_map (hfZ_meas k) (hZs_meas k i),
          ← Measure.map_map (hfZ_meas k) (hZs_meas k 0),
          (hZs_law k i).map_eq, (hZs_law k 0).map_eq]⟩
    have hmap_eq : Ps.map (W 0) = (μZ k).map (fun ω ↦ fZ k (Z ω)) := by
      change Ps.map (fZ k ∘ Zs k 0) = (μZ k).map (fZ k ∘ Z)
      rw [← Measure.map_map (hfZ_meas k) (hZs_meas k 0), ← Measure.map_map (hfZ_meas k) hZ_meas,
        (hZs_law k 0).map_eq]
    have hLp : MemLp (W 0) 2 Ps :=
      (memLp_map_measure_iff (hfZ_meas k).aestronglyMeasurable
        (hZs_meas k 0).aemeasurable).mp ((hZs_law k 0).map_eq ▸
          (memLp_map_measure_iff (hfZ_meas k).aestronglyMeasurable hZ_meas.aemeasurable).mpr
            (hfZ_Lp k))
    have hcov_eq : TauCeti.covMatrix (Ps.map (W 0)) = covf k := by simp only [covf, hmap_eq]
    have hmean_eq : ∫ ω', W 0 ω' ∂Ps = ∫ ω', fZ k (Z ω') ∂(μZ k) := by
      rw [← integral_map (hZs_meas k 0).aemeasurable (hfZ_meas k).aestronglyMeasurable,
        (hZs_law k 0).map_eq, integral_map hZ_meas.aemeasurable (hfZ_meas k).aestronglyMeasurable]
    have hclt0 := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
      ((hZs_indep k).comp (fun _ z ↦ fZ k z) (fun _ ↦ hfZ_meas k)) hident hLp
      (hcov_eq ▸ HasLaw.id (μ := multivariateGaussian 0 (covf k)))
    have heq : (fun (n : ℕ) ω ↦ (√((n + 1 : ℕ) : ℝ))⁻¹ •
          (∑ i ∈ Finset.range (n + 1), W i ω - ((n + 1 : ℕ) : ℝ) • ∫ ω', W 0 ω' ∂Ps)) =
        fun n ω ↦ S k n (fun i ↦ Zs k i ω) := by
      ext n ω a; have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      simp only [S, W, hmean_eq, PiLp.smul_apply, PiLp.sub_apply, finiteMean_apply,
        Fintype.card_fin, smul_eq_mul, ← Fin.sum_univ_eq_sum_range, WithLp.ofLp_sum,
        Finset.sum_apply]
      push_cast; field_simp [(Real.sqrt_pos.mpr hpos).ne', hpos.ne']
      rw [Real.sq_sqrt hpos.le]
    have hshift : TendstoInDistribution (fun n ω ↦ S k n (fun i ↦ Zs k i ω))
        atTop id (fun _ ↦ Ps) (multivariateGaussian 0 (covf k)) := by
      rw [← heq, ← hcov_eq]
      exact ⟨fun n ↦ hclt0.forall_aemeasurable (n + 1), hclt0.aemeasurable_limit,
        hclt0.tendsto.comp (tendsto_add_atTop_nat 1)⟩
    exact ⟨fun n ↦ (hS_meas k n).aemeasurable, aemeasurable_id,
      hshift.tendsto.congr fun n ↦ Subtype.ext (Measure.map_map (hS_meas k n) (seqMeas k)).symm⟩
  have hpi := tendstoInDistribution_pi_multivariateGaussian
    (fun k ↦ posSemidef_covMatrix_map (hfZ_Lp k)) hclt
    (fun k ↦ HasLaw.id (μ := multivariateGaussian 0 (covf k)))
    (HasLaw.id (μ := multivariateGaussian (WithLp.toLp 2 fun _ : Σ _ : Fin K, ιZ ↦ 0)
      (Matrix.blockDiagonal' covf)))
  have h0_eq : (WithLp.toLp 2 fun _ : Σ _ : Fin K, ιZ ↦ (0 : ℝ)) = 0 := by ext p; rfl
  have hcomp_eq : (fun (n : ℕ) (ωZ : Fin K → ℕ → α) ↦
        WithLp.toLp 2 fun p : Σ _ : Fin K, ιZ ↦ S p.1 n (ωZ p.1) p.2) =
      fun (n : ℕ) (ωZ : Fin K → ℕ → α) ↦ WithLp.toLp 2 fun p : Σ _ : Fin K, ιZ ↦
        √(n + 1 : ℝ) *
          (TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ fZ p.1 (ωZ p.1 i.1)) p.2 -
            (∫ ω', fZ p.1 (Z ω') ∂(μZ p.1)) p.2) := by ext n ωZ p; simp [S, smul_eq_mul]
  rwa [← hcomp_eq, ← h0_eq]

/-- **General Two-Cohort Group-Statistic CLT**: for any measurable within-group transforms
`fX k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ιX` and `fY k : ℝ → EuclideanSpace ℝ ιY`
that are square-integrable given `G = k`, the stacked vector of normalized empirical group means
converges in distribution under `Ps` to the block-diagonal centered multivariate Gaussian law. -/
theorem tendstoInDistribution_twoCohort_groupStat_multivariateGaussian
    {Ω Ωs Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs] [MeasurableSpace Ω']
    {P : Measure Ω} {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d K : ℕ} {ιX ιY : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys)
    {fX : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ιX}
    {fY : Fin K → ℝ → EuclideanSpace ℝ ιY}
    (hfX_meas : ∀ k, Measurable (fX k)) (hfY_meas : ∀ k, Measurable (fY k))
    (hfX_Lp : ∀ k, MemLp (fun ω ↦ fX k (X ω)) 2 (P[|G ⁻¹' {k}]))
    (hfY_Lp : ∀ k, MemLp (fun ω ↦ fY k (Y ω)) 2 (P[|G ⁻¹' {k}]))
    {Z : Ω' → EuclideanSpace ℝ ((Σ _ : Fin K, ιX) ⊕ (Σ _ : Fin K, ιY))}
    (hZ : HasLaw Z (multivariateGaussian 0
      (Matrix.fromBlocks
        (Matrix.blockDiagonal' fun k ↦ TauCeti.covMatrix ((P[|G ⁻¹' {k}]).map fun ω ↦ fX k (X ω)))
        0 0
        (Matrix.blockDiagonal' fun k ↦
          TauCeti.covMatrix ((P[|G ⁻¹' {k}]).map fun ω ↦ fY k (Y ω))))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ WithLp.toLp 2 (Sum.elim
        (fun p : Σ _ : Fin K, ιX ↦
          √(n + 1 : ℝ) *
            (TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ fX p.1 (Xs p.1 i.1 ω)) p.2 -
              (∫ ω', fX p.1 (X ω') ∂(P[|G ⁻¹' {p.1}])) p.2))
        (fun q : Σ _ : Fin K, ιY ↦
          √(n + 1 : ℝ) *
            (TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ fY q.1 (Ys q.1 i.1 ω)) q.2 -
              (∫ ω', fY q.1 (Y ω') ∂(P[|G ⁻¹' {q.1}])) q.2))))
      atTop Z (fun _ ↦ Ps) P' := by
  have hs := isTwoCohortSample_def P Ps X Y G Xs Ys ▸ hsamp
  have hseqX (k : Fin K) : Measurable (fun (ω : Ωs) (i : ℕ) ↦ Xs k i ω) :=
    measurable_pi_iff.mpr (hs.1 k)
  have hseqY (k : Fin K) : Measurable (fun (ω : Ωs) (i : ℕ) ↦ Ys k i ω) :=
    measurable_pi_iff.mpr (hs.2.1 k)
  let μXk := fun k ↦ Ps.map (fun ω i ↦ Xs k i ω)
  let μYk := fun k ↦ Ps.map (fun ω i ↦ Ys k i ω)
  have hprob_μXk (k : Fin K) : IsProbabilityMeasure (μXk k) :=
    (Measure.isProbabilityMeasure_map_iff (hseqX k).aemeasurable).mpr inferInstance
  have hprob_μYk (k : Fin K) : IsProbabilityMeasure (μYk k) :=
    (Measure.isProbabilityMeasure_map_iff (hseqY k).aemeasurable).mpr inferInstance
  let covfX := fun k ↦ TauCeti.covMatrix ((P[|G ⁻¹' {k}]).map fun ω ↦ fX k (X ω))
  let covfY := fun k ↦ TauCeti.covMatrix ((P[|G ⁻¹' {k}]).map fun ω ↦ fY k (Y ω))
  have hprob_cond (k : Fin K) : IsProbabilityMeasure (P[|G ⁻¹' {k}]) :=
    isProbabilityMeasure_of_hasLaw_map hX_meas (hs.1 k 0) (hs.2.2.2.2.2.2.2.1 k 0)
  have h0_elim : (WithLp.toLp 2 (Sum.elim (0 : EuclideanSpace ℝ (Σ _ : Fin K, ιX)).ofLp
      (0 : EuclideanSpace ℝ (Σ _ : Fin K, ιY)).ofLp) :
      EuclideanSpace ℝ ((Σ _ : Fin K, ιX) ⊕ (Σ _ : Fin K, ιY))) = 0 := by ext (p | q) <;> rfl
  have hprod := tendstoInDistribution_prod_multivariateGaussian
    (posSemidef_blockDiagonal' fun k ↦ posSemidef_covMatrix_map (hfX_Lp k))
    (posSemidef_blockDiagonal' fun k ↦ posSemidef_covMatrix_map (hfY_Lp k))
    (tendstoInDistribution_cohortStat_pi hX_meas hs.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hfX_meas
      hfX_Lp)
    (tendstoInDistribution_cohortStat_pi hY_meas hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2
      hfY_meas hfY_Lp)
    (HasLaw.id (μ := multivariateGaussian 0 (Matrix.blockDiagonal' covfX)))
    (HasLaw.id (μ := multivariateGaussian 0 (Matrix.blockDiagonal' covfY))) (by rwa [h0_elim])
  let φX : Ωs → Fin K → ℕ → EuclideanSpace ℝ (Fin d) := fun ω k i ↦ Xs k i ω
  let φY : Ωs → Fin K → ℕ → ℝ := fun ω k i ↦ Ys k i ω
  have hφX_m : Measurable φX := measurable_pi_iff.mpr hseqX
  have hφY_m : Measurable φY := measurable_pi_iff.mpr hseqY
  have hmap_prod : Ps.map (fun ω ↦ (φX ω, φY ω)) = (Measure.pi μXk).prod (Measure.pi μYk) := by
    rw [← (iIndepFun_iff_map_fun_eq_pi_map fun k ↦ (hseqX k).aemeasurable).mp hs.2.2.2.1,
      ← (iIndepFun_iff_map_fun_eq_pi_map fun k ↦ (hseqY k).aemeasurable).mp hs.2.2.2.2.1]
    exact (indepFun_iff_map_prod_eq_prod_map_map hφX_m.aemeasurable
      hφY_m.aemeasurable).mp hs.2.2.1
  let stat (n : ℕ) (p : (Fin K → ℕ → EuclideanSpace ℝ (Fin d)) × (Fin K → ℕ → ℝ)) :
      EuclideanSpace ℝ ((Σ _ : Fin K, ιX) ⊕ (Σ _ : Fin K, ιY)) :=
    WithLp.toLp 2 (Sum.elim
      (fun q : Σ _ : Fin K, ιX ↦ √(n + 1 : ℝ) * (TauCeti.finiteMean ℝ
        (fun i : Fin (n + 1) ↦ fX q.1 (p.1 q.1 i.1)) q.2 -
          (∫ ω', fX q.1 (X ω') ∂(P[|G ⁻¹' {q.1}])) q.2))
      (fun q : Σ _ : Fin K, ιY ↦ √(n + 1 : ℝ) * (TauCeti.finiteMean ℝ
        (fun i : Fin (n + 1) ↦ fY q.1 (p.2 q.1 i.1)) q.2 -
          (∫ ω', fY q.1 (Y ω') ∂(P[|G ⁻¹' {q.1}])) q.2)))
  have hstat_m (n : ℕ) : Measurable (stat n) := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun s ↦ ?_)
    rcases s with ⟨k, j⟩ | ⟨k, j⟩
    · exact (((measurable_euclid_coord j).comp ((measurable_seq_finiteMean (hfX_meas k) n).comp
        ((measurable_pi_apply k).comp measurable_fst))).sub_const _).const_mul (√(n + 1 : ℝ))
    · exact (((measurable_euclid_coord j).comp ((measurable_seq_finiteMean (hfY_meas k) n).comp
        ((measurable_pi_apply k).comp measurable_snd))).sub_const _).const_mul (√(n + 1 : ℝ))
  have hmap_stat (n : ℕ) : ((Measure.pi μXk).prod (Measure.pi μYk)).map (stat n) =
      Ps.map (fun ω ↦ stat n (φX ω, φY ω)) := by
    rw [← hmap_prod, Measure.map_map (hstat_m n) (hφX_m.prodMk hφY_m)]; rfl
  refine ⟨fun n ↦ ((hstat_m n).comp (hφX_m.prodMk hφY_m)).aemeasurable, hZ.aemeasurable,
    hprod.tendsto.congr fun n ↦ Subtype.ext (hmap_stat n)⟩

/-- **Joint asymptotic normality of empirical group means**:
under a grouped linear regression model with square-integrable covariates `X`, the stacked vector
`√(n + 1) • (packGroupMeans (sampleGroupMeanX ...) (sampleGroupMeanY ...) -
  packGroupMeans (condMeanX P X G) (condMeanY P Y G))`
converges in distribution under `Ps` to `multivariateGaussian 0 (jointMeanCovMatrix P X Y G)`. -/
theorem sample_groupMeans_tendstoInDistribution_multivariateGaussian
    {Ω Ωs Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K} {ε : Ω → ℝ}
    {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys)
    {Z : Ω' → EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ Fin K)}
    (hZ : HasLaw Z (multivariateGaussian 0 (jointMeanCovMatrix P X Y G)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n + 1 : ℝ) •
        (packGroupMeans (sampleGroupMeanX (prefixX Xs (fun _ ↦ n + 1) ω))
            (sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω)) -
          packGroupMeans (condMeanX P X G) (condMeanY P Y G)))
      atTop Z (fun _ ↦ Ps) P' := by
  obtain ⟨hX_meas, hY_meas, _, _, _, _, _, _, _⟩ := isGroupedLinearModel_iff.mp h
  let fX : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ z ↦ z
  let fY : Fin K → ℝ → EuclideanSpace ℝ Unit := fun _ y ↦ WithLp.toLp 2 fun _ : Unit ↦ y
  have hfX_m (k : Fin K) : Measurable (fX k) := measurable_id
  have hfY_m (k : Fin K) : Measurable (fY k) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  have hfX_Lp (k : Fin K) : MemLp (fun ω ↦ fX k (X ω)) 2 (P[|G ⁻¹' {k}]) := memLp_X_cond h hX k
  have hfY_Lp (k : Fin K) : MemLp (fun ω ↦ fY k (Y ω)) 2 (P[|G ⁻¹' {k}]) := by
    let emb : ℝ →L[ℝ] EuclideanSpace ℝ Unit :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single () (1 : ℝ))
    have hemb : (fun y : ℝ ↦ fY k y) = emb := by ext y u; simp [fY, emb]
    simp_rw [hemb]; exact emb.comp_memLp' (memLp_Y_cond h hX k)
  let covX := fun k ↦ TauCeti.covMatrix ((P[|G ⁻¹' {k}]).map fun ω ↦ fX k (X ω))
  let covY := fun k ↦ TauCeti.covMatrix ((P[|G ⁻¹' {k}]).map fun ω ↦ fY k (Y ω))
  let S₀ := Matrix.fromBlocks (Matrix.blockDiagonal' covX) 0 0 (Matrix.blockDiagonal' covY)
  have hS₀_pos : S₀.PosSemidef := posSemidef_fromBlocks_zero
    (posSemidef_blockDiagonal' fun k ↦ posSemidef_covMatrix_map (hfX_Lp k))
    (posSemidef_blockDiagonal' fun k ↦ posSemidef_covMatrix_map (hfY_Lp k))
  let idx : (Σ _ : Fin K, Fin d) ⊕ Fin K → (Σ _ : Fin K, Fin d) ⊕ (Σ _ : Fin K, Unit) :=
    Sum.elim Sum.inl fun k ↦ Sum.inr ⟨k, ()⟩
  let reidx : EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ (Σ _ : Fin K, Unit)) →
      EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ Fin K) := fun z ↦ WithLp.toLp 2 fun u ↦ z (idx u)
  have htd := (tendstoInDistribution_twoCohort_groupStat_multivariateGaussian hX_meas hY_meas
      hsamp hfX_m hfY_m hfX_Lp hfY_Lp
      (HasLaw.id (μ := multivariateGaussian 0 S₀))).continuous_comp
    ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun u ↦ (EuclideanSpace.proj (𝕜 := ℝ) (idx u)).continuous))
  have hmap_law : (multivariateGaussian 0 S₀).map (reidx ∘ id) = P'.map Z := by
    rw [Function.comp_id, hZ.map_eq,
      TauCeti.Probability.map_comp_multivariateGaussian 0 hS₀_pos idx]
    have hm0 : (WithLp.toLp 2 fun k ↦ (0 : EuclideanSpace ℝ _) (idx k)) =
        (0 : EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ Fin K)) := by ext u; rfl
    have hsub_eq : S₀.submatrix idx idx = jointMeanCovMatrix P X Y G := by
      ext u v; rcases u with ⟨k₁, j₁⟩ | k₁ <;> rcases v with ⟨k₂, j₂⟩ | k₂
      · by_cases hk : k₁ = k₂
        · subst hk; simp [S₀, idx, covX, fX, condCovX_apply, Matrix.blockDiagonal'_apply]
        · simp [S₀, idx, Matrix.blockDiagonal'_apply, hk]
      · simp [S₀, idx]
      · simp [S₀, idx]
      · by_cases hk : k₁ = k₂
        · subst hk
          have hprob : IsProbabilityMeasure (P[|G ⁻¹' {k₁}]) :=
            isProbabilityMeasure_cond_group h k₁
          have hcov_Y : covY k₁ () () = condVarY P Y G k₁ := by
            simp only [covY]; rw [covMatrix_map_apply (hfY_Lp k₁) () (), condVarY_apply]
            exact covariance_self hY_meas.aemeasurable
          simp [S₀, idx, Matrix.blockDiagonal'_apply, hcov_Y]
        · simp [S₀, idx, Matrix.blockDiagonal'_apply, hk]
    rw [hm0, hsub_eq]
  have hcomp_eq : (fun (n : ℕ) ω ↦ reidx (WithLp.toLp 2 (Sum.elim
      (fun p : Σ _ : Fin K, Fin d ↦ √(n + 1 : ℝ) * (TauCeti.finiteMean ℝ
        (fun i : Fin (n + 1) ↦ fX p.1 (Xs p.1 i.1 ω)) p.2 -
          (∫ ω', fX p.1 (X ω') ∂(P[|G ⁻¹' {p.1}])) p.2))
      (fun q : Σ _ : Fin K, Unit ↦ √(n + 1 : ℝ) * (TauCeti.finiteMean ℝ
        (fun i : Fin (n + 1) ↦ fY q.1 (Ys q.1 i.1 ω)) q.2 -
          (∫ ω', fY q.1 (Y ω') ∂(P[|G ⁻¹' {q.1}])) q.2))))) =
      fun (n : ℕ) ω ↦ √(n + 1 : ℝ) •
        (packGroupMeans (sampleGroupMeanX (prefixX Xs (fun _ ↦ n + 1) ω))
            (sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω)) -
          packGroupMeans (condMeanX P X G) (condMeanY P Y G)) := by
    ext n ω u; rcases u with ⟨k, j⟩ | k
    · simp [reidx, idx, fX, condMeanX_apply, smul_eq_mul,
        TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]
    · have hprob : IsProbabilityMeasure (P[|G ⁻¹' {k}]) := isProbabilityMeasure_cond_group h k
      have heval_int : (∫ ω', fY k (Y ω') ∂(P[|G ⁻¹' {k}])) () = condMeanY P Y G k := by
        rw [condMeanY_apply]; simpa [fY] using ((EuclideanSpace.proj (𝕜 := ℝ)
          ()).integral_comp_comm ((hfY_Lp k).integrable one_le_two)).symm
      simp [reidx, idx, fY, heval_int, smul_eq_mul,
        TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]
  rw [← hcomp_eq]
  have hlim : (⟨(multivariateGaussian 0 S₀).map (reidx ∘ id),
      (Measure.isProbabilityMeasure_map_iff htd.aemeasurable_limit).mpr inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ Fin K))) =
      ⟨P'.map Z, inferInstance⟩ := Subtype.ext hmap_law
  exact ⟨htd.forall_aemeasurable, hZ.aemeasurable, hlim ▸ htd.tendsto⟩

end TwoCohortAsymptoticNormality

end Papers.arxiv_2403_00140
