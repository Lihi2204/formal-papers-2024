module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Vlahov, Jason Gibson, David D. Fan,
   Patrick Spieler, Ali-akbar Agha-mohammadi, Evangelos A. Theodorou, "Low Frequency Sampling in
   Model Predictive Path Integral Control", arXiv:2404.03094 (v1),
   https://arxiv.org/abs/2404.03094v1, DOI: https://doi.org/10.1109/LRA.2024.3382530. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.HermitianDFT
public import PaperLib.Optimization.Stochastic.StochasticSearch
public import Papers.arxiv_2404_03094.ColoredNoise
public import Papers.arxiv_2404_03094.Experiments

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Frequency-Domain MPPI Derivation, Natural-Gradient Equivalence, and Algorithm 1

Formalization of Section III-B (`subsec:mppi_derivation`, Eqs. (6)--(18), Algorithm 1
`alg:frequencyMPPI`) and Section IV-C (`subsec:double_integrator`) Colored-MPPI verification from
Vlahov et al. (2024), *Low Frequency Sampling in Model Predictive Path Integral Control*
(`arXiv:2404.03094v1`), proved unconditionally under standard Lean axioms:

1. **Exponential shaping, log-utility, free-energy Jensen bound, and Eq. (8) order-equivalence**:
   `expShaping`, `mppiLogUtility`, `mppiExpLogUtility`, `mppiFreeEnergy`, the Jensen bound
   `mppiFreeEnergy_le_integral`, exact equivalence for Dirac (`mppiExpLogUtility_orderEquiv_dirac`)
   and affine-Gaussian (`mppiExpLogUtility_orderEquiv_affine_multivariateGaussian`) cases, and the
   counterexample `counterexample_logUtility_not_orderEquiv_expectedCost`.
2. **Information-theoretic weights, natural-gradient equivalence, and Eqs. (16)--(18)**:
   `mppiContinuousWeight`, `freqSubsumedCost`, `exactFreqDiagCovMatrix`, `paperFreqDiagCovMatrix`,
   `mppiExpLogUtility_freq_eq_time`, `gradient_freqLogUtility_eq`,
   `naturalGrad_freqLogUtility_pushforward_eq`, `naturalGrad_freqLogUtility_eq_timeDomain` (plus
   `paperColoredNoiseLaw` counterparts), and `counterexample_unpreconditioned_freq_gradient_ne`.
3. **Algorithm 1 (`alg:frequencyMPPI`), step-size schedule, and Section IV-C verification**:
   `IsMPPIStepSizeSchedule`, `algMinCost`, `algPartitionSum`, `algSampleWeight`,
   `algNumericalStability_bounds`, `algTimeDomainStep`, `algFreqToTime_comm`, `algSingleIterMPPI`,
   `algMultiIterMPPI`, `algMultiIterMPPI_freq_comm`, and `doubleIntegrator_coloredMPPI_wellPosed`.

## Main declarations

- `Papers.arxiv_2404_03094.expShaping`, `mppiLogUtility`, `mppiExpLogUtility`, `mppiFreeEnergy`,
  `mppiFreeEnergy_le_integral`, `mppiExpLogUtility_orderEquiv_dirac`,
  `mppiExpLogUtility_affine_multivariateGaussian`,
  `mppiExpLogUtility_orderEquiv_affine_multivariateGaussian`,
  `counterexample_logUtility_not_orderEquiv_expectedCost`.
- `Papers.arxiv_2404_03094.mppiContinuousWeight`, `freqSubsumedCost`, `exactFreqDiagCovMatrix`,
  `paperFreqDiagCovMatrix`, `mppiExpLogUtility_freq_eq_time`, `gradient_freqLogUtility_eq`,
  `naturalGrad_freqLogUtility_pushforward_eq`, `naturalGrad_freqLogUtility_step_pushforward_eq`,
  `naturalGrad_freqLogUtility_eq_timeDomain`, `naturalGrad_paperFreqLogUtility_pushforward_eq`,
  `counterexample_unpreconditioned_freq_gradient_ne`.
- `Papers.arxiv_2404_03094.IsMPPIStepSizeSchedule`, `algMinCost`, `algPartitionSum`,
  `algSampleWeight`, `algNumericalStability_bounds`, `algTimeDomainStep`, `algFreqToTime_comm`,
  `algTimeDomainStep_one_mem_convexHull`, `algSingleIterMPPI`, `algMultiIterMPPI`,
  `algMultiIterMPPI_freq_comm`, `doubleIntegrator_coloredMPPI_wellPosed`.

## Source correspondence

* `ms.tex` (`arXiv:2404.03094v1`), Section III-B
  (, lines 235--345): Eqs. (8)--(18) (`expShaping`,
  `mppiLogUtility`, `mppiExpLogUtility`, `mppiFreeEnergy`, `IsMPPIStepSizeSchedule`,
  `mppiContinuousWeight`, `freqSubsumedCost`, `exactFreqDiagCovMatrix`,
  `mppiExpLogUtility_freq_eq_time`, `gradient_freqLogUtility_eq`,
  `naturalGrad_freqLogUtility_pushforward_eq`, `naturalGrad_freqLogUtility_eq_timeDomain`) and
  Algorithm 1 (, lines 291--339: `algMinCost`, `algPartitionSum`,
  `algSampleWeight`, `algNumericalStability_bounds`, `algTimeDomainStep`, `algFreqToTime_comm`,
  `algSingleIterMPPI`, `algMultiIterMPPI`, `algMultiIterMPPI_freq_comm`).
* `ms.tex`, Section IV-C (,
  lines 518--535): `doubleIntegrator_coloredMPPI_wellPosed`.

## Formalization notes

* `ms.tex` (`arXiv:2404.03094v1`), Section III-B, line 250: the
  unqualified claim "Maximizing $l(\theta)$ is equivalent to minimizing
  $\mathbb{E}[\mathbf{J}(X, U)]$" fails for nonlinear exponential shaping without restriction; in
  general only the Jensen bound $-\lambda \ln \mathbb{E}[\exp(-J/\lambda)] \le \mathbb{E}[J]$
  holds (`mppiFreeEnergy_le_integral`), with equivalence for Dirac
  (`mppiExpLogUtility_orderEquiv_dirac`) or affine-Gaussian
  (`mppiExpLogUtility_orderEquiv_affine_multivariateGaussian`) cases, while bounded nonnegative
  non-monotone costs allow Gaussian shifts increasing both expected cost and exponential
  log-utility (`counterexample_logUtility_not_orderEquiv_expectedCost`).
* `ms.tex` (`arXiv:2404.03094v1`), Section III-B, Eqs. (16)--(18)
  (lines 274--288): equating $\Psi(\nabla_{\mu_N} l(\mu_N^k))$ directly to the importance-weighted
  perturbation omits the diagonal frequency covariance $\Sigma_{\mathrm{freq}}$ canceling
  $\Sigma_{\mathrm{freq}}^{-1}$ in the Gaussian score
  (`counterexample_unpreconditioned_freq_gradient_ne`); inserting $\Sigma_{\mathrm{freq}}$ restores
  exact equivalence (`naturalGrad_freqLogUtility_pushforward_eq`,
  `naturalGrad_freqLogUtility_eq_timeDomain`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_03094

open Filter Finset MeasureTheory Matrix ProbabilityTheory Real Set TauCeti.Probability
open scoped InnerProductSpace MatrixOrder NNReal Topology

/-! ### Section 1: Exponential Shaping, Log-Utility, Free-Energy Bound, and Eq. (8) -/

section LogUtilityAndFreeEnergy

/-- Exponential utility shaping function `S(y; λ) = exp (y / λ)`. -/
def expShaping (lam y : ℝ) : ℝ := Real.exp (y / lam)

/-- Function-level definitional formula for `expShaping`. -/
theorem expShaping_def (lam : ℝ) : expShaping lam = fun y ↦ Real.exp (y / lam) := rfl

/-- Pointwise evaluation formula for `expShaping`. -/
@[simp, grind =]
theorem expShaping_apply (lam y : ℝ) : expShaping lam y = Real.exp (y / lam) := rfl

/-- `expShaping lam y` is strictly positive for all `lam` and `y`. -/
theorem expShaping_pos (lam y : ℝ) : 0 < expShaping lam y := Real.exp_pos _

/-- Evaluation of `expShaping` at zero argument. -/
theorem expShaping_zero (lam : ℝ) : expShaping lam 0 = 1 := by
  rw [expShaping_apply, zero_div, Real.exp_zero]

/-- For positive temperature `0 < lam`, `expShaping lam` is strictly increasing. -/
theorem strictMono_expShaping {lam : ℝ} (hlam : 0 < lam) : StrictMono (expShaping lam) :=
  fun _ _ hab ↦ Real.exp_lt_exp.mpr (div_lt_div_of_pos_right hab hlam)

/-- Log-expectation utility `log (∫ u, S (-J u) ∂μ)` for shaping `S` and cost `J` under `μ`. -/
def mppiLogUtility {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S : ℝ → ℝ) (J : Ω → ℝ) : ℝ :=
  Real.log (∫ u, S (-J u) ∂μ)

/-- Function-level definitional formula for `mppiLogUtility`. -/
theorem mppiLogUtility_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S : ℝ → ℝ) :
    mppiLogUtility μ S = fun J ↦ Real.log (∫ u, S (-J u) ∂μ) := rfl

/-- Pointwise evaluation formula for `mppiLogUtility`. -/
@[simp, grind =]
theorem mppiLogUtility_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S : ℝ → ℝ)
    (J : Ω → ℝ) : mppiLogUtility μ S J = Real.log (∫ u, S (-J u) ∂μ) := rfl

/-- Exponential-shaping log-utility `log (∫ u, exp (-J u / λ) ∂μ)`. -/
def mppiExpLogUtility {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (lam : ℝ) (J : Ω → ℝ) : ℝ :=
  Real.log (∫ u, Real.exp (-J u / lam) ∂μ)

/-- Function-level definitional formula for `mppiExpLogUtility`. -/
theorem mppiExpLogUtility_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (lam : ℝ) :
    mppiExpLogUtility μ lam = fun J ↦ Real.log (∫ u, Real.exp (-J u / lam) ∂μ) := rfl

/-- Pointwise evaluation formula for `mppiExpLogUtility`. -/
@[simp, grind =]
theorem mppiExpLogUtility_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (lam : ℝ)
    (J : Ω → ℝ) : mppiExpLogUtility μ lam J = Real.log (∫ u, Real.exp (-J u / lam) ∂μ) := rfl

/-- `mppiLogUtility` with exponential shaping `expShaping lam` equals `mppiExpLogUtility`. -/
theorem mppiLogUtility_expShaping {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (lam : ℝ)
    (J : Ω → ℝ) : mppiLogUtility μ (expShaping lam) J = mppiExpLogUtility μ lam J := rfl

/-- MPPI free-energy functional `-λ * mppiExpLogUtility μ λ J`. -/
def mppiFreeEnergy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (lam : ℝ) (J : Ω → ℝ) : ℝ :=
  -lam * mppiExpLogUtility μ lam J

/-- Function-level definitional formula for `mppiFreeEnergy`. -/
theorem mppiFreeEnergy_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (lam : ℝ) :
    mppiFreeEnergy μ lam = fun J ↦ -lam * mppiExpLogUtility μ lam J := rfl

/-- Pointwise evaluation formula for `mppiFreeEnergy`. -/
theorem mppiFreeEnergy_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (lam : ℝ)
    (J : Ω → ℝ) : mppiFreeEnergy μ lam J = -lam * mppiExpLogUtility μ lam J := rfl

/-- **Jensen log-utility lower bound**: for any probability measure `μ`, `lam : ℝ`, integrable `J`,
and integrable `u ↦ exp (-J u / lam)`, `∫ u, (-J u / lam) ∂μ ≤ mppiExpLogUtility μ lam J`. -/
theorem integral_neg_div_le_mppiExpLogUtility {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (lam : ℝ) {J : Ω → ℝ}
    (hJ_int : Integrable J μ) (hexp_int : Integrable (fun u ↦ Real.exp (-J u / lam)) μ) :
    ∫ u, (-J u / lam) ∂μ ≤ mppiExpLogUtility μ lam J := by
  have hjensen := ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn
    isClosed_univ (ae_of_all _ fun _ ↦ Set.mem_univ _) (hJ_int.neg.div_const lam) hexp_int
  change Real.exp (∫ u, -J u / lam ∂μ) ≤ ∫ u, Real.exp (-J u / lam) ∂μ at hjensen
  rw [mppiExpLogUtility_apply, ← Real.log_exp (∫ u, -J u / lam ∂μ)]
  exact Real.log_le_log (Real.exp_pos _) hjensen

/-- **Jensen free-energy lower bound**: for any probability measure `μ`, `0 < lam`, integrable `J`,
and integrable `u ↦ exp (-J u / lam)`, `mppiFreeEnergy μ lam J ≤ ∫ u, J u ∂μ`. -/
theorem mppiFreeEnergy_le_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {lam : ℝ} (hlam : 0 < lam) {J : Ω → ℝ}
    (hJ_int : Integrable J μ) (hexp_int : Integrable (fun u ↦ Real.exp (-J u / lam)) μ) :
    mppiFreeEnergy μ lam J ≤ ∫ u, J u ∂μ := by
  have hj := integral_neg_div_le_mppiExpLogUtility μ lam hJ_int hexp_int
  have hmul := mul_le_mul_of_nonpos_left hj (neg_nonpos.mpr hlam.le)
  have hleft : (-lam) * ∫ u, (-J u / lam) ∂μ = ∫ u, J u ∂μ := by
    have hfun : (fun u ↦ -J u / lam) = fun u ↦ (-lam⁻¹) * J u := by ext u; ring
    rw [hfun, integral_const_mul, ← mul_assoc]; field_simp [hlam.ne']
  rw [hleft, ← mppiFreeEnergy_apply] at hmul; exact hmul

/-- Integrability of `u ↦ exp (-J u / lam)` from measurability and lower-boundedness of `J`. -/
theorem integrable_exp_neg_div_of_bddBelow {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {lam : ℝ} (hlam : 0 < lam) {J : Ω → ℝ} (hJ_meas : Measurable J)
    (hJ_bdd : BddBelow (Set.range J)) : Integrable (fun u ↦ Real.exp (-J u / lam)) μ := by
  obtain ⟨B, hB⟩ := hJ_bdd
  refine (integrable_const (Real.exp (-B / lam))).mono'
    (Real.continuous_exp.measurable.comp (hJ_meas.neg.div_const lam)).aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (hB ⟨u, rfl⟩)) hlam.le)

/-- **Jensen free-energy lower bound for lower-bounded costs** on a probability space. -/
theorem mppiFreeEnergy_le_integral_of_bddBelow {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {lam : ℝ} (hlam : 0 < lam) {J : Ω → ℝ} (hJ_meas : Measurable J)
    (hJ_bdd : BddBelow (Set.range J)) (hJ_int : Integrable J μ) :
    mppiFreeEnergy μ lam J ≤ ∫ u, J u ∂μ :=
  mppiFreeEnergy_le_integral μ hlam hJ_int
    (integrable_exp_neg_div_of_bddBelow μ hlam hJ_meas hJ_bdd)

/-- On a Dirac point mass `Measure.dirac u₀` with `0 < lam`, `mppiFreeEnergy` recovers `J u₀`. -/
theorem mppiFreeEnergy_dirac {Ω : Type*} [MeasurableSpace Ω] (u₀ : Ω) {lam : ℝ} (hlam : 0 < lam)
    {J : Ω → ℝ} (hJ_meas : Measurable J) : mppiFreeEnergy (Measure.dirac u₀) lam J = J u₀ := by
  have hexp_sm : StronglyMeasurable (fun u ↦ Real.exp (-J u / lam)) :=
    (Real.continuous_exp.measurable.comp (hJ_meas.neg.div_const lam)).stronglyMeasurable
  rw [mppiFreeEnergy_apply, mppiExpLogUtility_apply, integral_dirac' _ u₀ hexp_sm, Real.log_exp]
  field_simp [hlam.ne']

/-- For deterministic (Dirac) laws with `0 < lam`, maximizing `mppiExpLogUtility` is equivalent
to minimizing cost `J`. -/
theorem mppiExpLogUtility_orderEquiv_dirac {Ω : Type*} [MeasurableSpace Ω] (u₁ u₂ : Ω) {lam : ℝ}
    (hlam : 0 < lam) {J : Ω → ℝ} (hJ_meas : Measurable J) :
    mppiExpLogUtility (Measure.dirac u₁) lam J ≤ mppiExpLogUtility (Measure.dirac u₂) lam J ↔
      J u₂ ≤ J u₁ := by
  have hexp_sm : StronglyMeasurable (fun u ↦ Real.exp (-J u / lam)) :=
    (Real.continuous_exp.measurable.comp (hJ_meas.neg.div_const lam)).stronglyMeasurable
  rw [mppiExpLogUtility_apply, mppiExpLogUtility_apply, integral_dirac' _ u₁ hexp_sm,
    integral_dirac' _ u₂ hexp_sm, Real.log_exp, Real.log_exp]
  refine ⟨fun h ↦ ?_, fun h ↦ div_le_div_of_nonneg_right (neg_le_neg h) hlam.le⟩
  have hmul := mul_le_mul_of_nonneg_right h hlam.le
  rw [div_mul_cancel₀ _ hlam.ne', div_mul_cancel₀ _ hlam.ne'] at hmul; linarith

section AffineGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma integrable_exp_neg_affine_multivariateGaussian
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (b lam : ℝ) :
    Integrable (fun u : EuclideanSpace ℝ ι ↦ Real.exp (-(⟪c, u⟫_ℝ + b) / lam))
      (multivariateGaussian μ S) := by
  let L : StrongDual ℝ (EuclideanSpace ℝ ι) := innerSL ℝ c
  have h1d : Integrable (fun t : ℝ ↦ Real.exp ((-lam⁻¹) * t)) ((multivariateGaussian μ S).map L) :=
    by rw [IsGaussian.map_eq_gaussianReal L]; exact integrable_exp_mul_gaussianReal (-lam⁻¹)
  have hfun : (fun u : EuclideanSpace ℝ ι ↦ Real.exp (-(⟪c, u⟫_ℝ + b) / lam)) =
      fun u ↦ Real.exp (-b / lam) * Real.exp ((-lam⁻¹) * ⟪c, u⟫_ℝ) := by
    ext u; rw [← Real.exp_add]; congr 1; ring
  rw [hfun]; exact (h1d.comp_measurable L.continuous.measurable).const_mul (Real.exp (-b / lam))

private lemma integral_exp_neg_affine_multivariateGaussian_pos
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (b lam : ℝ) :
    0 < ∫ u : EuclideanSpace ℝ ι, Real.exp (-(⟪c, u⟫_ℝ + b) / lam)
      ∂multivariateGaussian μ S := by
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
    (integrable_exp_neg_affine_multivariateGaussian μ S c b lam)]
  have hsupp : Function.support
      (fun u : EuclideanSpace ℝ ι ↦ Real.exp (-(⟪c, u⟫_ℝ + b) / lam)) = Set.univ := by
    ext u; simp [Real.exp_ne_zero]
  rw [hsupp, measure_univ]; exact one_pos

/-- **Affine-cost Gaussian shift identity for log-utility**: `mppiExpLogUtility` under
`multivariateGaussian μ S` (`S.PosSemidef`) shifts linearly by `-⟪c, μ⟫_ℝ / lam`. -/
theorem mppiExpLogUtility_affine_multivariateGaussian
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (c : EuclideanSpace ℝ ι) (b lam : ℝ) :
    mppiExpLogUtility (multivariateGaussian μ S) lam (fun u ↦ ⟪c, u⟫_ℝ + b) =
      -⟪c, μ⟫_ℝ / lam +
        mppiExpLogUtility (multivariateGaussian 0 S) lam (fun z ↦ ⟪c, z⟫_ℝ + b) := by
  have htrans : (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).map (fun z ↦ μ + z) =
      multivariateGaussian μ S := by
    simpa only [one_smul, add_zero, one_pow] using
      TauCeti.Probability.map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ ι) hS μ 1
  have hpos0 := integral_exp_neg_affine_multivariateGaussian_pos 0 S c b lam
  have hint_eq :
      ∫ u : EuclideanSpace ℝ ι, Real.exp (-(⟪c, u⟫_ℝ + b) / lam) ∂multivariateGaussian μ S =
        Real.exp (-⟪c, μ⟫_ℝ / lam) * ∫ z : EuclideanSpace ℝ ι,
          Real.exp (-(⟪c, z⟫_ℝ + b) / lam) ∂multivariateGaussian 0 S := by
    rw [← htrans, integral_map (by fun_prop) (by fun_prop)]
    have hsplit : (fun z : EuclideanSpace ℝ ι ↦ Real.exp (-(⟪c, μ + z⟫_ℝ + b) / lam)) =
        fun z ↦ Real.exp (-⟪c, μ⟫_ℝ / lam) * Real.exp (-(⟪c, z⟫_ℝ + b) / lam) := by
      ext z; rw [inner_add_right, ← Real.exp_add]; congr 1; ring
    rw [hsplit, integral_const_mul]
  rw [mppiExpLogUtility_apply, mppiExpLogUtility_apply, hint_eq,
    Real.log_mul (Real.exp_ne_zero _) hpos0.ne', Real.log_exp]

/-- **Affine-cost Gaussian shift identity for free energy**: for `S.PosSemidef` and `0 < lam`,
`mppiFreeEnergy` shifts linearly by `⟪c, μ⟫_ℝ`. -/
theorem mppiFreeEnergy_affine_multivariateGaussian
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (c : EuclideanSpace ℝ ι) (b : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    mppiFreeEnergy (multivariateGaussian μ S) lam (fun u ↦ ⟪c, u⟫_ℝ + b) =
      ⟪c, μ⟫_ℝ + mppiFreeEnergy (multivariateGaussian 0 S) lam (fun z ↦ ⟪c, z⟫_ℝ + b) := by
  rw [mppiFreeEnergy_apply, mppiExpLogUtility_affine_multivariateGaussian μ hS c b lam,
    mppiFreeEnergy_apply]
  have hmul : -lam * (-⟪c, μ⟫_ℝ / lam) = ⟪c, μ⟫_ℝ := by field_simp [hlam.ne']
  linarith

/-- Expected affine cost under `multivariateGaussian μ S` equals `⟪c, μ⟫_ℝ + b`. -/
theorem integral_affine_multivariateGaussian
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (b : ℝ) :
    ∫ u : EuclideanSpace ℝ ι, (⟪c, u⟫_ℝ + b) ∂multivariateGaussian μ S = ⟪c, μ⟫_ℝ + b := by
  let L : StrongDual ℝ (EuclideanSpace ℝ ι) := innerSL ℝ c
  have hL : (fun u : EuclideanSpace ℝ ι ↦ ⟪c, u⟫_ℝ + b) = fun u ↦ L u + b := rfl
  have hLint : Integrable (fun u ↦ L u) (multivariateGaussian μ S) :=
    L.integrable_comp IsGaussian.integrable_id
  rw [hL, integral_add hLint (integrable_const b), integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]; congr 1
  have hcomm : ∫ a, L a ∂multivariateGaussian μ S = L (∫ a, a ∂multivariateGaussian μ S) :=
    L.integral_comp_comm IsGaussian.integrable_id
  rw [hcomm, integral_id_multivariateGaussian]; rfl

/-- **Exact order equivalence for affine costs under Gaussian sampling**: for fixed `S.PosSemidef`
and `0 < lam`, maximizing `mppiExpLogUtility` over `μ` equals minimizing expected affine cost. -/
theorem mppiExpLogUtility_orderEquiv_affine_multivariateGaussian
    (μ₁ μ₂ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (c : EuclideanSpace ℝ ι) (b : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    mppiExpLogUtility (multivariateGaussian μ₁ S) lam (fun u ↦ ⟪c, u⟫_ℝ + b) ≤
        mppiExpLogUtility (multivariateGaussian μ₂ S) lam (fun u ↦ ⟪c, u⟫_ℝ + b) ↔
      ∫ u, (⟪c, u⟫_ℝ + b) ∂multivariateGaussian μ₂ S ≤
        ∫ u, (⟪c, u⟫_ℝ + b) ∂multivariateGaussian μ₁ S := by
  rw [mppiExpLogUtility_affine_multivariateGaussian μ₁ hS c b lam,
    mppiExpLogUtility_affine_multivariateGaussian μ₂ hS c b lam,
    integral_affine_multivariateGaussian μ₁ S c b,
    integral_affine_multivariateGaussian μ₂ S c b]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : -⟪c, μ₁⟫_ℝ / lam ≤ -⟪c, μ₂⟫_ℝ / lam := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hlam.le
    rw [div_mul_cancel₀ _ hlam.ne', div_mul_cancel₀ _ hlam.ne'] at h2; linarith
  · have h1 : -⟪c, μ₁⟫_ℝ / lam ≤ -⟪c, μ₂⟫_ℝ / lam :=
      div_le_div_of_nonneg_right (by linarith) hlam.le
    linarith

end AffineGaussian

section LogUtilityOrderCounterexample

private lemma hasDerivAt_neg_exp_neg_half_sq (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -Real.exp (-(x ^ 2 / 2))) (t * Real.exp (-(t ^ 2 / 2))) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2)) (-t) t := by
    convert ((hasDerivAt_pow 2 t).div_const 2).neg using 1; ring
  convert h1.exp.neg using 1; ring

private lemma integrable_mul_exp_neg_half_sq :
    Integrable (fun t : ℝ ↦ t * Real.exp (-(t ^ 2 / 2))) volume := by
  have hfun : (fun t : ℝ ↦ t * Real.exp (-(t ^ 2 / 2))) =
      fun t ↦ t * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by ext t; ring_nf
  rw [hfun]
  exact integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)

private lemma integral_Ioo_mul_exp_neg_half_sq :
    ∫ t : ℝ in Set.Ioo 0 2, t * Real.exp (-(t ^ 2 / 2)) = 1 - Real.exp (-2) := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_neg_exp_neg_half_sq x)
      integrable_mul_exp_neg_half_sq.intervalIntegrable]
  norm_num; ring

private lemma integral_Ici_mul_exp_neg_half_sq :
    ∫ t : ℝ in Set.Ici 2, t * Real.exp (-(t ^ 2 / 2)) = Real.exp (-2) := by
  have hlim : Tendsto (fun x : ℝ ↦ -Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
      (by norm_num : -(1 / 2 : ℝ) < 0)
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp hpow).congr fun x ↦ by dsimp only [Function.comp_apply]; ring_nf
    simpa only [neg_zero] using hexp.neg
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hasDerivAt_neg_exp_neg_half_sq x)
      integrable_mul_exp_neg_half_sq.integrableOn hlim]
  norm_num

private lemma integral_piecewise_mul_gaussianReal (c₀ c₁ c₂ : ℝ) :
    let g : ℝ → ℝ := fun t ↦ if t ≤ 0 then c₀ else if t < 2 then c₁ else c₂
    ∫ t : ℝ, g t * t ∂gaussianReal 0 1 =
      (√(2 * Real.pi))⁻¹ * ((c₁ - c₀) * (1 - Real.exp (-2)) + (c₂ - c₀) * Real.exp (-2)) := by
  intro g
  let M : ℝ := max |c₀| (max |c₁| |c₂|)
  have hg_bdd : ∀ t, |g t| ≤ M := fun t ↦ by
    dsimp [g, M]; split_ifs
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hg_meas : Measurable g := Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have h_gt_int : Integrable (fun t : ℝ ↦ g t * t) (gaussianReal 0 1) := by
    refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul M).mono'
      (hg_meas.mul measurable_id).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hg_bdd t) (abs_nonneg t)
  have h_c0_int : Integrable (fun t : ℝ ↦ c₀ * t) (gaussianReal 0 1) :=
    (IsGaussian.integrable_id (μ := gaussianReal 0 1)).const_mul c₀
  have h_sub_eq :
      ∫ t : ℝ, g t * t ∂gaussianReal 0 1 = ∫ t : ℝ, (g t - c₀) * t ∂gaussianReal 0 1 := by
    have hsplit : (fun t : ℝ ↦ g t * t) = fun t ↦ (g t - c₀) * t + c₀ * t := by ext t; ring
    have h_sub_int : Integrable (fun t : ℝ ↦ (g t - c₀) * t) (gaussianReal 0 1) :=
      (h_gt_int.sub h_c0_int).congr (ae_of_all _ fun t ↦ by dsimp only [Pi.sub_apply]; ring)
    rw [hsplit, integral_add h_sub_int h_c0_int, integral_const_mul, integral_id_gaussianReal,
      mul_zero, add_zero]
  rw [h_sub_eq, ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpdf : (fun t : ℝ ↦ gaussianPDFReal 0 1 t • ((g t - c₀) * t)) =
      fun t ↦ (√(2 * Real.pi))⁻¹ * ((g t - c₀) * (t * Real.exp (-(t ^ 2 / 2)))) := by
    ext t; rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one]; ring
  rw [hpdf, integral_const_mul]; congr 1
  let f1 : ℝ → ℝ := fun t ↦ (c₁ - c₀) * (t * Real.exp (-(t ^ 2 / 2)))
  let f2 : ℝ → ℝ := fun t ↦ (c₂ - c₀) * (t * Real.exp (-(t ^ 2 / 2)))
  have h_ind : (fun t : ℝ ↦ (g t - c₀) * (t * Real.exp (-(t ^ 2 / 2)))) =
      fun t ↦ Set.indicator (Set.Ioo 0 2) f1 t + Set.indicator (Set.Ici 2) f2 t := by
    ext t; dsimp [g, f1, f2]
    by_cases ht0 : t ≤ 0
    · have h1 : t ∉ Set.Ioo (0 : ℝ) 2 := fun h ↦ by linarith [h.1]
      have h2 : t ∉ Set.Ici (2 : ℝ) := fun h ↦ by linarith [Set.mem_Ici.mp h]
      simp [ht0, h1, h2]
    · push Not at ht0
      by_cases ht2 : t < 2
      · have h2 : t ∉ Set.Ici (2 : ℝ) := fun h ↦ by linarith [Set.mem_Ici.mp h]
        simp [ht0.not_ge, ht2, (⟨ht0, ht2⟩ : t ∈ Set.Ioo (0 : ℝ) 2), h2]
      · have h1 : t ∉ Set.Ioo (0 : ℝ) 2 := fun h ↦ ht2 h.2
        simp [ht0.not_ge, ht2, h1, (not_lt.mp ht2 : t ∈ Set.Ici (2 : ℝ))]
  rw [h_ind,
    integral_add ((integrable_mul_exp_neg_half_sq.const_mul _).indicator measurableSet_Ioo)
      ((integrable_mul_exp_neg_half_sq.const_mul _).indicator measurableSet_Ici),
    integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ici]
  simp only [integral_const_mul, integral_Ioo_mul_exp_neg_half_sq, integral_Ici_mul_exp_neg_half_sq]

private lemma piecewise_fin1_log_integral_pos_deriv (c₀ c₁ c₂ : ℝ)
    (h_pos : 0 < ∫ u : EuclideanSpace ℝ (Fin 1),
      (if u 0 ≤ 0 then c₀ else if u 0 < 2 then c₁ else c₂) ∂multivariateGaussian 0 1)
    (h_slope_pos : 0 < (c₁ - c₀) * (1 - Real.exp (-2)) + (c₂ - c₀) * Real.exp (-2)) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ 0
    let f : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun u ↦ if u 0 ≤ 0 then c₀ else if u 0 < 2 then c₁ else c₂
    ∃ d : ℝ, 0 < d ∧
      HasDerivAt (fun t : ℝ ↦ Real.log (∫ u, f u ∂multivariateGaussian (t • e₀) 1)) d 0 := by
  intro e₀ f
  let M : ℝ := max |c₀| (max |c₁| |c₂|)
  have hf_bdd : ∀ u, |f u| ≤ M := fun u ↦ by
    dsimp [f, M]; split_ifs
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hproj_meas : Measurable (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  have hf1d_meas : Measurable (fun t : ℝ ↦ if t ≤ 0 then c₀ else if t < 2 then c₁ else c₂) :=
    Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have hf_meas : Measurable f := hf1d_meas.comp hproj_meas
  have hg := Optimization.hasGradientAt_log_integral_multivariateGaussian
    (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef) 0 hf_meas ⟨M, hf_bdd⟩ h_pos
  let η := ∫ u, f u ∂multivariateGaussian 0 1
  let g := (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin
    (∫ u, (η⁻¹ * f u) • (u - 0) ∂multivariateGaussian 0 1)
  have he₀ : HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ 0 := by
    convert (hasDerivAt_id (0 : ℝ)).smul_const e₀ using 1
    · rfl
    · exact (one_smul ℝ e₀).symm
  have hgf0 : HasFDerivAt (fun μ ↦ Real.log (∫ u, f u ∂multivariateGaussian μ 1))
      (innerSL ℝ g) ((0 : ℝ) • e₀) := by
    rw [zero_smul]; exact hasGradientAt_iff_hasFDerivAt.mp hg
  have hd : HasDerivAt (fun t : ℝ ↦ Real.log (∫ u, f u ∂multivariateGaussian (t • e₀) 1))
      ⟪g, e₀⟫_ℝ 0 := by
    simpa only [Function.comp_def, innerSL_apply_apply] using hgf0.comp_hasDerivAt 0 he₀
  refine ⟨⟪g, e₀⟫_ℝ, ?_, hd⟩
  have hint_g : Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦ (η⁻¹ * f u) • u)
      (multivariateGaussian 0 1) := by
    refine ((IsGaussian.integrable_id (μ := multivariateGaussian 0 1)).norm.const_mul
      (|η⁻¹| * M)).mono' (((measurable_const.mul hf_meas).smul
        measurable_id).aestronglyMeasurable) (ae_of_all _ fun u ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hf_bdd u) (abs_nonneg _)) (norm_nonneg u)
  have hinner : ⟪g, e₀⟫_ℝ = η⁻¹ * ∫ u : EuclideanSpace ℝ (Fin 1), f u * u 0
      ∂multivariateGaussian 0 1 := by
    dsimp [g]; rw [inv_one, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_comm]
    have hcomm : ⟪e₀, ∫ u : EuclideanSpace ℝ (Fin 1), (η⁻¹ * f u) • (u - 0)
        ∂multivariateGaussian 0 1⟫_ℝ = ∫ u : EuclideanSpace ℝ (Fin 1),
          ⟪e₀, (η⁻¹ * f u) • (u - 0)⟫_ℝ ∂multivariateGaussian 0 1 := by
      simpa only [sub_zero, innerSL_apply_apply] using
        ((innerSL ℝ e₀).integral_comp_comm hint_g).symm
    have hfun : (fun u : EuclideanSpace ℝ (Fin 1) ↦ ⟪e₀, (η⁻¹ * f u) • (u - 0)⟫_ℝ) =
        fun u ↦ η⁻¹ * (f u * u 0) := by
      ext u; rw [sub_zero, real_inner_smul_right, EuclideanSpace.basisFun_inner]; ring
    rw [hcomm, hfun, integral_const_mul]
  have hmp : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1).map (fun u ↦ u 0) =
      gaussianReal 0 1 := by
    simpa using (measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 1))) Matrix.PosSemidef.one (i := (0 : Fin 1))).map_eq
  have h1d : ∫ u : EuclideanSpace ℝ (Fin 1), f u * u 0 ∂multivariateGaussian 0 1 =
      ∫ t : ℝ, (if t ≤ 0 then c₀ else if t < 2 then c₁ else c₂) * t ∂gaussianReal 0 1 := by
    have hmap := integral_map (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1)
      hproj_meas.aemeasurable ((hf1d_meas.mul measurable_id).aestronglyMeasurable)
      (f := fun t : ℝ ↦ (if t ≤ 0 then c₀ else if t < 2 then c₁ else c₂) * t)
    rw [hmp] at hmap; exact hmap.symm
  rw [hinner, h1d, integral_piecewise_mul_gaussianReal c₀ c₁ c₂]
  exact mul_pos (inv_pos.mpr h_pos) (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
    h_slope_pos)

/-- **Non-equivalence counterexample**: on `EuclideanSpace ℝ (Fin 1)` with `S = 1` and `lam = 1`,
there exist a measurable, nonnegative, bounded cost `J` and Gaussian means `μ₁, μ₂` such that
shifting from `μ₁` to `μ₂` strictly increases both expected cost and exponential log-utility. -/
theorem counterexample_logUtility_not_orderEquiv_expectedCost :
    ∃ (J : EuclideanSpace ℝ (Fin 1) → ℝ) (μ₁ μ₂ : EuclideanSpace ℝ (Fin 1)),
      Measurable J ∧ (∀ u, 0 ≤ J u) ∧ BddAbove (Set.range J) ∧
      (∫ u, J u ∂multivariateGaussian μ₁ 1 < ∫ u, J u ∂multivariateGaussian μ₂ 1) ∧
      (mppiExpLogUtility (multivariateGaussian μ₁ 1) 1 J <
        mppiExpLogUtility (multivariateGaussian μ₂ 1) 1 J) := by
  let J : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun u ↦ if u 0 ≤ 0 then 2 else if u 0 < 2 then 0 else 20
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ 0
  let f₁ : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun u ↦ if u 0 ≤ 0 then 3 else if u 0 < 2 then 1 else 21
  let f₂ : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun u ↦ if u 0 ≤ 0 then Real.exp (-2) else if u 0 < 2 then 1 else Real.exp (-20)
  have hproj_meas : Measurable (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  have hJ_meas : Measurable J :=
    (Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)).comp hproj_meas
  have hJ_nonneg : ∀ u, 0 ≤ J u := fun u ↦ by dsimp [J]; split_ifs <;> norm_num
  have hJ_le : ∀ u, J u ≤ 20 := fun u ↦ by dsimp [J]; split_ifs <;> norm_num
  have hJ_bdd : BddAbove (Set.range J) := ⟨20, by rintro _ ⟨u, rfl⟩; exact hJ_le u⟩
  have hf₁_eq : ∀ u, f₁ u = J u + 1 := fun u ↦ by
    by_cases h1 : u 0 ≤ 0
    · simp [f₁, J, h1]; norm_num
    · by_cases h2 : u 0 < 2
      · simp [f₁, J, h1, h2]
      · simp [f₁, J, h1, h2]; norm_num
  have hf₂_eq : ∀ u, f₂ u = Real.exp (-J u / 1) := fun u ↦ by
    by_cases h1 : u 0 ≤ 0
    · simp [f₂, J, h1]
    · by_cases h2 : u 0 < 2 <;> simp [f₂, J, h1, h2]
  have hf₁_meas : Measurable f₁ := by
    rw [show f₁ = fun u ↦ J u + 1 from funext hf₁_eq]; exact hJ_meas.add measurable_const
  have hf₁_int (μ : EuclideanSpace ℝ (Fin 1)) : Integrable f₁ (multivariateGaussian μ 1) :=
    (integrable_const (21 : ℝ)).mono' hf₁_meas.aestronglyMeasurable (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs, hf₁_eq, abs_of_nonneg (by linarith [hJ_nonneg u])]
      linarith [hJ_le u])
  have hf₁_pos (μ : EuclideanSpace ℝ (Fin 1)) : 0 < ∫ u, f₁ u ∂multivariateGaussian μ 1 := by
    have hle : (1 : ℝ) ≤ ∫ u, f₁ u ∂multivariateGaussian μ 1 := by
      calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂multivariateGaussian μ 1 := by simp
        _ ≤ ∫ u, f₁ u ∂multivariateGaussian μ 1 :=
            integral_mono (integrable_const 1) (hf₁_int μ) fun u ↦ by
              rw [hf₁_eq]; linarith [hJ_nonneg u]
    linarith
  have hf₂_pos : 0 < ∫ u, f₂ u ∂multivariateGaussian 0 1 := by
    rw [show f₂ = fun u ↦ Real.exp (-J u / 1) from funext hf₂_eq]
    exact Optimization.integral_exp_neg_div_multivariateGaussian_pos_of_nonneg 0 1 hJ_meas
      hJ_nonneg one_pos
  have hexp2_lt : Real.exp 2 < 10 := by
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  have hexp_neg2_gt : (1 / 10 : ℝ) < Real.exp (-2) := by
    rw [Real.exp_neg, ← one_div]; exact one_div_lt_one_div_of_lt (Real.exp_pos 2) hexp2_lt
  have hexp_neg2_le : Real.exp (-2) ≤ 1 / 3 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (2 : ℝ)])
  have hslope₁ : 0 < (1 - 3 : ℝ) * (1 - Real.exp (-2)) + (21 - 3) * Real.exp (-2) := by linarith
  have hslope₂ : 0 < (1 - Real.exp (-2)) * (1 - Real.exp (-2)) +
      (Real.exp (-20) - Real.exp (-2)) * Real.exp (-2) := by
    have hexp22 : Real.exp (-20) * Real.exp (-2) = Real.exp (-22) := by
      rw [← Real.exp_add]; norm_num
    nlinarith [hexp22, Real.exp_pos (-22)]
  obtain ⟨d₁, hd₁_pos, hd₁⟩ := piecewise_fin1_log_integral_pos_deriv 3 1 21 (hf₁_pos 0) hslope₁
  obtain ⟨d₂, hd₂_pos, hd₂⟩ :=
    piecewise_fin1_log_integral_pos_deriv (Real.exp (-2)) 1 (Real.exp (-20)) hf₂_pos hslope₂
  have h_pos_evt {φ : ℝ → ℝ} {d : ℝ} (hd_pos : 0 < d) (hd : HasDerivAt φ d 0) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), φ 0 < φ t := by
    filter_upwards [hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hd_pos),
      self_mem_nhdsWithin] with t hst ht_pos
    simp only [zero_add, smul_eq_mul] at hst
    have hmul := mul_pos ht_pos hst
    rw [mul_inv_cancel_left₀ (ne_of_gt ht_pos)] at hmul
    exact sub_pos.mp hmul
  obtain ⟨t, hlt₁, hlt₂⟩ := ((h_pos_evt hd₁_pos hd₁).and (h_pos_evt hd₂_pos hd₂)).exists
  refine ⟨J, 0, t • e₀, hJ_meas, hJ_nonneg, hJ_bdd, ?_, ?_⟩
  · simp only [zero_smul] at hlt₁
    have hf1_lt := (Real.log_lt_log_iff (hf₁_pos 0) (hf₁_pos (t • e₀))).mp hlt₁
    have hJ_int (μ : EuclideanSpace ℝ (Fin 1)) : Integrable J (multivariateGaussian μ 1) :=
      (integrable_const (20 : ℝ)).mono' hJ_meas.aestronglyMeasurable (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hJ_nonneg u)]; exact hJ_le u)
    have hadd (μ : EuclideanSpace ℝ (Fin 1)) :
        ∫ u, f₁ u ∂multivariateGaussian μ 1 = (∫ u, J u ∂multivariateGaussian μ 1) + 1 := by
      simp_rw [hf₁_eq]; rw [integral_add (hJ_int μ) (integrable_const 1)]; simp
    linarith [hadd 0, hadd (t • e₀)]
  · simp only [zero_smul] at hlt₂
    rw [mppiExpLogUtility_apply, mppiExpLogUtility_apply,
      show (fun u ↦ Real.exp (-J u / 1)) = f₂ from (funext hf₂_eq).symm]
    exact hlt₂

end LogUtilityOrderCounterexample

end LogUtilityAndFreeEnergy

/-! ### Section 2: Information-Theoretic Weights and Natural-Gradient Equivalence -/

section FrequencyNaturalGradient

/-- Continuous MPPI importance weight `w(v) = (∫ u, exp (-J u / λ) ∂μ)⁻¹ * exp (-J v / λ)`. -/
def mppiContinuousWeight {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (lam : ℝ) (J : Ω → ℝ)
    (v : Ω) : ℝ := (∫ u, Real.exp (-J u / lam) ∂μ)⁻¹ * Real.exp (-J v / lam)

/-- Function-level definitional formula for `mppiContinuousWeight`. -/
theorem mppiContinuousWeight_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (lam : ℝ)
    (J : Ω → ℝ) :
    mppiContinuousWeight μ lam J =
      fun v ↦ (∫ u, Real.exp (-J u / lam) ∂μ)⁻¹ * Real.exp (-J v / lam) := rfl

/-- Pointwise evaluation formula for `mppiContinuousWeight`. -/
@[simp, grind =]
theorem mppiContinuousWeight_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (lam : ℝ)
    (J : Ω → ℝ) (v : Ω) :
    mppiContinuousWeight μ lam J v =
      (∫ u, Real.exp (-J u / lam) ∂μ)⁻¹ * Real.exp (-J v / lam) := rfl

/-- `mppiContinuousWeight` is everywhere nonnegative. -/
theorem mppiContinuousWeight_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (lam : ℝ)
    (J : Ω → ℝ) (v : Ω) : 0 ≤ mppiContinuousWeight μ lam J v := by
  rw [mppiContinuousWeight_apply]
  exact mul_nonneg (inv_nonneg.mpr (integral_nonneg fun _ ↦ (Real.exp_pos _).le))
    (Real.exp_pos _).le

/-- Whenever the partition integral is strictly positive, `mppiContinuousWeight` integrates to `1`.
-/
theorem integral_mppiContinuousWeight_eq_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (lam : ℝ) (J : Ω → ℝ) (h_pos : 0 < ∫ u, Real.exp (-J u / lam) ∂μ) :
    ∫ v, mppiContinuousWeight μ lam J v ∂μ = 1 := by
  simp_rw [mppiContinuousWeight_apply]; rw [integral_const_mul, inv_mul_cancel₀ h_pos.ne']

/-- Frequency-subsumed cost `\check{J}(U) = J(Ψ(U))` pulling back a time-domain cost `J`. -/
def freqSubsumedCost (T : ℕ) (J : EuclideanSpace ℝ (Fin T) → ℝ)
    (U : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) : ℝ :=
  J ((ZMod.hermitianSynthMatrix T).toEuclideanLin U)

/-- Function-level definitional formula for `freqSubsumedCost`. -/
theorem freqSubsumedCost_def (T : ℕ) (J : EuclideanSpace ℝ (Fin T) → ℝ) :
    freqSubsumedCost T J = fun U ↦ J ((ZMod.hermitianSynthMatrix T).toEuclideanLin U) := rfl

/-- Pointwise evaluation formula for `freqSubsumedCost`. -/
@[simp, grind =]
theorem freqSubsumedCost_apply (T : ℕ) (J : EuclideanSpace ℝ (Fin T) → ℝ)
    (U : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) :
    freqSubsumedCost T J U = J ((ZMod.hermitianSynthMatrix T).toEuclideanLin U) := rfl

/-- Measurability of `freqSubsumedCost` inherited from measurability of `J`. -/
theorem measurable_freqSubsumedCost {T : ℕ} {J : EuclideanSpace ℝ (Fin T) → ℝ} (hJ : Measurable J) :
    Measurable (freqSubsumedCost T J) := by
  rw [freqSubsumedCost_def]
  exact hJ.comp
    (ZMod.hermitianSynthMatrix T).toEuclideanLin.continuous_of_finiteDimensional.measurable

/-- Nonnegativity of `freqSubsumedCost` inherited from nonnegativity of `J`. -/
theorem freqSubsumedCost_nonneg {T : ℕ} {J : EuclideanSpace ℝ (Fin T) → ℝ} (hJ : ∀ v, 0 ≤ J v)
    (U : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) : 0 ≤ freqSubsumedCost T J U := hJ _

/-- Lower-boundedness of `Set.range (freqSubsumedCost T J)` inherited from `BddBelow (Set.range J)`.
-/
theorem bddBelow_range_freqSubsumedCost {T : ℕ} {J : EuclideanSpace ℝ (Fin T) → ℝ}
    (hJ : BddBelow (Set.range J)) : BddBelow (Set.range (freqSubsumedCost T J)) := by
  obtain ⟨B, hB⟩ := hJ; exact ⟨B, by rintro _ ⟨U, rfl⟩; exact hB ⟨_, rfl⟩⟩

/-- Frequency-domain diagonal covariance matrix using the parity-aware exact variance profile. -/
def exactFreqDiagCovMatrix (T : ℕ) (γ σ : ℝ) :
    Matrix (ZMod.HermitianFreqCoord T) (ZMod.HermitianFreqCoord T) ℝ :=
  Matrix.diagonal (ZMod.packHermitianVar T (exactColoredFreqVar T γ σ))

/-- Matrix-level definitional formula for `exactFreqDiagCovMatrix`. -/
theorem exactFreqDiagCovMatrix_def (T : ℕ) (γ σ : ℝ) :
    exactFreqDiagCovMatrix T γ σ =
      Matrix.diagonal (ZMod.packHermitianVar T (exactColoredFreqVar T γ σ)) := rfl

/-- Entrywise evaluation formula for `exactFreqDiagCovMatrix`. -/
theorem exactFreqDiagCovMatrix_apply (T : ℕ) (γ σ : ℝ) (i j : ZMod.HermitianFreqCoord T) :
    exactFreqDiagCovMatrix T γ σ i j =
      Matrix.diagonal (ZMod.packHermitianVar T (exactColoredFreqVar T γ σ)) i j := rfl

/-- Frequency-domain diagonal covariance matrix using the paper variance profile. -/
def paperFreqDiagCovMatrix (T : ℕ) (γ σ : ℝ) :
    Matrix (ZMod.HermitianFreqCoord T) (ZMod.HermitianFreqCoord T) ℝ :=
  Matrix.diagonal (ZMod.packHermitianVar T (paperColoredFreqVar T γ σ))

/-- Matrix-level definitional formula for `paperFreqDiagCovMatrix`. -/
theorem paperFreqDiagCovMatrix_def (T : ℕ) (γ σ : ℝ) :
    paperFreqDiagCovMatrix T γ σ =
      Matrix.diagonal (ZMod.packHermitianVar T (paperColoredFreqVar T γ σ)) := rfl

/-- Entrywise evaluation formula for `paperFreqDiagCovMatrix`. -/
theorem paperFreqDiagCovMatrix_apply (T : ℕ) (γ σ : ℝ) (i j : ZMod.HermitianFreqCoord T) :
    paperFreqDiagCovMatrix T γ σ i j =
      Matrix.diagonal (ZMod.packHermitianVar T (paperColoredFreqVar T γ σ)) i j := rfl

/-- `exactFreqDiagCovMatrix` is positive semidefinite for all parameters `T, γ, σ`. -/
theorem posSemidef_exactFreqDiagCovMatrix (T : ℕ) (γ σ : ℝ) :
    (exactFreqDiagCovMatrix T γ σ).PosSemidef := by
  rw [exactFreqDiagCovMatrix_def]
  exact Matrix.PosSemidef.diagonal
    (ProbabilityTheory.packHermitianVar_nonneg T (exactColoredFreqVar_nonneg T γ σ))

/-- `paperFreqDiagCovMatrix` is positive semidefinite for all parameters `T, γ, σ`. -/
theorem posSemidef_paperFreqDiagCovMatrix (T : ℕ) (γ σ : ℝ) :
    (paperFreqDiagCovMatrix T γ σ).PosSemidef := by
  rw [paperFreqDiagCovMatrix_def]
  exact Matrix.PosSemidef.diagonal
    (ProbabilityTheory.packHermitianVar_nonneg T (paperColoredFreqVar_nonneg T γ σ))

/-- For `0 < T` and `σ ≠ 0`, `exactFreqDiagCovMatrix` is strictly positive definite. -/
theorem posDef_exactFreqDiagCovMatrix {T : ℕ} (hT : 0 < T) (γ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    (exactFreqDiagCovMatrix T γ σ).PosDef := by
  rw [exactFreqDiagCovMatrix_def]; refine Matrix.PosDef.diagonal fun j ↦ ?_
  rw [ZMod.packHermitianVar_apply]; rcases j with ⟨⟩ | (⟨k, _⟩ | ⟨⟩) <;>
    exact exactColoredFreqVar_pos hT γ hσ _

/-- For `0 < T` and `σ ≠ 0`, `paperFreqDiagCovMatrix` is strictly positive definite. -/
theorem posDef_paperFreqDiagCovMatrix {T : ℕ} (hT : 0 < T) (γ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    (paperFreqDiagCovMatrix T γ σ).PosDef := by
  rw [paperFreqDiagCovMatrix_def]; refine Matrix.PosDef.diagonal fun j ↦ ?_
  rw [ZMod.packHermitianVar_apply]; rcases j with ⟨⟩ | (⟨k, _⟩ | ⟨⟩) <;>
    exact paperColoredFreqVar_pos hT γ hσ _

/-- Exponential partition integral pushforward identity for `exactColoredNoiseLaw`. -/
theorem integral_exp_freqSubsumedCost_eq (T : ℕ)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ σ lam : ℝ)
    {J : EuclideanSpace ℝ (Fin T) → ℝ} (hJ_meas : Measurable J) :
    ∫ U, Real.exp (-freqSubsumedCost T J U / lam)
        ∂multivariateGaussian μ_freq (exactFreqDiagCovMatrix T γ σ) =
      ∫ v, Real.exp (-J v / lam) ∂exactColoredNoiseLaw T μ_freq γ σ := by
  rw [exactColoredNoiseLaw_def, ← exactFreqDiagCovMatrix_def]
  let Ψ := (ZMod.hermitianSynthMatrix T).toEuclideanLin
  symm
  exact integral_map Ψ.continuous_of_finiteDimensional.measurable.aemeasurable
    (Real.continuous_exp.measurable.comp (hJ_meas.neg.div_const lam)).aestronglyMeasurable

/-- Log-utility pushforward identity between frequency sampling and `exactColoredNoiseLaw`. -/
theorem mppiExpLogUtility_freq_eq_time (T : ℕ)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ σ lam : ℝ)
    {J : EuclideanSpace ℝ (Fin T) → ℝ} (hJ_meas : Measurable J) :
    mppiExpLogUtility (multivariateGaussian μ_freq (exactFreqDiagCovMatrix T γ σ)) lam
        (freqSubsumedCost T J) =
      mppiExpLogUtility (exactColoredNoiseLaw T μ_freq γ σ) lam J := by
  rw [mppiExpLogUtility_apply, mppiExpLogUtility_apply,
    integral_exp_freqSubsumedCost_eq T μ_freq γ σ lam hJ_meas]

/-- Exponential partition integral pushforward identity for `paperColoredNoiseLaw`. -/
theorem integral_exp_paperFreqSubsumedCost_eq (T : ℕ)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ σ lam : ℝ)
    {J : EuclideanSpace ℝ (Fin T) → ℝ} (hJ_meas : Measurable J) :
    ∫ U, Real.exp (-freqSubsumedCost T J U / lam)
        ∂multivariateGaussian μ_freq (paperFreqDiagCovMatrix T γ σ) =
      ∫ v, Real.exp (-J v / lam) ∂paperColoredNoiseLaw T μ_freq γ σ := by
  rw [paperColoredNoiseLaw_def, ← paperFreqDiagCovMatrix_def]
  let Ψ := (ZMod.hermitianSynthMatrix T).toEuclideanLin
  symm
  exact integral_map Ψ.continuous_of_finiteDimensional.measurable.aemeasurable
    (Real.continuous_exp.measurable.comp (hJ_meas.neg.div_const lam)).aestronglyMeasurable

/-- Log-utility pushforward identity between frequency sampling and `paperColoredNoiseLaw`. -/
theorem mppiExpLogUtility_paperFreq_eq_time (T : ℕ)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ σ lam : ℝ)
    {J : EuclideanSpace ℝ (Fin T) → ℝ} (hJ_meas : Measurable J) :
    mppiExpLogUtility (multivariateGaussian μ_freq (paperFreqDiagCovMatrix T γ σ)) lam
        (freqSubsumedCost T J) =
      mppiExpLogUtility (paperColoredNoiseLaw T μ_freq γ σ) lam J := by
  rw [mppiExpLogUtility_apply, mppiExpLogUtility_apply,
    integral_exp_paperFreqSubsumedCost_eq T μ_freq γ σ lam hJ_meas]

private lemma integral_weighted_pushforward_eq {T : ℕ}
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T))
    (S_freq : Matrix (ZMod.HermitianFreqCoord T) (ZMod.HermitianFreqCoord T) ℝ)
    {lam : ℝ} (hlam : 0 < lam) {J : EuclideanSpace ℝ (Fin T) → ℝ} (hJ_meas : Measurable J)
    (hJ_bdd : BddBelow (Set.range J)) :
    let Ψ := (ZMod.hermitianSynthMatrix T).toEuclideanLin
    let ν_time := (multivariateGaussian μ_freq S_freq).map Ψ
    let η := ∫ U, Real.exp (-freqSubsumedCost T J U / lam) ∂multivariateGaussian μ_freq S_freq
    Ψ (∫ U, (η⁻¹ * Real.exp (-freqSubsumedCost T J U / lam)) • U
        ∂multivariateGaussian μ_freq S_freq) =
      ∫ v, mppiContinuousWeight ν_time lam J v • v ∂ν_time := by
  intro Ψ ν_time η
  obtain ⟨B, hB⟩ := hJ_bdd
  have hΨ_cont : Continuous Ψ := Ψ.continuous_of_finiteDimensional
  have hJ_freq_meas : Measurable (freqSubsumedCost T J) := measurable_freqSubsumedCost hJ_meas
  have hbound : ∀ U, |Real.exp (-freqSubsumedCost T J U / lam)| ≤ Real.exp (-B / lam) := fun U ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (hB ⟨Ψ U, rfl⟩)) hlam.le)
  have h_int : Integrable (fun U ↦ (η⁻¹ * Real.exp (-freqSubsumedCost T J U / lam)) • U)
      (multivariateGaussian μ_freq S_freq) := by
    refine ((IsGaussian.integrable_id
      (μ := multivariateGaussian μ_freq S_freq)).norm.const_mul
        (|η⁻¹| * Real.exp (-B / lam))).mono'
      (((measurable_const.mul (Real.continuous_exp.measurable.comp
        (hJ_freq_meas.neg.div_const lam))).smul measurable_id).aestronglyMeasurable)
      (ae_of_all _ fun U ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hbound U) (abs_nonneg _)) (norm_nonneg U)
  have hη_eq : η = ∫ v, Real.exp (-J v / lam) ∂ν_time := by
    dsimp [η, ν_time]; symm
    exact integral_map hΨ_cont.measurable.aemeasurable
      (Real.continuous_exp.measurable.comp (hJ_meas.neg.div_const lam)).aestronglyMeasurable
  have hcomm : Ψ (∫ U, (η⁻¹ * Real.exp (-freqSubsumedCost T J U / lam)) • U
      ∂multivariateGaussian μ_freq S_freq) = ∫ U, Ψ ((η⁻¹ * Real.exp (-freqSubsumedCost T J U /
        lam)) • U) ∂multivariateGaussian μ_freq S_freq :=
    (Ψ.toContinuousLinearMap.integral_comp_comm h_int).symm
  rw [hcomm]
  have hsmul : (fun U ↦ Ψ ((η⁻¹ * Real.exp (-freqSubsumedCost T J U / lam)) • U)) =
      fun U ↦ (η⁻¹ * Real.exp (-J (Ψ U) / lam)) • Ψ U := by
    ext U; rw [map_smul, freqSubsumedCost_apply]
  have hmap := integral_map (μ := multivariateGaussian μ_freq S_freq)
    hΨ_cont.measurable.aemeasurable (((measurable_const.mul (Real.continuous_exp.measurable.comp
      (hJ_meas.neg.div_const lam))).smul measurable_id).aestronglyMeasurable)
    (f := fun v : EuclideanSpace ℝ (Fin T) ↦ (η⁻¹ * Real.exp (-J v / lam)) • v)
  rw [hsmul, ← hmap]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  simp only [mppiContinuousWeight_apply, hη_eq]

/-- Hilbert-space gradient `HasGradientAt` of the frequency-domain log-utility under
`exactFreqDiagCovMatrix`. -/
theorem hasGradientAt_freqLogUtility {T : ℕ} (hT : 0 < T)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ : ℝ) {σ lam : ℝ}
    (hσ : σ ≠ 0) (hlam : 0 < lam) {J : EuclideanSpace ℝ (Fin T) → ℝ}
    (hJ_meas : Measurable J) (hJ_bdd : BddBelow (Set.range J)) :
    let ν := multivariateGaussian μ_freq (exactFreqDiagCovMatrix T γ σ)
    HasGradientAt
      (fun μ ↦ mppiExpLogUtility (multivariateGaussian μ (exactFreqDiagCovMatrix T γ σ)) lam
        (freqSubsumedCost T J))
      ((exactFreqDiagCovMatrix T γ σ)⁻¹.toEuclideanLin
        (∫ U, mppiContinuousWeight ν lam (freqSubsumedCost T J) U • (U - μ_freq) ∂ν))
      μ_freq := by
  intro ν
  simpa only [mppiExpLogUtility_def, mppiContinuousWeight_apply] using
    Optimization.hasGradientAt_log_integral_exp_multivariateGaussian
      (posDef_exactFreqDiagCovMatrix hT γ hσ) μ_freq (measurable_freqSubsumedCost hJ_meas)
      (bddBelow_range_freqSubsumedCost hJ_bdd) hlam

/-- Explicit `gradient` formula for the frequency-domain log-utility under `exactFreqDiagCovMatrix`.
-/
theorem gradient_freqLogUtility_eq {T : ℕ} (hT : 0 < T)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ : ℝ) {σ lam : ℝ}
    (hσ : σ ≠ 0) (hlam : 0 < lam) {J : EuclideanSpace ℝ (Fin T) → ℝ}
    (hJ_meas : Measurable J) (hJ_bdd : BddBelow (Set.range J)) :
    let ν := multivariateGaussian μ_freq (exactFreqDiagCovMatrix T γ σ)
    gradient
        (fun μ ↦ mppiExpLogUtility (multivariateGaussian μ (exactFreqDiagCovMatrix T γ σ)) lam
          (freqSubsumedCost T J)) μ_freq =
      (exactFreqDiagCovMatrix T γ σ)⁻¹.toEuclideanLin
        (∫ U, mppiContinuousWeight ν lam (freqSubsumedCost T J) U • (U - μ_freq) ∂ν) :=
  (hasGradientAt_freqLogUtility hT μ_freq γ hσ hlam hJ_meas hJ_bdd).gradient

/-- **Natural-Gradient Colored-MPPI Pushforward Equivalence**: preconditioning the frequency-domain
Euclidean gradient by `exactFreqDiagCovMatrix T γ σ` and pushing forward via `Ψ` equals the
importance-weighted time-domain perturbation under `exactColoredNoiseLaw`. -/
theorem naturalGrad_freqLogUtility_pushforward_eq {T : ℕ} (hT : 0 < T)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ : ℝ) {σ lam : ℝ}
    (hσ : σ ≠ 0) (hlam : 0 < lam) {J : EuclideanSpace ℝ (Fin T) → ℝ}
    (hJ_meas : Measurable J) (hJ_bdd : BddBelow (Set.range J)) :
    let Ψ := (ZMod.hermitianSynthMatrix T).toEuclideanLin
    Ψ ((exactFreqDiagCovMatrix T γ σ).toEuclideanLin
        (gradient (fun μ ↦ mppiExpLogUtility
          (multivariateGaussian μ (exactFreqDiagCovMatrix T γ σ)) lam (freqSubsumedCost T J))
          μ_freq)) =
      (∫ v, mppiContinuousWeight (exactColoredNoiseLaw T μ_freq γ σ) lam J v • v
        ∂exactColoredNoiseLaw T μ_freq γ σ) - Ψ μ_freq := by
  intro Ψ
  have hcov := Optimization.toEuclideanLin_cov_log_integral_exp_grad
    (posDef_exactFreqDiagCovMatrix hT γ hσ) μ_freq (measurable_freqSubsumedCost hJ_meas)
    (bddBelow_range_freqSubsumedCost hJ_bdd) hlam
  simp only [mppiExpLogUtility_apply]
  rw [hcov, map_sub]; congr 1
  rw [exactColoredNoiseLaw_def, ← exactFreqDiagCovMatrix_def]
  exact integral_weighted_pushforward_eq μ_freq (exactFreqDiagCovMatrix T γ σ) hlam hJ_meas hJ_bdd

/-- **Natural-Gradient Colored-MPPI Update Step Equivalence**: for any step size `α : ℝ`, pushing
forward the covariance-preconditioned frequency-domain ascent step along `Ψ` equals the exact
time-domain MPPI interpolation update under `exactColoredNoiseLaw`. -/
theorem naturalGrad_freqLogUtility_step_pushforward_eq {T : ℕ} (hT : 0 < T)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ : ℝ) {σ lam : ℝ}
    (hσ : σ ≠ 0) (hlam : 0 < lam) (α : ℝ) {J : EuclideanSpace ℝ (Fin T) → ℝ}
    (hJ_meas : Measurable J) (hJ_bdd : BddBelow (Set.range J)) :
    let Ψ := (ZMod.hermitianSynthMatrix T).toEuclideanLin
    Ψ (μ_freq + α • (exactFreqDiagCovMatrix T γ σ).toEuclideanLin
        (gradient (fun μ ↦ mppiExpLogUtility
          (multivariateGaussian μ (exactFreqDiagCovMatrix T γ σ)) lam (freqSubsumedCost T J))
          μ_freq)) =
      (1 - α) • Ψ μ_freq +
        α • ∫ v, mppiContinuousWeight (exactColoredNoiseLaw T μ_freq γ σ) lam J v • v
          ∂exactColoredNoiseLaw T μ_freq γ σ := by
  intro Ψ
  rw [map_add, map_smul,
    naturalGrad_freqLogUtility_pushforward_eq hT μ_freq γ hσ hlam hJ_meas hJ_bdd,
    smul_sub, sub_smul, one_smul]
  abel

/-- **Frequency-to-Time Natural-Gradient Equivalence**: the preconditioned frequency-domain ascent
step pushed forward by `Ψ` also coincides with the time-domain natural-gradient MPPI step under
the circulant spectral covariance `ZMod.hermitianSpectralCovMatrix T (exactColoredFreqVar T γ σ)`.
-/
theorem naturalGrad_freqLogUtility_eq_timeDomain {T : ℕ} (hT : 0 < T)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ : ℝ) {σ lam : ℝ}
    (hσ : σ ≠ 0) (hlam : 0 < lam) (α : ℝ) {J : EuclideanSpace ℝ (Fin T) → ℝ}
    (hJ_meas : Measurable J) (hJ_bdd : BddBelow (Set.range J)) :
    let Ψ := (ZMod.hermitianSynthMatrix T).toEuclideanLin
    let S_time := ZMod.hermitianSpectralCovMatrix T (exactColoredFreqVar T γ σ)
    Ψ (μ_freq + α • (exactFreqDiagCovMatrix T γ σ).toEuclideanLin
        (gradient (fun μ ↦ mppiExpLogUtility
          (multivariateGaussian μ (exactFreqDiagCovMatrix T γ σ)) lam (freqSubsumedCost T J))
          μ_freq)) =
      Ψ μ_freq + α • S_time.toEuclideanLin
        (gradient (fun μ_t ↦ mppiExpLogUtility (multivariateGaussian μ_t S_time) lam J)
          (Ψ μ_freq)) := by
  intro Ψ S_time
  rw [naturalGrad_freqLogUtility_step_pushforward_eq hT μ_freq γ hσ hlam α hJ_meas hJ_bdd]
  have hS_time : S_time.PosDef := posDef_coloredSpectralCovMatrix hT γ hσ
  have hstep := Optimization.mppiPreconditionedStep_exp_eq hS_time (Ψ μ_freq) α hJ_meas hJ_bdd hlam
  have hlaw := exactColoredNoiseLaw_eq_multivariateGaussian T μ_freq γ σ
  simp only [mppiExpLogUtility_apply]
  rw [hstep, ← hlaw]; simp only [mppiContinuousWeight_apply]
  rfl

/-- Hilbert-space gradient `HasGradientAt` of the frequency-domain log-utility under
`paperFreqDiagCovMatrix`. -/
theorem hasGradientAt_paperFreqLogUtility {T : ℕ} (hT : 0 < T)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ : ℝ) {σ lam : ℝ}
    (hσ : σ ≠ 0) (hlam : 0 < lam) {J : EuclideanSpace ℝ (Fin T) → ℝ}
    (hJ_meas : Measurable J) (hJ_bdd : BddBelow (Set.range J)) :
    let ν := multivariateGaussian μ_freq (paperFreqDiagCovMatrix T γ σ)
    HasGradientAt
      (fun μ ↦ mppiExpLogUtility (multivariateGaussian μ (paperFreqDiagCovMatrix T γ σ)) lam
        (freqSubsumedCost T J))
      ((paperFreqDiagCovMatrix T γ σ)⁻¹.toEuclideanLin
        (∫ U, mppiContinuousWeight ν lam (freqSubsumedCost T J) U • (U - μ_freq) ∂ν))
      μ_freq := by
  intro ν
  simpa only [mppiExpLogUtility_def, mppiContinuousWeight_apply] using
    Optimization.hasGradientAt_log_integral_exp_multivariateGaussian
      (posDef_paperFreqDiagCovMatrix hT γ hσ) μ_freq (measurable_freqSubsumedCost hJ_meas)
      (bddBelow_range_freqSubsumedCost hJ_bdd) hlam

/-- Natural-gradient pushforward equivalence for `paperColoredNoiseLaw`. -/
theorem naturalGrad_paperFreqLogUtility_pushforward_eq {T : ℕ} (hT : 0 < T)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ : ℝ) {σ lam : ℝ}
    (hσ : σ ≠ 0) (hlam : 0 < lam) {J : EuclideanSpace ℝ (Fin T) → ℝ}
    (hJ_meas : Measurable J) (hJ_bdd : BddBelow (Set.range J)) :
    let Ψ := (ZMod.hermitianSynthMatrix T).toEuclideanLin
    Ψ ((paperFreqDiagCovMatrix T γ σ).toEuclideanLin
        (gradient (fun μ ↦ mppiExpLogUtility
          (multivariateGaussian μ (paperFreqDiagCovMatrix T γ σ)) lam (freqSubsumedCost T J))
          μ_freq)) =
      (∫ v, mppiContinuousWeight (paperColoredNoiseLaw T μ_freq γ σ) lam J v • v
        ∂paperColoredNoiseLaw T μ_freq γ σ) - Ψ μ_freq := by
  intro Ψ
  have hcov := Optimization.toEuclideanLin_cov_log_integral_exp_grad
    (posDef_paperFreqDiagCovMatrix hT γ hσ) μ_freq (measurable_freqSubsumedCost hJ_meas)
    (bddBelow_range_freqSubsumedCost hJ_bdd) hlam
  simp only [mppiExpLogUtility_apply]
  rw [hcov, map_sub]; congr 1
  rw [paperColoredNoiseLaw_def, ← paperFreqDiagCovMatrix_def]
  exact integral_weighted_pushforward_eq μ_freq (paperFreqDiagCovMatrix T γ σ) hlam hJ_meas hJ_bdd

/-- Multi-step natural-gradient equivalence for `paperColoredNoiseLaw`. -/
theorem naturalGrad_paperFreqLogUtility_step_pushforward_eq {T : ℕ} (hT : 0 < T)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ : ℝ) {σ lam : ℝ}
    (hσ : σ ≠ 0) (hlam : 0 < lam) (α : ℝ) {J : EuclideanSpace ℝ (Fin T) → ℝ}
    (hJ_meas : Measurable J) (hJ_bdd : BddBelow (Set.range J)) :
    let Ψ := (ZMod.hermitianSynthMatrix T).toEuclideanLin
    Ψ (μ_freq + α • (paperFreqDiagCovMatrix T γ σ).toEuclideanLin
        (gradient (fun μ ↦ mppiExpLogUtility
          (multivariateGaussian μ (paperFreqDiagCovMatrix T γ σ)) lam (freqSubsumedCost T J))
          μ_freq)) =
      (1 - α) • Ψ μ_freq +
        α • ∫ v, mppiContinuousWeight (paperColoredNoiseLaw T μ_freq γ σ) lam J v • v
          ∂paperColoredNoiseLaw T μ_freq γ σ := by
  intro Ψ
  rw [map_add, map_smul,
    naturalGrad_paperFreqLogUtility_pushforward_eq hT μ_freq γ hσ hlam hJ_meas hJ_bdd,
    smul_sub, sub_smul, one_smul]
  abel

section PreconditioningCounterexample

private def nyqCoord4 : ZMod.HermitianFreqCoord 4 :=
  Sum.inr (Sum.inr ((Equiv.cast (by simp [show Even 4 from ⟨2, rfl⟩])).symm ()))

private def altFunctional4 (v : EuclideanSpace ℝ (Fin 4)) : ℝ := v 0 - v 1 + v 2 - v 3

private lemma altFunctional4_hermitianSynth (u : EuclideanSpace ℝ (ZMod.HermitianFreqCoord 4)) :
    altFunctional4 ((ZMod.hermitianSynthMatrix 4).toEuclideanLin u) = u nyqCoord4 := by
  have hcoord (t : Fin 4) : ((ZMod.hermitianSynthMatrix 4).toEuclideanLin u) t =
      (4 : ℝ)⁻¹ * u (Sum.inl ()) + ((2 / (4 : ℝ)) * Real.cos (2 * Real.pi * 1 * t.val / 4) *
        u (Sum.inr (Sum.inl (0, false))) - (2 / (4 : ℝ)) * Real.sin (2 * Real.pi * 1 * t.val / 4) *
          u (Sum.inr (Sum.inl (0, true)))) + (4 : ℝ)⁻¹ * (-1 : ℝ) ^ t.val * u nyqCoord4 := by
    change (ZMod.hermitianSynthMatrix 4).mulVec u.ofLp t = _
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_subsingleton _ (), Fin.sum_univ_one, Fintype.sum_bool]
    simp only [ZMod.hermitianSynthMatrix_apply]; push_cast
    have hnyq :
        (∑ j : (if Even 4 then Unit else Empty),
          (4 : ℝ)⁻¹ * (-1 : ℝ) ^ t.val * u (Sum.inr (Sum.inr j))) =
          (4 : ℝ)⁻¹ * (-1 : ℝ) ^ t.val * u nyqCoord4 := by
      have heq : (if Even 4 then Unit else Empty) = Unit := by simp [show Even 4 from ⟨2, rfl⟩]
      refine (Fintype.sum_equiv (Equiv.cast heq).symm _ _ fun _ ↦ rfl).symm.trans ?_
      rw [Fintype.sum_subsingleton _ ()]; rfl
    rw [hnyq]; simp only [Fin.val_zero, Nat.cast_zero, zero_add]; ring
  change ((ZMod.hermitianSynthMatrix 4).toEuclideanLin u) 0 -
      ((ZMod.hermitianSynthMatrix 4).toEuclideanLin u) 1 +
      ((ZMod.hermitianSynthMatrix 4).toEuclideanLin u) 2 -
      ((ZMod.hermitianSynthMatrix 4).toEuclideanLin u) 3 = u nyqCoord4
  rw [hcoord 0, hcoord 1, hcoord 2, hcoord 3]
  rw [show (0 : Fin 4).val = 0 from rfl, show (1 : Fin 4).val = 1 from rfl,
    show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl]; push_cast
  have hc0 : Real.cos (2 * Real.pi * 1 * 0 / 4) = 1 := by simp
  have hs0 : Real.sin (2 * Real.pi * 1 * 0 / 4) = 0 := by simp
  have hc1 : Real.cos (2 * Real.pi * 1 * 1 / 4) = 0 := by
    rw [show (2 * Real.pi * 1 * 1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hs1 : Real.sin (2 * Real.pi * 1 * 1 / 4) = 1 := by
    rw [show (2 * Real.pi * 1 * 1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hc2 : Real.cos (2 * Real.pi * 1 * 2 / 4) = -1 := by
    rw [show (2 * Real.pi * 1 * 2 / 4 : ℝ) = Real.pi by ring, Real.cos_pi]
  have hs2 : Real.sin (2 * Real.pi * 1 * 2 / 4) = 0 := by
    rw [show (2 * Real.pi * 1 * 2 / 4 : ℝ) = Real.pi by ring, Real.sin_pi]
  have hc3 : Real.cos (2 * Real.pi * 1 * 3 / 4) = 0 := by
    rw [show (2 * Real.pi * 1 * 3 / 4 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have hs3 : Real.sin (2 * Real.pi * 1 * 3 / 4) = -1 := by
    rw [show (2 * Real.pi * 1 * 3 / 4 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  rw [hc0, hs0, hc1, hs1, hc2, hs2, hc3, hs3]; norm_num; ring

private lemma exactColoredFreqVar_four_two_one_two :
    exactColoredFreqVar 4 2 1 2 = 16 / 21 := by
  have hIco : Finset.Ico 1 ((4 + 1) / 2) = {1} := by decide
  have hex : exactZeta 4 2 = 189 / 64 := by
    rw [exactZeta_apply, hIco, show numFreqSamples 4 = 3 from rfl, Finset.sum_singleton]
    simp only [show Even 4 from ⟨2, rfl⟩, ite_true]; norm_num
  rw [exactColoredFreqVar_apply, unnormColoredVar_pos_freq 4 2 (by decide),
    show numFreqSamples 4 = 3 from rfl, hex]; norm_num

private lemma paperColoredFreqVar_four_two_one_two :
    paperColoredFreqVar 4 2 1 2 = 2 / 3 := by
  have hIco : Finset.Ico 1 (numFreqSamples 4) = {1, 2} := by decide
  have hpa : paperZeta 4 2 = 27 / 8 := by
    rw [paperZeta_apply, hIco, show numFreqSamples 4 = 3 from rfl]; norm_num
  rw [paperColoredFreqVar_apply, unnormColoredVar_pos_freq 4 2 (by decide),
    show numFreqSamples 4 = 3 from rfl, hpa]; norm_num

private lemma pos_integral_weight_nyqCoord4
    {S : Matrix (ZMod.HermitianFreqCoord 4) (ZMod.HermitianFreqCoord 4) ℝ}
    (hS : S.PosSemidef) (hv : 0 < S nyqCoord4 nyqCoord4) :
    let J_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord 4) → ℝ :=
      fun U ↦ if 0 ≤ U nyqCoord4 then 0 else 1
    let η := ∫ U, Real.exp (-J_freq U / 1) ∂multivariateGaussian 0 S
    0 < (∫ U, (η⁻¹ * Real.exp (-J_freq U / 1)) • U ∂multivariateGaussian 0 S) nyqCoord4 := by
  intro J_freq η
  let projN : EuclideanSpace ℝ (ZMod.HermitianFreqCoord 4) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) nyqCoord4
  have hJ_meas : Measurable J_freq :=
    Measurable.ite (measurableSet_Ici.preimage projN.continuous.measurable)
      measurable_const measurable_const
  have hJ_nonneg : ∀ U, 0 ≤ J_freq U := fun U ↦ by dsimp [J_freq]; split_ifs <;> norm_num
  have hη : 0 < η := Optimization.integral_exp_neg_div_multivariateGaussian_pos_of_nonneg 0 S
    hJ_meas hJ_nonneg one_pos
  have hint : Integrable (fun U ↦ (η⁻¹ * Real.exp (-J_freq U / 1)) • U)
      (multivariateGaussian 0 S) := by
    refine ((IsGaussian.integrable_id (μ := multivariateGaussian 0 S)).norm.const_mul
      (|η⁻¹| * 1)).mono' (((measurable_const.mul (Real.continuous_exp.measurable.comp
        (hJ_meas.neg.div_const 1))).smul measurable_id).aestronglyMeasurable)
      (ae_of_all _ fun U ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have hfb : |Real.exp (-J_freq U / 1)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _), div_one, Real.exp_le_one_iff, neg_nonpos]; exact hJ_nonneg U
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfb (abs_nonneg _)) (norm_nonneg U)
  have hproj : (∫ U, (η⁻¹ * Real.exp (-J_freq U / 1)) • U ∂multivariateGaussian 0 S) nyqCoord4 =
      η⁻¹ * ∫ U, Real.exp (-J_freq U / 1) * U nyqCoord4 ∂multivariateGaussian 0 S := by
    rw [show (∫ U, (η⁻¹ * Real.exp (-J_freq U / 1)) • U ∂multivariateGaussian 0 S) nyqCoord4 =
        projN (∫ U, (η⁻¹ * Real.exp (-J_freq U / 1)) • U ∂multivariateGaussian 0 S) from rfl,
      (projN.integral_comp_comm hint).symm]
    have hfun : (fun U : EuclideanSpace ℝ (ZMod.HermitianFreqCoord 4) ↦
        projN ((η⁻¹ * Real.exp (-J_freq U / 1)) • U)) =
        fun U ↦ η⁻¹ * (Real.exp (-J_freq U / 1) * U nyqCoord4) := by
      ext U; simp [projN, mul_assoc]
    rw [hfun, integral_const_mul]
  let a : ℝ := (1 + Real.exp (-1)) / 2
  let b : ℝ := (1 - Real.exp (-1)) / 2
  have hb_pos : 0 < b := by
    dsimp [b]; linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hdecomp : ∀ U : EuclideanSpace ℝ (ZMod.HermitianFreqCoord 4),
      Real.exp (-J_freq U / 1) * U nyqCoord4 = a * U nyqCoord4 + b * |U nyqCoord4| := fun U ↦ by
    dsimp [J_freq, a, b]; split_ifs with h
    · rw [neg_zero, zero_div, Real.exp_zero, abs_of_nonneg h]; ring
    · push Not at h; rw [div_one, abs_of_neg h]; ring
  have hU_int : Integrable (fun U : EuclideanSpace ℝ (ZMod.HermitianFreqCoord 4) ↦ U nyqCoord4)
      (multivariateGaussian 0 S) := projN.integrable_comp IsGaussian.integrable_id
  have hmp : (multivariateGaussian (0 : EuclideanSpace ℝ (ZMod.HermitianFreqCoord 4)) S).map
      (fun U ↦ U nyqCoord4) = gaussianReal 0 (S nyqCoord4 nyqCoord4).toNNReal := by
    simpa using (measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := nyqCoord4)).map_eq
  have habs_pos : 0 < ∫ U : EuclideanSpace ℝ (ZMod.HermitianFreqCoord 4), |U nyqCoord4|
      ∂multivariateGaussian 0 S := by
    have hval : ∫ U : EuclideanSpace ℝ (ZMod.HermitianFreqCoord 4), |U nyqCoord4|
        ∂multivariateGaussian 0 S = √(2 * ((S nyqCoord4 nyqCoord4).toNNReal : ℝ) / Real.pi) := by
      rw [← TauCeti.Probability.integral_abs_gaussianReal (S nyqCoord4 nyqCoord4).toNNReal, ← hmp,
        integral_map (by fun_prop) (by fun_prop)]
    rw [hval, Real.coe_toNNReal _ hv.le]
    exact Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hv) Real.pi_pos)
  rw [hproj]; simp_rw [hdecomp]
  rw [integral_add (hU_int.const_mul a) (hU_int.abs.const_mul b), integral_const_mul,
    integral_eval_multivariateGaussian 0 S nyqCoord4]
  simp only [PiLp.zero_apply, mul_zero, zero_add, integral_const_mul]
  exact mul_pos (inv_pos.mpr hη) (mul_pos hb_pos habs_pos)

private lemma unpreconditioned_freq_grad_ne_aux
    {v : ℕ → ℝ} (hv_pos : ∀ n, 0 < v n) (hv2_ne : v 2 ≠ 1)
    (J : EuclideanSpace ℝ (Fin 4) → ℝ)
    (hJ_eq : freqSubsumedCost 4 J = fun U ↦ if 0 ≤ U nyqCoord4 then 0 else 1)
    (hJ_meas : Measurable J) (hJ_bdd_below : BddBelow (Set.range J)) :
    let Ψ := (ZMod.hermitianSynthMatrix 4).toEuclideanLin
    let S_freq := Matrix.diagonal (ZMod.packHermitianVar 4 v)
    let ν_time := (multivariateGaussian 0 S_freq).map Ψ
    (Ψ (gradient (fun μ ↦ mppiExpLogUtility (multivariateGaussian μ S_freq) 1
        (freqSubsumedCost 4 J)) 0) ≠
      ∫ x, mppiContinuousWeight ν_time 1 J x • x ∂ν_time) ∧
    (Ψ (S_freq.toEuclideanLin (gradient (fun μ ↦ mppiExpLogUtility (multivariateGaussian μ S_freq)
        1 (freqSubsumedCost 4 J)) 0)) =
      ∫ x, mppiContinuousWeight ν_time 1 J x • x ∂ν_time) := by
  intro Ψ S_freq ν_time
  have hS_posdef : S_freq.PosDef := Matrix.PosDef.diagonal fun j ↦ by
    rw [ZMod.packHermitianVar_apply]; rcases j with ⟨⟩ | (⟨k, _⟩ | ⟨⟩) <;> exact hv_pos _
  have hcov := Optimization.toEuclideanLin_cov_log_integral_exp_grad hS_posdef 0
    (measurable_freqSubsumedCost hJ_meas) (bddBelow_range_freqSubsumedCost hJ_bdd_below) one_pos
  have hnat : Ψ (S_freq.toEuclideanLin (gradient (fun μ ↦ mppiExpLogUtility
      (multivariateGaussian μ S_freq) 1 (freqSubsumedCost 4 J)) 0)) =
      ∫ x, mppiContinuousWeight ν_time 1 J x • x ∂ν_time := by
    simp only [mppiExpLogUtility_apply]
    rw [hcov, sub_zero]
    exact integral_weighted_pushforward_eq 0 S_freq one_pos hJ_meas hJ_bdd_below
  refine ⟨fun heq ↦ ?_, hnat⟩
  have hS_nyq : S_freq nyqCoord4 nyqCoord4 = v 2 := by
    dsimp [S_freq]; rw [Matrix.diagonal_apply_eq]; rfl
  have hpos' : 0 < (S_freq.toEuclideanLin (gradient (fun μ ↦ mppiExpLogUtility
      (multivariateGaussian μ S_freq) 1 (freqSubsumedCost 4 J)) 0)) nyqCoord4 := by
    simp only [mppiExpLogUtility_apply]; rw [hcov, sub_zero, hJ_eq]
    exact pos_integral_weight_nyqCoord4 hS_posdef.posSemidef (hS_nyq ▸ hv_pos 2)
  let g := gradient (fun μ ↦ mppiExpLogUtility (multivariateGaussian μ S_freq) 1
    (freqSubsumedCost 4 J)) 0
  have hpos : 0 < (S_freq.toEuclideanLin g) nyqCoord4 := hpos'
  have hscale : (S_freq.toEuclideanLin g) nyqCoord4 = v 2 * g nyqCoord4 := by
    change (S_freq *ᵥ g.ofLp) nyqCoord4 = v 2 * g nyqCoord4
    dsimp [S_freq]; rw [Matrix.mulVec_diagonal]
    have hpack : ZMod.packHermitianVar 4 v nyqCoord4 = v 2 := rfl; rw [hpack]
  have halt_eq : altFunctional4 (Ψ g) = altFunctional4 (Ψ (S_freq.toEuclideanLin g)) := by
    rw [heq, hnat]
  rw [altFunctional4_hermitianSynth, altFunctional4_hermitianSynth, hscale] at halt_eq
  have hg_ne : g nyqCoord4 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hscale; linarith
  exact hv2_ne (mul_right_cancel₀ hg_ne (by linarith))

/-- **Preconditioning necessity counterexample**: at `T = 4, γ = 2, σ = 1, lam = 1, μ_freq = 0`,
there exists a measurable nonnegative bounded cost `J` whose unpreconditioned frequency gradient
differs from the time-domain weighted perturbation under both `exactColoredNoiseLaw` and
`paperColoredNoiseLaw`, while covariance preconditioning restores equality. -/
theorem counterexample_unpreconditioned_freq_gradient_ne :
    let Ψ := (ZMod.hermitianSynthMatrix 4).toEuclideanLin
    ∃ J : EuclideanSpace ℝ (Fin 4) → ℝ,
      Measurable J ∧ (∀ v, 0 ≤ J v) ∧ BddAbove (Set.range J) ∧
      (Ψ (gradient (fun μ ↦ mppiExpLogUtility
          (multivariateGaussian μ (exactFreqDiagCovMatrix 4 2 1)) 1 (freqSubsumedCost 4 J)) 0) ≠
        ∫ v, mppiContinuousWeight (exactColoredNoiseLaw 4 0 2 1) 1 J v • v
          ∂exactColoredNoiseLaw 4 0 2 1) ∧
      (Ψ ((exactFreqDiagCovMatrix 4 2 1).toEuclideanLin
          (gradient (fun μ ↦ mppiExpLogUtility
            (multivariateGaussian μ (exactFreqDiagCovMatrix 4 2 1)) 1 (freqSubsumedCost 4 J)) 0)) =
        ∫ v, mppiContinuousWeight (exactColoredNoiseLaw 4 0 2 1) 1 J v • v
          ∂exactColoredNoiseLaw 4 0 2 1) ∧
      (Ψ (gradient (fun μ ↦ mppiExpLogUtility
          (multivariateGaussian μ (paperFreqDiagCovMatrix 4 2 1)) 1 (freqSubsumedCost 4 J)) 0) ≠
        ∫ v, mppiContinuousWeight (paperColoredNoiseLaw 4 0 2 1) 1 J v • v
          ∂paperColoredNoiseLaw 4 0 2 1) ∧
      (Ψ ((paperFreqDiagCovMatrix 4 2 1).toEuclideanLin
          (gradient (fun μ ↦ mppiExpLogUtility
            (multivariateGaussian μ (paperFreqDiagCovMatrix 4 2 1)) 1 (freqSubsumedCost 4 J)) 0)) =
        ∫ v, mppiContinuousWeight (paperColoredNoiseLaw 4 0 2 1) 1 J v • v
          ∂paperColoredNoiseLaw 4 0 2 1) := by
  intro Ψ
  let J : EuclideanSpace ℝ (Fin 4) → ℝ := fun v ↦ if 0 ≤ altFunctional4 v then 0 else 1
  have halt_meas : Measurable altFunctional4 := by
    change Measurable (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0 - v 1 + v 2 - v 3)
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.measurable.sub
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.measurable).add
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.measurable).sub
      (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.measurable
  have hJ_meas : Measurable J :=
    Measurable.ite (measurableSet_Ici.preimage halt_meas) measurable_const measurable_const
  have hJ_nonneg : ∀ v, 0 ≤ J v := fun v ↦ by dsimp [J]; split_ifs <;> norm_num
  have hJ_bdd : BddAbove (Set.range J) :=
    ⟨1, by rintro _ ⟨v, rfl⟩; dsimp [J]; split_ifs <;> norm_num⟩
  have hJ_bdd_below : BddBelow (Set.range J) := ⟨0, by rintro _ ⟨v, rfl⟩; exact hJ_nonneg v⟩
  have hfreq_eq : freqSubsumedCost 4 J = fun U ↦ if 0 ≤ U nyqCoord4 then 0 else 1 := by
    ext U; simp only [freqSubsumedCost_apply, J, altFunctional4_hermitianSynth]
  have hex := unpreconditioned_freq_grad_ne_aux
    (exactColoredFreqVar_pos (T := 4) (by decide) 2 one_ne_zero)
    (by rw [exactColoredFreqVar_four_two_one_two]; norm_num) J hfreq_eq hJ_meas hJ_bdd_below
  have hpa := unpreconditioned_freq_grad_ne_aux
    (paperColoredFreqVar_pos (T := 4) (by decide) 2 one_ne_zero)
    (by rw [paperColoredFreqVar_four_two_one_two]; norm_num) J hfreq_eq hJ_meas hJ_bdd_below
  dsimp only at hex hpa
  rw [← exactColoredNoiseLaw_def, ← exactFreqDiagCovMatrix_def] at hex
  rw [← paperColoredNoiseLaw_def, ← paperFreqDiagCovMatrix_def] at hpa
  exact ⟨J, hJ_meas, hJ_nonneg, hJ_bdd, hex.1, hex.2, hpa.1, hpa.2⟩

end PreconditioningCounterexample

end FrequencyNaturalGradient

/-! ### Section 3: Algorithm 1, Step-Size Schedule, and Section IV-C Verification -/

section Algorithm1AndBenchmark

/-- Step-size schedule condition: positive, diminishing to `0`, and non-summable. -/
abbrev IsMPPIStepSizeSchedule (α : ℕ → ℝ) : Prop := Optimization.IsDiminishingNonSummableStepSize α

/-- Definitional formula for `IsMPPIStepSizeSchedule`. -/
theorem isMPPIStepSizeSchedule_def (α : ℕ → ℝ) :
    IsMPPIStepSizeSchedule α = ((∀ k, 0 < α k) ∧ Tendsto α atTop (nhds 0) ∧ ¬ Summable α) := rfl

/-- Characterization of `IsMPPIStepSizeSchedule`. -/
theorem isMPPIStepSizeSchedule_iff {α : ℕ → ℝ} :
    IsMPPIStepSizeSchedule α ↔ (∀ k, 0 < α k) ∧ Tendsto α atTop (nhds 0) ∧ ¬ Summable α := Iff.rfl

/-- Concrete harmonic step-size schedule `k ↦ 1 / (k + 1)` satisfies `IsMPPIStepSizeSchedule`. -/
theorem isMPPIStepSizeSchedule_harmonic : IsMPPIStepSizeSchedule (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) :=
  Optimization.isDiminishingNonSummableStepSize_one_div_succ

/-- Minimum sampled trajectory cost `ρ = min_m J m` over `Fin M` for `0 < M`. -/
def algMinCost {M : ℕ} (hM : 0 < M) (J : Fin M → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) J

/-- Definitional formula for `algMinCost`. -/
theorem algMinCost_def {M : ℕ} (hM : 0 < M) (J : Fin M → ℝ) :
    algMinCost hM J = Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) J := rfl

/-- Pointwise evaluation formula for `algMinCost`. -/
@[simp, grind =]
theorem algMinCost_apply {M : ℕ} (hM : 0 < M) (J : Fin M → ℝ) :
    algMinCost hM J = Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) J := rfl

/-- `algMinCost hM J` is at most every sampled cost `J m`. -/
theorem algMinCost_le {M : ℕ} (hM : 0 < M) (J : Fin M → ℝ) (m : Fin M) : algMinCost hM J ≤ J m :=
  Finset.inf'_le J (Finset.mem_univ m)

/-- Minimum-shifted exponential partition sum `η = ∑ m, exp (-(J m - ρ) / λ)`. -/
def algPartitionSum (M : ℕ) (lam ρ : ℝ) (J : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, Real.exp (-(J m - ρ) / lam)

/-- Function-level definitional formula for `algPartitionSum`. -/
theorem algPartitionSum_def (M : ℕ) (lam ρ : ℝ) :
    algPartitionSum M lam ρ = fun J ↦ ∑ m : Fin M, Real.exp (-(J m - ρ) / lam) := rfl

/-- Pointwise evaluation formula for `algPartitionSum`. -/
@[simp, grind =]
theorem algPartitionSum_apply (M : ℕ) (lam ρ : ℝ) (J : Fin M → ℝ) :
    algPartitionSum M lam ρ J = ∑ m : Fin M, Real.exp (-(J m - ρ) / lam) := rfl

/-- Shifted Boltzmann sample weight `w_m = (1 / η) exp (-(J m - ρ) / λ)` over `Fin M`. -/
def algSampleWeight (M : ℕ) (lam ρ : ℝ) (J : Fin M → ℝ) (m : Fin M) : ℝ :=
  Optimization.shiftedBoltzmannWeight Finset.univ J lam ρ m

/-- Function-level definitional formula for `algSampleWeight`. -/
theorem algSampleWeight_def (M : ℕ) (lam ρ : ℝ) (J : Fin M → ℝ) :
    algSampleWeight M lam ρ J = Optimization.shiftedBoltzmannWeight Finset.univ J lam ρ := rfl

/-- Pointwise evaluation formula for `algSampleWeight`. -/
theorem algSampleWeight_apply (M : ℕ) (lam ρ : ℝ) (J : Fin M → ℝ) (m : Fin M) :
    algSampleWeight M lam ρ J m =
      Real.exp (-(J m - ρ) / lam) / ∑ j : Fin M, Real.exp (-(J j - ρ) / lam) := rfl

/-- Ratio representation `algSampleWeight M lam ρ J m = exp (-(J m - ρ) / lam) / algPartitionSum`.
-/
theorem algSampleWeight_eq_div_algPartitionSum (M : ℕ) (lam ρ : ℝ) (J : Fin M → ℝ) (m : Fin M) :
    algSampleWeight M lam ρ J m = Real.exp (-(J m - ρ) / lam) / algPartitionSum M lam ρ J := rfl

/-- Subtracting any baseline `ρ` leaves `algSampleWeight` mathematically invariant. -/
theorem algSampleWeight_shift_invariance (M : ℕ) (lam ρ : ℝ) (J : Fin M → ℝ) :
    algSampleWeight M lam ρ J = algSampleWeight M lam 0 J :=
  Optimization.shiftedBoltzmannWeight_shift_invariance Finset.univ J lam ρ 0

/-- **Shifted Boltzmann numerical-stability bounds**: for `0 < M` and `0 < lam`, shifting by
`ρ = algMinCost hM J` guarantees numerators in `(0, 1]`, `1 ≤ algPartitionSum ≤ M`, strictly
positive sample weights, and sum `1`. -/
theorem algNumericalStability_bounds {M : ℕ} (hM : 0 < M) {lam : ℝ} (hlam : 0 < lam)
    (J : Fin M → ℝ) :
    let ρ := algMinCost hM J
    (∀ m : Fin M, Real.exp (-(J m - ρ) / lam) ∈ Set.Ioc 0 1) ∧ 1 ≤ algPartitionSum M lam ρ J ∧
      algPartitionSum M lam ρ J ≤ M ∧ (∀ m : Fin M, 0 < algSampleWeight M lam ρ J m) ∧
      ∑ m : Fin M, algSampleWeight M lam ρ J m = 1 := by
  intro ρ
  have hs : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  refine ⟨fun m ↦ Optimization.exp_neg_sub_min_mem_Ioc hs J hlam (Finset.mem_univ m),
    Optimization.one_le_sum_exp_neg_sub_min hs J lam, ?_,
    fun m ↦ Optimization.shiftedBoltzmannWeight_pos hs J lam ρ m,
    Optimization.sum_shiftedBoltzmannWeight_eq_one hs J lam ρ⟩
  dsimp only [ρ]; rw [algMinCost_apply, algPartitionSum_apply]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Optimization.sum_exp_neg_sub_min_le_card hs J hlam

/-- Single-iteration discrete MPPI sample update `u + α • ∑ m, w_m • z_m`. -/
def algTimeDomainStep {E : Type*} [AddCommMonoid E] [Module ℝ E] (M : ℕ) (lam ρ α : ℝ)
    (J : Fin M → ℝ) (u : E) (z : Fin M → E) : E :=
  Optimization.mppiSampleUpdate u α (algSampleWeight M lam ρ J) z

/-- Function-level definitional formula for `algTimeDomainStep`. -/
theorem algTimeDomainStep_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (M : ℕ) (lam ρ α : ℝ)
    (J : Fin M → ℝ) (u : E) :
    algTimeDomainStep M lam ρ α J u =
      Optimization.mppiSampleUpdate u α (algSampleWeight M lam ρ J) := rfl

/-- Pointwise evaluation formula for `algTimeDomainStep`. -/
@[simp, grind =]
theorem algTimeDomainStep_apply {E : Type*} [AddCommMonoid E] [Module ℝ E] (M : ℕ) (lam ρ α : ℝ)
    (J : Fin M → ℝ) (u : E) (z : Fin M → E) :
    algTimeDomainStep M lam ρ α J u z =
      u + α • ∑ m : Fin M, algSampleWeight M lam ρ J m • z m := rfl

/-- Scaling the perturbation vectors by `σ` multiplies the effective update step size by `σ`. -/
theorem algTimeDomainStep_smul_sigma {E : Type*} [AddCommMonoid E] [Module ℝ E] (M : ℕ)
    (lam ρ α σ : ℝ) (J : Fin M → ℝ) (u : E) (z : Fin M → E) :
    algTimeDomainStep M lam ρ α J u (fun m ↦ σ • z m) =
      algTimeDomainStep M lam ρ (α * σ) J u z := by
  simp only [algTimeDomainStep_apply]; congr 1
  have hterm : ∑ m : Fin M, algSampleWeight M lam ρ J m • (σ • z m) =
      σ • ∑ m : Fin M, algSampleWeight M lam ρ J m • z m := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun m _ ↦ smul_comm _ _ _
  rw [hterm, smul_smul]

/-- **Exact Frequency-to-Time Sample Update Commutativity**: updating in packed frequency space and
pushing forward through `Ψ` equals updating in the time domain with `m ↦ Ψ (ε_freq m)`. -/
theorem algFreqToTime_comm (T M : ℕ) (lam ρ α : ℝ) (J : Fin M → ℝ)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T))
    (ε_freq : Fin M → EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) :
    let Ψ := (ZMod.hermitianSynthMatrix T).toEuclideanLin
    Ψ (algTimeDomainStep M lam ρ α J μ_freq ε_freq) =
      algTimeDomainStep M lam ρ α J (Ψ μ_freq) (fun m ↦ Ψ (ε_freq m)) :=
  Optimization.linearMap_mppiSampleUpdate_eq (ZMod.hermitianSynthMatrix T).toEuclideanLin
    μ_freq α (algSampleWeight M lam ρ J) ε_freq

/-- At unit step size `α = 1`, `algTimeDomainStep` collapses to `∑ m, w_m • (u + δ m)`. -/
theorem algTimeDomainStep_one_eq_sum {E : Type*} [AddCommMonoid E] [Module ℝ E] {M : ℕ}
    (hM : 0 < M) (lam ρ : ℝ) (J : Fin M → ℝ) (u : E) (δ : Fin M → E) :
    algTimeDomainStep M lam ρ 1 J u δ = ∑ m : Fin M, algSampleWeight M lam ρ J m • (u + δ m) := by
  have hs : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  have hsum : ∑ m : Fin M, algSampleWeight M lam ρ J m = 1 :=
    Optimization.sum_shiftedBoltzmannWeight_eq_one hs J lam ρ
  rw [algTimeDomainStep_apply, one_smul]
  simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hsum, one_smul]

/-- **Convex-hull enclosure**: for `0 < M` and `α = 1`, the updated control from perturbations `δ`
lies inside `convexHull ℝ (Set.range fun m ↦ u + δ m)`. -/
theorem algTimeDomainStep_one_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] {M : ℕ}
    (hM : 0 < M) (lam ρ : ℝ) (J : Fin M → ℝ) (u : E) (δ : Fin M → E) :
    algTimeDomainStep M lam ρ 1 J u δ ∈ convexHull ℝ (Set.range fun m ↦ u + δ m) := by
  have hs : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  rw [algTimeDomainStep_one_eq_sum hM]
  simpa only [Finset.coe_univ, Set.image_univ, algSampleWeight_def] using
    Optimization.shiftedBoltzmannWeight_smul_mem_convexHull hs J lam ρ (fun m ↦ u + δ m)

/-- Single MPPI iteration on a control vector space `E` with cost evaluator `costEval`. -/
def algSingleIterMPPI {E : Type*} [AddCommMonoid E] [Module ℝ E] {M : ℕ} (hM : 0 < M)
    (lam σ α : ℝ) (costEval : E → ℝ) (u : E) (ε : Fin M → E) : E :=
  let J : Fin M → ℝ := fun m ↦ costEval (u + σ • ε m)
  algTimeDomainStep M lam (algMinCost hM J) α J u ε

/-- Definitional formula for `algSingleIterMPPI`. -/
theorem algSingleIterMPPI_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {M : ℕ} (hM : 0 < M)
    (lam σ α : ℝ) (costEval : E → ℝ) (u : E) (ε : Fin M → E) :
    algSingleIterMPPI hM lam σ α costEval u ε =
      algTimeDomainStep M lam (algMinCost hM (fun m ↦ costEval (u + σ • ε m))) α
        (fun m ↦ costEval (u + σ • ε m)) u ε := rfl

/-- Multi-iteration MPPI control rollout over `I` steps with sample batches `ε_batches`. -/
def algMultiIterMPPI {E : Type*} [AddCommMonoid E] [Module ℝ E] {M : ℕ} (hM : 0 < M)
    (lam σ α : ℝ) (costEval : E → ℝ) (u₀ : E) : (I : ℕ) → (Fin I → Fin M → E) → E
  | 0, _ => u₀
  | I + 1, ε_batches => algSingleIterMPPI hM lam σ α costEval
      (algMultiIterMPPI hM lam σ α costEval u₀ I (fun i ↦ ε_batches i.castSucc))
      (ε_batches (Fin.last I))

/-- Base-case (`I = 0`) simplification for `algMultiIterMPPI`. -/
@[simp, grind =]
theorem algMultiIterMPPI_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] {M : ℕ} (hM : 0 < M)
    (lam σ α : ℝ) (costEval : E → ℝ) (u₀ : E) (ε_batches : Fin 0 → Fin M → E) :
    algMultiIterMPPI hM lam σ α costEval u₀ 0 ε_batches = u₀ := rfl

/-- Step-recurrence (`I + 1`) simplification for `algMultiIterMPPI`. -/
@[simp, grind =]
theorem algMultiIterMPPI_succ {E : Type*} [AddCommMonoid E] [Module ℝ E] {M : ℕ} (hM : 0 < M)
    (lam σ α : ℝ) (costEval : E → ℝ) (u₀ : E) (I : ℕ) (ε_batches : Fin (I + 1) → Fin M → E) :
    algMultiIterMPPI hM lam σ α costEval u₀ (I + 1) ε_batches =
      algSingleIterMPPI hM lam σ α costEval
        (algMultiIterMPPI hM lam σ α costEval u₀ I (fun i ↦ ε_batches i.castSucc))
        (ε_batches (Fin.last I)) := rfl

private theorem algSingleIterMPPI_linearMap_comm {E F : Type*} [AddCommMonoid E]
    [AddCommMonoid F] [Module ℝ E] [Module ℝ F] {M : ℕ} (hM : 0 < M) (Ψ : E →ₗ[ℝ] F)
    (lam σ α : ℝ) (costEval : F → ℝ) (u : E) (ε : Fin M → E) :
    Ψ (algSingleIterMPPI hM lam σ α (costEval ∘ Ψ) u ε) =
      algSingleIterMPPI hM lam σ α costEval (Ψ u) (fun m ↦ Ψ (ε m)) := by
  have hJ : (fun m ↦ (costEval ∘ Ψ) (u + σ • ε m)) = fun m ↦ costEval (Ψ u + σ • Ψ (ε m)) := by
    ext m; simp only [Function.comp_apply, map_add, map_smul]
  rw [algSingleIterMPPI_def, algSingleIterMPPI_def, hJ]
  exact Optimization.linearMap_mppiSampleUpdate_eq Ψ u α _ ε

/-- **Multi-iteration MPPI frequency-to-time equivalence**: iterating `I` steps in frequency space
and pushing forward by `Ψ` equals iterating `I` steps directly in the time domain with synthesized
noise `Ψ (ε_batches i m)`. -/
theorem algMultiIterMPPI_freq_comm (T : ℕ) {M : ℕ} (hM : 0 < M) (I : ℕ) (lam σ α : ℝ)
    (costEval : EuclideanSpace ℝ (Fin T) → ℝ)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T))
    (ε_batches : Fin I → Fin M → EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) :
    let Ψ := (ZMod.hermitianSynthMatrix T).toEuclideanLin
    Ψ (algMultiIterMPPI hM lam σ α (freqSubsumedCost T costEval) μ_freq I ε_batches) =
      algMultiIterMPPI hM lam σ α costEval (Ψ μ_freq) I (fun i m ↦ Ψ (ε_batches i m)) := by
  intro Ψ; induction I with
  | zero => simp
  | succ I ih =>
    simp only [algMultiIterMPPI_succ]
    have hcomp : freqSubsumedCost T costEval = costEval ∘ Ψ := rfl
    rw [hcomp, algSingleIterMPPI_linearMap_comm hM Ψ lam σ α costEval, ← hcomp, ih]

/-- **End-to-End Double-Integrator Colored-MPPI Verification**: for `T = 65` (odd), `dt = 0.015`,
`x₀ = doubleIntegratorInit`, `lam = 1`, `γ = 2`, `σ = 1.5`, and any `μ_freq` and `α`:
`paperColoredNoiseLaw` equals `exactColoredNoiseLaw`, coordinate variances equal `1.5 ^ 2`, both
covariances are positive definite, the partition integral is strictly positive, the frequency
log-utility is differentiable, and its Fisher-preconditioned natural gradient pushed forward along
`Ψ` equals the time-domain Colored-MPPI update. -/
theorem doubleIntegrator_coloredMPPI_wellPosed
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord 65)) (α : ℝ) :
    let dt : ℝ := 0.015
    let T : ℕ := 65
    let γ : ℝ := 2
    let σ : ℝ := 1.5
    let lam : ℝ := 1
    let J := doubleIntegratorHorizonCost dt T doubleIntegratorInit
    let Ψ := (ZMod.hermitianSynthMatrix T).toEuclideanLin
    let l_freq := fun μ' ↦ mppiExpLogUtility
      (multivariateGaussian μ' (exactFreqDiagCovMatrix T γ σ)) lam (freqSubsumedCost T J)
    paperColoredNoiseLaw T μ_freq γ σ = exactColoredNoiseLaw T μ_freq γ σ ∧
      (∀ t : Fin T, ProbabilityTheory.variance (fun z : EuclideanSpace ℝ (Fin T) ↦ z t)
        (exactColoredNoiseLaw T μ_freq γ σ) = σ ^ 2) ∧
      (exactFreqDiagCovMatrix T γ σ).PosDef ∧
      (ZMod.hermitianSpectralCovMatrix T (exactColoredFreqVar T γ σ)).PosDef ∧
      (0 < ∫ v, Real.exp (-J v / lam) ∂exactColoredNoiseLaw T μ_freq γ σ) ∧
      DifferentiableAt ℝ l_freq μ_freq ∧
      Ψ ((exactFreqDiagCovMatrix T γ σ).toEuclideanLin (gradient l_freq μ_freq)) =
        (∫ v, mppiContinuousWeight (exactColoredNoiseLaw T μ_freq γ σ) lam J v • v
          ∂exactColoredNoiseLaw T μ_freq γ σ) - Ψ μ_freq ∧
      Ψ (μ_freq + α • (exactFreqDiagCovMatrix T γ σ).toEuclideanLin (gradient l_freq μ_freq)) =
        (1 - α) • Ψ μ_freq +
          α • ∫ v, mppiContinuousWeight (exactColoredNoiseLaw T μ_freq γ σ) lam J v • v
            ∂exactColoredNoiseLaw T μ_freq γ σ := by
  intro dt T γ σ lam J Ψ l_freq
  have hT_pos : 0 < T := by decide
  have hσ_ne : σ ≠ 0 := by norm_num [σ]
  have hlam_pos : 0 < lam := by norm_num [lam]
  have hJ_meas : Measurable J := measurable_doubleIntegratorHorizonCost dt T doubleIntegratorInit
  have hJ_bdd : BddBelow (Set.range J) :=
    bddBelow_range_doubleIntegratorHorizonCost dt T doubleIntegratorInit
  have hpaper_eq : paperColoredNoiseLaw T μ_freq γ σ = exactColoredNoiseLaw T μ_freq γ σ := by
    have hvar : paperColoredFreqVar T γ σ = exactColoredFreqVar T γ σ := by
      ext n
      rw [paperColoredFreqVar_apply, exactColoredFreqVar_apply,
        paperZeta_eq_exactZeta_of_odd (⟨32, rfl⟩ : Odd T) γ]
    rw [paperColoredNoiseLaw_def, exactColoredNoiseLaw_def, hvar]
  exact ⟨hpaper_eq, fun t ↦ variance_exactColoredNoiseLaw hT_pos μ_freq γ σ t,
    posDef_exactFreqDiagCovMatrix hT_pos γ hσ_ne, posDef_coloredSpectralCovMatrix hT_pos γ hσ_ne,
    Optimization.integral_exp_neg_div_pos_of_bddBelow (exactColoredNoiseLaw T μ_freq γ σ)
      hJ_meas hJ_bdd hlam_pos,
    (hasGradientAt_freqLogUtility hT_pos μ_freq γ hσ_ne hlam_pos hJ_meas hJ_bdd).differentiableAt,
    naturalGrad_freqLogUtility_pushforward_eq hT_pos μ_freq γ hσ_ne hlam_pos hJ_meas hJ_bdd,
    naturalGrad_freqLogUtility_step_pushforward_eq hT_pos μ_freq γ hσ_ne hlam_pos α
      hJ_meas hJ_bdd⟩

end Algorithm1AndBenchmark

end Papers.arxiv_2404_03094

end
