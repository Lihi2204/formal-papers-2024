module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Bramao, Ilia Tarygin, "The New Era
   of Dynamic Pricing: Synergizing Supervised Learning and Quadratic Programming",
   arXiv:2402.14844, https://arxiv.org/abs/2402.14844. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.TiltedChannel
public import PaperLib.Statistics.LinearModel.SimpleOLS
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Log-Log Elasticity Regression, Bayesian Time-Varying Coefficients, and Prophet Decomposition

Formalizes the supervised elasticity estimation, Bayesian time-varying coefficient (BTVC)
inference, and Prophet additive time-series forecasting framework of Gustavo Bramao and Ilia
Tarygin ("The New Era of Dynamic Pricing: Synergizing Supervised Learning and Quadratic
Programming", `arXiv:2402.14844`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_14844.LogLogDemandPred`,
  `Papers.arxiv_2402_14844.logLogDemandPred_iff_powerLaw`,
  `Papers.arxiv_2402_14844.powerLawDemand`,
  `Papers.arxiv_2402_14844.hasDerivAt_powerLawDemand`,
  `Papers.arxiv_2402_14844.pointElasticity_powerLawDemand`: log-log demand specification,
  equivalence to the multiplicative power-law demand curve, derivative, and exact identification of
  $\beta_1$ as the constant point price elasticity of demand.
- `Papers.arxiv_2402_14844.logLogSlope`,
  `Papers.arxiv_2402_14844.logLogIntercept`,
  `Papers.arxiv_2402_14844.logLogR2`,
  `Papers.arxiv_2402_14844.logLogOLS_global_optimality`,
  `Papers.arxiv_2402_14844.logLogOLS_exact_recovery_of_noiseless`,
  `Papers.arxiv_2402_14844.integral_logLogSlope_eq_of_zero_mean_error`: finite-sample OLS
  estimation on log-transformed price-demand data, global sum-of-squared-residuals optimality,
  exact noiseless parameter and $R^2 = 1$ recovery, and finite-sample unbiasedness under strict
  exogeneity ($\mathbb{E}[\varepsilon_i] = 0$).
- `Papers.arxiv_2402_14844.btvcPosteriorVariance`,
  `Papers.arxiv_2402_14844.btvcPosteriorMean`,
  `Papers.arxiv_2402_14844.btvcPosteriorMeasure`,
  `Papers.arxiv_2402_14844.btvcJointPrior`,
  `Papers.arxiv_2402_14844.btvcPosteriorMeasure_eq_gaussianReal`,
  `Papers.arxiv_2402_14844.btvcPosteriorVariance_le_prior`,
  `Papers.arxiv_2402_14844.btvcPosteriorVariance_lt_prior`,
  `Papers.arxiv_2402_14844.btvcPosteriorMean_zero_predictor`,
  `Papers.arxiv_2402_14844.btvcPosteriorVariance_zero_predictor`,
  `Papers.arxiv_2402_14844.btvcPosteriorMeasure_zero_predictor`: conjugate Gaussian posterior
  closed forms, exponential scale prior integration, variance shrinkage, and zero-predictor
  collapse to the prior.
- `Papers.arxiv_2402_14844.prophetForecast`,
  `Papers.arxiv_2402_14844.integral_prophetForecast_eq`,
  `Papers.arxiv_2402_14844.variance_prophetForecast_eq`: additive Prophet decomposition
  $y(t) = g(t) + s(t) + h(t) + \beta R(t) + \varepsilon_t$ with expectation and variance laws.
- `Papers.arxiv_2402_14844.exists_nontrivial_logLogOLS_witness`,
  `Papers.arxiv_2402_14844.exists_nontrivial_btvcPosterior_witness`: concrete non-degenerate
  witnesses for negative-elasticity log-log OLS and BTVC conjugate updating.

## Source correspondence

From `paper.tex`:

- Section III ("Supervised Learning Methods for Addressing Endogeneity in Price-Demand Modeling",
  "Log-Log Regression Modeling", "Causality and Strict Exogeneity", Sections 3.1--3.2):
  `LogLogDemandPred`, `logLogDemandPred_iff_powerLaw`, `powerLawDemand`,
  `hasDerivAt_powerLawDemand`, `pointElasticity_powerLawDemand`, `logLogSlope`, `logLogIntercept`,
  `logLogR2`, `logLogOLS_global_optimality`, `logLogOLS_exact_recovery_of_noiseless`, and
  `integral_logLogSlope_eq_of_zero_mean_error`.
- Section 3.4.1 ("Predicting Future Elasticity: Bayesian Time Varying Coefficient Model",
  "Priors in the Bayesian Model", "Implementation and Analysis using Stan"):
  `btvcPosteriorVariance`, `btvcPosteriorMean`, `btvcPosteriorMeasure`, `btvcJointPrior`,
  `btvcPosteriorMeasure_eq_tilted_log_gaussianPDFReal`, `btvcPosteriorMeasure_eq_gaussianReal`,
  `btvcPosteriorVariance_le_prior`, `btvcPosteriorVariance_lt_prior`,
  `btvcPosteriorMean_zero_predictor`, `btvcPosteriorVariance_zero_predictor`, and
  `btvcPosteriorMeasure_zero_predictor`.
- Section 3.4.1 ("Interpreting the Results", Prophet forecasting equation):
  `prophetForecast`, `integral_prophetForecast_eq`, and `variance_prophetForecast_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2402_14844

/-! ### Log-Log Demand Specification and Point Price Elasticity -/

section LogLogDemandModel

/-- Log-log price-demand relation $\log Y = \beta_0 + \beta_1 \log X + \varepsilon$ relating
demand $Y$, price $X$, baseline log-level $\beta_0$, elasticity $\beta_1$, and error
$\varepsilon$. -/
def LogLogDemandPred (Y X β₀ β₁ ε : ℝ) : Prop :=
  Real.log Y = β₀ + β₁ * Real.log X + ε

/-- Unfolding equation for `Papers.arxiv_2402_14844.LogLogDemandPred`. -/
lemma logLogDemandPred_def (Y X β₀ β₁ ε : ℝ) :
    LogLogDemandPred Y X β₀ β₁ ε = (Real.log Y = β₀ + β₁ * Real.log X + ε) := rfl

/-- Characterization of `Papers.arxiv_2402_14844.LogLogDemandPred` as a raw logarithmic
identity. -/
@[simp, grind =]
lemma logLogDemandPred_iff (Y X β₀ β₁ ε : ℝ) :
    LogLogDemandPred Y X β₀ β₁ ε ↔ Real.log Y = β₀ + β₁ * Real.log X + ε := Iff.rfl

/-- For strictly positive price `X` and demand `Y`, the log-log regression equation
$\log Y = \beta_0 + \beta_1 \log X + \varepsilon$ holds if and only if
$Y = \exp(\beta_0) X^{\beta_1} \exp(\varepsilon)$. -/
theorem logLogDemandPred_iff_powerLaw {Y X β₀ β₁ ε : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    LogLogDemandPred Y X β₀ β₁ ε ↔ Y = Real.exp β₀ * X ^ β₁ * Real.exp ε := by
  rw [logLogDemandPred_iff, ← Real.exp_eq_exp, Real.exp_log hY, Real.exp_add, Real.exp_add,
    Real.rpow_def_of_pos hX, mul_comm β₁ (Real.log X)]

/-- Deterministic isoelastic power-law demand curve $D(x) = \exp(\beta_0) x^{\beta_1}$ as a
function of price $x$. -/
noncomputable def powerLawDemand (β₀ β₁ x : ℝ) : ℝ :=
  Real.exp β₀ * x ^ β₁

/-- Unfolding equation for `Papers.arxiv_2402_14844.powerLawDemand`. -/
lemma powerLawDemand_def (β₀ β₁ : ℝ) :
    powerLawDemand β₀ β₁ = fun x ↦ Real.exp β₀ * x ^ β₁ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2402_14844.powerLawDemand`. -/
@[simp, grind =]
lemma powerLawDemand_apply (β₀ β₁ x : ℝ) :
    powerLawDemand β₀ β₁ x = Real.exp β₀ * x ^ β₁ := rfl

/-- Positivity of `Papers.arxiv_2402_14844.powerLawDemand` for any strictly positive price
`x`. -/
lemma powerLawDemand_pos (β₀ β₁ : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < powerLawDemand β₀ β₁ x := by
  rw [powerLawDemand_apply]
  exact mul_pos (Real.exp_pos β₀) (Real.rpow_pos_of_pos hx β₁)

/-- For any strictly positive price `x`, the power-law demand curve $x \mapsto \exp(\beta_0)
x^{\beta_1}$ is differentiable with derivative $\beta_1 \exp(\beta_0) x^{\beta_1 - 1}$. -/
theorem hasDerivAt_powerLawDemand (β₀ β₁ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (powerLawDemand β₀ β₁) (β₁ * Real.exp β₀ * x ^ (β₁ - 1)) x := by
  rw [powerLawDemand_def]
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ β₁) (β₁ * x ^ (β₁ - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  exact (hpow.const_mul (Real.exp β₀)).congr_deriv (by ring)

/-- For any strictly positive price `x`, the point price elasticity of
`Papers.arxiv_2402_14844.powerLawDemand` equals $\beta_1$ identically:
$(x / D(x)) \frac{\mathrm{d}D}{\mathrm{d}x}(x) = \beta_1$. -/
theorem pointElasticity_powerLawDemand (β₀ β₁ : ℝ) {x : ℝ} (hx : 0 < x) :
    x * deriv (powerLawDemand β₀ β₁) x / powerLawDemand β₀ β₁ x = β₁ := by
  rw [(hasDerivAt_powerLawDemand β₀ β₁ hx).deriv, powerLawDemand_apply]
  have hexp : Real.exp β₀ ≠ 0 := (Real.exp_pos β₀).ne'
  have hrpow : x ^ β₁ ≠ 0 := (Real.rpow_pos_of_pos hx β₁).ne'
  have hmul : x * x ^ (β₁ - 1) = x ^ β₁ := by
    calc x * x ^ (β₁ - 1) = x ^ (1 : ℝ) * x ^ (β₁ - 1) := by rw [Real.rpow_one]
      _ = x ^ (1 + (β₁ - 1)) := (Real.rpow_add hx 1 (β₁ - 1)).symm
      _ = x ^ β₁ := by ring_nf
  calc x * (β₁ * Real.exp β₀ * x ^ (β₁ - 1)) / (Real.exp β₀ * x ^ β₁)
      = β₁ * (Real.exp β₀ * (x * x ^ (β₁ - 1))) / (Real.exp β₀ * x ^ β₁) := by ring
    _ = β₁ * (Real.exp β₀ * x ^ β₁) / (Real.exp β₀ * x ^ β₁) := by rw [hmul]
    _ = β₁ := mul_div_cancel_right₀ β₁ (mul_ne_zero hexp hrpow)

end LogLogDemandModel

/-! ### Log-Log OLS Estimation and Exogeneity Unbiasedness -/

section LogLogOLSEstimation

variable {ι : Type*} [Fintype ι]

/-- Log-log OLS slope estimator $\hat{\beta}_1$ obtained by regressing $\log Y_i$ on
$\log X_i$ over a finite sample `ι`. -/
noncomputable def logLogSlope (X Y : ι → ℝ) : ℝ :=
  ProbabilityTheory.olsSlope (fun i ↦ Real.log (X i)) (fun i ↦ Real.log (Y i))

/-- Unfolding equation for `Papers.arxiv_2402_14844.logLogSlope`. -/
lemma logLogSlope_def (X Y : ι → ℝ) :
    logLogSlope X Y =
      ProbabilityTheory.olsSlope (fun i ↦ Real.log (X i)) (fun i ↦ Real.log (Y i)) := rfl

/-- Log-log OLS intercept estimator $\hat{\beta}_0$ obtained by regressing $\log Y_i$ on
$\log X_i$ over a finite sample `ι`. -/
noncomputable def logLogIntercept (X Y : ι → ℝ) : ℝ :=
  ProbabilityTheory.olsIntercept (fun i ↦ Real.log (X i)) (fun i ↦ Real.log (Y i))

/-- Unfolding equation for `Papers.arxiv_2402_14844.logLogIntercept`. -/
lemma logLogIntercept_def (X Y : ι → ℝ) :
    logLogIntercept X Y =
      ProbabilityTheory.olsIntercept (fun i ↦ Real.log (X i)) (fun i ↦ Real.log (Y i)) := rfl

/-- Log-log OLS coefficient of determination $R^2$ for regressing $\log Y_i$ on $\log X_i$
over a finite sample `ι`. -/
noncomputable def logLogR2 (X Y : ι → ℝ) : ℝ :=
  ProbabilityTheory.olsR2 (fun i ↦ Real.log (X i)) (fun i ↦ Real.log (Y i))

/-- Unfolding equation for `Papers.arxiv_2402_14844.logLogR2`. -/
lemma logLogR2_def (X Y : ι → ℝ) :
    logLogR2 X Y =
      ProbabilityTheory.olsR2 (fun i ↦ Real.log (X i)) (fun i ↦ Real.log (Y i)) := rfl

/-- Global least-squares optimality of the log-log OLS estimator: whenever the log-prices have
positive sample variance, `(logLogIntercept X Y, logLogSlope X Y)` minimizes
$\sum_{i \in \iota} (\log Y_i - (a + b \log X_i))^2$ over all $(a, b) \in \mathbb{R}^2$. -/
theorem logLogOLS_global_optimality {X : ι → ℝ}
    (hx : 0 < ProbabilityTheory.sampleVariance (fun i ↦ Real.log (X i)))
    (Y : ι → ℝ) (a b : ℝ) :
    ∑ i : ι, (Real.log (Y i) - (logLogIntercept X Y + logLogSlope X Y * Real.log (X i))) ^ 2 ≤
      ∑ i : ι, (Real.log (Y i) - (a + b * Real.log (X i))) ^ 2 := by
  simpa only [ProbabilityTheory.olsRSS_def, ProbabilityTheory.olsResidual_apply,
    ProbabilityTheory.olsFitted_apply, ProbabilityTheory.olsPredict_apply,
    logLogIntercept_def, logLogSlope_def] using
    ProbabilityTheory.olsRSS_le_sum_sq_affine hx (fun i ↦ Real.log (Y i)) a b

/-- Uniqueness characterization of the log-log OLS global minimizer under positive log-price
sample variance. -/
theorem logLogOLS_global_optimality_iff {X : ι → ℝ}
    (hx : 0 < ProbabilityTheory.sampleVariance (fun i ↦ Real.log (X i)))
    (Y : ι → ℝ) (a b : ℝ) :
    ∑ i : ι, (Real.log (Y i) - (logLogIntercept X Y + logLogSlope X Y * Real.log (X i))) ^ 2 =
        ∑ i : ι, (Real.log (Y i) - (a + b * Real.log (X i))) ^ 2 ↔
      a = logLogIntercept X Y ∧ b = logLogSlope X Y := by
  simpa only [ProbabilityTheory.olsRSS_def, ProbabilityTheory.olsResidual_apply,
    ProbabilityTheory.olsFitted_apply, ProbabilityTheory.olsPredict_apply,
    logLogIntercept_def, logLogSlope_def] using
    ProbabilityTheory.olsRSS_eq_sum_sq_affine_iff hx (fun i ↦ Real.log (Y i)) a b

/-- Exact identity $R^2 = \rho(\log X, \log Y)^2$ when both log-prices and log-demands have
strictly positive sample variance. -/
theorem logLogR2_eq_sq_empiricalCorrelation {X Y : ι → ℝ}
    (hx : 0 < ProbabilityTheory.sampleVariance (fun i ↦ Real.log (X i)))
    (hy : 0 < ProbabilityTheory.sampleVariance (fun i ↦ Real.log (Y i))) :
    logLogR2 X Y =
      ProbabilityTheory.empiricalCorrelation
        (fun i ↦ Real.log (X i)) (fun i ↦ Real.log (Y i)) ^ 2 :=
  ProbabilityTheory.olsR2_eq_sq_empiricalCorrelation hx hy

/-- Exact recovery on noiseless log-linear data: if the log-prices have positive sample variance
and $\log Y_i = \beta_0 + \beta_1 \log X_i$ for all $i \in \iota$, then `logLogSlope X Y = β₁`,
`logLogIntercept X Y = β₀`, and `logLogR2 X Y = 1`. -/
theorem logLogOLS_exact_recovery_of_noiseless {X Y : ι → ℝ}
    (hx : 0 < ProbabilityTheory.sampleVariance (fun i ↦ Real.log (X i)))
    (β₀ β₁ : ℝ) (hy : ∀ i : ι, Real.log (Y i) = β₀ + β₁ * Real.log (X i)) :
    logLogSlope X Y = β₁ ∧ logLogIntercept X Y = β₀ ∧ logLogR2 X Y = 1 := by
  let x : ι → ℝ := fun i ↦ Real.log (X i)
  let y : ι → ℝ := fun i ↦ Real.log (Y i)
  have hrss_le : ProbabilityTheory.olsRSS x y ≤ ∑ i : ι, (y i - (β₀ + β₁ * x i)) ^ 2 :=
    ProbabilityTheory.olsRSS_le_sum_sq_affine hx y β₀ β₁
  have hsum_zero : ∑ i : ι, (y i - (β₀ + β₁ * x i)) ^ 2 = 0 := by
    simp [x, y, hy]
  have hrss_zero : ProbabilityTheory.olsRSS x y = 0 :=
    le_antisymm (hrss_le.trans_eq hsum_zero) (ProbabilityTheory.olsRSS_nonneg x y)
  have huniq : β₀ = ProbabilityTheory.olsIntercept x y ∧ β₁ = ProbabilityTheory.olsSlope x y :=
    (ProbabilityTheory.olsRSS_eq_sum_sq_affine_iff hx y β₀ β₁).mp (hrss_zero.trans hsum_zero.symm)
  refine ⟨huniq.2.symm, huniq.1.symm, ?_⟩
  rw [logLogR2_def, ProbabilityTheory.olsR2_def, hrss_zero, zero_div, sub_zero]

/-- Finite-sample unbiasedness of the log-log OLS elasticity estimator under strict exogeneity:
for deterministic prices `X` with positive log-price sample variance and random log-responses
$\log Y_i(\omega) = \beta_0 + \beta_1 \log X_i + \varepsilon_i(\omega)$ on a probability space
`(Ω, μ)` where each error $\varepsilon_i$ is integrable with zero expectation, the expected OLS
slope equals $\beta_1$. -/
theorem integral_logLogSlope_eq_of_zero_mean_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → ℝ}
    (hx : 0 < ProbabilityTheory.sampleVariance (fun i ↦ Real.log (X i)))
    (β₀ β₁ : ℝ) (logY ε : ι → Ω → ℝ)
    (hlogY : ∀ i ω, logY i ω = β₀ + β₁ * Real.log (X i) + ε i ω)
    (hε_int : ∀ i, Integrable (ε i) μ)
    (hε_mean : ∀ i, ∫ ω, ε i ω ∂μ = 0) :
    ∫ ω, logLogSlope X (fun i ↦ Real.exp (logY i ω)) ∂μ = β₁ := by
  let x : ι → ℝ := fun i ↦ Real.log (X i)
  let c : ι → ℝ := ProbabilityTheory.centerVec x
  let D : ℝ := ∑ i : ι, c i ^ 2
  have hι : Nonempty ι := ProbabilityTheory.nonempty_of_sampleVariance_pos hx
  have hD_pos : 0 < D := by
    have h1 : D = ProbabilityTheory.olsTSS x := by
      simp only [D, c, ProbabilityTheory.olsTSS_def, ProbabilityTheory.centerVec_apply]
    rw [h1, ProbabilityTheory.olsTSS_eq_card_mul_sampleVariance]
    exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hx
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have h_pt : ∀ ω : Ω,
      logLogSlope X (fun i ↦ Real.exp (logY i ω)) = β₁ + ∑ i : ι, (c i / D) * ε i ω := by
    intro ω
    rw [logLogSlope_def]
    have hlog_eq : (fun i ↦ Real.log (Real.exp (logY i ω))) =
        fun i ↦ β₀ + β₁ * x i + ε i ω := by
      ext i
      rw [Real.log_exp, hlogY i ω]
    rw [hlog_eq, ProbabilityTheory.olsSlope_eq_sum_centerVec_div]
    change (∑ i : ι, c i * ProbabilityTheory.centerVec (fun j ↦ β₀ + β₁ * x j + ε j ω) i) / D =
      β₁ + ∑ i : ι, (c i / D) * ε i ω
    set m : ℝ := ProbabilityTheory.sampleMean (fun j ↦ β₀ + β₁ * x j + ε j ω)
    have hterm : ∀ i : ι,
        c i * ProbabilityTheory.centerVec (fun j ↦ β₀ + β₁ * x j + ε j ω) i =
          (β₀ + β₁ * ProbabilityTheory.sampleMean x - m) * c i + β₁ * c i ^ 2 +
            c i * ε i ω := by
      intro i
      simp only [c, ProbabilityTheory.centerVec_apply, m]
      ring
    have hsum_c : ∑ i : ι, c i = 0 := ProbabilityTheory.sum_centerVec x
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_c, mul_zero, zero_add]
    change (β₁ * D + ∑ i : ι, c i * ε i ω) / D = β₁ + ∑ i : ι, (c i / D) * ε i ω
    rw [add_div, mul_div_cancel_right₀ β₁ hD_ne, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h_int_sum : Integrable (fun ω ↦ ∑ i : ι, (c i / D) * ε i ω) μ := by
    classical
    refine Finset.induction_on Finset.univ (by simp) fun i s hi ih ↦ ?_
    simp_rw [Finset.sum_insert hi]
    exact ((hε_int i).const_mul (c i / D)).add ih
  simp_rw [h_pt]
  rw [integral_add (integrable_const β₁) h_int_sum, integral_const, probReal_univ,
    one_smul, integral_finsetSum Finset.univ fun i _ ↦ (hε_int i).const_mul (c i / D)]
  simp_rw [integral_const_mul, hε_mean, mul_zero, Finset.sum_const_zero, add_zero]

end LogLogOLSEstimation

/-! ### Bayesian Time-Varying Coefficient (BTVC) Conjugate Gaussian Model -/

section BTVCModel

/-- Conjugate Gaussian posterior variance
$v_{\mathrm{post}} = v_\beta / (1 + v_\beta x_t^2 / v_\sigma)$ for a Gaussian prior
$\mathcal{N}(\mu_{\mathrm{elast}}, v_\beta)$ and Gaussian observation likelihood with predictor
$x_t$ and noise variance $v_\sigma$. -/
noncomputable def btvcPosteriorVariance (vBeta vSigma : ℝ≥0) (xT : ℝ) : ℝ≥0 :=
  vBeta / (1 + vBeta * (Real.toNNReal (xT ^ 2) / vSigma))

/-- Unfolding equation for `Papers.arxiv_2402_14844.btvcPosteriorVariance`. -/
lemma btvcPosteriorVariance_def (vBeta vSigma : ℝ≥0) (xT : ℝ) :
    btvcPosteriorVariance vBeta vSigma xT =
      vBeta / (1 + vBeta * (Real.toNNReal (xT ^ 2) / vSigma)) := rfl

/-- Real-valued coercion of `Papers.arxiv_2402_14844.btvcPosteriorVariance`. -/
lemma coe_btvcPosteriorVariance (vBeta vSigma : ℝ≥0) (xT : ℝ) :
    (btvcPosteriorVariance vBeta vSigma xT : ℝ) =
      (vBeta : ℝ) / (1 + (vBeta : ℝ) * (xT ^ 2 / (vSigma : ℝ))) := by
  simp [btvcPosteriorVariance_def, Real.coe_toNNReal _ (sq_nonneg xT)]

/-- Precision-additivity form $v_{\mathrm{post}} = (v_\beta^{-1} + x_t^2 v_\sigma^{-1})^{-1}$
when both `vBeta` and `vSigma` are nonzero. -/
theorem btvcPosteriorVariance_eq_inv_precision {vBeta vSigma : ℝ≥0}
    (hvBeta : vBeta ≠ 0) (hvSigma : vSigma ≠ 0) (xT : ℝ) :
    btvcPosteriorVariance vBeta vSigma xT =
      (vBeta⁻¹ + Real.toNNReal (xT ^ 2) * vSigma⁻¹)⁻¹ := by
  apply NNReal.coe_injective
  have hvb : (vBeta : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvBeta)).ne'
  have hvs : (vSigma : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvSigma)).ne'
  have h1 : (1 : ℝ) + (vBeta : ℝ) * (xT ^ 2 / (vSigma : ℝ)) ≠ 0 := by positivity
  have h2 : (vBeta : ℝ)⁻¹ + xT ^ 2 * (vSigma : ℝ)⁻¹ ≠ 0 := by positivity
  simp only [coe_btvcPosteriorVariance, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_mul,
    Real.coe_toNNReal _ (sq_nonneg xT)]
  field_simp

/-- Conjugate Gaussian posterior mean
$\mu_{\mathrm{post}} = (\mu_{\mathrm{elast}} v_\sigma + v_\beta x_t (y_t - \alpha)) /
(v_\sigma + v_\beta x_t^2)$ for a Gaussian prior $\mathcal{N}(\mu_{\mathrm{elast}}, v_\beta)$ and
observation $y_t \sim \mathcal{N}(x_t \beta_t + \alpha, v_\sigma)$. -/
noncomputable def btvcPosteriorMean (μElast : ℝ) (vBeta vSigma : ℝ≥0) (xT α yT : ℝ) : ℝ :=
  (μElast * (vSigma : ℝ) + (vBeta : ℝ) * xT * (yT - α)) /
    ((vSigma : ℝ) + (vBeta : ℝ) * xT ^ 2)

/-- Unfolding equation for `Papers.arxiv_2402_14844.btvcPosteriorMean`. -/
lemma btvcPosteriorMean_def (μElast : ℝ) (vBeta vSigma : ℝ≥0) (xT α yT : ℝ) :
    btvcPosteriorMean μElast vBeta vSigma xT α yT =
      (μElast * (vSigma : ℝ) + (vBeta : ℝ) * xT * (yT - α)) /
        ((vSigma : ℝ) + (vBeta : ℝ) * xT ^ 2) := rfl

/-- Precision-weighted form
$\mu_{\mathrm{post}} = v_{\mathrm{post}} (\mu_{\mathrm{elast}} / v_\beta + x_t (y_t - \alpha) /
v_\sigma)$ when both `vBeta` and `vSigma` are nonzero. -/
theorem btvcPosteriorMean_eq_precision_weighted (μElast : ℝ) {vBeta vSigma : ℝ≥0}
    (hvBeta : vBeta ≠ 0) (hvSigma : vSigma ≠ 0) (xT α yT : ℝ) :
    btvcPosteriorMean μElast vBeta vSigma xT α yT =
      (btvcPosteriorVariance vBeta vSigma xT : ℝ) *
        (μElast / (vBeta : ℝ) + xT * (yT - α) / (vSigma : ℝ)) := by
  have hvb : (vBeta : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvBeta)).ne'
  have hvs : (vSigma : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvSigma)).ne'
  have h1 : (vSigma : ℝ) + (vBeta : ℝ) * xT ^ 2 ≠ 0 := by positivity
  have h2 : (1 : ℝ) + (vBeta : ℝ) * (xT ^ 2 / (vSigma : ℝ)) ≠ 0 := by positivity
  rw [btvcPosteriorMean_def, coe_btvcPosteriorVariance]
  field_simp

/-- Conjugate Gaussian posterior measure obtained by exponential tilting of the prior
$\mathcal{N}(\mu_{\mathrm{elast}}, v_\beta)$ by the Gaussian log-likelihood
$\beta \mapsto -(y_t - (x_t \beta + \alpha))^2 / (2 v_\sigma)$. -/
noncomputable def btvcPosteriorMeasure (μElast : ℝ) (vBeta vSigma : ℝ≥0) (xT α yT : ℝ) :
    Measure ℝ :=
  (ProbabilityTheory.gaussianReal μElast vBeta).tilted
    (fun β ↦ -((yT - (xT * β + α)) ^ 2) / (2 * (vSigma : ℝ)))

/-- Unfolding equation for `Papers.arxiv_2402_14844.btvcPosteriorMeasure`. -/
lemma btvcPosteriorMeasure_def (μElast : ℝ) (vBeta vSigma : ℝ≥0) (xT α yT : ℝ) :
    btvcPosteriorMeasure μElast vBeta vSigma xT α yT =
      (ProbabilityTheory.gaussianReal μElast vBeta).tilted
        (fun β ↦ -((yT - (xT * β + α)) ^ 2) / (2 * (vSigma : ℝ))) := rfl

/-- Joint hierarchical BTVC prior on $(\beta_t, \sigma) \in \mathbb{R} \times \mathbb{R}$
combining the Gaussian elasticity prior $\mathcal{N}(\mu_{\mathrm{elast}}, v_\beta)$ and the
Exponential scale prior $\mathrm{Exponential}(\lambda_\sigma)$. -/
noncomputable def btvcJointPrior (μElast : ℝ) (vBeta : ℝ≥0) (lamSigma : ℝ) : Measure (ℝ × ℝ) :=
  (ProbabilityTheory.gaussianReal μElast vBeta).prod (ProbabilityTheory.expMeasure lamSigma)

/-- Unfolding equation for `Papers.arxiv_2402_14844.btvcJointPrior`. -/
lemma btvcJointPrior_def (μElast : ℝ) (vBeta : ℝ≥0) (lamSigma : ℝ) :
    btvcJointPrior μElast vBeta lamSigma =
      (ProbabilityTheory.gaussianReal μElast vBeta).prod
        (ProbabilityTheory.expMeasure lamSigma) := rfl

/-- For any positive scale rate `0 < lamSigma`, `Papers.arxiv_2402_14844.btvcJointPrior` is a
probability measure. -/
theorem isProbabilityMeasure_btvcJointPrior (μElast : ℝ) (vBeta : ℝ≥0) {lamSigma : ℝ}
    (hlam : 0 < lamSigma) :
    IsProbabilityMeasure (btvcJointPrior μElast vBeta lamSigma) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure lamSigma) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  rw [btvcJointPrior_def]
  infer_instance

/-- Under `Papers.arxiv_2402_14844.btvcJointPrior`, the residual scale coordinate $\sigma$ is
almost surely strictly positive for every `lamSigma`. -/
theorem ae_pos_snd_btvcJointPrior (μElast : ℝ) (vBeta : ℝ≥0) (lamSigma : ℝ) :
    ∀ᵐ p ∂btvcJointPrior μElast vBeta lamSigma, 0 < p.2 := by
  rw [btvcJointPrior_def]
  exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
    (TauCeti.Probability.ae_pos_expMeasure lamSigma)

private lemma tilted_add_const_left (ν : Measure ℝ) (c : ℝ) (g : ℝ → ℝ) :
    ν.tilted (fun x ↦ c + g x) = ν.tilted g := by
  rw [Measure.tilted, Measure.tilted]
  congr 1
  ext x
  simp_rw [Real.exp_add]
  rw [integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos c).ne']

private lemma tilted_map_add_const (ν : Measure ℝ) (μ₀ : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) :
    (ν.map (· + μ₀)).tilted f = (ν.tilted (fun x ↦ f (x + μ₀))).map (· + μ₀) := by
  have hφ : Measurable (fun x : ℝ ↦ x + μ₀) := measurable_id.add_const μ₀
  have hZ : ∫ y, Real.exp (f y) ∂(ν.map (· + μ₀)) = ∫ x, Real.exp (f (x + μ₀)) ∂ν :=
    integral_map hφ.aemeasurable (Real.measurable_exp.comp hf).aestronglyMeasurable
  let g : ℝ → ℝ≥0∞ :=
    fun y ↦ ENNReal.ofReal (Real.exp (f y) / ∫ x, Real.exp (f x) ∂ν.map (· + μ₀))
  have hg : Measurable g := ((Real.measurable_exp.comp hf).div_const _).ennreal_ofReal
  ext s hs
  rw [tilted_apply' _ _ hs]
  change ∫⁻ y in s, g y ∂ν.map (· + μ₀) = (ν.tilted (fun x ↦ f (x + μ₀))).map (· + μ₀) s
  rw [setLIntegral_map hs hg hφ, Measure.map_apply hφ hs, tilted_apply' _ _ (hφ hs)]
  dsimp only [g]
  rw [hZ]

/-- Connection between `Papers.arxiv_2402_14844.btvcPosteriorMeasure` and the log-likelihood of
`ProbabilityTheory.gaussianPDFReal`: when `0 < vSigma`, tilting the Gaussian prior by
$\beta \mapsto \log \mathcal{N}(y_t \mid x_t \beta + \alpha, v_\sigma)$ produces
`Papers.arxiv_2402_14844.btvcPosteriorMeasure`. -/
theorem btvcPosteriorMeasure_eq_tilted_log_gaussianPDFReal (μElast : ℝ) (vBeta : ℝ≥0)
    {vSigma : ℝ≥0} (hvSigma : 0 < vSigma) (xT α yT : ℝ) :
    (ProbabilityTheory.gaussianReal μElast vBeta).tilted
        (fun β ↦ Real.log (ProbabilityTheory.gaussianPDFReal (xT * β + α) vSigma yT)) =
      btvcPosteriorMeasure μElast vBeta vSigma xT α yT := by
  have hnorm_pos : 0 < (Real.sqrt (2 * Real.pi * (vSigma : ℝ)))⁻¹ := by positivity
  have hlog : (fun β : ℝ ↦ Real.log (ProbabilityTheory.gaussianPDFReal (xT * β + α) vSigma yT)) =
      fun β : ℝ ↦ Real.log (Real.sqrt (2 * Real.pi * (vSigma : ℝ)))⁻¹ +
        (-((yT - (xT * β + α)) ^ 2) / (2 * (vSigma : ℝ))) := by
    ext β
    rw [ProbabilityTheory.gaussianPDFReal, Real.log_mul hnorm_pos.ne' (Real.exp_pos _).ne',
      Real.log_exp]
  rw [hlog, tilted_add_const_left, btvcPosteriorMeasure_def]

/-- Conjugate Gaussian posterior closed form: whenever `0 < vSigma`, the exponentially tilted
BTVC posterior measure equals
$\mathcal{N}(\mu_{\mathrm{post}}, v_{\mathrm{post}})$ with exact mean
`btvcPosteriorMean` and variance `btvcPosteriorVariance`. -/
theorem btvcPosteriorMeasure_eq_gaussianReal (μElast : ℝ) (vBeta : ℝ≥0)
    {vSigma : ℝ≥0} (hvSigma : 0 < vSigma) (xT α yT : ℝ) :
    btvcPosteriorMeasure μElast vBeta vSigma xT α yT =
      ProbabilityTheory.gaussianReal
        (btvcPosteriorMean μElast vBeta vSigma xT α yT)
        (btvcPosteriorVariance vBeta vSigma xT) := by
  have hvs : (vSigma : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hvSigma).ne'
  let f : ℝ → ℝ := fun β ↦ -((yT - (xT * β + α)) ^ 2) / (2 * (vSigma : ℝ))
  have hf : Measurable f := by fun_prop
  have hprior : ProbabilityTheory.gaussianReal μElast vBeta =
      (ProbabilityTheory.gaussianReal 0 vBeta).map (· + μElast) := by
    simpa using (ProbabilityTheory.gaussianReal_map_add_const μElast (μ := 0) (v := vBeta)).symm
  rw [btvcPosteriorMeasure_def]
  change (ProbabilityTheory.gaussianReal μElast vBeta).tilted f = _
  rw [hprior, tilted_map_add_const _ μElast hf]
  let r : ℝ := yT - (xT * μElast + α)
  let c : ℝ := -(r ^ 2) / (2 * (vSigma : ℝ))
  let t : ℝ := xT ^ 2 / (vSigma : ℝ)
  let b : ℝ := xT * r / (vSigma : ℝ)
  have hf_shift : (fun δ : ℝ ↦ f (δ + μElast)) = fun δ : ℝ ↦ c + (b * δ - t * δ ^ 2 / 2) := by
    ext δ
    dsimp only [f, c, b, t, r]
    field_simp
    ring
  have ht : 0 < 1 + (vBeta : ℝ) * t := by positivity
  rw [hf_shift, tilted_add_const_left, ← ProbabilityTheory.tiltedPosterior_def,
    ProbabilityTheory.tiltedPosterior_gaussianReal vBeta ht b,
    ProbabilityTheory.gaussianReal_map_add_const μElast]
  have hden : (vSigma : ℝ) + (vBeta : ℝ) * xT ^ 2 ≠ 0 := by positivity
  have hmean : (vBeta : ℝ) * b / (1 + (vBeta : ℝ) * t) + μElast =
      btvcPosteriorMean μElast vBeta vSigma xT α yT := by
    rw [btvcPosteriorMean_def]
    dsimp only [b, t, r]
    field_simp
    ring
  have hvar : vBeta / (1 + (vBeta : ℝ) * t).toNNReal =
      btvcPosteriorVariance vBeta vSigma xT := by
    rw [btvcPosteriorVariance_def]
    congr 1
    apply NNReal.coe_injective
    have ht_nonneg : 0 ≤ 1 + (vBeta : ℝ) * t := ht.le
    simp [t, Real.coe_toNNReal _ ht_nonneg, Real.coe_toNNReal _ (sq_nonneg xT)]
  rw [hmean, hvar]

/-- For any positive observation noise variance `0 < vSigma`,
`Papers.arxiv_2402_14844.btvcPosteriorMeasure` is a probability measure. -/
theorem isProbabilityMeasure_btvcPosteriorMeasure (μElast : ℝ) (vBeta : ℝ≥0)
    {vSigma : ℝ≥0} (hvSigma : 0 < vSigma) (xT α yT : ℝ) :
    IsProbabilityMeasure (btvcPosteriorMeasure μElast vBeta vSigma xT α yT) := by
  rw [btvcPosteriorMeasure_eq_gaussianReal μElast vBeta hvSigma xT α yT]
  infer_instance

/-- Posterior expectation identity: for `0 < vSigma`, integrating the identity under
`Papers.arxiv_2402_14844.btvcPosteriorMeasure` yields
`Papers.arxiv_2402_14844.btvcPosteriorMean`. -/
theorem integral_id_btvcPosteriorMeasure (μElast : ℝ) (vBeta : ℝ≥0)
    {vSigma : ℝ≥0} (hvSigma : 0 < vSigma) (xT α yT : ℝ) :
    ∫ β, β ∂btvcPosteriorMeasure μElast vBeta vSigma xT α yT =
      btvcPosteriorMean μElast vBeta vSigma xT α yT := by
  rw [btvcPosteriorMeasure_eq_gaussianReal μElast vBeta hvSigma xT α yT,
    ProbabilityTheory.integral_id_gaussianReal]

/-- Posterior variance identity: for `0 < vSigma`, the variance of the identity under
`Papers.arxiv_2402_14844.btvcPosteriorMeasure` equals
`Papers.arxiv_2402_14844.btvcPosteriorVariance`. -/
theorem variance_id_btvcPosteriorMeasure (μElast : ℝ) (vBeta : ℝ≥0)
    {vSigma : ℝ≥0} (hvSigma : 0 < vSigma) (xT α yT : ℝ) :
    ProbabilityTheory.variance id (btvcPosteriorMeasure μElast vBeta vSigma xT α yT) =
      (btvcPosteriorVariance vBeta vSigma xT : ℝ) := by
  rw [btvcPosteriorMeasure_eq_gaussianReal μElast vBeta hvSigma xT α yT,
    ProbabilityTheory.variance_id_gaussianReal]

/-- Bayesian information monotonicity: the BTVC posterior variance never exceeds the prior
variance `vBeta`. -/
theorem btvcPosteriorVariance_le_prior (vBeta vSigma : ℝ≥0) (xT : ℝ) :
    btvcPosteriorVariance vBeta vSigma xT ≤ vBeta :=
  div_le_self zero_le (le_add_of_nonneg_right zero_le)

/-- Strict Bayesian variance shrinkage: when the prior variance `vBeta` and observation variance
`vSigma` are strictly positive and the predictor `xT` is nonzero, the BTVC posterior variance is
strictly smaller than the prior variance `vBeta`. -/
theorem btvcPosteriorVariance_lt_prior {vBeta vSigma : ℝ≥0}
    (hvBeta : 0 < vBeta) (hvSigma : 0 < vSigma) {xT : ℝ} (hxT : xT ≠ 0) :
    btvcPosteriorVariance vBeta vSigma xT < vBeta := by
  have hxSq : 0 < Real.toNNReal (xT ^ 2) := Real.toNNReal_pos.mpr (sq_pos_of_ne_zero hxT)
  have hinfo : 0 < vBeta * (Real.toNNReal (xT ^ 2) / vSigma) :=
    mul_pos hvBeta (div_pos hxSq hvSigma)
  exact div_lt_self hvBeta (lt_add_of_pos_right 1 hinfo)

/-- Zero-predictor variance collapse: when `xT = 0`, `btvcPosteriorVariance` equals the prior
variance `vBeta`. -/
theorem btvcPosteriorVariance_zero_predictor (vBeta vSigma : ℝ≥0) :
    btvcPosteriorVariance vBeta vSigma 0 = vBeta := by
  apply NNReal.coe_injective
  simp [coe_btvcPosteriorVariance]

/-- Zero-predictor mean collapse: when `xT = 0` and `0 < vSigma`, `btvcPosteriorMean` equals
the prior mean `μElast`. -/
theorem btvcPosteriorMean_zero_predictor (μElast : ℝ) (vBeta : ℝ≥0)
    {vSigma : ℝ≥0} (hvSigma : 0 < vSigma) (α yT : ℝ) :
    btvcPosteriorMean μElast vBeta vSigma 0 α yT = μElast := by
  have hvs : (vSigma : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hvSigma).ne'
  rw [btvcPosteriorMean_def]
  simp [hvs]

/-- Zero-predictor posterior measure collapse: when `xT = 0`,
`Papers.arxiv_2402_14844.btvcPosteriorMeasure` collapses to the prior
`ProbabilityTheory.gaussianReal μElast vBeta`. -/
theorem btvcPosteriorMeasure_zero_predictor (μElast : ℝ) (vBeta vSigma : ℝ≥0) (α yT : ℝ) :
    btvcPosteriorMeasure μElast vBeta vSigma 0 α yT =
      ProbabilityTheory.gaussianReal μElast vBeta := by
  rw [btvcPosteriorMeasure_def]
  simp only [zero_mul, zero_add]
  exact tilted_const (ProbabilityTheory.gaussianReal μElast vBeta) _

end BTVCModel

/-! ### Prophet Additive Time-Series Decomposition -/

section ProphetDecomposition

/-- Prophet additive time-series forecasting model
$y(t) = g(t) + s(t) + h(t) + \beta R(t) + \varepsilon_t$ decomposing demand or elasticity
forecasts into trend $g(t)$, seasonality $s(t)$, holiday effects $h(t)$, external regressor
$\beta R(t)$, and noise $\varepsilon_t$. -/
def prophetForecast (g s h R : ℕ → ℝ) (β : ℝ) (ε : ℕ → ℝ) (t : ℕ) : ℝ :=
  g t + s t + h t + β * R t + ε t

/-- Unfolding equation for `Papers.arxiv_2402_14844.prophetForecast`. -/
lemma prophetForecast_def (g s h R : ℕ → ℝ) (β : ℝ) (ε : ℕ → ℝ) :
    prophetForecast g s h R β ε = fun t ↦ g t + s t + h t + β * R t + ε t := rfl

/-- Pointwise evaluation of `Papers.arxiv_2402_14844.prophetForecast`. -/
@[simp, grind =]
lemma prophetForecast_apply (g s h R : ℕ → ℝ) (β : ℝ) (ε : ℕ → ℝ) (t : ℕ) :
    prophetForecast g s h R β ε t = g t + s t + h t + β * R t + ε t := rfl

/-- Expected Prophet forecast under zero-mean integrable noise: if `ε t` is integrable with
$\int \varepsilon_t(\omega)\,\mathrm{d}\mu(\omega) = 0$ on a probability space `(Ω, μ)`, then the
expected forecast at step `t` equals the deterministic structural component
$g(t) + s(t) + h(t) + \beta R(t)$. -/
theorem integral_prophetForecast_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (g s h R : ℕ → ℝ) (β : ℝ)
    (ε : ℕ → Ω → ℝ) (t : ℕ) (hε_int : Integrable (ε t) μ)
    (hε_mean : ∫ ω, ε t ω ∂μ = 0) :
    ∫ ω, prophetForecast g s h R β (fun t' ↦ ε t' ω) t ∂μ =
      g t + s t + h t + β * R t := by
  simp_rw [prophetForecast_apply]
  rw [integral_add (integrable_const (g t + s t + h t + β * R t)) hε_int, integral_const,
    probReal_univ, one_smul, hε_mean, add_zero]

/-- Variance invariance of the Prophet additive forecast: shifting the stochastic error `ε t` by
the deterministic structural signal $g(t) + s(t) + h(t) + \beta R(t)$ leaves the forecast
variance equal to $\mathrm{Var}[\varepsilon_t; \mu]$. -/
theorem variance_prophetForecast_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (g s h R : ℕ → ℝ) (β : ℝ)
    (ε : ℕ → Ω → ℝ) (t : ℕ) (hε_meas : AEStronglyMeasurable (ε t) μ) :
    ProbabilityTheory.variance
        (fun ω ↦ prophetForecast g s h R β (fun t' ↦ ε t' ω) t) μ =
      ProbabilityTheory.variance (ε t) μ := by
  simpa only [prophetForecast_apply] using
    ProbabilityTheory.variance_const_add hε_meas (g t + s t + h t + β * R t)

end ProphetDecomposition

/-! ### Concrete Non-Degenerate Witnesses -/

section ConcreteWitnesses

/-- Concrete non-degenerate `Fin 3` witness for log-log OLS elasticity estimation: with strictly
positive distinct prices `X = ![1, 2, 4]` and power-law demands generated at elasticity
$\beta_1 = -3 / 2$, the log-price sample variance is strictly positive, `logLogSlope X Y = -3 / 2`,
and `logLogR2 X Y = 1`. -/
theorem exists_nontrivial_logLogOLS_witness :
    ∃ (X Y : Fin 3 → ℝ),
      (∀ i, 0 < X i) ∧
      (∀ i, 0 < Y i) ∧
      Function.Injective X ∧
      0 < ProbabilityTheory.sampleVariance (fun i ↦ Real.log (X i)) ∧
      logLogSlope X Y = -3 / 2 ∧
      logLogR2 X Y = 1 := by
  let X : Fin 3 → ℝ := ![1, 2, 4]
  let Y : Fin 3 → ℝ := fun i ↦ powerLawDemand 1 (-3 / 2) (X i)
  have hX : ∀ i : Fin 3, 0 < X i := by
    intro i
    fin_cases i <;> norm_num [X]
  have hY : ∀ i : Fin 3, 0 < Y i :=
    fun i ↦ powerLawDemand_pos 1 (-3 / 2) (hX i)
  have hX_inj : Function.Injective X := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [X]
  have hx_var : 0 < ProbabilityTheory.sampleVariance (fun i ↦ Real.log (X i)) := by
    rw [ProbabilityTheory.sampleVariance_pos_iff]
    refine ⟨0, 1, ?_⟩
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    simpa [X] using hlog2.ne
  have hy_eq : ∀ i : Fin 3, Real.log (Y i) = 1 + (-3 / 2 : ℝ) * Real.log (X i) := by
    intro i
    simpa [Y, powerLawDemand_apply] using
      (logLogDemandPred_iff_powerLaw (hX i) (hY i) (β₀ := 1) (β₁ := -3 / 2) (ε := 0)).mpr
        (by simp [Y, powerLawDemand_apply])
  obtain ⟨hslope, _, hr2⟩ := logLogOLS_exact_recovery_of_noiseless hx_var 1 (-3 / 2) hy_eq
  exact ⟨X, Y, hX, hY, hX_inj, hx_var, hslope, hr2⟩

/-- Concrete non-degenerate witness for BTVC conjugate Gaussian updating: with prior
$\mathcal{N}(-1, 4)$, observation $y_t = -3$ at predictor $x_t = 2$, intercept $\alpha = 1$, and
observation variance $v_\sigma = 2$, the posterior is $\mathcal{N}(-17 / 9, 4 / 9)$ with strict
variance shrinkage $4 / 9 < 4$. -/
theorem exists_nontrivial_btvcPosterior_witness :
    ∃ (μElast : ℝ) (vBeta vSigma : ℝ≥0) (xT α yT : ℝ),
      0 < vBeta ∧
      0 < vSigma ∧
      xT ≠ 0 ∧
      btvcPosteriorMean μElast vBeta vSigma xT α yT = -17 / 9 ∧
      btvcPosteriorVariance vBeta vSigma xT = 4 / 9 ∧
      btvcPosteriorVariance vBeta vSigma xT < vBeta ∧
      btvcPosteriorMeasure μElast vBeta vSigma xT α yT =
        ProbabilityTheory.gaussianReal (-17 / 9) (4 / 9) := by
  refine ⟨-1, 4, 2, 2, 1, -3, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [btvcPosteriorMean_def]
    norm_num
  · apply NNReal.coe_injective
    rw [coe_btvcPosteriorVariance]
    norm_num
  · exact btvcPosteriorVariance_lt_prior (by norm_num) (by norm_num) (by norm_num)
  · rw [btvcPosteriorMeasure_eq_gaussianReal (-1) 4 (by norm_num) 2 1 (-3)]
    have hmean : btvcPosteriorMean (-1) 4 2 2 1 (-3) = -17 / 9 := by
      rw [btvcPosteriorMean_def]
      norm_num
    have hvar : btvcPosteriorVariance 4 2 2 = (4 / 9 : ℝ≥0) := by
      apply NNReal.coe_injective
      rw [coe_btvcPosteriorVariance]
      norm_num
    rw [hmean, hvar]

end ConcreteWitnesses

end Papers.arxiv_2402_14844
