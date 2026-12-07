module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddy Kwessi, "Information Theory in a
   Darwinian Evolution Population Dynamics Model", arXiv:2403.05044 (v1),
   https://arxiv.org/abs/2403.05044. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.ExponentialDistribution
public import PaperLib.InformationTheory.FisherInformation.DataProcessing.CramerRao
public import PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.InformationTheory.FisherInformation.Multivariate.GaussianMean
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Review of Fisher's Information Theory (`arXiv:2403.05044v1`, Section 2)

Formalization of Section 2 (`Paper1_edited.tex:366–405`) of Eddy Kwessi, *"Information Theory
in a Darwinian Evolution Population Dynamics Model"*, `arXiv:2403.05044v1`:

1. Regularity assumptions $A_1, A_2, A_3$ (`RegularDensityFamily`), log-density `logDensity`,
   score function `scoreFun`, and second log-derivative `hessianLogDensity`.
2. Definition 2.1 (Equation (2.1)): pointwise second-derivative identity for
   $\ln G(x, \theta)$, the score-variance / expected-Hessian identity
   $\mathbb{E}_X[(g(X, \theta))^2] = -\mathbb{E}_X[h(X, \theta)]$, and sample Fisher information
   scaling $I_n(\theta) = n\,I(\theta)$ on finite product experiments.
3. Definition 2.2 and the scalar Cramér–Rao lower bound (Equations (2.3)–(2.4)):
   `IsUnbiasedEstimator`, `IsEfficientEstimator`, general estimand lower bound
   $(g'(\theta))^2 \le \mathrm{Var}_{P_\theta}(T)\,I_P(\theta)$, unbiased variance floor
   $I_P(\theta)^{-1} \le \mathrm{Var}_{P_\theta}(T)$, and efficiency characterizations.
4. Multivariate matrix Fisher information and Cramér–Rao bounds (`Paper1_edited.tex:383–404`,
   Equations (2.2)–(2.4)): `mvLogDensity`, `mvScoreFun`, `mvHessianLogDensity`, density-weighted
   Hessian/score-product identity with the restored minus sign (and counterexample
   `eq22_missing_minus_counterexample`), `mvSampleScoreOp` and $m$-sample scaling
   `fisherMatrix_mvSampleScoreOp` ($I_m(\Theta) = m I(\Theta)$), scalar-estimator matrix quadratic
   form `mv_cramerRao_scalar_bound` / `mv_cramerRao_scalar_bound_pi` (Equation (2.3)),
   vector-estimator Loewner matrix bounds `mv_cramerRao_matrix_bound`,
   `mv_cramerRao_unbiased_bound`, `mv_isEfficient_iff_cramerRao_eq`, non-vacuity witness
   `mv_cramerRao_witness_fin2`, and counterexample `eq24_unbiased_ne_efficient_counterexample`.
5. Example 1 (`Paper1_edited.tex:405`): rate-parametrized exponential distribution
   $\theta e^{-\theta x}$ ($\theta > 0$), single-observation and $n$-sample Fisher information
   $I(\theta) = \theta^{-2}$ and $I_n(\theta) = n\,\theta^{-2}$, exact Cramér–Rao equality for the
   sample mean estimating the scale $\psi(\theta) = \theta^{-1}$, and a concrete counterexample
   (`example1_rate_vs_scale_counterexample`) disproving the paper's claim that
   $\mathbb{E}[T_n] = \theta$ and $\mathrm{Var}(T_n) = \theta^2 / n$.

## Source correspondence

- `Paper1_edited.tex`, Section 2 (lines 366–405):
  - Assumptions $A_1, A_2, A_3$ (lines 371–376): `logDensity`, `scoreFun`, `hessianLogDensity`,
    `RegularDensityFamily`.
  - Definition 2.1 (Equation (2.1), lines 377–388): `iteratedDeriv_two_log_eq`,
    `hessianLogDensity_eq_sub_scoreFun_sq`,
    `integral_sq_scoreFun_mul_eq_neg_integral_hessianLogDensity`,
    `integral_sq_scoreFun_eq_neg_integral_hessianLogDensity_withDensity`,
    `sampleFisherInfo_eq_nsmul`, `toReal_sampleFisherInfo_eq_mul`.
  - Definition 2.2 & scalar Cramér–Rao (Equations (2.3)–(2.4), lines 390–404):
    `IsUnbiasedEstimator`, `IsEfficientEstimator`, `cramerRao_bound_general`,
    `cramerRao_bound_general_div`, `cramerRao_bound_unbiased`, `cramerRao_bound_unbiased_inv`,
    `isEfficientEstimator_iff_cramerRao_eq`.
  - Multivariate Fisher matrix & Cramér–Rao (Equations (2.2)–(2.4), lines 383–404):
    `mvLogDensity`, `mvScoreFun`, `mvHessianLogDensity`, `mvHessianLogDensity_eq_sub_score_mul`,
    `integral_mvScoreFun_mul_eq_neg_integral_mvHessianLogDensity`,
    `eq22_missing_minus_counterexample`, `mvFisherMatrix_isSymm`, `mvFisherMatrix_posSemidef`,
    `mvFisherMatrix_posDef_iff_injective`, `mvSampleScoreOp`, `hasLinearScoreOpAt_mvSampleScoreOp`,
    `fisherMatrix_mvSampleScoreOp`, `mv_cramerRao_scalar_bound`, `mv_cramerRao_scalar_bound_pi`,
    `mv_cramerRao_matrix_bound`, `mv_cramerRao_matrix_bound_pi`, `mv_cramerRao_unbiased_bound`,
    `mv_cramerRao_unbiased_bound_pi`, `mv_isEfficient_iff_cramerRao_eq`,
    `mv_cramerRao_witness_fin2`, `eq24_unbiased_ne_efficient_counterexample`.
  - Example 1 (line 405): `expRateDensity`, `regularDensityFamily_expRateDensity`,
    `logDensity_expRateDensity`, `scoreFun_expRateDensity`, `hessianLogDensity_expRateDensity`,
    `example1_single_fisherInfo`, `example1_sample_fisherInfo`, `example1_sampleMean_expectation`,
    `example1_sampleMean_variance`, `example1_sampleMean_cramerRao_eq`,
    `example1_rate_vs_scale_counterexample`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2403_05044

section RegularityAndLogDerivatives

variable {α : Type*}

/-- Pointwise log-density $\lambda(x, \theta) = \ln G(x, \theta)$ (`Paper1_edited.tex:376`). -/
@[expose] noncomputable def logDensity (G : α → ℝ → ℝ) (x : α) (θ : ℝ) : ℝ :=
  Real.log (G x θ)

/-- Evaluation lemma for `logDensity`. -/
@[simp] lemma logDensity_apply (G : α → ℝ → ℝ) (x : α) (θ : ℝ) :
    logDensity G x θ = Real.log (G x θ) := rfl

/-- Pointwise score function $g(x, \theta) = \frac{\partial}{\partial \theta} \ln G(x, \theta)$
(`Paper1_edited.tex:376`). -/
@[expose] noncomputable def scoreFun (G : α → ℝ → ℝ) (x : α) (θ : ℝ) : ℝ :=
  deriv (fun t ↦ Real.log (G x t)) θ

/-- Evaluation lemma for `scoreFun`. -/
@[simp] lemma scoreFun_apply (G : α → ℝ → ℝ) (x : α) (θ : ℝ) :
    scoreFun G x θ = deriv (fun t ↦ Real.log (G x t)) θ := rfl

/-- `scoreFun G x θ` is the derivative of `logDensity G x` at `θ`. -/
lemma scoreFun_eq_deriv_logDensity (G : α → ℝ → ℝ) (x : α) (θ : ℝ) :
    scoreFun G x θ = deriv (logDensity G x) θ := rfl

/-- Second log-density derivative $h(x, \theta) = \frac{\partial^2}{\partial \theta^2}
\ln G(x, \theta)$ (`Paper1_edited.tex:376`). -/
@[expose] noncomputable def hessianLogDensity (G : α → ℝ → ℝ) (x : α) (θ : ℝ) : ℝ :=
  iteratedDeriv 2 (fun t ↦ Real.log (G x t)) θ

/-- Evaluation lemma for `hessianLogDensity`. -/
@[simp] lemma hessianLogDensity_apply (G : α → ℝ → ℝ) (x : α) (θ : ℝ) :
    hessianLogDensity G x θ = iteratedDeriv 2 (fun t ↦ Real.log (G x t)) θ := rfl

/-- `hessianLogDensity G x θ` equals the derivative of `scoreFun G x` at `θ`. -/
lemma hessianLogDensity_eq_deriv_scoreFun (G : α → ℝ → ℝ) (x : α) (θ : ℝ) :
    hessianLogDensity G x θ = deriv (scoreFun G x) θ := by
  rw [hessianLogDensity_apply, iteratedDeriv_succ', iteratedDeriv_one]
  rfl

/-- Regularity assumptions $A_1, A_2, A_3$ (`Paper1_edited.tex:371-375`) for a parametric density
family $G(x, \theta)$ with respect to $\mu$ over an open parameter domain
$\Omega \subseteq \mathbb{R}$. -/
structure RegularDensityFamily {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (Ω : Set ℝ) (G : α → ℝ → ℝ) : Prop where
  /-- Parameter domain $\Omega$ is open (`Paper1_edited.tex:369`). -/
  isOpen_domain : IsOpen Ω
  /-- Assumption $A_1$: support $\{x \mid G(x, \theta) \neq 0\}$ is independent of
  $\theta \in \Omega$. -/
  support_indep : ∀ θ₁ ∈ Ω, ∀ θ₂ ∈ Ω, {x | G x θ₁ ≠ 0} = {x | G x θ₂ ≠ 0}
  /-- Assumption $A_2$ (nonnegativity): $G(x, \theta) \ge 0$ for all $\theta \in \Omega$. -/
  nonneg : ∀ θ ∈ Ω, ∀ x, 0 ≤ G x θ
  /-- Assumption $A_2$ (integrability): $G(\cdot, \theta) \in L^1(\mu)$ for all $\theta \in \Omega$.
  -/
  integrable : ∀ θ ∈ Ω, Integrable (fun x ↦ G x θ) μ
  /-- Density normalization: $\int G(x, \theta)\,d\mu(x) = 1$ for all $\theta \in \Omega$. -/
  integral_eq_one : ∀ θ ∈ Ω, ∫ x, G x θ ∂μ = 1
  /-- Assumption $A_3$: $G(x, \cdot) \in C^2(\Omega)$ for every $x$ (`Paper1_edited.tex:374`). -/
  contDiffOn : ∀ x, ContDiffOn ℝ 2 (fun t ↦ G x t) Ω

namespace RegularDensityFamily

variable [MeasurableSpace α] {μ : Measure α} {Ω : Set ℝ} {G : α → ℝ → ℝ}

/-- Under $A_2$, any point where $G(x, \theta) \neq 0$ satisfies $0 < G(x, \theta)$. -/
lemma pos_of_ne_zero (hG : RegularDensityFamily μ Ω G) {θ : ℝ} (hθ : θ ∈ Ω) {x : α}
    (hx : G x θ ≠ 0) : 0 < G x θ :=
  lt_of_le_of_ne (hG.nonneg θ hθ x) hx.symm

/-- Under $A_1$ and $A_2$, if $G(x, \theta_0) \neq 0$ for some $\theta_0 \in \Omega$, then
$0 < G(x, \theta)$ for every $\theta \in \Omega$. -/
lemma pos_of_mem_support (hG : RegularDensityFamily μ Ω G) {θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Ω) (hθ : θ ∈ Ω) {x : α} (hx : G x θ₀ ≠ 0) : 0 < G x θ := by
  have hx' : x ∈ {y | G y θ ≠ 0} := by
    rw [← hG.support_indep θ₀ hθ₀ θ hθ]
    exact hx
  exact hG.pos_of_ne_zero hθ hx'

/-- Under $A_3$ and openness of $\Omega$, $G(x, \cdot)$ is $C^2$ at every $\theta \in \Omega$. -/
lemma contDiffAt (hG : RegularDensityFamily μ Ω G) {θ : ℝ} (hθ : θ ∈ Ω) (x : α) :
    ContDiffAt ℝ 2 (fun t ↦ G x t) θ :=
  (hG.contDiffOn x).contDiffAt (hG.isOpen_domain.mem_nhds hθ)

/-- Under $A_1, A_2, A_3$, if $G(x, \theta) \neq 0$ at $\theta \in \Omega$, then `logDensity G x` is
$C^2$ at $\theta$. -/
lemma contDiffAt_logDensity (hG : RegularDensityFamily μ Ω G) {θ : ℝ} (hθ : θ ∈ Ω) {x : α}
    (hx : G x θ ≠ 0) : ContDiffAt ℝ 2 (logDensity G x) θ :=
  (hG.contDiffAt hθ x).log (hG.pos_of_ne_zero hθ hx).ne'

end RegularDensityFamily

end RegularityAndLogDerivatives

section Definition21AndSampleFisher

/-- First derivative of $\ln f$ at $\theta$ for a differentiable positive function $f$. -/
lemma deriv_log_eq_div {f : ℝ → ℝ} {θ : ℝ} (hf : DifferentiableAt ℝ f θ) (hf0 : f θ ≠ 0) :
    deriv (fun t ↦ Real.log (f t)) θ = deriv f θ / f θ :=
  (hf.hasDerivAt.log hf0).deriv

/-- Pointwise second-derivative identity (`Paper1_edited.tex:376-381`):
$\frac{d^2}{d\theta^2}\ln f(\theta) = \frac{f''(\theta)}{f(\theta)} -
\left(\frac{f'(\theta)}{f(\theta)}\right)^2$ for $C^2$ positive $f$ at $\theta$. -/
theorem iteratedDeriv_two_log_eq {f : ℝ → ℝ} {θ : ℝ}
    (hf : ContDiffAt ℝ 2 f θ) (hf_pos : 0 < f θ) :
    iteratedDeriv 2 (fun t ↦ Real.log (f t)) θ =
      iteratedDeriv 2 f θ / f θ - (deriv f θ / f θ) ^ 2 := by
  have h_ev : deriv (fun t ↦ Real.log (f t)) =ᶠ[𝓝 θ] fun t ↦ deriv f t / f t := by
    filter_upwards [hf.eventually (by norm_num),
      (continuousAt_const.eventually_lt hf.continuousAt hf_pos)] with t hft ht_pos
    exact deriv_log_eq_div (hft.differentiableAt (by norm_num)) ht_pos.ne'
  rw [iteratedDeriv_succ', iteratedDeriv_one, h_ev.deriv_eq]
  have hd_f : DifferentiableAt ℝ f θ := hf.differentiableAt (by norm_num)
  have hd_df : DifferentiableAt ℝ (deriv f) θ :=
    (hf.derivWithin (m := 1) le_rfl).differentiableAt (by norm_num)
  have hdiv := (hd_df.hasDerivAt.div hd_f.hasDerivAt hf_pos.ne').deriv
  change deriv (fun t ↦ deriv f t / f t) θ = _ at hdiv
  rw [hdiv, ← iteratedDeriv_one, ← iteratedDeriv_succ']
  have hne : f θ ≠ 0 := hf_pos.ne'
  field_simp [hne]

/-- Pointwise score formula $g(x, \theta) = G'(x, \theta) / G(x, \theta)$ when $G(x, \cdot)$ is
differentiable and nonzero at $\theta$. -/
lemma scoreFun_eq_deriv_div {α : Type*} (G : α → ℝ → ℝ) (x : α) {θ : ℝ}
    (hG : DifferentiableAt ℝ (fun t ↦ G x t) θ) (hG0 : G x θ ≠ 0) :
    scoreFun G x θ = deriv (fun t ↦ G x t) θ / G x θ :=
  deriv_log_eq_div hG hG0

/-- Pointwise second log-density identity (`Paper1_edited.tex:376-381`):
$h(x, \theta) = \frac{G''(x, \theta)}{G(x, \theta)} - (g(x, \theta))^2$. -/
theorem hessianLogDensity_eq_sub_scoreFun_sq {α : Type*} (G : α → ℝ → ℝ) (x : α) {θ : ℝ}
    (hG : ContDiffAt ℝ 2 (fun t ↦ G x t) θ) (hG_pos : 0 < G x θ) :
    hessianLogDensity G x θ =
      iteratedDeriv 2 (fun t ↦ G x t) θ / G x θ - (scoreFun G x θ) ^ 2 := by
  rw [hessianLogDensity_apply, iteratedDeriv_two_log_eq hG hG_pos,
    scoreFun_eq_deriv_div G x (hG.differentiableAt (by norm_num)) hG_pos.ne']

/-- Density-weighted pointwise identity $G(x, \theta) h(x, \theta) =
G''(x, \theta) - G(x, \theta) (g(x, \theta))^2$ for positive $C^2$ $G(x, \cdot)$ at $\theta$. -/
lemma mul_hessianLogDensity_eq {α : Type*} (G : α → ℝ → ℝ) (x : α) {θ : ℝ}
    (hG : ContDiffAt ℝ 2 (fun t ↦ G x t) θ) (hG_pos : 0 < G x θ) :
    G x θ * hessianLogDensity G x θ =
      iteratedDeriv 2 (fun t ↦ G x t) θ - G x θ * (scoreFun G x θ) ^ 2 := by
  rw [hessianLogDensity_eq_sub_scoreFun_sq G x hG hG_pos]
  have hne : G x θ ≠ 0 := hG_pos.ne'
  field_simp [hne]

/-- If $\int G(x, t)\,d\mu(x) = 1$ near $\theta$ and differentiation under the integral sign gives
$\frac{d^2}{d\theta^2}\int G(x, \theta)\,d\mu(x) = \int G''(x, \theta)\,d\mu(x)$, then
$\int G''(x, \theta)\,d\mu(x) = 0$. -/
theorem integral_iteratedDeriv_two_eq_zero_of_const_integral
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {G : α → ℝ → ℝ} {θ : ℝ}
    (hconst : ∀ᶠ t in 𝓝 θ, ∫ x, G x t ∂μ = 1)
    (hdiff2 : HasDerivAt (deriv (fun t ↦ ∫ x, G x t ∂μ))
      (∫ x, iteratedDeriv 2 (fun t ↦ G x t) θ ∂μ) θ) :
    ∫ x, iteratedDeriv 2 (fun t ↦ G x t) θ ∂μ = 0 := by
  have hd1 : deriv (fun t ↦ ∫ x, G x t ∂μ) =ᶠ[𝓝 θ] fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [eventually_eventually_nhds.mpr hconst] with t ht
    rw [Filter.EventuallyEq.deriv_eq ht, deriv_const]
  exact hdiff2.unique ((hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq hd1)

/-- Definition 2.1 (Equation (2.1), `Paper1_edited.tex:377-381`) in density-weighted
integral form: $\int (g(x, \theta))^2 G(x, \theta)\,d\mu = -\int h(x, \theta) G(x, \theta)\,d\mu$.
-/
theorem integral_sq_scoreFun_mul_eq_neg_integral_hessianLogDensity
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {G : α → ℝ → ℝ} {θ : ℝ}
    (hpos : ∀ᵐ x ∂μ, 0 < G x θ)
    (hc2 : ∀ᵐ x ∂μ, ContDiffAt ℝ 2 (fun t ↦ G x t) θ)
    (hint_g : Integrable (fun x ↦ (scoreFun G x θ) ^ 2 * G x θ) μ)
    (hint_G2 : Integrable (fun x ↦ iteratedDeriv 2 (fun t ↦ G x t) θ) μ)
    (hzero : ∫ x, iteratedDeriv 2 (fun t ↦ G x t) θ ∂μ = 0) :
    ∫ x, (scoreFun G x θ) ^ 2 * G x θ ∂μ =
      -∫ x, hessianLogDensity G x θ * G x θ ∂μ := by
  have hae : (fun x ↦ hessianLogDensity G x θ * G x θ) =ᵐ[μ]
      fun x ↦ iteratedDeriv 2 (fun t ↦ G x t) θ - (scoreFun G x θ) ^ 2 * G x θ := by
    filter_upwards [hpos, hc2] with x hx_pos hx_c2
    have hmul := mul_hessianLogDensity_eq G x hx_c2 hx_pos
    linarith [mul_comm (G x θ) (hessianLogDensity G x θ),
      mul_comm (G x θ) ((scoreFun G x θ) ^ 2)]
  rw [integral_congr_ae hae, integral_sub hint_G2 hint_g, hzero, zero_sub, neg_neg]

/-- Definition 2.1 (Equation (2.1), `Paper1_edited.tex:377-381`) under
$P_\theta = \mu.\mathrm{withDensity}(G(\cdot, \theta))$:
$\mathbb{E}_{P_\theta}[(g(X, \theta))^2] = -\mathbb{E}_{P_\theta}[h(X, \theta)]$. -/
theorem integral_sq_scoreFun_eq_neg_integral_hessianLogDensity_withDensity
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {G : α → ℝ → ℝ} {θ : ℝ}
    (hG_meas : Measurable (fun x ↦ G x θ))
    (hG_nn : ∀ x, 0 ≤ G x θ)
    (hpos : ∀ᵐ x ∂μ, 0 < G x θ)
    (hc2 : ∀ᵐ x ∂μ, ContDiffAt ℝ 2 (fun t ↦ G x t) θ)
    (hint_g : Integrable (fun x ↦ (scoreFun G x θ) ^ 2 * G x θ) μ)
    (hint_G2 : Integrable (fun x ↦ iteratedDeriv 2 (fun t ↦ G x t) θ) μ)
    (hzero : ∫ x, iteratedDeriv 2 (fun t ↦ G x t) θ ∂μ = 0) :
    ∫ x, (scoreFun G x θ) ^ 2 ∂(μ.withDensity fun x ↦ ENNReal.ofReal (G x θ)) =
      -∫ x, hessianLogDensity G x θ ∂(μ.withDensity fun x ↦ ENNReal.ofReal (G x θ)) := by
  have h_enn : Measurable (fun x ↦ ENNReal.ofReal (G x θ)) := hG_meas.ennreal_ofReal
  have h_top : ∀ᵐ x ∂μ, ENNReal.ofReal (G x θ) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul h_enn h_top,
    integral_withDensity_eq_integral_toReal_smul h_enn h_top]
  have h1 : (fun x ↦ (ENNReal.ofReal (G x θ)).toReal • (scoreFun G x θ) ^ 2) =
      fun x ↦ (scoreFun G x θ) ^ 2 * G x θ := by
    ext x; rw [ENNReal.toReal_ofReal (hG_nn x), smul_eq_mul, mul_comm]
  have h2 : (fun x ↦ (ENNReal.ofReal (G x θ)).toReal • hessianLogDensity G x θ) =
      fun x ↦ hessianLogDensity G x θ * G x θ := by
    ext x; rw [ENNReal.toReal_ofReal (hG_nn x), smul_eq_mul, mul_comm]
  rw [h1, h2]
  exact integral_sq_scoreFun_mul_eq_neg_integral_hessianLogDensity
    hpos hc2 hint_g hint_G2 hzero

/-- Sample Fisher information for a finite index type $\iota$ (`Paper1_edited.tex:387-388`):
$I_{\iota}(\theta) = |\iota|\,I(\theta)$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem fisherInfo_pi_eq_card_mul {Ω : Type*} [MeasurableSpace Ω] (ι : Type*) [Fintype ι]
    {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) :
    fisherInfo (fun t ↦ Measure.pi fun _ : ι ↦ P t) θ =
      (Fintype.card ι : ℝ≥0∞) * fisherInfo P θ :=
  hP.fisherInfo_pi

/-- Sample Fisher information for $n$ i.i.d. observations (`Paper1_edited.tex:387-388`):
$I_n(\theta) = n\,I(\theta)$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem sampleFisherInfo_eq_nsmul {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) (n : ℕ) :
    fisherInfo (fun t ↦ Measure.pi fun _ : Fin n ↦ P t) θ =
      (n : ℝ≥0∞) * fisherInfo P θ := by
  simpa only [Fintype.card_fin] using hP.fisherInfo_pi (ι := Fin n)

/-- Real-valued sample Fisher information for $n$ i.i.d. observations
(`Paper1_edited.tex:387-388`): $I_n(\theta) = n\,I(\theta)$ in $\mathbb{R}$. -/
theorem toReal_sampleFisherInfo_eq_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) (n : ℕ) :
    (fisherInfo (fun t ↦ Measure.pi fun _ : Fin n ↦ P t) θ).toReal =
      (n : ℝ) * (fisherInfo P θ).toReal := by
  rw [sampleFisherInfo_eq_nsmul hP n, ENNReal.toReal_mul, ENNReal.toReal_natCast]

end Definition21AndSampleFisher

section Definition22AndCramerRao

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Definition 2.2 (`Paper1_edited.tex:390-393`): $T : \Omega \to \mathbb{R}$ is an unbiased
estimator of $\theta$ over $\Omega_{\mathrm{param}} \subseteq \mathbb{R}$ if
$\mathbb{E}_{P_\theta}[T] = \theta$ for all $\theta \in \Omega_{\mathrm{param}}$. -/
@[expose] def IsUnbiasedEstimator (P : ℝ → Measure Ω) (Ω_param : Set ℝ) (T : Ω → ℝ) : Prop :=
  ∀ θ ∈ Ω_param, ∫ x, T x ∂(P θ) = θ

/-- Characterization of `IsUnbiasedEstimator`. -/
@[simp] lemma isUnbiasedEstimator_iff {P : ℝ → Measure Ω} {Ω_param : Set ℝ} {T : Ω → ℝ} :
    IsUnbiasedEstimator P Ω_param T ↔ ∀ θ ∈ Ω_param, ∫ x, T x ∂(P θ) = θ := Iff.rfl

/-- Definition 2.2 (`Paper1_edited.tex:394`): an unbiased estimator $T$ is efficient over
$\Omega_{\mathrm{param}}$ if $\mathrm{Var}_{P_\theta}(T) \cdot I_P(\theta) = 1$ for all
$\theta \in \Omega_{\mathrm{param}}$. -/
@[expose] def IsEfficientEstimator (P : ℝ → Measure Ω) (Ω_param : Set ℝ) (T : Ω → ℝ) : Prop :=
  IsUnbiasedEstimator P Ω_param T ∧
    ∀ θ ∈ Ω_param, variance T (P θ) * (fisherInfo P θ).toReal = 1

/-- Characterization of `IsEfficientEstimator`. -/
lemma isEfficientEstimator_iff {P : ℝ → Measure Ω} {Ω_param : Set ℝ} {T : Ω → ℝ} :
    IsEfficientEstimator P Ω_param T ↔
      IsUnbiasedEstimator P Ω_param T ∧
        ∀ θ ∈ Ω_param, variance T (P θ) * (fisherInfo P θ).toReal = 1 := Iff.rfl

/-- Efficiency implies positive finite Fisher information on $\Omega_{\mathrm{param}}$. -/
lemma IsEfficientEstimator.fisherInfo_pos {P : ℝ → Measure Ω} {Ω_param : Set ℝ} {T : Ω → ℝ}
    (heff : IsEfficientEstimator P Ω_param T) {θ : ℝ} (hθ : θ ∈ Ω_param) :
    0 < (fisherInfo P θ).toReal := by
  have h1 := heff.2 θ hθ
  rcases eq_or_lt_of_le ENNReal.toReal_nonneg with h0 | hpos
  · rw [← h0, mul_zero] at h1; norm_num at h1
  · exact hpos

/-- Efficiency implies strictly positive variance on $\Omega_{\mathrm{param}}$. -/
lemma IsEfficientEstimator.variance_pos {P : ℝ → Measure Ω} {Ω_param : Set ℝ} {T : Ω → ℝ}
    (heff : IsEfficientEstimator P Ω_param T) {θ : ℝ} (hθ : θ ∈ Ω_param) :
    0 < variance T (P θ) := by
  have h1 := heff.2 θ hθ
  rcases eq_or_lt_of_le (variance_nonneg T (P θ)) with h0 | hpos
  · rw [← h0, zero_mul] at h1; norm_num at h1
  · exact hpos

/-- Equivalence between `IsEfficientEstimator` and $\mathrm{Var}_{P_\theta}(T) = I_P(\theta)^{-1}$
(`Paper1_edited.tex:394`) when $0 < (I_P(\theta)).\mathrm{toReal}$ on $\Omega_{\mathrm{param}}$. -/
theorem isEfficientEstimator_iff_variance_eq_inv {P : ℝ → Measure Ω} {Ω_param : Set ℝ}
    {T : Ω → ℝ} (hI : ∀ θ ∈ Ω_param, 0 < (fisherInfo P θ).toReal) :
    IsEfficientEstimator P Ω_param T ↔
      IsUnbiasedEstimator P Ω_param T ∧
        ∀ θ ∈ Ω_param, variance T (P θ) = ((fisherInfo P θ).toReal)⁻¹ := by
  refine ⟨fun ⟨hunb, heq⟩ ↦ ⟨hunb, fun θ hθ ↦ ?_⟩, fun ⟨hunb, hinv⟩ ↦ ⟨hunb, fun θ hθ ↦ ?_⟩⟩
  · exact eq_inv_of_mul_eq_one_left (heq θ hθ)
  · rw [hinv θ hθ, inv_mul_cancel₀ (hI θ hθ).ne']

/-- Cramér–Rao inequality (Equation (2.3), `Paper1_edited.tex:398-400`) in product form for a
general estimand $g(\theta) = \mathbb{E}_{P_\theta}[T]$:
$(g'(\theta))^2 \le \mathrm{Var}_{P_\theta}(T)\,I_P(\theta)$. -/
theorem cramerRao_bound_general {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {T : Ω → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2 (P t))
    (hT_cont : ContinuousAt (fun t ↦ ∫ x, T x ^ 2 ∂(P t)) θ)
    {g : ℝ → ℝ} (hg : (fun t ↦ ∫ x, T x ∂(P t)) =ᶠ[𝓝 θ] g) :
    deriv g θ ^ 2 ≤ variance T (P θ) * (fisherInfo P θ).toReal :=
  hP.sq_deriv_le_variance_mul_fisherInfo hT_meas hT_lp hT_cont hg

/-- Cramér–Rao lower bound (Equation (2.3), `Paper1_edited.tex:398-400`) in division form when
$0 < (I_P(\theta)).\mathrm{toReal}$:
$(g'(\theta))^2 / I_P(\theta) \le \mathrm{Var}_{P_\theta}(T)$. -/
theorem cramerRao_bound_general_div {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {T : Ω → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2 (P t))
    (hT_cont : ContinuousAt (fun t ↦ ∫ x, T x ^ 2 ∂(P t)) θ)
    {g : ℝ → ℝ} (hg : (fun t ↦ ∫ x, T x ∂(P t)) =ᶠ[𝓝 θ] g)
    (hI : 0 < (fisherInfo P θ).toReal) :
    deriv g θ ^ 2 / (fisherInfo P θ).toReal ≤ variance T (P θ) :=
  (div_le_iff₀ hI).mpr (cramerRao_bound_general hP hT_meas hT_lp hT_cont hg)

/-- Cramér–Rao inequality (Equation (2.3)) on an $n$-sample product model
$P_\theta^{\otimes n}$:
$(g'(\theta))^2 \le \mathrm{Var}_{P_\theta^{\otimes n}}(T)\,(n\,I_P(\theta))$. -/
theorem cramerRao_bound_pi_general (n : ℕ) {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {T : (Fin n → Ω) → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2 (Measure.pi fun _ : Fin n ↦ P t))
    (hT_cont : ContinuousAt (fun t ↦ ∫ x, T x ^ 2 ∂(Measure.pi fun _ : Fin n ↦ P t)) θ)
    {g : ℝ → ℝ} (hg : (fun t ↦ ∫ x, T x ∂(Measure.pi fun _ : Fin n ↦ P t)) =ᶠ[𝓝 θ] g) :
    deriv g θ ^ 2 ≤
      variance T (Measure.pi fun _ : Fin n ↦ P θ) * ((n : ℝ) * (fisherInfo P θ).toReal) := by
  have h := (hP.pi (ι := Fin n)).sq_deriv_le_variance_mul_fisherInfo hT_meas hT_lp hT_cont hg
  rwa [toReal_sampleFisherInfo_eq_mul hP n] at h

/-- Unbiased Cramér–Rao bound (Equation (2.4), `Paper1_edited.tex:401-404`):
$1 \le \mathrm{Var}_{P_\theta}(T)\,I_P(\theta)$ for an unbiased estimator on open
$\Omega_{\mathrm{param}}$. -/
theorem cramerRao_bound_unbiased {P : ℝ → Measure Ω} {Ω_param : Set ℝ}
    (hΩ : IsOpen Ω_param) {θ : ℝ} (hθ : θ ∈ Ω_param) {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {T : Ω → ℝ} (hunb : IsUnbiasedEstimator P Ω_param T)
    (hT_meas : Measurable T) (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2 (P t))
    (hT_cont : ContinuousAt (fun t ↦ ∫ x, T x ^ 2 ∂(P t)) θ) :
    1 ≤ variance T (P θ) * (fisherInfo P θ).toReal := by
  have hev : ∀ᶠ t in 𝓝 θ, ∫ x, T x ∂(P t) = t := by
    filter_upwards [hΩ.mem_nhds hθ] with t ht
    exact hunb t ht
  exact hP.one_le_variance_mul_fisherInfo_of_unbiased hT_meas hT_lp hT_cont hev

/-- Unbiased Cramér–Rao variance floor (Equation (2.4), `Paper1_edited.tex:401-404`):
$I_P(\theta)^{-1} \le \mathrm{Var}_{P_\theta}(T)$. -/
theorem cramerRao_bound_unbiased_inv {P : ℝ → Measure Ω} {Ω_param : Set ℝ}
    (hΩ : IsOpen Ω_param) {θ : ℝ} (hθ : θ ∈ Ω_param) {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {T : Ω → ℝ} (hunb : IsUnbiasedEstimator P Ω_param T)
    (hT_meas : Measurable T) (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2 (P t))
    (hT_cont : ContinuousAt (fun t ↦ ∫ x, T x ^ 2 ∂(P t)) θ) :
    ((fisherInfo P θ).toReal)⁻¹ ≤ variance T (P θ) := by
  have hev : ∀ᶠ t in 𝓝 θ, ∫ x, T x ∂(P t) = t := by
    filter_upwards [hΩ.mem_nhds hθ] with t ht
    exact hunb t ht
  rw [← one_div]
  exact hP.inv_fisherInfo_le_variance_of_unbiased hT_meas hT_lp hT_cont hev

/-- Unbiased $n$-sample Cramér–Rao variance floor (Equation (2.4), `Paper1_edited.tex:401-404`):
$I_n(\theta)^{-1} = (n\,I_P(\theta))^{-1} \le \mathrm{Var}_{P_\theta^{\otimes n}}(T)$. -/
theorem cramerRao_bound_pi_unbiased_inv (n : ℕ) {P : ℝ → Measure Ω} {Ω_param : Set ℝ}
    (hΩ : IsOpen Ω_param) {θ : ℝ} (hθ : θ ∈ Ω_param) {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {T : (Fin n → Ω) → ℝ}
    (hunb : IsUnbiasedEstimator (fun t ↦ Measure.pi fun _ : Fin n ↦ P t) Ω_param T)
    (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2 (Measure.pi fun _ : Fin n ↦ P t))
    (hT_cont : ContinuousAt (fun t ↦ ∫ x, T x ^ 2 ∂(Measure.pi fun _ : Fin n ↦ P t)) θ) :
    ((n : ℝ) * (fisherInfo P θ).toReal)⁻¹ ≤
      variance T (Measure.pi fun _ : Fin n ↦ P θ) := by
  rw [← toReal_sampleFisherInfo_eq_mul hP n]
  exact cramerRao_bound_unbiased_inv hΩ hθ (hP.pi (ι := Fin n)) hunb hT_meas hT_lp hT_cont

/-- Characterization of unbiased efficiency by almost-everywhere score alignment (Equation (2.4)).
-/
theorem isEfficientEstimator_iff_cramerRao_eq {P : ℝ → Measure Ω} {Ω_param : Set ℝ}
    (hΩ : IsOpen Ω_param) {u : ∀ θ ∈ Ω_param, Lp ℝ 2 (P θ)}
    (hP : ∀ θ (hθ : θ ∈ Ω_param), HasScoreAt P θ (u θ hθ))
    {T : Ω → ℝ} (hunb : IsUnbiasedEstimator P Ω_param T)
    (hT_meas : Measurable T)
    (hT_lp : ∀ θ ∈ Ω_param, ∀ᶠ t in 𝓝 θ, MemLp T 2 (P t))
    (hT_cont : ∀ θ ∈ Ω_param, ContinuousAt (fun t ↦ ∫ x, T x ^ 2 ∂(P t)) θ)
    (hI : ∀ θ ∈ Ω_param, 0 < (fisherInfo P θ).toReal) :
    IsEfficientEstimator P Ω_param T ↔
      ∀ θ (hθ : θ ∈ Ω_param),
        ∀ᵐ x ∂(P θ), T x - θ = ((fisherInfo P θ).toReal)⁻¹ * (u θ hθ) x := by
  have hev : ∀ θ ∈ Ω_param, (fun t ↦ ∫ x, T x ∂(P t)) =ᶠ[𝓝 θ] id := by
    intro θ hθ
    filter_upwards [hΩ.mem_nhds hθ] with t ht
    exact hunb t ht
  refine ⟨fun heff θ hθ ↦ ?_, fun hae ↦ ⟨hunb, fun θ hθ ↦ ?_⟩⟩
  · have hiff := ((hP θ hθ).sq_deriv_eq_variance_mul_fisherInfo_iff hT_meas (hT_lp θ hθ)
      (hT_cont θ hθ) (hev θ hθ) (hI θ hθ)).mp
    have h1 : deriv id θ ^ 2 = variance T (P θ) * (fisherInfo P θ).toReal := by
      rw [(hasDerivAt_id θ).deriv, one_pow, heff.2 θ hθ]
    filter_upwards [hiff h1] with x hx
    rwa [hunb θ hθ, (hasDerivAt_id θ).deriv, one_div] at hx
  · have hiff := ((hP θ hθ).sq_deriv_eq_variance_mul_fisherInfo_iff hT_meas (hT_lp θ hθ)
      (hT_cont θ hθ) (hev θ hθ) (hI θ hθ)).mpr
    have hae' : ∀ᵐ x ∂(P θ),
        T x - ∫ y, T y ∂(P θ) = (deriv id θ / (fisherInfo P θ).toReal) * (u θ hθ) x := by
      filter_upwards [hae θ hθ] with x hx
      rwa [hunb θ hθ, (hasDerivAt_id θ).deriv, one_div]
    have h1 := hiff hae'
    rwa [(hasDerivAt_id θ).deriv, one_pow, eq_comm] at h1

end Definition22AndCramerRao

section Example1Exponential

/-- Rate-parametrized exponential density $f(x, \theta) = \theta e^{-\theta x}$
(`Paper1_edited.tex:405`). -/
@[expose] noncomputable def expRateDensity (x θ : ℝ) : ℝ :=
  θ * Real.exp (-θ * x)

/-- Evaluation lemma for `expRateDensity`. -/
@[simp] lemma expRateDensity_apply (x θ : ℝ) :
    expRateDensity x θ = θ * Real.exp (-θ * x) := rfl

/-- Positivity of `expRateDensity x θ` for every $\theta > 0$. -/
lemma expRateDensity_pos {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    0 < expRateDensity x θ :=
  mul_pos hθ (Real.exp_pos _)

/-- Agreement of `expRateDensity x θ` with Mathlib's `ProbabilityTheory.exponentialPDFReal θ x`
for $0 \le x$ and $0 < \theta$. -/
lemma expRateDensity_eq_exponentialPDFReal {θ x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) :
    expRateDensity x θ = ProbabilityTheory.exponentialPDFReal θ x := by
  have henn : ENNReal.ofReal (ProbabilityTheory.exponentialPDFReal θ x) =
      ENNReal.ofReal (θ * Real.exp (-(θ * x))) := by
    rw [← ProbabilityTheory.exponentialPDF, ProbabilityTheory.exponentialPDF_of_nonneg hx]
  have h1 := congrArg ENNReal.toReal henn
  rw [ENNReal.toReal_ofReal (ProbabilityTheory.exponentialPDFReal_nonneg hθ x),
    ENNReal.toReal_ofReal (mul_nonneg hθ.le (Real.exp_nonneg _))] at h1
  rw [expRateDensity_apply, h1, neg_mul]

private lemma exponentialPDFReal_eq_zero_of_neg {θ x : ℝ} (hθ : 0 < θ) (hx : x < 0) :
    ProbabilityTheory.exponentialPDFReal θ x = 0 := by
  have henn : ENNReal.ofReal (ProbabilityTheory.exponentialPDFReal θ x) = 0 := by
    rw [← ProbabilityTheory.exponentialPDF, ProbabilityTheory.exponentialPDF_of_neg hx]
  exact le_antisymm ((ENNReal.ofReal_eq_zero).mp henn)
    (ProbabilityTheory.exponentialPDFReal_nonneg hθ x)

/-- The rate-parametrized exponential family $f(x, \theta) = \theta e^{-\theta x}$ ($\theta > 0$) on
$(0, \infty)$ satisfies the regularity assumptions $A_1, A_2, A_3$ (`RegularDensityFamily`). -/
theorem regularDensityFamily_expRateDensity :
    RegularDensityFamily (volume.restrict (Ioi (0 : ℝ))) (Ioi (0 : ℝ)) expRateDensity where
  isOpen_domain := isOpen_Ioi
  support_indep θ₁ hθ₁ θ₂ hθ₂ := by
    ext x
    simp only [mem_ofPred_eq, ne_eq, (expRateDensity_pos hθ₁ x).ne',
      (expRateDensity_pos hθ₂ x).ne']
  nonneg θ hθ x := (expRateDensity_pos hθ x).le
  integrable θ hθ := by
    have : IsProbabilityMeasure (ProbabilityTheory.expMeasure θ) :=
      ProbabilityTheory.isProbabilityMeasure_expMeasure hθ
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (ProbabilityTheory.expMeasure θ) :=
      integrable_const 1
    rw [TauCeti.Probability.integrable_expMeasure_iff hθ] at h1
    simp only [smul_eq_mul, mul_one] at h1
    refine h1.integrableOn.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    exact (expRateDensity_eq_exponentialPDFReal hθ hx.le).symm
  integral_eq_one θ hθ := by
    have : IsProbabilityMeasure (ProbabilityTheory.expMeasure θ) :=
      ProbabilityTheory.isProbabilityMeasure_expMeasure hθ
    have h1 : ∫ x : ℝ, (1 : ℝ) ∂(ProbabilityTheory.expMeasure θ) = 1 := by simp [probReal_univ]
    rw [TauCeti.Probability.integral_expMeasure_eq hθ] at h1
    have h_ae : (fun x ↦ ProbabilityTheory.exponentialPDFReal θ x • (1 : ℝ)) =ᵐ[volume]
        (Ioi (0 : ℝ)).indicator (fun x ↦ expRateDensity x θ) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx0
      simp only [smul_eq_mul, mul_one]
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · rw [indicator_of_notMem (not_lt.mpr hx.le), exponentialPDFReal_eq_zero_of_neg hθ hx]
      · exact False.elim (hx0 rfl)
      · rw [indicator_of_mem hx, expRateDensity_eq_exponentialPDFReal hθ hx.le]
    rw [integral_congr_ae h_ae, integral_indicator measurableSet_Ioi] at h1
    exact h1
  contDiffOn x :=
    (contDiff_id.mul ((contDiff_id.neg.mul contDiff_const).exp)).contDiffOn

/-- Pointwise log-density for Example 1 (`Paper1_edited.tex:405`):
$\lambda(x, \theta) = \ln \theta - \theta x$ for $\theta > 0$. -/
theorem logDensity_expRateDensity {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    logDensity expRateDensity x θ = Real.log θ - θ * x := by
  rw [logDensity_apply, expRateDensity_apply, Real.log_mul hθ.ne' (Real.exp_ne_zero _),
    Real.log_exp]
  ring

/-- Pointwise score function for Example 1 (`Paper1_edited.tex:405`):
$g(x, \theta) = \theta^{-1} - x$ for $\theta > 0$. -/
theorem scoreFun_expRateDensity {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    scoreFun expRateDensity x θ = θ⁻¹ - x := by
  have hev : (fun t ↦ Real.log (expRateDensity x t)) =ᶠ[𝓝 θ] fun t ↦ Real.log t - t * x := by
    filter_upwards [eventually_gt_nhds hθ] with t ht
    exact logDensity_expRateDensity ht x
  rw [scoreFun_apply, hev.deriv_eq]
  have hd : HasDerivAt (fun t : ℝ ↦ Real.log t - t * x) (θ⁻¹ - 1 * x) θ :=
    (Real.hasDerivAt_log hθ.ne').sub ((hasDerivAt_id θ).mul_const x)
  simpa using hd.deriv

/-- Pointwise second log-derivative for Example 1 (`Paper1_edited.tex:405`):
$h(x, \theta) = -\theta^{-2}$ for $\theta > 0$. -/
theorem hessianLogDensity_expRateDensity {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    hessianLogDensity expRateDensity x θ = -(θ ^ 2)⁻¹ := by
  have hev : scoreFun expRateDensity x =ᶠ[𝓝 θ] fun t ↦ t⁻¹ - x := by
    filter_upwards [eventually_gt_nhds hθ] with t ht
    exact scoreFun_expRateDensity ht x
  rw [hessianLogDensity_eq_deriv_scoreFun, hev.deriv_eq]
  exact ((hasDerivAt_inv hθ.ne').sub_const x).deriv

/-- Expectation identity in Example 1 (`Paper1_edited.tex:405`):
$-\mathbb{E}_X[h(X, \theta)] = \theta^{-2}$ under `ProbabilityTheory.expMeasure θ`
($\theta > 0$). -/
theorem integral_neg_hessianLogDensity_expMeasure {θ : ℝ} (hθ : 0 < θ) :
    -(∫ x, hessianLogDensity expRateDensity x θ ∂(ProbabilityTheory.expMeasure θ)) =
      (θ ^ 2)⁻¹ := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure θ) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hθ
  simp_rw [hessianLogDensity_expRateDensity hθ]
  rw [integral_const, probReal_univ, one_smul, neg_neg]

/-- Second-moment score identity in Example 1 (`Paper1_edited.tex:405`):
$\mathbb{E}_X[(g(X, \theta))^2] = \theta^{-2}$ under `ProbabilityTheory.expMeasure θ`
($\theta > 0$). -/
theorem integral_sq_scoreFun_expMeasure {θ : ℝ} (hθ : 0 < θ) :
    ∫ x, (scoreFun expRateDensity x θ) ^ 2 ∂(ProbabilityTheory.expMeasure θ) = (θ ^ 2)⁻¹ := by
  have hscore := hasScoreAt_expMeasure hθ
  have hae : (fun x ↦ (scoreFun expRateDensity x θ) ^ 2) =ᵐ[ProbabilityTheory.expMeasure θ]
      fun x ↦ (expScore θ : ℝ → ℝ) x ^ 2 := by
    filter_upwards [expScore_ae_eq hθ] with x hx
    rw [scoreFun_expRateDensity hθ x, hx, expScoreFun_apply]
  rw [integral_congr_ae hae, ← hscore.toReal_fisherInfo_eq_integral_sq,
    toReal_fisherInfo_expMeasure hθ]

/-- Single-observation Fisher information in Example 1 (`Paper1_edited.tex:405`):
$I(\theta) = \theta^{-2}$ for $\theta > 0$. -/
theorem example1_single_fisherInfo {θ : ℝ} (hθ : 0 < θ) :
    (fisherInfo ProbabilityTheory.expMeasure θ).toReal = (θ ^ 2)⁻¹ :=
  toReal_fisherInfo_expMeasure hθ

/-- Sample Fisher information for $n$ i.i.d. observations in Example 1 (`Paper1_edited.tex:405`):
$I_n(\theta) = n\,\theta^{-2}$ for $\theta > 0$. -/
theorem example1_sample_fisherInfo (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    (fisherInfo (fun t ↦ Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure t) θ).toReal =
      (n : ℝ) * (θ ^ 2)⁻¹ := by
  simpa only [Fintype.card_fin] using toReal_fisherInfo_pi_expMeasure (Fin n) hθ

/-- Exact expectation of the sample mean $T_n = \frac{1}{n} \sum_{i=1}^n X_i$ under
$\mathrm{expMeasure}(\theta)^{\otimes n}$ ($n \ge 1, \theta > 0$):
$\mathbb{E}[T_n] = \theta^{-1}$. -/
theorem example1_sampleMean_expectation {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : 0 < θ) :
    ∫ x, expSampleMean (Fin n) x ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure θ) =
      θ⁻¹ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact integral_expSampleMean_pi_expMeasure (Fin n) hθ

/-- Exact variance of the sample mean $T_n = \frac{1}{n} \sum_{i=1}^n X_i$ under
$\mathrm{expMeasure}(\theta)^{\otimes n}$ ($n \ge 1, \theta > 0$):
$\mathrm{Var}(T_n) = (n\,\theta^2)^{-1}$. -/
theorem example1_sampleMean_variance {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : 0 < θ) :
    variance (expSampleMean (Fin n))
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure θ) = ((n : ℝ) * θ ^ 2)⁻¹ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa only [Fintype.card_fin] using variance_expSampleMean_pi_expMeasure (Fin n) hθ

/-- Exact Cramér–Rao equality (Equations (2.3)–(2.4)) for the sample mean $T_n$
estimating the scale $\psi(\theta) = \theta^{-1}$ under $\mathrm{expMeasure}(\theta)^{\otimes n}$
($n \ge 1, \theta > 0$). -/
theorem example1_sampleMean_cramerRao_eq {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : 0 < θ) :
    (deriv (fun t : ℝ ↦ t⁻¹) θ) ^ 2 =
      variance (expSampleMean (Fin n))
          (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure θ) *
        (fisherInfo (fun t ↦ Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure t) θ).toReal
    ∧
    variance (expSampleMean (Fin n))
        (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure θ) =
      (deriv (fun t : ℝ ↦ t⁻¹) θ) ^ 2 /
        (fisherInfo
          (fun t ↦ Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure t) θ).toReal := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hderiv : deriv (fun t : ℝ ↦ t⁻¹) θ = -(θ ^ 2)⁻¹ := (hasDerivAt_inv hθ.ne').deriv
  have hcr : (deriv (fun t : ℝ ↦ t⁻¹) θ) ^ 2 =
      variance (expSampleMean (Fin n))
          (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure θ) *
        (fisherInfo
          (fun t ↦ Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure t) θ).toReal := by
    rw [hderiv]
    exact cramerRao_eq_expSampleMean_pi_expMeasure (Fin n) hθ
  refine ⟨hcr, ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hI_pos : 0 < (fisherInfo
      (fun t ↦ Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure t) θ).toReal := by
    rw [example1_sample_fisherInfo n hθ]
    positivity
  exact (eq_div_iff hI_pos.ne').mpr hcr.symm

/-- Parametric discrepancy in Example 1 (`Paper1_edited.tex:405`): for any rate $\theta > 0$ with
$\theta \neq 1$ and sample size $n \ge 1$, the rate-parametrized density $\theta e^{-\theta x}$
satisfies $\mathbb{E}[T_n] = \theta^{-1} \neq \theta$ and
$\mathrm{Var}(T_n) = (n\,\theta^2)^{-1} \neq \theta^2 / n$. -/
theorem example1_rate_vs_scale_ne_of_ne_one {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≠ 1) :
    ∫ x, expSampleMean (Fin n) x ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure θ) ≠ θ ∧
    variance (expSampleMean (Fin n))
        (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure θ) ≠ θ ^ 2 / n := by
  rw [example1_sampleMean_expectation hn hθ, example1_sampleMean_variance hn hθ]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨?_, ?_⟩
  · intro heq
    have hmul : θ⁻¹ * θ = θ * θ := congrArg (· * θ) heq
    rw [inv_mul_cancel₀ hθ.ne', ← sq] at hmul
    rcases sq_eq_one_iff.mp hmul.symm with rfl | hneg
    · exact hθ1 rfl
    · linarith
  · intro hvar
    have hden_ne : (n : ℝ) * θ ^ 2 ≠ 0 := by positivity
    have hmul : ((n : ℝ) * θ ^ 2)⁻¹ * ((n : ℝ) * θ ^ 2) = (θ ^ 2 / n) * ((n : ℝ) * θ ^ 2) :=
      congrArg (· * ((n : ℝ) * θ ^ 2)) hvar
    rw [inv_mul_cancel₀ hden_ne] at hmul
    have hrhs : (θ ^ 2 / (n : ℝ)) * ((n : ℝ) * θ ^ 2) = (θ ^ 2) ^ 2 := by
      field_simp [hn_pos.ne']
    rw [hrhs] at hmul
    have hsq : θ ^ 2 = 1 := by nlinarith [sq_nonneg (θ ^ 2 - 1), sq_nonneg (θ ^ 2)]
    rcases sq_eq_one_iff.mp hsq with rfl | hneg
    · exact hθ1 rfl
    · linarith

/-- Concrete counterexample disproving the paper's Example 1 claim (`Paper1_edited.tex:405`) that
$\mathbb{E}[T_n] = \theta$ and $\mathrm{Var}(T_n) = \theta^2 / n$ under the rate density
$f(x, \theta) = \theta e^{-\theta x}$: at $\theta = 2 > 0$ and $n = 1$,
$\mathbb{E}[T_1] = 2^{-1} \neq 2$ and $\mathrm{Var}(T_1) = 4^{-1} \neq 2^2 / 1$. -/
theorem example1_rate_vs_scale_counterexample :
    (0 : ℝ) < 2 ∧
    ∫ x, expSampleMean (Fin 1) x ∂(Measure.pi fun _ : Fin 1 ↦ ProbabilityTheory.expMeasure 2) =
      (2 : ℝ)⁻¹ ∧
    ∫ x, expSampleMean (Fin 1) x ∂(Measure.pi fun _ : Fin 1 ↦ ProbabilityTheory.expMeasure 2) ≠
      2 ∧
    variance (expSampleMean (Fin 1)) (Measure.pi fun _ : Fin 1 ↦ ProbabilityTheory.expMeasure 2) =
      (4 : ℝ)⁻¹ ∧
    variance (expSampleMean (Fin 1)) (Measure.pi fun _ : Fin 1 ↦ ProbabilityTheory.expMeasure 2) ≠
      (2 : ℝ) ^ 2 / 1 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hexp := example1_sampleMean_expectation (n := 1) le_rfl h2
  have hvar := example1_sampleMean_variance (n := 1) le_rfl h2
  refine ⟨h2, hexp, ?_, ?_, ?_⟩
  · rw [hexp]; norm_num
  · rw [hvar]; norm_num
  · rw [hvar]; norm_num

end Example1Exponential

section MultivariateFisherAndCramerRao

open scoped Matrix InnerProductSpace

section MultivariateLogDerivatives

/-- Multivariate pointwise log-density $\lambda(x, \Theta) = \ln G(x, \Theta)$
(`Paper1_edited.tex:376`). -/
@[expose] noncomputable def mvLogDensity {α ι : Type*} (G : α → (ι → ℝ) → ℝ)
    (x : α) (Θ : ι → ℝ) : ℝ :=
  Real.log (G x Θ)

/-- Evaluation lemma for `mvLogDensity`. -/
@[simp] lemma mvLogDensity_apply {α ι : Type*} (G : α → (ι → ℝ) → ℝ)
    (x : α) (Θ : ι → ℝ) :
    mvLogDensity G x Θ = Real.log (G x Θ) := rfl

/-- Multivariate pointwise score component
$g_k(x, \Theta) = \frac{\partial}{\partial \theta_k} \ln G(x, \Theta)$
(`Paper1_edited.tex:376`). -/
@[expose] noncomputable def mvScoreFun {α ι : Type*} [DecidableEq ι]
    (G : α → (ι → ℝ) → ℝ) (x : α) (Θ : ι → ℝ) (k : ι) : ℝ :=
  deriv (fun t ↦ Real.log (G x (Function.update Θ k t))) (Θ k)

/-- Evaluation lemma for `mvScoreFun`. -/
@[simp] lemma mvScoreFun_apply {α ι : Type*} [DecidableEq ι]
    (G : α → (ι → ℝ) → ℝ) (x : α) (Θ : ι → ℝ) (k : ι) :
    mvScoreFun G x Θ k = deriv (fun t ↦ Real.log (G x (Function.update Θ k t))) (Θ k) := rfl

/-- Multivariate pointwise second log-density partial derivative
$h_{kl}(x, \Theta) = \frac{\partial^2}{\partial \theta_l \partial \theta_k} \ln G(x, \Theta)$
(`Paper1_edited.tex:376, 385`). -/
@[expose] noncomputable def mvHessianLogDensity {α ι : Type*} [DecidableEq ι]
    (G : α → (ι → ℝ) → ℝ) (x : α) (Θ : ι → ℝ) (k l : ι) : ℝ :=
  deriv (fun t ↦ mvScoreFun G x (Function.update Θ l t) k) (Θ l)

/-- Evaluation lemma for `mvHessianLogDensity`. -/
@[simp] lemma mvHessianLogDensity_apply {α ι : Type*} [DecidableEq ι]
    (G : α → (ι → ℝ) → ℝ) (x : α) (Θ : ι → ℝ) (k l : ι) :
    mvHessianLogDensity G x Θ k l =
      deriv (fun t ↦ mvScoreFun G x (Function.update Θ l t) k) (Θ l) := rfl

private lemma hasDerivAt_update_coord {ι : Type*} [Finite ι] [DecidableEq ι]
    (y : ι → ℝ) (k : ι) :
    HasDerivAt (fun t : ℝ ↦ Function.update y k t) (Pi.single k (1 : ℝ)) (y k) := by
  have := Fintype.ofFinite ι
  have hfn : (fun t : ℝ ↦ Function.update y k t) =
      fun t : ℝ ↦ y + (t - y k) • Pi.single k (1 : ℝ) := by
    ext t i; by_cases hik : i = k
    · subst hik; simp
    · simp [Function.update_of_ne hik, Pi.single_eq_of_ne hik]
  rw [hfn]
  simpa using (((hasDerivAt_id (y k)).sub_const (y k)).smul_const (Pi.single k (1 : ℝ))).const_add y

private lemma deriv_update_eq_fderiv_of_contDiffAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {y : ι → ℝ} (hf : ContDiffAt ℝ 1 f y) (k : ι) :
    deriv (fun t ↦ f (Function.update y k t)) (y k) = fderiv ℝ f y (Pi.single k 1) := by
  have hf' : HasFDerivAt f (fderiv ℝ f y) (Function.update y k (y k)) := by
    simpa [Function.update_eq_self] using (hf.differentiableAt one_ne_zero).hasFDerivAt
  exact (hf'.comp_hasDerivAt (y k) (hasDerivAt_update_coord y k)).deriv

/-- Pointwise multivariate score formula $g_k(x, \Theta) = \partial_k G(x, \Theta) / G(x, \Theta)$
when $G(x, \cdot)$ is $C^1$ and positive at $\Theta$. -/
theorem mvScoreFun_eq_fderiv_div {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : α → (ι → ℝ) → ℝ) (x : α) {Θ : ι → ℝ}
    (hG : ContDiffAt ℝ 1 (G x) Θ) (hG_pos : 0 < G x Θ) (k : ι) :
    mvScoreFun G x Θ k = fderiv ℝ (G x) Θ (Pi.single k 1) / G x Θ := by
  have hlog_c1 : ContDiffAt ℝ 1 (fun y ↦ Real.log (G x y)) Θ := hG.log hG_pos.ne'
  have hlog_fd : HasFDerivAt (fun y ↦ Real.log (G x y))
      ((G x Θ)⁻¹ • fderiv ℝ (G x) Θ) Θ :=
    (hG.differentiableAt one_ne_zero).hasFDerivAt.log hG_pos.ne'
  rw [mvScoreFun_apply, deriv_update_eq_fderiv_of_contDiffAt hlog_c1 k, hlog_fd.fderiv]
  simp [smul_eq_mul, div_eq_inv_mul]

/-- Pointwise multivariate second log-density identity (`Paper1_edited.tex:376, 385`):
$\frac{\partial^2 \ln G}{\partial \theta_l \partial \theta_k} =
\frac{\partial_l \partial_k G}{G} - g_k g_l$ for $C^2$ positive $G(x, \cdot)$ at $\Theta$. -/
theorem mvHessianLogDensity_eq_sub_score_mul {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : α → (ι → ℝ) → ℝ) (x : α) {Θ : ι → ℝ}
    (hG : ContDiffAt ℝ 2 (G x) Θ) (hG_pos : 0 < G x Θ) (k l : ι) :
    mvHessianLogDensity G x Θ k l =
      fderiv ℝ (fun y ↦ fderiv ℝ (G x) y (Pi.single k 1)) Θ (Pi.single l 1) / G x Θ -
        mvScoreFun G x Θ k * mvScoreFun G x Θ l := by
  have hcoord := hasDerivAt_update_coord Θ l
  have hG_c1 : ContDiffAt ℝ 1 (G x) Θ := hG.of_le one_le_two
  have hG_ev' : ∀ᶠ y in 𝓝 Θ, ContDiffAt ℝ 1 (G x) y ∧ 0 < G x y :=
    ((hG.eventually (by norm_num)).and
      (continuousAt_const.eventually_lt hG.continuousAt hG_pos)).mono
      fun _ ⟨hc2, hpos⟩ ↦ ⟨hc2.of_le one_le_two, hpos⟩
  have hG_ev : ∀ᶠ y in 𝓝 (Function.update Θ l (Θ l)),
      ContDiffAt ℝ 1 (G x) y ∧ 0 < G x y := by
    rwa [Function.update_eq_self]
  have hev_score : (fun t ↦ mvScoreFun G x (Function.update Θ l t) k) =ᶠ[𝓝 (Θ l)]
      fun t ↦ fderiv ℝ (G x) (Function.update Θ l t) (Pi.single k 1) /
        G x (Function.update Θ l t) := by
    filter_upwards [hcoord.continuousAt.eventually hG_ev] with t ⟨ht_c1, ht_pos⟩
    rw [mvScoreFun_eq_fderiv_div G x ht_c1 ht_pos k]
  rw [mvHessianLogDensity_apply, hev_score.deriv_eq]
  have hfd : DifferentiableAt ℝ (fderiv ℝ (G x)) Θ :=
    (hG.fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num)
  have hdf_diff : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (G x) y (Pi.single k 1)) Θ :=
    hfd.clm_apply (differentiableAt_const _)
  have hdf_upd : HasFDerivAt (fun y ↦ fderiv ℝ (G x) y (Pi.single k 1))
      (fderiv ℝ (fun y ↦ fderiv ℝ (G x) y (Pi.single k 1)) Θ) (Function.update Θ l (Θ l)) := by
    simpa [Function.update_eq_self] using hdf_diff.hasFDerivAt
  have hG_upd : HasFDerivAt (G x) (fderiv ℝ (G x) Θ) (Function.update Θ l (Θ l)) := by
    simpa [Function.update_eq_self] using (hG_c1.differentiableAt one_ne_zero).hasFDerivAt
  have hd_div := ((hdf_upd.comp_hasDerivAt (Θ l) hcoord).div
    (hG_upd.comp_hasDerivAt (Θ l) hcoord)
    (by simpa [Function.update_eq_self] using hG_pos.ne')).deriv
  change deriv (fun t ↦ fderiv ℝ (G x) (Function.update Θ l t) (Pi.single k 1) /
      G x (Function.update Θ l t)) (Θ l) = _ at hd_div
  have h1 : deriv (fun t ↦ fderiv ℝ (G x) (Function.update Θ l t) (Pi.single k 1) /
      G x (Function.update Θ l t)) (Θ l) =
      (fderiv ℝ (fun y ↦ fderiv ℝ (G x) y (Pi.single k 1)) Θ (Pi.single l 1) * G x Θ -
        fderiv ℝ (G x) Θ (Pi.single k 1) * fderiv ℝ (G x) Θ (Pi.single l 1)) /
        (G x Θ) ^ 2 := by
    simpa [Function.update_eq_self] using hd_div
  rw [h1, mvScoreFun_eq_fderiv_div G x hG_c1 hG_pos k,
    mvScoreFun_eq_fderiv_div G x hG_c1 hG_pos l]
  have hne : G x Θ ≠ 0 := hG_pos.ne'
  field_simp [hne]

/-- Density-weighted multivariate score-product / negated-Hessian identity
(`Paper1_edited.tex:380, 385`, Equation (2.2) with the restored minus sign):
$\int g_k(x, \Theta) g_l(x, \Theta) G(x, \Theta)\,d\mu =
-\int h_{kl}(x, \Theta) G(x, \Theta)\,d\mu$. -/
theorem integral_mvScoreFun_mul_eq_neg_integral_mvHessianLogDensity
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    {μ : Measure α} {G : α → (ι → ℝ) → ℝ} {Θ : ι → ℝ} {k l : ι}
    (hpos : ∀ᵐ x ∂μ, 0 < G x Θ)
    (hc2 : ∀ᵐ x ∂μ, ContDiffAt ℝ 2 (G x) Θ)
    (hint_g : Integrable (fun x ↦ mvScoreFun G x Θ k * mvScoreFun G x Θ l * G x Θ) μ)
    (hint_G2 : Integrable
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (G x) y (Pi.single k 1)) Θ (Pi.single l 1)) μ)
    (hzero : ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ (G x) y (Pi.single k 1)) Θ (Pi.single l 1) ∂μ = 0) :
    ∫ x, mvScoreFun G x Θ k * mvScoreFun G x Θ l * G x Θ ∂μ =
      -∫ x, mvHessianLogDensity G x Θ k l * G x Θ ∂μ := by
  have hae : (fun x ↦ mvHessianLogDensity G x Θ k l * G x Θ) =ᵐ[μ]
      fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (G x) y (Pi.single k 1)) Θ (Pi.single l 1) -
        mvScoreFun G x Θ k * mvScoreFun G x Θ l * G x Θ := by
    filter_upwards [hpos, hc2] with x hx_pos hx_c2
    rw [mvHessianLogDensity_eq_sub_score_mul G x hx_c2 hx_pos k l]
    have hne : G x Θ ≠ 0 := hx_pos.ne'
    field_simp [hne]
  rw [integral_congr_ae hae, integral_sub hint_G2 hint_g, hzero, zero_sub, neg_neg]

/-- Counterexample showing that omitting the minus sign in Equation (2.2)
(`Paper1_edited.tex:385`, writing $I_{kl} = \mathbb{E}_X[\partial^2 \lambda / (\partial \theta_k
\partial \theta_l)]$) yields a negative value $-1 < 0$ for the rate-exponential density
$\theta e^{-\theta x}$ at $\theta = 1$, contradicting positive definiteness. -/
theorem eq22_missing_minus_counterexample :
    ∫ x, hessianLogDensity expRateDensity x 1 ∂(ProbabilityTheory.expMeasure 1) = -1 ∧
      ∫ x, hessianLogDensity expRateDensity x 1 ∂(ProbabilityTheory.expMeasure 1) < 0 := by
  have h1 := integral_neg_hessianLogDensity_expMeasure (θ := 1) zero_lt_one
  have heq : ∫ x, hessianLogDensity expRateDensity x 1 ∂(ProbabilityTheory.expMeasure 1) = -1 := by
    rw [one_pow, inv_one] at h1
    linarith
  exact ⟨heq, by linarith⟩

end MultivariateLogDerivatives

section MultivariateFisherMatrixAndSampleScaling

/-- Symmetry of the multivariate Fisher information matrix $I(\Theta)$
(`Paper1_edited.tex:383-385`). -/
theorem mvFisherMatrix_isSymm {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {μ : Measure Ω} (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) :
    (fisherMatrix S).IsSymm :=
  isSymm_fisherMatrix S

/-- Positive semidefiniteness of the multivariate Fisher information matrix $I(\Theta)$. -/
theorem mvFisherMatrix_posSemidef {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {μ : Measure Ω} (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) :
    (fisherMatrix S).PosSemidef :=
  posSemidef_fisherMatrix S

/-- Positive definiteness of the multivariate Fisher information matrix $I(\Theta)$
(`Paper1_edited.tex:383`) holds if and only if the score operator $S$ is injective. -/
theorem mvFisherMatrix_posDef_iff_injective {Ω ι : Type*} [MeasurableSpace Ω]
    [Finite ι] [DecidableEq ι] {μ : Measure Ω} (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) :
    (fisherMatrix S).PosDef ↔ Function.Injective S :=
  posDef_fisherMatrix_iff_injective S

/-- The $m$-sample i.i.d. linear score operator on `Measure.pi (fun _ : Fin m ↦ P θ)` obtained
by summing the coordinate pullbacks of `S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)`. -/
@[expose] noncomputable def mvSampleScoreOp {Ω ι : Type*} [MeasurableSpace Ω]
    {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ} [IsProbabilityMeasure (P θ)]
    (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)) (m : ℕ) :
    (ι → ℝ) →L[ℝ] Lp ℝ 2 (Measure.pi fun _ : Fin m ↦ P θ) :=
  ∑ k : Fin m,
    ((Lp.compMeasurePreservingₗᵢ (p := 2) ℝ (Function.eval k)
      (measurePreserving_eval (fun _ : Fin m ↦ P θ) k)).toContinuousLinearMap).comp S

private lemma coeFn_finset_sum_ae {α κ : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset κ) (f : κ → Lp ℝ 2 μ) :
    ((∑ k ∈ s, f k : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] fun x ↦ ∑ k ∈ s, (f k : α → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    simp only [Finset.sum_empty]
    exact hx
  | insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    filter_upwards [Lp.coeFn_add (f a) (∑ k ∈ s, f k), ih] with x hadd hsum
    simp only [Pi.add_apply] at hadd
    rw [hadd, hsum]

private lemma mvSampleScoreOp_ae_eq {Ω ι : Type*} [MeasurableSpace Ω]
    {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ} [IsProbabilityMeasure (P θ)]
    (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)) (m : ℕ) (v : ι → ℝ) :
    (mvSampleScoreOp S m v : (Fin m → Ω) → ℝ) =ᵐ[Measure.pi fun _ : Fin m ↦ P θ]
      fun ω ↦ ∑ k : Fin m, (S v) (ω k) := by
  classical
  have hsum :
      (mvSampleScoreOp S m v : (Fin m → Ω) → ℝ) =ᵐ[Measure.pi fun _ : Fin m ↦ P θ]
        fun ω ↦ ∑ k : Fin m, (((Lp.compMeasurePreserving (Function.eval k)
          (measurePreserving_eval (fun _ : Fin m ↦ P θ) k) (S v) :
            Lp ℝ 2 (Measure.pi fun _ : Fin m ↦ P θ)) : (Fin m → Ω) → ℝ) ω) := by
    simp only [mvSampleScoreOp, sum_apply]
    exact coeFn_finset_sum_ae Finset.univ _
  have hterm : ∀ k : Fin m,
      (((Lp.compMeasurePreserving (Function.eval k)
        (measurePreserving_eval (fun _ : Fin m ↦ P θ) k) (S v) :
          Lp ℝ 2 (Measure.pi fun _ : Fin m ↦ P θ)) : (Fin m → Ω) → ℝ)) =ᵐ[
            Measure.pi fun _ : Fin m ↦ P θ] fun ω ↦ (S v) (ω k) := fun k ↦
    Lp.coeFn_compMeasurePreserving (S v) (measurePreserving_eval (fun _ : Fin m ↦ P θ) k)
  filter_upwards [hsum, ae_all_iff.mpr hterm] with ω h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun k _ ↦ h2 k

private lemma hasDirectionalScoreAt_pi_aux {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : (ι → ℝ) → Measure Ω} {θ₀ θ v : ι → ℝ} (hθ₀ : θ + (0 : ℝ) • v = θ₀)
    {u : Lp ℝ 2 (P θ₀)} (hd : HasDirectionalScoreAt P θ₀ v u) (m : ℕ)
    {u_pi : Lp ℝ 2 (Measure.pi fun _ : Fin m ↦ P θ₀)}
    (hae : (u_pi : (Fin m → Ω) → ℝ) =ᵐ[Measure.pi fun _ : Fin m ↦ P θ₀]
      fun ω ↦ ∑ k : Fin m, u (ω k)) :
    HasDirectionalScoreAt (fun η ↦ Measure.pi fun _ : Fin m ↦ P η) θ₀ v u_pi := by
  subst hθ₀
  have hpath : ∀ t : ℝ, θ + (0 + t) • v = (θ + (0 : ℝ) • v) + t • v := fun t ↦ by
    rw [add_smul, add_assoc]
  have hv : HasScoreAt (fun t : ℝ ↦ P (θ + t • v)) 0 u := by
    rw [hasDirectionalScoreAt_iff] at hd
    rw [hasScoreAt_iff]
    simpa only [hpath] using hd
  have hv_pi := hv.pi (ι := Fin m)
  have hae' : ((((hv.memLp_pi_sum (Fin m)).toLp (fun ω ↦ ∑ k : Fin m, u (ω k)) :
      Lp ℝ 2 (Measure.pi fun _ : Fin m ↦ P (θ + (0 : ℝ) • v))) : (Fin m → Ω) → ℝ)) =ᵐ[
        Measure.pi fun _ : Fin m ↦ P (θ + (0 : ℝ) • v)] (u_pi : (Fin m → Ω) → ℝ) :=
    ((hv.memLp_pi_sum (Fin m)).coeFn_toLp).trans hae.symm
  have hpi' := hv_pi.congr_nhds EventuallyEq.rfl hae'
  rw [hasDirectionalScoreAt_iff]
  rw [hasScoreAt_iff] at hpi'
  simpa only [hpath] using hpi'

/-- Tensorization of `HasLinearScoreOpAt` to the $m$-sample i.i.d. product model
$\eta \mapsto P_\eta^{\otimes m}$ (`Paper1_edited.tex:387-388`). -/
theorem hasLinearScoreOpAt_mvSampleScoreOp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ} [IsProbabilityMeasure (P θ)]
    {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)} (hP : HasLinearScoreOpAt P θ S) (m : ℕ) :
    HasLinearScoreOpAt (fun η ↦ Measure.pi fun _ : Fin m ↦ P η) θ (mvSampleScoreOp S m) := by
  rw [hasLinearScoreOpAt_iff] at hP ⊢
  intro v
  exact hasDirectionalScoreAt_pi_aux (by simp : θ + (0 : ℝ) • v = θ) (hP v) m
    (mvSampleScoreOp_ae_eq S m v)

private lemma integral_eval_pi {α κ : Type*} [Fintype κ] [MeasurableSpace α]
    {μ : κ → Measure α} [∀ i, IsProbabilityMeasure (μ i)] (k : κ) {g : α → ℝ}
    (hg : AEStronglyMeasurable g (μ k)) :
    ∫ ω, g (ω k) ∂(Measure.pi μ) = ∫ x, g x ∂(μ k) := by
  have h1 := integral_map (measurable_pi_apply k).aemeasurable (f := g) (by
    rwa [(measurePreserving_eval μ k).map_eq])
  rw [(measurePreserving_eval μ k).map_eq] at h1
  exact h1.symm

/-- Multivariate sample Fisher information scaling (`Paper1_edited.tex:388`):
$I_m(\Theta) = m\,I(\Theta)$ for $m$ i.i.d. observations. -/
theorem fisherMatrix_mvSampleScoreOp {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ}
    [IsProbabilityMeasure (P θ)] {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)}
    (hP : HasLinearScoreOpAt P θ S) (m : ℕ) :
    fisherMatrix (mvSampleScoreOp S m) = (m : ℝ) • fisherMatrix S := by
  set μ : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m ↦ P θ
  ext i j
  rw [fisherMatrix_apply, Matrix.smul_apply, smul_eq_mul, fisherMatrix_apply]
  let T : Fin m → Lp ℝ 2 (P θ) →L[ℝ] Lp ℝ 2 μ := fun k ↦
    (Lp.compMeasurePreservingₗᵢ (p := 2) ℝ (Function.eval k)
      (measurePreserving_eval (fun _ : Fin m ↦ P θ) k)).toContinuousLinearMap
  have hT_ae : ∀ (k : Fin m) (u : Lp ℝ 2 (P θ)),
      (T k u : (Fin m → Ω) → ℝ) =ᵐ[μ] fun ω ↦ u (ω k) := fun k u ↦
    Lp.coeFn_compMeasurePreserving u (measurePreserving_eval (fun _ : Fin m ↦ P θ) k)
  have h_diag : ∀ (k : Fin m) (u w : Lp ℝ 2 (P θ)),
      ⟪T k u, T k w⟫_ℝ = ⟪u, w⟫_ℝ := fun k u w ↦ by
    rw [L2.inner_def, L2.inner_def]
    have hae : (fun ω ↦ inner ℝ ((T k u) ω) ((T k w) ω)) =ᵐ[μ]
        fun ω ↦ u (ω k) * w (ω k) := by
      filter_upwards [hT_ae k u, hT_ae k w] with ω h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hae2 : (fun x ↦ inner ℝ (u x) (w x)) = fun x ↦ u x * w x := by
      ext x; rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hae, hae2]
    exact integral_eval_pi k
      ((Lp.stronglyMeasurable u).mul (Lp.stronglyMeasurable w)).aestronglyMeasurable
  have h_off : ∀ (k l : Fin m), k ≠ l → ∀ (u w : Lp ℝ 2 (P θ)),
      ∫ x, u x ∂(P θ) = 0 → ∫ x, w x ∂(P θ) = 0 → ⟪T k u, T l w⟫_ℝ = 0 := by
    intro k l hkl u w hu0 _
    rw [L2.inner_def]
    have hae : (fun ω ↦ inner ℝ ((T k u) ω) ((T l w) ω)) =ᵐ[μ]
        fun ω ↦ u (ω k) * w (ω l) := by
      filter_upwards [hT_ae k u, hT_ae l w] with ω h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hae]
    have hind_id : iIndepFun (fun (r : Fin m) (ω : Fin m → Ω) ↦ ω r) μ :=
      iIndepFun_pi (μ := fun _ : Fin m ↦ P θ) (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id
    have hind_pair : IndepFun (fun ω : Fin m → Ω ↦ u (ω k)) (fun ω : Fin m → Ω ↦ w (ω l)) μ :=
      (hind_id.indepFun hkl).comp (Lp.stronglyMeasurable u).measurable
        (Lp.stronglyMeasurable w).measurable
    have hu_int : Integrable (fun ω : Fin m → Ω ↦ u (ω k)) μ :=
      (measurePreserving_eval (fun _ : Fin m ↦ P θ) k).integrable_comp_of_integrable
        ((Lp.memLp u).integrable one_le_two)
    have hw_int : Integrable (fun ω : Fin m → Ω ↦ w (ω l)) μ :=
      (measurePreserving_eval (fun _ : Fin m ↦ P θ) l).integrable_comp_of_integrable
        ((Lp.memLp w).integrable one_le_two)
    rw [IndepFun.integral_fun_mul_eq_mul_integral hind_pair hu_int.aestronglyMeasurable
      hw_int.aestronglyMeasurable]
    have hIu : ∫ ω : Fin m → Ω, u (ω k) ∂μ = ∫ x, u x ∂(P θ) :=
      integral_eval_pi k (Lp.stronglyMeasurable u).aestronglyMeasurable
    change (∫ ω : Fin m → Ω, u (ω k) ∂μ) * (∫ ω, w (ω l) ∂μ) = 0
    rw [hIu, hu0, zero_mul]
  have hmv : ∀ v : ι → ℝ, mvSampleScoreOp S m v = ∑ k : Fin m, T k (S v) := fun v ↦ by
    simp [mvSampleScoreOp, T, sum_apply, ContinuousLinearMap.comp_apply]
  rw [hmv (Pi.single i 1), hmv (Pi.single j 1), sum_inner]
  have hrow : ∀ k : Fin m,
      ⟪T k (S (Pi.single i 1)), ∑ l : Fin m, T l (S (Pi.single j 1))⟫_ℝ =
        ⟪S (Pi.single i 1), S (Pi.single j 1)⟫_ℝ := fun k ↦ by
    rw [inner_sum, Finset.sum_eq_single k
      (fun l _ hlk ↦ h_off k l hlk.symm _ _ (hP.integral_eq_zero _) (hP.integral_eq_zero _))
      (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]
    exact h_diag k _ _
  rw [Finset.sum_congr rfl fun k _ ↦ hrow k, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

end MultivariateFisherMatrixAndSampleScaling

section MultivariateCramerRao

private lemma memLp_finset_sum_real {Ω κ : Type*} [MeasurableSpace Ω] (s : Finset κ)
    {f : κ → Ω → ℝ} {p : ℝ≥0∞} {μ : Measure Ω} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    exact ((hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).ae_eq
      (ae_of_all _ fun ω ↦ by simp [Finset.sum_insert hi])

private lemma integrable_and_integral_finset_sum_real {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset κ) {f : κ → Ω → ℝ} (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun ω ↦ ∑ a ∈ s, f a ω) μ ∧
      ∫ ω, (∑ a ∈ s, f a ω) ∂μ = ∑ a ∈ s, ∫ ω, f a ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    rcases ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) with ⟨hs_int, hs_eq⟩
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩

private lemma variance_dotProduct_eq_integral {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → (κ → ℝ)}
    (hT_meas : ∀ a : κ, Measurable (fun ω ↦ T ω a))
    (hT_lp : ∀ a : κ, MemLp (fun ω ↦ T ω a) 2 μ)
    {m : κ → ℝ} (hm : ∀ a : κ, ∫ ω, T ω a ∂μ = m a) (w : κ → ℝ) :
    variance (fun ω ↦ w ⬝ᵥ T ω) μ = ∫ ω, (w ⬝ᵥ (T ω - m)) ^ 2 ∂μ := by
  have hmeas : Measurable (fun ω ↦ w ⬝ᵥ T ω) := by
    simp only [dotProduct]
    exact Finset.measurable_sum _ fun a _ ↦ measurable_const.mul (hT_meas a)
  rw [variance_eq_integral hmeas.aemeasurable]
  have hint_a : ∀ a : κ, Integrable (fun ω ↦ w a * T ω a) μ := fun a ↦
    ((hT_lp a).integrable one_le_two).const_mul (w a)
  have hmean : ∫ ω, w ⬝ᵥ T ω ∂μ = w ⬝ᵥ m := by
    simp only [dotProduct]
    rw [(integrable_and_integral_finset_sum_real Finset.univ fun a _ ↦ hint_a a).2]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_const_mul, hm a]
  rw [hmean]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  have hsub : w ⬝ᵥ T ω - w ⬝ᵥ m = w ⬝ᵥ (T ω - m) := by
    simp [dotProduct, Finset.sum_sub_distrib, mul_sub]
  dsimp only
  rw [hsub]

/-- Multivariate Cramér–Rao inequality (Equation (2.3), `Paper1_edited.tex:398-400`) for a
scalar-valued estimator $T : \Omega \to \mathbb{R}$ estimating a differentiable function
$g(\Theta) = \mathbb{E}_{P_\Theta}[T]$ of a multivariate parameter $\Theta \in \mathbb{R}^\iota$:
$(\nabla_\Theta \mathbb{E}[T])^T I(\Theta)^{-1} (\nabla_\Theta \mathbb{E}[T]) \le
\mathrm{Var}_{P_\Theta}(T)$. -/
theorem mv_cramerRao_scalar_bound {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ}
    {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)} (hP : HasLinearScoreOpAt P θ S)
    (hPos : (fisherMatrix S).PosDef) {T : Ω → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ η in 𝓝 θ, MemLp T 2 (P η))
    (hT_cont : ContinuousAt (fun η ↦ ∫ ω, (T ω) ^ 2 ∂(P η)) θ)
    {g : (ι → ℝ) → ℝ} {G : (ι → ℝ) →L[ℝ] ℝ} (hg_diff : HasFDerivAt g G θ)
    (hunb : (fun η ↦ ∫ ω, T ω ∂(P η)) =ᶠ[𝓝 θ] g) :
    let grad : ι → ℝ := fun i ↦ G (Pi.single i 1)
    grad ⬝ᵥ ((fisherMatrix S)⁻¹ *ᵥ grad) ≤ variance T (P θ) := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  dsimp only
  let grad : ι → ℝ := fun i ↦ G (Pi.single i 1)
  have hbound := hP.cramerRao_unbiased hPos
    (T := fun ω (_ : Fin 1) ↦ T ω) (fun _ ↦ hT_meas) (fun _ ↦ hT_lp) (fun _ ↦ hT_cont)
    (g := fun η (_ : Fin 1) ↦ g η) (G := fun _ ↦ G) (fun _ ↦ hg_diff) (fun _ ↦ hunb)
    (fun _ ↦ 1)
  let J : Matrix (Fin 1) ι ℝ := Matrix.of fun _ i ↦ G (Pi.single i 1)
  have hJT : Jᵀ *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = grad := by
    ext i; simp [J, grad, Matrix.mulVec, dotProduct]
  have hquad : (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ ((J * (fisherMatrix S)⁻¹ * Jᵀ) *ᵥ fun _ ↦ 1) =
      grad ⬝ᵥ ((fisherMatrix S)⁻¹ *ᵥ grad) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hJT, Matrix.dotProduct_mulVec]
    congr 1; ext i; simp [J, grad, Matrix.vecMul, dotProduct]
  have hm : ∫ ω, T ω ∂(P θ) = g θ := hunb.self_of_nhds
  have hvar : ∫ ω, ((fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ
      ((fun (_ : Fin 1) ↦ T ω) - fun _ ↦ g θ)) ^ 2 ∂(P θ) = variance T (P θ) := by
    rw [variance_eq_integral hT_meas.aemeasurable, hm]
    simp [dotProduct]
  rw [hquad, hvar] at hbound
  exact hbound

private lemma mvSampleModel_posDef {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ}
    [IsProbabilityMeasure (P θ)] {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)}
    (hP : HasLinearScoreOpAt P θ S) (hPos : (fisherMatrix S).PosDef)
    {m : ℕ} (hm : 1 ≤ m) :
    HasLinearScoreOpAt (fun η ↦ Measure.pi fun _ : Fin m ↦ P η) θ (mvSampleScoreOp S m) ∧
      (fisherMatrix (mvSampleScoreOp S m)).PosDef := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨hasLinearScoreOpAt_mvSampleScoreOp hP m, ?_⟩
  rw [fisherMatrix_mvSampleScoreOp hP m]
  exact hPos.smul hm_pos

/-- Multivariate $m$-sample Cramér–Rao inequality (Equation (2.3), `Paper1_edited.tex:398-400`)
for a scalar-valued estimator $T$ on $P_\Theta^{\otimes m}$ ($m \ge 1$):
$(\nabla_\Theta \mathbb{E}[T])^T (m\,I(\Theta))^{-1} (\nabla_\Theta \mathbb{E}[T]) \le
\mathrm{Var}_{P_\Theta^{\otimes m}}(T)$. -/
theorem mv_cramerRao_scalar_bound_pi {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ}
    {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)} (hP : HasLinearScoreOpAt P θ S)
    (hPos : (fisherMatrix S).PosDef) {m : ℕ} (hm : 1 ≤ m)
    {T : (Fin m → Ω) → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ η in 𝓝 θ, MemLp T 2 (Measure.pi fun _ : Fin m ↦ P η))
    (hT_cont : ContinuousAt (fun η ↦ ∫ ω, (T ω) ^ 2 ∂(Measure.pi fun _ : Fin m ↦ P η)) θ)
    {g : (ι → ℝ) → ℝ} {G : (ι → ℝ) →L[ℝ] ℝ} (hg_diff : HasFDerivAt g G θ)
    (hunb : (fun η ↦ ∫ ω, T ω ∂(Measure.pi fun _ : Fin m ↦ P η)) =ᶠ[𝓝 θ] g) :
    let grad : ι → ℝ := fun i ↦ G (Pi.single i 1)
    grad ⬝ᵥ (((m : ℝ) • fisherMatrix S)⁻¹ *ᵥ grad) ≤
      variance T (Measure.pi fun _ : Fin m ↦ P θ) := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  dsimp only
  obtain ⟨hP_pi, hPos_pi⟩ := mvSampleModel_posDef hP hPos hm
  have h := mv_cramerRao_scalar_bound hP_pi hPos_pi hT_meas hT_lp hT_cont hg_diff hunb
  rwa [fisherMatrix_mvSampleScoreOp hP m] at h

/-- Vector-valued multivariate Cramér–Rao Loewner inequality (Equation (2.3),
`Paper1_edited.tex:398-400`): for an estimator $T : \Omega \to \mathbb{R}^\kappa$ with
expectation $g(\Theta) = \mathbb{E}_{P_\Theta}[T]$ and Jacobian $J_{ai} = (\partial_i g_a)(\Theta)$,
$w^T (J\,I(\Theta)^{-1} J^T) w \le \mathrm{Var}_{P_\Theta}(w \cdot T)$ for all
$w \in \mathbb{R}^\kappa$. -/
theorem mv_cramerRao_matrix_bound {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ}
    {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)} (hP : HasLinearScoreOpAt P θ S)
    (hPos : (fisherMatrix S).PosDef) {T : Ω → (κ → ℝ)}
    (hT_meas : ∀ a : κ, Measurable (fun ω ↦ T ω a))
    (hT_lp : ∀ a : κ, ∀ᶠ η in 𝓝 θ, MemLp (fun ω ↦ T ω a) 2 (P η))
    (hT_cont : ∀ a : κ, ContinuousAt (fun η ↦ ∫ ω, (T ω a) ^ 2 ∂(P η)) θ)
    {g : (ι → ℝ) → (κ → ℝ)} {G : κ → ((ι → ℝ) →L[ℝ] ℝ)}
    (hg_diff : ∀ a : κ, HasFDerivAt (fun η ↦ g η a) (G a) θ)
    (hunb : ∀ a : κ, (fun η ↦ ∫ ω, T ω a ∂(P η)) =ᶠ[𝓝 θ] (fun η ↦ g η a))
    (w : κ → ℝ) :
    let J : Matrix κ ι ℝ := Matrix.of fun a i ↦ G a (Pi.single i 1)
    w ⬝ᵥ ((J * (fisherMatrix S)⁻¹ * Jᵀ) *ᵥ w) ≤ variance (fun ω ↦ w ⬝ᵥ T ω) (P θ) := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  dsimp only
  have hbound := hP.cramerRao_unbiased hPos hT_meas hT_lp hT_cont hg_diff hunb w
  have hvar := variance_dotProduct_eq_integral hT_meas (fun a ↦ (hT_lp a).self_of_nhds)
    (fun a ↦ (hunb a).self_of_nhds) w
  rwa [hvar]

/-- Vector-valued $m$-sample multivariate Cramér–Rao Loewner inequality (Equation (2.3),
`Paper1_edited.tex:398-400`) on $P_\Theta^{\otimes m}$ ($m \ge 1$):
$w^T (J\,(m\,I(\Theta))^{-1} J^T) w \le \mathrm{Var}_{P_\Theta^{\otimes m}}(w \cdot T)$. -/
theorem mv_cramerRao_matrix_bound_pi {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ}
    {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)} (hP : HasLinearScoreOpAt P θ S)
    (hPos : (fisherMatrix S).PosDef) {m : ℕ} (hm : 1 ≤ m) {T : (Fin m → Ω) → (κ → ℝ)}
    (hT_meas : ∀ a : κ, Measurable (fun ω ↦ T ω a))
    (hT_lp : ∀ a : κ, ∀ᶠ η in 𝓝 θ, MemLp (fun ω ↦ T ω a) 2 (Measure.pi fun _ : Fin m ↦ P η))
    (hT_cont : ∀ a : κ, ContinuousAt
      (fun η ↦ ∫ ω, (T ω a) ^ 2 ∂(Measure.pi fun _ : Fin m ↦ P η)) θ)
    {g : (ι → ℝ) → (κ → ℝ)} {G : κ → ((ι → ℝ) →L[ℝ] ℝ)}
    (hg_diff : ∀ a : κ, HasFDerivAt (fun η ↦ g η a) (G a) θ)
    (hunb : ∀ a : κ,
      (fun η ↦ ∫ ω, T ω a ∂(Measure.pi fun _ : Fin m ↦ P η)) =ᶠ[𝓝 θ] (fun η ↦ g η a))
    (w : κ → ℝ) :
    let J : Matrix κ ι ℝ := Matrix.of fun a i ↦ G a (Pi.single i 1)
    w ⬝ᵥ ((J * ((m : ℝ) • fisherMatrix S)⁻¹ * Jᵀ) *ᵥ w) ≤
      variance (fun ω ↦ w ⬝ᵥ T ω) (Measure.pi fun _ : Fin m ↦ P θ) := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  dsimp only
  obtain ⟨hP_pi, hPos_pi⟩ := mvSampleModel_posDef hP hPos hm
  have h := mv_cramerRao_matrix_bound hP_pi hPos_pi hT_meas hT_lp hT_cont hg_diff hunb w
  rwa [fisherMatrix_mvSampleScoreOp hP m] at h

/-- Unbiased multivariate Cramér–Rao Loewner bound (Equation (2.4), `Paper1_edited.tex:401-404`):
for a locally unbiased vector estimator $T : \Omega \to \mathbb{R}^\iota$ with
$\mathbb{E}_{P_\eta}[T] = \eta$ near $\theta$ (so the Jacobian is $I_\iota$ rather than the
all-ones vector $\mathbf{1}$), $w^T I(\theta)^{-1} w \le \mathrm{Var}_{P_\theta}(w \cdot T)$
for all $w \in \mathbb{R}^\iota$. -/
theorem mv_cramerRao_unbiased_bound {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ}
    {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)} (hP : HasLinearScoreOpAt P θ S)
    (hPos : (fisherMatrix S).PosDef) {T : Ω → (ι → ℝ)}
    (hT_meas : ∀ a : ι, Measurable (fun ω ↦ T ω a))
    (hT_lp : ∀ a : ι, ∀ᶠ η in 𝓝 θ, MemLp (fun ω ↦ T ω a) 2 (P η))
    (hT_cont : ∀ a : ι, ContinuousAt (fun η ↦ ∫ ω, (T ω a) ^ 2 ∂(P η)) θ)
    (hunb : ∀ a : ι, (fun η ↦ ∫ ω, T ω a ∂(P η)) =ᶠ[𝓝 θ] (fun η ↦ η a))
    (w : ι → ℝ) :
    w ⬝ᵥ ((fisherMatrix S)⁻¹ *ᵥ w) ≤ variance (fun ω ↦ w ⬝ᵥ T ω) (P θ) := by
  have hg_diff : ∀ a : ι, HasFDerivAt (fun η : ι → ℝ ↦ η a)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) a) θ :=
    fun a ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) a).hasFDerivAt
  have hJ : (Matrix.of fun a i : ι ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) a) (Pi.single i 1)) =
      (1 : Matrix ι ι ℝ) := by
    ext a i
    by_cases hai : a = i
    · subst hai; simp
    · simp [hai, Matrix.one_apply_ne hai]
  have hbound := mv_cramerRao_matrix_bound hP hPos hT_meas hT_lp hT_cont hg_diff hunb w
  dsimp only at hbound
  rw [hJ] at hbound
  simpa using hbound

/-- Unbiased $m$-sample multivariate Cramér–Rao Loewner bound (Equation (2.4),
`Paper1_edited.tex:401-404`): for $m \ge 1$ i.i.d. observations and a locally unbiased vector
estimator $T$, $w^T (m\,I(\theta))^{-1} w \le \mathrm{Var}_{P_\theta^{\otimes m}}(w \cdot T)$. -/
theorem mv_cramerRao_unbiased_bound_pi {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ}
    {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)} (hP : HasLinearScoreOpAt P θ S)
    (hPos : (fisherMatrix S).PosDef) {m : ℕ} (hm : 1 ≤ m) {T : (Fin m → Ω) → (ι → ℝ)}
    (hT_meas : ∀ a : ι, Measurable (fun ω ↦ T ω a))
    (hT_lp : ∀ a : ι, ∀ᶠ η in 𝓝 θ, MemLp (fun ω ↦ T ω a) 2 (Measure.pi fun _ : Fin m ↦ P η))
    (hT_cont : ∀ a : ι, ContinuousAt
      (fun η ↦ ∫ ω, (T ω a) ^ 2 ∂(Measure.pi fun _ : Fin m ↦ P η)) θ)
    (hunb : ∀ a : ι,
      (fun η ↦ ∫ ω, T ω a ∂(Measure.pi fun _ : Fin m ↦ P η)) =ᶠ[𝓝 θ] (fun η ↦ η a))
    (w : ι → ℝ) :
    w ⬝ᵥ (((m : ℝ) • fisherMatrix S)⁻¹ *ᵥ w) ≤
      variance (fun ω ↦ w ⬝ᵥ T ω) (Measure.pi fun _ : Fin m ↦ P θ) := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  obtain ⟨hP_pi, hPos_pi⟩ := mvSampleModel_posDef hP hPos hm
  have h := mv_cramerRao_unbiased_bound hP_pi hPos_pi hT_meas hT_lp hT_cont hunb w
  rwa [fisherMatrix_mvSampleScoreOp hP m] at h

private lemma hasDerivAt_ray_of_hasDirectionalScoreAt_aux {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E → Measure Ω} {θ₀ θ v : E}
    (hθ₀ : θ + (0 : ℝ) • v = θ₀) {u : Lp ℝ 2 (P θ₀)}
    (hd : HasDirectionalScoreAt P θ₀ v u) {T : Ω → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ η in 𝓝 θ₀, MemLp T 2 (P η))
    (hT_cont : ContinuousAt (fun η ↦ ∫ ω, T ω ^ 2 ∂(P η)) θ₀)
    {g : E → ℝ} (hg : (fun η ↦ ∫ ω, T ω ∂(P η)) =ᶠ[𝓝 θ₀] g) :
    HasDerivAt (fun t : ℝ ↦ g (θ + t • v))
      (∫ ω, (T ω - ∫ y, T y ∂(P θ₀)) * u ω ∂(P θ₀)) 0 := by
  subst hθ₀
  have hscore : HasScoreAt (fun t : ℝ ↦ P (θ + t • v)) 0 u := by
    rw [hasDirectionalScoreAt_iff] at hd
    rw [hasScoreAt_iff]
    have hpath : ∀ t : ℝ, θ + (0 + t) • v = (θ + (0 : ℝ) • v) + t • v := fun t ↦ by
      rw [add_smul, add_assoc]
    simpa only [hpath] using hd
  have hray_cont : ContinuousAt (fun t : ℝ ↦ θ + t • v) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  exact hscore.hasDerivAt_of_integral_eventuallyEq hT_meas (hray_cont.eventually hT_lp)
    (ContinuousAt.comp (g := fun η ↦ ∫ ω, T ω ^ 2 ∂(P η)) hT_cont hray_cont)
    (hg.comp_tendsto hray_cont)

/-- Multivariate efficiency / Cramér–Rao equality characterization
(`Paper1_edited.tex:394, 400-404`): for a locally unbiased vector estimator $T$, equality
$\mathrm{Var}_{P_\theta}(w \cdot T) = w^T I(\theta)^{-1} w$ holds in direction $w$ if and only if
$w \cdot (T - \theta) = S(I(\theta)^{-1} w)$ $P_\theta$-almost everywhere. -/
theorem mv_isEfficient_iff_cramerRao_eq {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ}
    {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)} (hP : HasLinearScoreOpAt P θ S)
    (hPos : (fisherMatrix S).PosDef) {T : Ω → (ι → ℝ)}
    (hT_meas : ∀ a : ι, Measurable (fun ω ↦ T ω a))
    (hT_lp : ∀ a : ι, ∀ᶠ η in 𝓝 θ, MemLp (fun ω ↦ T ω a) 2 (P η))
    (hT_cont : ∀ a : ι, ContinuousAt (fun η ↦ ∫ ω, (T ω a) ^ 2 ∂(P η)) θ)
    (hunb : ∀ a : ι, (fun η ↦ ∫ ω, T ω a ∂(P η)) =ᶠ[𝓝 θ] (fun η ↦ η a))
    (w : ι → ℝ) :
    variance (fun ω ↦ w ⬝ᵥ T ω) (P θ) = w ⬝ᵥ ((fisherMatrix S)⁻¹ *ᵥ w) ↔
      (fun ω ↦ w ⬝ᵥ (T ω - θ)) =ᵐ[P θ] S ((fisherMatrix S)⁻¹ *ᵥ w) := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have hTθ : ∀ a : ι, MemLp (fun ω ↦ T ω a) 2 (P θ) := fun a ↦ (hT_lp a).self_of_nhds
  have hf_lp : MemLp (fun ω ↦ w ⬝ᵥ (T ω - θ)) 2 (P θ) := by
    have hsum : MemLp (fun ω ↦ ∑ a : ι, w a * (T ω a - θ a)) 2 (P θ) :=
      memLp_finset_sum_real Finset.univ fun a _ ↦
        ((hTθ a).sub (memLp_const (θ a))).const_mul (w a)
    simpa only [dotProduct, Pi.sub_apply] using hsum
  let fLp : Lp ℝ 2 (P θ) := hf_lp.toLp (fun ω ↦ w ⬝ᵥ (T ω - θ))
  let v : ι → ℝ := (fisherMatrix S)⁻¹ *ᵥ w
  rw [hasLinearScoreOpAt_iff] at hP
  have hcov : ∀ z : ι → ℝ, ⟪fLp, S z⟫_ℝ = w ⬝ᵥ z := by
    intro z
    rw [L2.inner_def]
    have hae : (fun ω ↦ inner ℝ (fLp ω) ((S z) ω)) =ᵐ[P θ]
        fun ω ↦ w ⬝ᵥ (T ω - θ) * (S z) ω := by
      filter_upwards [hf_lp.coeFn_toLp] with ω hω
      rw [hω, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hae]
    have hdot : (fun ω ↦ w ⬝ᵥ (T ω - θ) * (S z) ω) =
        fun ω ↦ ∑ a : ι, w a * ((T ω a - θ a) * (S z) ω) := by
      ext ω
      simp only [dotProduct, Pi.sub_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    rw [hdot]
    have hint_a : ∀ a : ι, Integrable (fun ω ↦ w a * ((T ω a - θ a) * (S z) ω)) (P θ) :=
      fun a ↦ (((hTθ a).sub (memLp_const (θ a))).integrable_mul (Lp.memLp (S z))).const_mul (w a)
    rw [(integrable_and_integral_finset_sum_real Finset.univ fun a _ ↦ hint_a a).2]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_const_mul]
    have hderiv_ray : HasDerivAt (fun t : ℝ ↦ (θ + t • z) a) (z a) 0 := by
      have hfn : (fun t : ℝ ↦ (θ + t • z) a) = fun t : ℝ ↦ θ a + t * z a := by
        ext t; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hfn]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (z a)).const_add (θ a)
    have hderiv_int : HasDerivAt (fun t : ℝ ↦ (θ + t • z) a)
        (∫ ω, (T ω a - ∫ y, T y a ∂(P θ)) * (S z) ω ∂(P θ)) 0 :=
      hasDerivAt_ray_of_hasDirectionalScoreAt_aux (by simp) (hP z) (hT_meas a)
        (hT_lp a) (hT_cont a) (hunb a)
    have hza : z a = ∫ ω, (T ω a - ∫ y, T y a ∂(P θ)) * (S z) ω ∂(P θ) :=
      hderiv_ray.unique hderiv_int
    have hm_eq : ∫ y, T y a ∂(P θ) = θ a := (hunb a).self_of_nhds
    rw [hm_eq] at hza
    rw [← hza]
  have hunit : IsUnit (fisherMatrix S).det := IsUnit.mk0 _ hPos.det_pos.ne'
  have hmul_inv : fisherMatrix S * (fisherMatrix S)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have hSv_norm : ‖S v‖ ^ 2 = w ⬝ᵥ v := by
    rw [← real_inner_self_eq_norm_sq, ← fisherBilin_apply, ← dotProduct_mulVec_fisherMatrix]
    have hMv : fisherMatrix S *ᵥ v = w := by
      simp only [v, Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
    rw [hMv, dotProduct_comm]
  have hvar : variance (fun ω ↦ w ⬝ᵥ T ω) (P θ) = ‖fLp‖ ^ 2 := by
    rw [variance_dotProduct_eq_integral hT_meas hTθ (fun a ↦ (hunb a).self_of_nhds) w,
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf_lp.coeFn_toLp] with ω hω
    rw [hω, RCLike.inner_apply, conj_trivial, ← sq]
  have hdefect : variance (fun ω ↦ w ⬝ᵥ T ω) (P θ) - w ⬝ᵥ v = ‖fLp - S v‖ ^ 2 := by
    rw [hvar, norm_sub_sq_real, hcov v, hSv_norm]
    ring
  constructor
  · intro heq
    have h0 : ‖fLp - S v‖ ^ 2 = 0 := by
      change variance (fun ω ↦ w ⬝ᵥ T ω) (P θ) = w ⬝ᵥ v at heq
      linarith
    have hLp : fLp = S v := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    have hcoe : (fLp : Ω → ℝ) =ᵐ[P θ] (S v : Ω → ℝ) := by rw [hLp]
    exact hf_lp.coeFn_toLp.symm.trans hcoe
  · intro hae
    have hLp : fLp = S v := Lp.ext (hf_lp.coeFn_toLp.trans hae)
    have h0 : ‖fLp - S v‖ ^ 2 = 0 := by rw [hLp, sub_self, norm_zero, sq, zero_mul]
    change variance (fun ω ↦ w ⬝ᵥ T ω) (P θ) = w ⬝ᵥ v
    linarith

/-- Joint non-vacuity witness for multivariate Fisher information on `Fin 2 → ℝ` and
`Bool × Bool`: there exist a two-parameter probability family `P` and a continuous linear score
operator `S` satisfying `HasLinearScoreOpAt P 0 S` with `fisherMatrix S = 1` and
`(fisherMatrix S).PosDef`. -/
theorem mv_cramerRao_witness_fin2 :
    ∃ (P : (Fin 2 → ℝ) → Measure (Bool × Bool)) (S : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (P 0)),
      HasLinearScoreOpAt P 0 S ∧ fisherMatrix S = 1 ∧ (fisherMatrix S).PosDef :=
  exists_hasLinearScoreOpAt_posDef_fin2

/-- Counterexample showing that unbiasedness alone does not yield equality in Equation (2.4)
(`Paper1_edited.tex:403`): for $m = 2$ i.i.d. $\mathrm{Bernoulli}(1/2)$ observations, the first
coordinate estimator $T(\omega) = \mathbf{1}_{\omega_0 = \mathrm{true}}$ is unbiased
($\mathbb{E}[T] = \theta$), yet $\mathrm{Var}(T) = 1/4 > 1/8 = I_2(1/2)^{-1}$. -/
theorem eq24_unbiased_ne_efficient_counterexample :
    let P2 : ℝ → Measure (Fin 2 → Bool) :=
      fun θ ↦ Measure.pi fun _ : Fin 2 ↦ bernoulliParamMeasure θ
    let T : (Fin 2 → Bool) → ℝ := fun ω ↦ bernoulliIndicator (ω 0)
    (∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∫ ω, T ω ∂(P2 θ) = θ) ∧
      variance T (P2 (1 / 2)) = (4 : ℝ)⁻¹ ∧
      ((fisherInfo P2 (1 / 2)).toReal)⁻¹ = (8 : ℝ)⁻¹ ∧
      variance T (P2 (1 / 2)) ≠ ((fisherInfo P2 (1 / 2)).toReal)⁻¹ := by
  intro P2 T
  have hunb : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∫ ω, T ω ∂(P2 θ) = θ := by
    intro θ hθ
    have := isProbabilityMeasure_bernoulliParamMeasure (Set.Ioo_subset_Icc_self hθ)
    rw [show (∫ ω, T ω ∂(P2 θ)) = ∫ b, bernoulliIndicator b ∂(bernoulliParamMeasure θ) from
      integral_eval_pi 0 Measurable.of_discrete.aestronglyMeasurable]
    exact integral_bernoulliIndicator_bernoulliParamMeasure hθ.1.le
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have := isProbabilityMeasure_bernoulliParamMeasure (Set.Ioo_subset_Icc_self h12)
  have hvar : variance T (P2 (1 / 2)) = (4 : ℝ)⁻¹ := by
    have hmeas : Measurable T :=
      (Measurable.of_discrete : Measurable bernoulliIndicator).comp (measurable_pi_apply 0)
    have hmean : ∫ ω, T ω ∂(P2 (1 / 2)) = 1 / 2 := hunb (1 / 2) h12
    rw [variance_eq_integral hmeas.aemeasurable, hmean]
    have hcomp : ∫ ω, (T ω - 1 / 2) ^ 2 ∂(P2 (1 / 2)) =
        ∫ b, (bernoulliIndicator b - 1 / 2) ^ 2 ∂(bernoulliParamMeasure (1 / 2)) :=
      integral_eval_pi (g := fun b : Bool ↦ (bernoulliIndicator b - 1 / 2) ^ 2) 0
        Measurable.of_discrete.aestronglyMeasurable
    have hmean1 : ∫ b, bernoulliIndicator b ∂(bernoulliParamMeasure (1 / 2)) = 1 / 2 :=
      integral_bernoulliIndicator_bernoulliParamMeasure (by norm_num)
    have hvar1 : variance bernoulliIndicator (bernoulliParamMeasure (1 / 2)) =
        ∫ b, (bernoulliIndicator b - 1 / 2) ^ 2 ∂(bernoulliParamMeasure (1 / 2)) := by
      rw [variance_eq_integral Measurable.of_discrete.aemeasurable, hmean1]
    rw [hcomp, ← hvar1,
      variance_bernoulliIndicator_bernoulliParamMeasure (Set.Ioo_subset_Icc_self h12)]
    norm_num
  have hI : ((fisherInfo P2 (1 / 2)).toReal)⁻¹ = (8 : ℝ)⁻¹ := by
    have hscore := hasScoreAt_bernoulliParamMeasure h12
    have hfi := hscore.fisherInfo_pi (ι := Fin 2)
    rw [fisherInfo_bernoulliParamMeasure h12, Fintype.card_fin] at hfi
    have htoReal : (fisherInfo P2 (1 / 2)).toReal = 8 := by
      change (fisherInfo
        (fun t ↦ Measure.pi fun _ : Fin 2 ↦ bernoulliParamMeasure t) (1 / 2)).toReal = 8
      rw [hfi, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    rw [htoReal]
  refine ⟨hunb, hvar, hI, ?_⟩
  rw [hvar, hI]
  norm_num

end MultivariateCramerRao

end MultivariateFisherAndCramerRao

end Papers.arxiv_2403_05044
