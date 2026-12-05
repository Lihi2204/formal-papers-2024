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
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Review of Fisher's Information Theory (`arXiv:2403.05044v1`, Section 2)

Formalization of Section 2 (`\label{sec1}`, lines 366–405) of Eddy Kwessi, *"Information Theory
in a Darwinian Evolution Population Dynamics Model"*, `arXiv:2403.05044v1`:

1. Regularity assumptions $A_1, A_2, A_3$ (`RegularDensityFamily`), log-density `logDensity`,
   score function `scoreFun`, and second log-derivative `hessianLogDensity`.
2. Definition 2.1 (`\label{def1}`, `\label{eqn0}`): pointwise second-derivative identity for
   $\ln G(x, \theta)$, the score-variance / expected-Hessian identity
   $\mathbb{E}_X[(g(X, \theta))^2] = -\mathbb{E}_X[h(X, \theta)]$, and sample Fisher information
   scaling $I_n(\theta) = n\,I(\theta)$ on finite product experiments.
3. Definition 2.2 and the scalar Cramér–Rao lower bound (`\label{eqn1}`, `\label{eqn2}`):
   `IsUnbiasedEstimator`, `IsEfficientEstimator`, general estimand lower bound
   $(g'(\theta))^2 \le \mathrm{Var}_{P_\theta}(T)\,I_P(\theta)$, unbiased variance floor
   $I_P(\theta)^{-1} \le \mathrm{Var}_{P_\theta}(T)$, and efficiency characterizations.
4. Example 1 (`Paper1_edited.tex:405`): rate-parametrized exponential distribution
   $\theta e^{-\theta x}$ ($\theta > 0$), single-observation and $n$-sample Fisher information
   $I(\theta) = \theta^{-2}$ and $I_n(\theta) = n\,\theta^{-2}$, exact Cramér–Rao equality for the
   sample mean estimating the scale $\psi(\theta) = \theta^{-1}$, and a concrete counterexample
   (`example1_rate_vs_scale_counterexample`) disproving the paper's claim that
   $\mathbb{E}[T_n] = \theta$ and $\mathrm{Var}(T_n) = \theta^2 / n$.

## Source correspondence

- `Paper1_edited.tex`, `\label{sec1}` (lines 366–405):
  - Assumptions $A_1, A_2, A_3$ (lines 371–376): `logDensity`, `scoreFun`, `hessianLogDensity`,
    `RegularDensityFamily`.
  - Definition 2.1 (`\label{def1}`, `\label{eqn0}`, lines 377–388): `iteratedDeriv_two_log_eq`,
    `hessianLogDensity_eq_sub_scoreFun_sq`,
    `integral_sq_scoreFun_mul_eq_neg_integral_hessianLogDensity`,
    `integral_sq_scoreFun_eq_neg_integral_hessianLogDensity_withDensity`,
    `sampleFisherInfo_eq_nsmul`, `toReal_sampleFisherInfo_eq_mul`.
  - Definition 2.2 & Cramér–Rao (`\label{eqn1}`, `\label{eqn2}`, lines 390–404):
    `IsUnbiasedEstimator`, `IsEfficientEstimator`, `cramerRao_bound_general`,
    `cramerRao_bound_general_div`, `cramerRao_bound_unbiased`, `cramerRao_bound_unbiased_inv`,
    `isEfficientEstimator_iff_cramerRao_eq`.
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

/-- Definition 2.1 (`\label{def1}`, `\label{eqn0}`, `Paper1_edited.tex:377-381`) in density-weighted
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

/-- Definition 2.1 (`\label{def1}`, `\label{eqn0}`, `Paper1_edited.tex:377-381`) under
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
@[simp] lemma isEfficientEstimator_iff {P : ℝ → Measure Ω} {Ω_param : Set ℝ} {T : Ω → ℝ} :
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

/-- Cramér–Rao inequality (`\label{eqn1}`, `Paper1_edited.tex:398-400`) in product form for a
general estimand $g(\theta) = \mathbb{E}_{P_\theta}[T]$:
$(g'(\theta))^2 \le \mathrm{Var}_{P_\theta}(T)\,I_P(\theta)$. -/
theorem cramerRao_bound_general {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {T : Ω → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2 (P t))
    (hT_cont : ContinuousAt (fun t ↦ ∫ x, T x ^ 2 ∂(P t)) θ)
    {g : ℝ → ℝ} (hg : (fun t ↦ ∫ x, T x ∂(P t)) =ᶠ[𝓝 θ] g) :
    deriv g θ ^ 2 ≤ variance T (P θ) * (fisherInfo P θ).toReal :=
  hP.sq_deriv_le_variance_mul_fisherInfo hT_meas hT_lp hT_cont hg

/-- Cramér–Rao lower bound (`\label{eqn1}`, `Paper1_edited.tex:398-400`) in division form when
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

/-- Cramér–Rao inequality (`\label{eqn1}`) on an $n$-sample product model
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

/-- Unbiased Cramér–Rao bound (`\label{eqn2}`, `Paper1_edited.tex:401-404`):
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

/-- Unbiased Cramér–Rao variance floor (`\label{eqn2}`, `Paper1_edited.tex:401-404`):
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

/-- Unbiased $n$-sample Cramér–Rao variance floor (`\label{eqn2}`, `Paper1_edited.tex:401-404`):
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

/-- Characterization of unbiased efficiency by almost-everywhere score alignment (`\label{eqn2}`).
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

/-- Exact Cramér–Rao equality (`\eqref{eqn1}` / `\eqref{eqn2}`) for the sample mean $T_n$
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

end Papers.arxiv_2403_05044
