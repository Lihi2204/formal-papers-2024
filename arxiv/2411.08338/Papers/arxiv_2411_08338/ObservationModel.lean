module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuto Miyatake, Kaoru Irie, Takeru Matsuda,
"Quantifying uncertainty in the numerical integration of evolution equations based on Bayesian
isotonic regression", arXiv:2411.08338 (v1), https://arxiv.org/abs/2411.08338. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Probability.Distributions.GaussianSum
import TauCeti.Analysis.Convolution.Density
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Autonomous ODE Observation Model, Residual Likelihood, and Diagonal Loewner Order

Formalization of Section 1, Subsection 1.1, Subsection 2.1, and the covariance-order preamble of
Subsection 2.2 of Yuto Miyatake, Kaoru Irie, and Takeru Matsuda, *"Quantifying uncertainty in the
numerical integration of evolution equations based on Bayesian isotonic regression"*
(`arXiv:2411.08338v1`).

Given an autonomous initial-value problem $\frac{\mathrm{d}}{\mathrm{d}t} x(t) = f(x(t))$,
$x(t_0) = x_0 \in V$ on a real normed space $V$, noisy time-series observations
$v_i = \mathcal{O}(x(t_i)) + e_i$ at strictly increasing times $t_0 \le t_1 < \dots < t_n$, and
numerical approximations $x_i \approx x(t_i)$, the observable residual
$r_i = v_i - \mathcal{O}(x_i)$ decomposes into the sum of the observation noise $e_i$ and the
mapped discretization error $\mathcal{O}(x(t_i)) - \mathcal{O}(x_i)$. Under mutually independent
centered multivariate Gaussian models $e_i \sim \mathrm{N}_p(0, \Gamma)$ and
$\mathcal{O}(x(t_i)) - \mathcal{O}(x_i) \sim \mathrm{N}_p(0, V_i)$, the residuals follow
independent laws $\mathrm{N}_p(0, \Gamma + V_i)$ with product Lebesgue density when
$\Sigma_i = \Gamma + V_i$ is positive definite. Marginalizing the unknown mapped trajectory value
$\theta = \mathcal{O}(x(t_i))$ against the improper flat prior density $1$ recovers the exact
single-step residual likelihood, and assuming diagonal covariances reduces the Loewner chain
$\Gamma \preceq \Sigma_1 \preceq \dots \preceq \Sigma_n$ to coordinatewise variance monotonicity.

## Main declarations

- **Autonomous ODE initial-value problem and observation residual decomposition**:
  - `IsAutonomousODESolutionOn`, `IsAutonomousODESolution`,
    `IsAutonomousODESolution.isAutonomousODESolutionOn`,
    `isAutonomousODESolutionOn_univ_iff`, `isAutonomousODESolution_exp_smul`.
  - `IsObservationTimeGrid`, `equidistantTimeGrid`,
    `isObservationTimeGrid_equidistantTimeGrid`.
  - `noisyObservation`, `obsDiscretizationError`, `obsResidual`,
    `obsResidual_eq_obs_sub_true_add_discretizationError`,
    `obsResidual_eq_noise_add_discretizationError`.
- **Single-step and joint multivariate Gaussian residual laws**:
  - `hasLaw_const_sub_multivariateGaussian_zero_iff`, `hasLaw_obsResidual`,
    `iIndepFun_add_of_sumElim`, `iIndepFun_obsResidual`, `hasLaw_pi_obsResidual`.
- **Joint Gaussian likelihood, product density, and displayed-sum statement discrepancy**:
  - `residualTotalCov`, `posSemidef_residualTotalCov`,
    `posDef_residualTotalCov_of_posSemidef`, `le_residualTotalCov_of_posSemidef`.
  - `jointResidualLikelihood`, `multivariateGaussianPDFReal_zero_eq_inv_sqrt`,
    `jointResidualLikelihood_eq_prod_inv_sqrt`, `jointResidualLikelihood_nonneg`,
    `jointResidualLikelihood_pos`, `measurable_jointResidualLikelihood`,
    `pi_multivariateGaussian_eq_withDensity_jointResidualLikelihood`,
    `integrable_jointResidualLikelihood`, `integral_jointResidualLikelihood_eq_one`.
  - `displayedSumResidualFormula`, `displayedSumResidualFormula_eq_sum_pdf`,
    `not_integrable_displayedSumResidualFormula_fin_two`,
    `displayedSumResidualFormula_ne_jointResidualLikelihood`.
- **Improper flat-prior marginalization**:
  - `integrable_improper_flat_prior_multivariateGaussian`,
    `integral_improper_flat_prior_multivariateGaussian`.
- **Diagonal covariance Loewner monotonicity reduction and intended-domain witness**:
  - `posSemidef_diagonal_sub_diagonal_iff`, `diagonal_le_diagonal_iff`,
    `posDef_diagonal_fin_iff`, `posSemidef_diagonal_chain_iff_monotone`,
    `posSemidef_diagonal_chain_iff_forall_le_and_monotone`,
    `diagonal_loewner_chain_iff_monotone`, `posDef_diagonal_of_posSemidef_chain`.
  - `exists_autonomousODE_observation_residual_witness`.

## Source correspondence

- `Bayes_v1.tex` (`arXiv:2411.08338v1`):
  - `\label{sec1}`, `\eqref{eq:ode_model}` (lines 142–151): `IsAutonomousODESolutionOn`,
    `IsAutonomousODESolution`, `IsAutonomousODESolution.isAutonomousODESolutionOn`,
    `isAutonomousODESolutionOn_univ_iff`, `isAutonomousODESolution_exp_smul`.
  - `\label{subsec:problem}` and Remark 1 (lines 199–221): `IsObservationTimeGrid`,
    `equidistantTimeGrid`, `isObservationTimeGrid_equidistantTimeGrid`, `noisyObservation`,
    `obsDiscretizationError`, `obsResidual`.
  - `\label{sec2}`, Subsection 2.1, `\eqref{lik1}` (lines 226–239):
    `obsResidual_eq_obs_sub_true_add_discretizationError`,
    `obsResidual_eq_noise_add_discretizationError`,
    `hasLaw_const_sub_multivariateGaussian_zero_iff`, `hasLaw_obsResidual`,
    `iIndepFun_add_of_sumElim`, `iIndepFun_obsResidual`, `hasLaw_pi_obsResidual`.
  - Subsection 2.1 likelihood display (lines 240–245): `residualTotalCov`,
    `jointResidualLikelihood`, `multivariateGaussianPDFReal_zero_eq_inv_sqrt`,
    `jointResidualLikelihood_eq_prod_inv_sqrt`,
    `pi_multivariateGaussian_eq_withDensity_jointResidualLikelihood`,
    `integrable_jointResidualLikelihood`, `integral_jointResidualLikelihood_eq_one`,
    `displayedSumResidualFormula`, `not_integrable_displayedSumResidualFormula_fin_two`,
    `displayedSumResidualFormula_ne_jointResidualLikelihood`.
  - Subsection 2.1 improper flat-prior marginalization (line 246):
    `integrable_improper_flat_prior_multivariateGaussian`,
    `integral_improper_flat_prior_multivariateGaussian`.
  - Subsection 2.1 diagonality assumption and Subsection 2.2 Loewner chain (lines 254, 271–275):
    `posSemidef_diagonal_sub_diagonal_iff`, `diagonal_le_diagonal_iff`,
    `posDef_diagonal_fin_iff`, `posSemidef_diagonal_chain_iff_monotone`,
    `posSemidef_diagonal_chain_iff_forall_le_and_monotone`,
    `diagonal_loewner_chain_iff_monotone`, `posDef_diagonal_of_posSemidef_chain`,
    `exists_autonomousODE_observation_residual_witness`.

## Formalization Notes

- **Joint residual likelihood display (`Bayes_v1.tex`, lines 243–245, `arXiv:2411.08338v1`)**:
  In the unnumbered display immediately following `\eqref{lik1}`, the joint density $p(r; \Sigma)$
  of the independent Gaussian residuals $r_1, \dots, r_n$ is written with a summation symbol
  $\sum_{i=1}^N$ (and uppercase upper limit $N$) instead of the product $\prod_{i=1}^n$ used later
  in Subsection 2.3. For $n \ge 2$ and positive-definite diagonal covariances satisfying
  $\Gamma \preceq \Sigma_1 \preceq \dots \preceq \Sigma_n$, the literal sum
  `displayedSumResidualFormula` neither equals the product density `jointResidualLikelihood` nor is
  Lebesgue integrable over the joint residual space
  (`displayedSumResidualFormula_ne_jointResidualLikelihood`,
  `not_integrable_displayedSumResidualFormula_fin_two`), whereas `jointResidualLikelihood`
  integrates to $1$ and presents the exact joint product law via `MeasureTheory.Measure.withDensity`
  (`pi_multivariateGaussian_eq_withDensity_jointResidualLikelihood`).
-/

public section

namespace Papers.arxiv_2411_08338

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal MatrixOrder RealInnerProductSpace Convolution

/-! ### 1. Autonomous ODE initial-value problem and observation residual decomposition -/

section AutonomousODE

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Predicate stating that `x : ℝ → V` solves the autonomous initial-value problem
$x'(t) = f(x(t))$ within a time domain `I ⊆ ℝ` with initial condition $x(t_0) = x_0$. -/
def IsAutonomousODESolutionOn (f : V → V) (t₀ : ℝ) (x₀ : V) (x : ℝ → V) (I : Set ℝ) : Prop :=
  x t₀ = x₀ ∧ ∀ t ∈ I, HasDerivWithinAt x (f (x t)) I t

theorem isAutonomousODESolutionOn_def (f : V → V) (t₀ : ℝ) (x₀ : V) (x : ℝ → V) (I : Set ℝ) :
    IsAutonomousODESolutionOn f t₀ x₀ x I =
      (x t₀ = x₀ ∧ ∀ t ∈ I, HasDerivWithinAt x (f (x t)) I t) := by rfl

@[simp, grind =]
theorem isAutonomousODESolutionOn_iff {f : V → V} {t₀ : ℝ} {x₀ : V} {x : ℝ → V} {I : Set ℝ} :
    IsAutonomousODESolutionOn f t₀ x₀ x I ↔
      x t₀ = x₀ ∧ ∀ t ∈ I, HasDerivWithinAt x (f (x t)) I t := by rfl

/-- Predicate stating that `x : ℝ → V` solves the global autonomous initial-value problem
$x'(t) = f(x(t))$ for all $t \in \mathbb{R}$ with initial condition $x(t_0) = x_0$. -/
def IsAutonomousODESolution (f : V → V) (t₀ : ℝ) (x₀ : V) (x : ℝ → V) : Prop :=
  x t₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt x (f (x t)) t

theorem isAutonomousODESolution_def (f : V → V) (t₀ : ℝ) (x₀ : V) (x : ℝ → V) :
    IsAutonomousODESolution f t₀ x₀ x = (x t₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt x (f (x t)) t) := by rfl

@[simp, grind =]
theorem isAutonomousODESolution_iff {f : V → V} {t₀ : ℝ} {x₀ : V} {x : ℝ → V} :
    IsAutonomousODESolution f t₀ x₀ x ↔ x t₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt x (f (x t)) t := by rfl

/-- Every global autonomous ODE solution restricts to a solution within any subset `I ⊆ ℝ`. -/
theorem IsAutonomousODESolution.isAutonomousODESolutionOn {f : V → V} {t₀ : ℝ} {x₀ : V}
    {x : ℝ → V} (hx : IsAutonomousODESolution f t₀ x₀ x) (I : Set ℝ) :
    IsAutonomousODESolutionOn f t₀ x₀ x I :=
  ⟨hx.1, fun t _ ↦ (hx.2 t).hasDerivWithinAt⟩

/-- An autonomous ODE trajectory solves the equation within `Set.univ` if and only if it is a
global solution on `ℝ`. -/
theorem isAutonomousODESolutionOn_univ_iff {f : V → V} {t₀ : ℝ} {x₀ : V} {x : ℝ → V} :
    IsAutonomousODESolutionOn f t₀ x₀ x Set.univ ↔ IsAutonomousODESolution f t₀ x₀ x := by
  simp only [isAutonomousODESolutionOn_iff, isAutonomousODESolution_iff, Set.mem_univ,
    hasDerivWithinAt_univ, forall_true_left]

/-- Exact exponential trajectory $x(t) = e^{c (t - t_0)} x_0$ solving the linear autonomous ODE
$x'(t) = c x(t)$ with $x(t_0) = x_0$. -/
theorem isAutonomousODESolution_exp_smul (c t₀ : ℝ) (x₀ : V) :
    IsAutonomousODESolution (fun v : V ↦ c • v) t₀ x₀
      (fun t : ℝ ↦ Real.exp (c * (t - t₀)) • x₀) := by
  refine ⟨by simp, fun t ↦ ?_⟩
  have hlin : HasDerivAt (fun s : ℝ ↦ c * (s - t₀)) c t := by
    convert ((hasDerivAt_id' t).sub_const t₀).const_mul c using 1; ring
  simpa only [mul_comm (Real.exp _) c, mul_smul] using hlin.exp.smul_const x₀

end AutonomousODE

section ObservationGridAndResiduals

/-- Predicate for a finite observation time grid $t_0 \le t_1 < t_2 < \dots < t_n$, allowing
arbitrarily uneven spacing between consecutive observation instants. -/
def IsObservationTimeGrid {n : ℕ} (t₀ : ℝ) (t : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, t₀ ≤ t i) ∧ StrictMono t

theorem isObservationTimeGrid_def {n : ℕ} (t₀ : ℝ) (t : Fin n → ℝ) :
    IsObservationTimeGrid t₀ t = ((∀ i : Fin n, t₀ ≤ t i) ∧ StrictMono t) := by rfl

@[simp, grind =]
theorem isObservationTimeGrid_iff {n : ℕ} {t₀ : ℝ} {t : Fin n → ℝ} :
    IsObservationTimeGrid t₀ t ↔ (∀ i : Fin n, t₀ ≤ t i) ∧ StrictMono t := by rfl

/-- Equidistant observation grid $t_i = t_1 + i \Delta t$ starting at $t_1$ with step $\Delta t$. -/
def equidistantTimeGrid (n : ℕ) (t₁ Δt : ℝ) (i : Fin n) : ℝ := t₁ + (i : ℝ) * Δt

theorem equidistantTimeGrid_def (n : ℕ) (t₁ Δt : ℝ) :
    equidistantTimeGrid n t₁ Δt = fun i : Fin n ↦ t₁ + (i : ℝ) * Δt := by rfl

@[simp, grind =]
theorem equidistantTimeGrid_apply (n : ℕ) (t₁ Δt : ℝ) (i : Fin n) :
    equidistantTimeGrid n t₁ Δt i = t₁ + (i : ℝ) * Δt := by rfl

/-- An equidistant time grid $t_i = t_1 + i \Delta t$ with $t_0 \le t_1$ and $0 < \Delta t$
satisfies `IsObservationTimeGrid`. -/
theorem isObservationTimeGrid_equidistantTimeGrid {n : ℕ} {t₀ t₁ Δt : ℝ}
    (ht₁ : t₀ ≤ t₁) (hΔt : 0 < Δt) :
    IsObservationTimeGrid t₀ (equidistantTimeGrid n t₁ Δt) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [equidistantTimeGrid_apply]
    linarith [mul_nonneg (Nat.cast_nonneg i) hΔt.le]
  · rw [equidistantTimeGrid_apply, equidistantTimeGrid_apply]
    linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij : (i : ℝ) < (j : ℝ)) hΔt]

variable {V : Type*} {n p : ℕ}

/-- Noisy mapped observation $v_i = \mathcal{O}(x(t_i)) + e_i$ at observation index `i`. -/
def noisyObservation (obsOp : V → EuclideanSpace ℝ (Fin p)) (x : ℝ → V) (t : Fin n → ℝ)
    (e : Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin n) : EuclideanSpace ℝ (Fin p) :=
  obsOp (x (t i)) + e i

theorem noisyObservation_def (obsOp : V → EuclideanSpace ℝ (Fin p)) (x : ℝ → V) (t : Fin n → ℝ)
    (e : Fin n → EuclideanSpace ℝ (Fin p)) :
    noisyObservation obsOp x t e = fun i ↦ obsOp (x (t i)) + e i := by rfl

@[simp, grind =]
theorem noisyObservation_apply (obsOp : V → EuclideanSpace ℝ (Fin p)) (x : ℝ → V) (t : Fin n → ℝ)
    (e : Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    noisyObservation obsOp x t e i = obsOp (x (t i)) + e i := by rfl

/-- Mapped discretization error $\mathcal{O}(x(t_i)) - \mathcal{O}(x_i)$ comparing the true mapped
trajectory value $\mathcal{O}(x(t_i))$ with the numerical approximation $\mathcal{O}(x_i)$. -/
def obsDiscretizationError (obsOp : V → EuclideanSpace ℝ (Fin p)) (x : ℝ → V) (t : Fin n → ℝ)
    (xApprox : Fin n → V) (i : Fin n) : EuclideanSpace ℝ (Fin p) :=
  obsOp (x (t i)) - obsOp (xApprox i)

theorem obsDiscretizationError_def (obsOp : V → EuclideanSpace ℝ (Fin p)) (x : ℝ → V)
    (t : Fin n → ℝ) (xApprox : Fin n → V) :
    obsDiscretizationError obsOp x t xApprox = fun i ↦ obsOp (x (t i)) - obsOp (xApprox i) := by
  rfl

@[simp, grind =]
theorem obsDiscretizationError_apply (obsOp : V → EuclideanSpace ℝ (Fin p)) (x : ℝ → V)
    (t : Fin n → ℝ) (xApprox : Fin n → V) (i : Fin n) :
    obsDiscretizationError obsOp x t xApprox i = obsOp (x (t i)) - obsOp (xApprox i) := by rfl

/-- Observable residual $r_i = v_i - \mathcal{O}(x_i)$ between the noisy observation and the mapped
numerical approximation. -/
def obsResidual (v : Fin n → EuclideanSpace ℝ (Fin p)) (obsOp : V → EuclideanSpace ℝ (Fin p))
    (xApprox : Fin n → V) (i : Fin n) : EuclideanSpace ℝ (Fin p) :=
  v i - obsOp (xApprox i)

theorem obsResidual_def (v : Fin n → EuclideanSpace ℝ (Fin p))
    (obsOp : V → EuclideanSpace ℝ (Fin p)) (xApprox : Fin n → V) :
    obsResidual v obsOp xApprox = fun i ↦ v i - obsOp (xApprox i) := by rfl

@[simp, grind =]
theorem obsResidual_apply (v : Fin n → EuclideanSpace ℝ (Fin p))
    (obsOp : V → EuclideanSpace ℝ (Fin p)) (xApprox : Fin n → V) (i : Fin n) :
    obsResidual v obsOp xApprox i = v i - obsOp (xApprox i) := by rfl

/-- Telescoping decomposition $v_i - \mathcal{O}(x_i) = (v_i - \mathcal{O}(x(t_i))) +
(\mathcal{O}(x(t_i)) - \mathcal{O}(x_i))$ separating observation noise from discretization error. -/
theorem obsResidual_eq_obs_sub_true_add_discretizationError
    (v : Fin n → EuclideanSpace ℝ (Fin p)) (obsOp : V → EuclideanSpace ℝ (Fin p))
    (x : ℝ → V) (t : Fin n → ℝ) (xApprox : Fin n → V) (i : Fin n) :
    obsResidual v obsOp xApprox i =
      (v i - obsOp (x (t i))) + obsDiscretizationError obsOp x t xApprox i := by
  simp only [obsResidual_apply, obsDiscretizationError_apply]
  abel

/-- Exact residual decomposition $r_i = e_i + (\mathcal{O}(x(t_i)) - \mathcal{O}(x_i))$ when
$v_i = \mathcal{O}(x(t_i)) + e_i$, eliminating the unobserved true value $\mathcal{O}(x(t_i))$ from
the sum of noise and discretization error. -/
theorem obsResidual_eq_noise_add_discretizationError
    (obsOp : V → EuclideanSpace ℝ (Fin p)) (x : ℝ → V) (t : Fin n → ℝ)
    (e : Fin n → EuclideanSpace ℝ (Fin p)) (xApprox : Fin n → V) (i : Fin n) :
    obsResidual (noisyObservation obsOp x t e) obsOp xApprox i =
      e i + obsDiscretizationError obsOp x t xApprox i := by
  simp only [obsResidual_apply, noisyObservation_apply, obsDiscretizationError_apply]
  abel

end ObservationGridAndResiduals

/-! ### 2. Single-step and joint multivariate Gaussian residual laws -/

section ResidualGaussianLaws

variable {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p : ℕ}

/-- Modeling the discretization error $\mu_0 - Y$ as $\mathrm{N}_p(0, V_i)$ is equivalent to
modeling the numerical approximation $Y$ as $\mathrm{N}_p(\mu_0, V_i)$ for any positive-semidefinite
covariance matrix $V_i$. -/
theorem hasLaw_const_sub_multivariateGaussian_zero_iff
    {Y : Ω → EuclideanSpace ℝ (Fin p)} {μ₀ : EuclideanSpace ℝ (Fin p)}
    {V_i : Matrix (Fin p) (Fin p) ℝ} (hV : V_i.PosSemidef) :
    HasLaw (fun ω ↦ μ₀ - Y ω) (multivariateGaussian 0 V_i) P ↔
      HasLaw Y (multivariateGaussian μ₀ V_i) P := by
  have hmap_zero :
      (multivariateGaussian 0 V_i).map (fun z ↦ μ₀ - z) = multivariateGaussian μ₀ V_i := by
    have h := TauCeti.Probability.map_add_smul_multivariateGaussian 0 hV μ₀ (-1 : ℝ)
    have hfun : (fun z : EuclideanSpace ℝ (Fin p) ↦ μ₀ + (-1 : ℝ) • z) = fun z ↦ μ₀ - z :=
      funext fun z ↦ by simp [sub_eq_add_neg]
    rw [hfun] at h
    simpa using h
  have hmap_mu :
      (multivariateGaussian μ₀ V_i).map (fun z ↦ μ₀ - z) = multivariateGaussian 0 V_i := by
    have h := TauCeti.Probability.map_add_smul_multivariateGaussian μ₀ hV μ₀ (-1 : ℝ)
    have hfun : (fun z : EuclideanSpace ℝ (Fin p) ↦ μ₀ + (-1 : ℝ) • z) = fun z ↦ μ₀ - z :=
      funext fun z ↦ by simp [sub_eq_add_neg]
    rw [hfun] at h
    simpa [sub_eq_add_neg] using h
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin p) ↦ μ₀ - z) := by fun_prop
  constructor
  · intro h
    have hcomp :
        HasLaw ((fun z ↦ μ₀ - z) ∘ (fun ω ↦ μ₀ - Y ω)) (multivariateGaussian μ₀ V_i) P := by
      rw [← hmap_zero]
      exact (hasLaw_map hmeas.aemeasurable).comp h
    have hinv : ((fun z ↦ μ₀ - z) ∘ fun ω ↦ μ₀ - Y ω) = Y :=
      funext fun ω ↦ sub_sub_cancel μ₀ (Y ω)
    rwa [hinv] at hcomp
  · intro h
    rw [← hmap_mu]
    exact (hasLaw_map hmeas.aemeasurable).comp h

/-- Single-step residual law: if the observation noise $e \sim \mathrm{N}_p(0, \Gamma)$ and the
mapped discretization error $\mathrm{err} \sim \mathrm{N}_p(0, V_i)$ are independent with
positive-semidefinite covariances, and $v(\omega) = \mathcal{O}(x(t_i)) + e(\omega)$,
$\mathrm{err}(\omega) = \mathcal{O}(x(t_i)) - \mathcal{O}(x_{\mathrm{approx}}(\omega))$, then the
observable residual $v(\omega) - \mathcal{O}(x_{\mathrm{approx}}(\omega))$ has law
$\mathrm{N}_p(0, \Gamma + V_i)$. -/
theorem hasLaw_obsResidual
    {obsOp : V → EuclideanSpace ℝ (Fin p)} {x : ℝ → V} {t : Fin n → ℝ} {i : Fin n}
    {v e err : Ω → EuclideanSpace ℝ (Fin p)} {xApprox : Ω → V}
    {Γ V_i : Matrix (Fin p) (Fin p) ℝ}
    (hindep : IndepFun e err P)
    (he : HasLaw e (multivariateGaussian 0 Γ) P)
    (herr : HasLaw err (multivariateGaussian 0 V_i) P)
    (hΓ : Γ.PosSemidef) (hV : V_i.PosSemidef)
    (hv : ∀ ω, v ω = obsOp (x (t i)) + e ω)
    (herr_eq : ∀ ω, err ω = obsOp (x (t i)) - obsOp (xApprox ω)) :
    HasLaw (fun ω ↦ v ω - obsOp (xApprox ω)) (multivariateGaussian 0 (Γ + V_i)) P := by
  have hsum : (fun ω ↦ v ω - obsOp (xApprox ω)) = e + err := by
    funext ω
    rw [Pi.add_apply, hv ω, herr_eq ω]
    abel
  rw [hsum]
  exact hindep.hasLaw_add_multivariateGaussian_zero he herr hΓ hV

/-- If the combined $2|\iota|$-indexed family `Sum.elim X Y` is mutually independent on `(Ω, P)`,
then the coordinatewise sum family `fun i ω ↦ X i ω + Y i ω` is mutually independent. -/
theorem iIndepFun_add_of_sumElim {ι E : Type*} [Finite ι] [MeasurableSpace E]
    [Add E] [MeasurableAdd₂ E] {X Y : ι → Ω → E}
    (hindep : iIndepFun (Sum.elim X Y) P)
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P) :
    iIndepFun (fun i ω ↦ X i ω + Y i ω) P := by
  cases nonempty_fintype ι
  have hP_prob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let μX : ι → Measure E := fun i ↦ P.map (X i)
  let μY : ι → Measure E := fun i ↦ P.map (Y i)
  have hμX_prob : ∀ i, IsProbabilityMeasure (μX i) := fun _ ↦ inferInstance
  have hμY_prob : ∀ i, IsProbabilityMeasure (μY i) := fun _ ↦ inferInstance
  have hμ_sum_prob : ∀ s : ι ⊕ ι, IsProbabilityMeasure (Sum.elim μX μY s) :=
    fun s ↦ by cases s <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have hsum_map :
      P.map (fun ω (s : ι ⊕ ι) ↦ Sum.elim X Y s ω) =
        Measure.pi (Sum.elim μX μY) := by
    rw [hindep.map_fun_eq_pi_map (Sum.rec hX hY)]
    congr 1
    funext s
    cases s <;> rfl
  let e₁ := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι ↦ E)
  let e₂ := (MeasurableEquiv.arrowProdEquivProdArrow E E ι).symm
  have mp₁ : MeasurePreserving e₁ (Measure.pi (Sum.elim μX μY))
      ((Measure.pi μX).prod (Measure.pi μY)) :=
    measurePreserving_sumPiEquivProdPi (Sum.elim μX μY)
  have mp₂ : MeasurePreserving e₂ ((Measure.pi μX).prod (Measure.pi μY))
      (Measure.pi fun i ↦ (μX i).prod (μY i)) :=
    (measurePreserving_arrowProdEquivProdArrow E E ι μX μY).symm
  have hpair_map :
      P.map (fun ω i ↦ (X i ω, Y i ω)) = Measure.pi (fun i ↦ (μX i).prod (μY i)) := by
    have hcomp :
        (fun ω i ↦ (X i ω, Y i ω)) = (e₂ ∘ e₁) ∘ (fun ω (s : ι ⊕ ι) ↦ Sum.elim X Y s ω) := by
      funext ω i
      simp [e₁, e₂, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
        MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
    have hae_all : AEMeasurable (fun ω (s : ι ⊕ ι) ↦ Sum.elim X Y s ω) P :=
      AEMeasurable.of_eval (Sum.rec hX hY)
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (mp₂.comp mp₁).measurable.aemeasurable
      hae_all, hsum_map]
    exact (mp₂.comp mp₁).map_eq
  have hpair_marg : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = (μX i).prod (μY i) := by
    intro i
    have hind_i : IndepFun (X i) (Y i) P := hindep.indepFun Sum.inl_ne_inr
    exact (indepFun_iff_map_prod_eq_prod_map_map (hX i) (hY i)).mp hind_i
  have hpair_indep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX i).prodMk (hY i))]
    rw [hpair_map]
    exact congrArg Measure.pi (funext fun i ↦ (hpair_marg i).symm)
  exact hpair_indep.comp (fun _ (q : E × E) ↦ q.1 + q.2) (fun _ ↦ measurable_add)

/-- Mutual independence of the observable residual series across time points when all $2n$
observation noises and discretization errors are mutually independent. -/
theorem iIndepFun_obsResidual
    {obsOp : V → EuclideanSpace ℝ (Fin p)} {x : ℝ → V} {t : Fin n → ℝ}
    {v e err : Fin n → Ω → EuclideanSpace ℝ (Fin p)} {xApprox : Fin n → Ω → V}
    (hindep : iIndepFun (Sum.elim e err) P)
    (he : ∀ i, AEMeasurable (e i) P) (herr : ∀ i, AEMeasurable (err i) P)
    (hv : ∀ i ω, v i ω = obsOp (x (t i)) + e i ω)
    (herr_eq : ∀ i ω, err i ω = obsOp (x (t i)) - obsOp (xApprox i ω)) :
    iIndepFun (fun i ω ↦ v i ω - obsOp (xApprox i ω)) P := by
  have hfun : (fun i ω ↦ v i ω - obsOp (xApprox i ω)) = fun i ω ↦ e i ω + err i ω := by
    funext i ω
    rw [hv i ω, herr_eq i ω]
    abel
  rw [hfun]
  exact iIndepFun_add_of_sumElim hindep he herr

/-- Joint time-series residual law: if all $2n$ observation noises
$e_i \sim \mathrm{N}_p(0, \Gamma)$ and mapped discretization errors
$\mathrm{err}_i \sim \mathrm{N}_p(0, V_i)$ are mutually independent with positive-semidefinite
covariances, then the observable residual trajectory
$\omega \mapsto (v_i(\omega) - \mathcal{O}(x_i(\omega)))_{i=1}^n$ has the product Gaussian law
$\bigotimes_{i=1}^n \mathrm{N}_p(0, \Gamma + V_i)$. -/
theorem hasLaw_pi_obsResidual
    {obsOp : V → EuclideanSpace ℝ (Fin p)} {x : ℝ → V} {t : Fin n → ℝ}
    {v e err : Fin n → Ω → EuclideanSpace ℝ (Fin p)} {xApprox : Fin n → Ω → V}
    {Γ : Matrix (Fin p) (Fin p) ℝ} {V_cov : Fin n → Matrix (Fin p) (Fin p) ℝ}
    (hindep : iIndepFun (Sum.elim e err) P)
    (he : ∀ i, HasLaw (e i) (multivariateGaussian 0 Γ) P)
    (herr : ∀ i, HasLaw (err i) (multivariateGaussian 0 (V_cov i)) P)
    (hΓ : Γ.PosSemidef) (hV : ∀ i, (V_cov i).PosSemidef)
    (hv : ∀ i ω, v i ω = obsOp (x (t i)) + e i ω)
    (herr_eq : ∀ i ω, err i ω = obsOp (x (t i)) - obsOp (xApprox i ω)) :
    HasLaw (fun ω i ↦ v i ω - obsOp (xApprox i ω))
      (Measure.pi fun i ↦ multivariateGaussian 0 (Γ + V_cov i)) P := by
  have hind_res : iIndepFun (fun i ω ↦ v i ω - obsOp (xApprox i ω)) P :=
    iIndepFun_obsResidual hindep (fun i ↦ (he i).aemeasurable) (fun i ↦ (herr i).aemeasurable)
      hv herr_eq
  refine hind_res.hasLaw_pi fun i ↦ ?_
  have hind_i : IndepFun (e i) (err i) P := hindep.indepFun Sum.inl_ne_inr
  exact hasLaw_obsResidual hind_i (he i) (herr i) hΓ (hV i) (hv i) (herr_eq i)

end ResidualGaussianLaws

/-! ### 3. Joint Gaussian likelihood, product density, and displayed-sum counterexample -/

section JointLikelihood

/-- Total residual covariance matrix $\Sigma_i = \Gamma + V_i$ combining the observation-noise
covariance $\Gamma$ and the discretization-error covariance $V_i$. -/
def residualTotalCov {p : ℕ} (Γ V_i : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Γ + V_i

theorem residualTotalCov_def {p : ℕ} (Γ V_i : Matrix (Fin p) (Fin p) ℝ) :
    residualTotalCov Γ V_i = Γ + V_i := by
  rfl

@[simp, grind =]
theorem residualTotalCov_apply {p : ℕ} (Γ V_i : Matrix (Fin p) (Fin p) ℝ) (j k : Fin p) :
    residualTotalCov Γ V_i j k = Γ j k + V_i j k := by
  rfl

/-- `residualTotalCov Γ V_i` is positive semidefinite whenever `Γ` and `V_i` are positive
semidefinite. -/
theorem posSemidef_residualTotalCov {p : ℕ} {Γ V_i : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosSemidef) (hV : V_i.PosSemidef) :
    (residualTotalCov Γ V_i).PosSemidef :=
  hΓ.add hV

/-- `residualTotalCov Γ V_i` is positive definite whenever `Γ` is positive definite and `V_i` is
positive semidefinite. -/
theorem posDef_residualTotalCov_of_posSemidef {p : ℕ} {Γ V_i : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (hV : V_i.PosSemidef) :
    (residualTotalCov Γ V_i).PosDef :=
  hΓ.add_posSemidef hV

/-- Under the Loewner order, $\Gamma \preceq \Gamma + V_i$ whenever $V_i$ is positive
semidefinite. -/
theorem le_residualTotalCov_of_posSemidef {p : ℕ} {Γ V_i : Matrix (Fin p) (Fin p) ℝ}
    (hV : V_i.PosSemidef) :
    Γ ≤ residualTotalCov Γ V_i := by
  rw [Matrix.le_iff, residualTotalCov_def, add_sub_cancel_left]
  exact hV

/-- Joint multivariate Gaussian likelihood $p(r; S) = \prod_{i=1}^n \phi_p(r_i; 0, S_i)$
for a residual time series $r = (r_1, \dots, r_n)$ with covariance sequence
$S = (S_1, \dots, S_n)$. -/
noncomputable def jointResidualLikelihood {n p : ℕ}
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (r : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∏ i : Fin n, multivariateGaussianPDFReal 0 (S i) (r i)

theorem jointResidualLikelihood_def {n p : ℕ}
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (r : Fin n → EuclideanSpace ℝ (Fin p)) :
    jointResidualLikelihood S r = ∏ i : Fin n, multivariateGaussianPDFReal 0 (S i) (r i) := by
  rfl

/-- Closed-form identity matching `multivariateGaussianPDFReal 0 S x` for positive-definite `S` to
$((2\pi)^p \det S)^{-1/2} \exp(-\frac{1}{2} \langle x, S^{-1} x \rangle)$. -/
theorem multivariateGaussianPDFReal_zero_eq_inv_sqrt {p : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin p)) :
    multivariateGaussianPDFReal 0 S x =
      ((2 * Real.pi) ^ p * S.det).sqrt⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * ⟪x, S⁻¹.toEuclideanLin x⟫) := by
  have hdet : 0 < S.det := hS.det_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcard : (Fintype.card (Fin p) : ℝ) = (p : ℝ) := by simp
  have h_pi_part :
      (2 * Real.pi) ^ (-(p : ℝ) / 2) = (((2 * Real.pi) ^ p).sqrt)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 * Real.pi) p,
      ← Real.rpow_mul h2pi.le, ← Real.rpow_neg h2pi.le]
    congr 1
    ring
  have h_det_part : S.det ^ (-(1 : ℝ) / 2) = (S.det.sqrt)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hdet.le]
    congr 1
    ring
  rw [congr_fun (multivariateGaussianPDFReal_def 0 S) x, hcard, h_pi_part, h_det_part,
    ← mul_inv, ← Real.sqrt_mul (by positivity), sub_zero]
  congr 2
  ring

/-- Product closed-form representation of `jointResidualLikelihood` when every covariance matrix
$S_i$ is positive definite. -/
theorem jointResidualLikelihood_eq_prod_inv_sqrt {n p : ℕ}
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ i, (S i).PosDef)
    (r : Fin n → EuclideanSpace ℝ (Fin p)) :
    jointResidualLikelihood S r =
      ∏ i : Fin n,
        ((2 * Real.pi) ^ p * (S i).det).sqrt⁻¹ *
          Real.exp (-(1 / 2 : ℝ) * ⟪r i, (S i)⁻¹.toEuclideanLin (r i)⟫) := by
  rw [jointResidualLikelihood_def]
  exact Finset.prod_congr rfl fun i _ ↦ multivariateGaussianPDFReal_zero_eq_inv_sqrt (hS i) (r i)

/-- `jointResidualLikelihood` is everywhere nonnegative for arbitrary covariance matrices. -/
theorem jointResidualLikelihood_nonneg {n p : ℕ}
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (r : Fin n → EuclideanSpace ℝ (Fin p)) :
    0 ≤ jointResidualLikelihood S r :=
  Finset.prod_nonneg fun i _ ↦ multivariateGaussianPDFReal_nonneg 0 (S i) (r i)

/-- `jointResidualLikelihood` is strictly positive everywhere when every $S_i$ is positive
definite. -/
theorem jointResidualLikelihood_pos {n p : ℕ}
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ i, (S i).PosDef)
    (r : Fin n → EuclideanSpace ℝ (Fin p)) :
    0 < jointResidualLikelihood S r :=
  Finset.prod_pos fun i _ ↦ multivariateGaussianPDFReal_pos (hS i).det_pos 0 (r i)

/-- `jointResidualLikelihood S` is measurable on `Fin n → EuclideanSpace ℝ (Fin p)`. -/
@[fun_prop]
theorem measurable_jointResidualLikelihood {n p : ℕ}
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ) :
    Measurable (jointResidualLikelihood S) := by
  rw [funext (jointResidualLikelihood_def S)]
  exact Finset.measurable_prod _ fun i _ ↦
    (measurable_multivariateGaussianPDFReal 0 (S i)).comp (measurable_pi_apply i)

/-- When every covariance matrix $S_i$ is positive definite, the joint product law
$\bigotimes_{i=1}^n \mathrm{N}_p(0, S_i)$ is Lebesgue measure on
`Fin n → EuclideanSpace ℝ (Fin p)` weighted by `jointResidualLikelihood S`. -/
theorem pi_multivariateGaussian_eq_withDensity_jointResidualLikelihood {n p : ℕ}
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ i, (S i).PosDef) :
    Measure.pi (fun i ↦ multivariateGaussian 0 (S i)) =
      (volume : Measure (Fin n → EuclideanSpace ℝ (Fin p))).withDensity
        (fun r ↦ ENNReal.ofReal (jointResidualLikelihood S r)) := by
  have hfac : ∀ i : Fin n,
      multivariateGaussian 0 (S i) = volume.withDensity (multivariateGaussianPDF 0 (S i)) :=
    fun i ↦ multivariateGaussian_eq_withDensity (hS i) 0
  have hprob : ∀ i : Fin n,
      IsProbabilityMeasure (volume.withDensity (multivariateGaussianPDF 0 (S i))) := by
    intro i
    rw [← hfac i]
    infer_instance
  have hfam :
      (fun i ↦ multivariateGaussian 0 (S i)) =
        fun i ↦ volume.withDensity (multivariateGaussianPDF 0 (S i)) :=
    funext hfac
  rw [hfam, TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin p))))
    (fun i ↦ measurable_multivariateGaussianPDF 0 (S i))]
  change (volume : Measure (Fin n → EuclideanSpace ℝ (Fin p))).withDensity
      (fun r ↦ ∏ i : Fin n, multivariateGaussianPDF 0 (S i) (r i)) = _
  refine withDensity_congr_ae (.of_forall fun r ↦ ?_)
  dsimp only
  rw [jointResidualLikelihood_def,
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ multivariateGaussianPDFReal_nonneg 0 (S i) (r i))]
  exact Finset.prod_congr rfl fun i _ ↦ congr_fun (multivariateGaussianPDF_def 0 (S i)) (r i)

private lemma lintegral_jointResidualLikelihood_eq_one {n p : ℕ}
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ i, (S i).PosDef) :
    (∫⁻ r, ENNReal.ofReal (jointResidualLikelihood S r)
      ∂(volume : Measure (Fin n → EuclideanSpace ℝ (Fin p)))) = 1 := by
  have hwd := pi_multivariateGaussian_eq_withDensity_jointResidualLikelihood hS
  have huniv :
      (Measure.pi (fun i ↦ multivariateGaussian 0 (S i))) Set.univ = 1 :=
    measure_univ
  rw [hwd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  exact huniv

/-- `jointResidualLikelihood S` is Lebesgue integrable on `Fin n → EuclideanSpace ℝ (Fin p)` when
every $S_i$ is positive definite. -/
theorem integrable_jointResidualLikelihood {n p : ℕ}
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ i, (S i).PosDef) :
    Integrable (jointResidualLikelihood S)
      (volume : Measure (Fin n → EuclideanSpace ℝ (Fin p))) := by
  refine ⟨(measurable_jointResidualLikelihood S).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (jointResidualLikelihood_nonneg S)),
    lintegral_jointResidualLikelihood_eq_one hS]
  exact ENNReal.one_lt_top

/-- `jointResidualLikelihood S` integrates to `1` over `Fin n → EuclideanSpace ℝ (Fin p)` when
every $S_i$ is positive definite. -/
theorem integral_jointResidualLikelihood_eq_one {n p : ℕ}
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ i, (S i).PosDef) :
    (∫ r, jointResidualLikelihood S r
      ∂(volume : Measure (Fin n → EuclideanSpace ℝ (Fin p)))) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (jointResidualLikelihood_nonneg S))
    (measurable_jointResidualLikelihood S).aestronglyMeasurable,
    lintegral_jointResidualLikelihood_eq_one hS, ENNReal.toReal_one]

/-- Literal displayed summation formula $\sum_{i=1}^n ((2\pi)^p \det S_i)^{-1/2}
\exp(-\frac{1}{2} \langle r_i, S_i^{-1} r_i \rangle)$ appearing in the unnumbered display
after the residual model equation in the source preprint. -/
noncomputable def displayedSumResidualFormula {n p : ℕ}
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (r : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ i : Fin n,
    ((2 * Real.pi) ^ p * (S i).det).sqrt⁻¹ *
      Real.exp (-(1 / 2 : ℝ) * ⟪r i, (S i)⁻¹.toEuclideanLin (r i)⟫)

theorem displayedSumResidualFormula_def {n p : ℕ}
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (r : Fin n → EuclideanSpace ℝ (Fin p)) :
    displayedSumResidualFormula S r =
      ∑ i : Fin n,
        ((2 * Real.pi) ^ p * (S i).det).sqrt⁻¹ *
          Real.exp (-(1 / 2 : ℝ) * ⟪r i, (S i)⁻¹.toEuclideanLin (r i)⟫) := by
  rfl

/-- For positive-definite covariances $S_i$, `displayedSumResidualFormula S r` equals the sum
of the marginal Gaussian densities $\sum_{i=1}^n \phi_p(r_i; 0, S_i)$. -/
theorem displayedSumResidualFormula_eq_sum_pdf {n p : ℕ}
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ i, (S i).PosDef)
    (r : Fin n → EuclideanSpace ℝ (Fin p)) :
    displayedSumResidualFormula S r =
      ∑ i : Fin n, multivariateGaussianPDFReal 0 (S i) (r i) := by
  rw [displayedSumResidualFormula_def]
  exact Finset.sum_congr rfl fun i _ ↦
    (multivariateGaussianPDFReal_zero_eq_inv_sqrt (hS i) (r i)).symm

/-- For $n = 2$ time steps and positive-definite covariance matrices on a positive-dimensional
observation space `EuclideanSpace ℝ (Fin (p + 1))`, `displayedSumResidualFormula S` is not
Lebesgue integrable over `Fin 2 → EuclideanSpace ℝ (Fin (p + 1))`, so it cannot serve as a joint
probability density. -/
theorem not_integrable_displayedSumResidualFormula_fin_two {p : ℕ}
    {S : Fin 2 → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hS : ∀ i, (S i).PosDef) :
    ¬ Integrable (displayedSumResidualFormula S)
        (volume : Measure (Fin 2 → EuclideanSpace ℝ (Fin (p + 1)))) := by
  intro hInt
  let E := EuclideanSpace ℝ (Fin (p + 1))
  have hlt :
      (∫⁻ r : Fin 2 → E, ENNReal.ofReal (displayedSumResidualFormula S r) ∂volume) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (.of_forall fun r ↦ by
      rw [displayedSumResidualFormula_eq_sum_pdf hS]
      exact Finset.sum_nonneg fun i _ ↦ multivariateGaussianPDFReal_nonneg 0 (S i) (r i))).mp
      hInt.hasFiniteIntegral
  have hle : ∀ r : Fin 2 → E,
      multivariateGaussianPDF 0 (S 0) (r 0) ≤
        ENNReal.ofReal (displayedSumResidualFormula S r) := by
    intro r
    rw [congr_fun (multivariateGaussianPDF_def 0 (S 0)) (r 0),
      displayedSumResidualFormula_eq_sum_pdf hS, Fin.sum_univ_two]
    exact ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right (multivariateGaussianPDFReal_nonneg 0 (S 1) (r 1)))
  have hprod_eq : ∀ r : Fin 2 → E,
      multivariateGaussianPDF 0 (S 0) (r 0) =
        ∏ i : Fin 2, (if i = 0 then multivariateGaussianPDF 0 (S 0) (r i) else 1) := by
    intro r
    rw [Fin.prod_univ_two]
    simp
  have hmeas_fac : ∀ i : Fin 2,
      Measurable (fun x : E ↦ if i = 0 then multivariateGaussianPDF 0 (S 0) x else 1) := by
    intro i
    by_cases hi : i = 0
    · simpa [hi] using measurable_multivariateGaussianPDF 0 (S 0)
    · simp [hi, measurable_const]
  have hlint0 : (∫⁻ x : E, multivariateGaussianPDF 0 (S 0) x ∂volume) = 1 := by
    have huniv : (multivariateGaussian 0 (S 0)) Set.univ = 1 := measure_univ
    rw [multivariateGaussian_eq_withDensity (hS 0) 0, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at huniv
    exact huniv
  have hlint1 : (∫⁻ _ : E, (1 : ℝ≥0∞) ∂volume) = ⊤ := by
    rw [lintegral_one]
    have huniv_eq : (Set.univ : Set (Fin (p + 1) → ℝ)) = Set.pi Set.univ (fun _ ↦ Set.univ) := by
      ext
      simp
    have hvol_pi : (volume : Measure (Fin (p + 1) → ℝ)) Set.univ = ⊤ := by
      rw [huniv_eq, volume_pi_pi]
      simp
    rw [← (PiLp.volume_preserving_toLp (Fin (p + 1))).map_eq,
      Measure.map_apply (PiLp.volume_preserving_toLp (Fin (p + 1))).measurable MeasurableSet.univ,
      Set.preimage_univ, hvol_pi]
  have htop :
      (∫⁻ r : Fin 2 → E, multivariateGaussianPDF 0 (S 0) (r 0) ∂volume) = ⊤ := by
    simp_rw [hprod_eq]
    change (∫⁻ r : Fin 2 → E,
      ∏ i : Fin 2, (if i = 0 then multivariateGaussianPDF 0 (S 0) (r i) else 1)
        ∂Measure.pi (fun _ : Fin 2 ↦ (volume : Measure E))) = ⊤
    rw [TauCeti.lintegral_fintype_prod_eq_prod _ hmeas_fac, Fin.prod_univ_two]
    simp [hlint0, hlint1]
  have hlt' : (∫⁻ r : Fin 2 → E, multivariateGaussianPDF 0 (S 0) (r 0) ∂volume) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono hle) hlt
  rw [htop] at hlt'
  exact lt_irrefl ⊤ hlt'

/-- Concrete counterexample on $n = 2$, $p = 1$ with diagonal positive-definite observation-noise
covariance $\Gamma = \mathrm{diag}(1/2)$ and diagonal discretization-error covariances
$V_i = \mathrm{diag}(1/2)$, so that $S_i = \Gamma + V_i = 1$ is diagonal positive definite and
satisfies every standing assumption $\Gamma \preceq S_0 \preceq S_1$: the literal sum
`displayedSumResidualFormula S` differs strictly from `jointResidualLikelihood S` at $r = 0$ and
fails to be Lebesgue integrable, whereas `jointResidualLikelihood S` integrates to $1$. -/
theorem displayedSumResidualFormula_ne_jointResidualLikelihood :
    let Γ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ (1 / 2 : ℝ))
    let V_cov : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun _ ↦ Matrix.diagonal (fun _ ↦ (1 / 2 : ℝ))
    let S : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun i ↦ residualTotalCov Γ (V_cov i)
    Γ.PosDef ∧
      (∀ i, (V_cov i).PosSemidef) ∧
      (∀ i, (S i).PosDef) ∧
      Γ ≤ S 0 ∧
      S 0 ≤ S 1 ∧
      displayedSumResidualFormula S 0 ≠ jointResidualLikelihood S 0 ∧
      ¬ Integrable (displayedSumResidualFormula S)
          (volume : Measure (Fin 2 → EuclideanSpace ℝ (Fin 1))) ∧
      (∫ r, jointResidualLikelihood S r
          ∂(volume : Measure (Fin 2 → EuclideanSpace ℝ (Fin 1)))) = 1 := by
  intro Γ V_cov S
  have hΓ : Γ.PosDef := Matrix.posDef_diagonal_iff.mpr fun _ ↦ by norm_num
  have hV : ∀ i, (V_cov i).PosSemidef := fun _ ↦
    Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ by norm_num
  have hS_eq : ∀ i, S i = 1 := by
    intro i; ext j k; fin_cases j; fin_cases k
    norm_num [S, Γ, V_cov, residualTotalCov_def, Matrix.diagonal_apply, Matrix.one_apply]
  have hS : ∀ i, (S i).PosDef := fun i ↦ hS_eq i ▸ Matrix.PosDef.one
  have hle0 : Γ ≤ S 0 := le_residualTotalCov_of_posSemidef (hV 0)
  have hle1 : S 0 ≤ S 1 := le_rfl
  refine ⟨hΓ, hV, hS, hle0, hle1, ?_,
    not_integrable_displayedSumResidualFormula_fin_two hS,
    integral_jointResidualLikelihood_eq_one hS⟩
  rw [displayedSumResidualFormula_def, jointResidualLikelihood_eq_prod_inv_sqrt hS,
    Fin.sum_univ_two, Fin.prod_univ_two]
  simp only [hS_eq, Pi.zero_apply, map_zero, inner_zero_right, mul_zero, Real.exp_zero, mul_one,
    Matrix.det_one, pow_one]
  intro heq
  set c : ℝ := (2 * Real.pi).sqrt⁻¹
  have h2pi_gt_one : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hsqrt_gt_one : (1 : ℝ) < (2 * Real.pi).sqrt := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one h2pi_gt_one
  have hc_pos : 0 < c := inv_pos.mpr (zero_lt_one.trans hsqrt_gt_one)
  have hc_lt_one : c < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt_one
  nlinarith

end JointLikelihood

/-! ### 4. Improper flat-prior marginalization -/

section ImproperFlatPrior

private lemma multivariateGaussianPDFReal_sub_zero {p : ℕ}
    (m : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    multivariateGaussianPDFReal m S x = multivariateGaussianPDFReal 0 S (x - m) := by
  rw [congr_fun (multivariateGaussianPDFReal_def m S) x,
    congr_fun (multivariateGaussianPDFReal_def 0 S) (x - m), sub_zero]

private lemma multivariateGaussianPDFReal_comm {p : ℕ}
    (m : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    multivariateGaussianPDFReal m S x = multivariateGaussianPDFReal x S m := by
  rw [congr_fun (multivariateGaussianPDFReal_def m S) x,
    congr_fun (multivariateGaussianPDFReal_def x S) m]
  have hneg : m - x = -(x - m) := (neg_sub x m).symm
  rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]

private lemma continuous_multivariateGaussianPDFReal_fin {p : ℕ}
    (m : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    Continuous (multivariateGaussianPDFReal m S) := by
  rw [multivariateGaussianPDFReal_def]
  fun_prop

private lemma norm_multivariateGaussianPDFReal_le_of_posDef {p : ℕ}
    (m : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin p)) :
    ‖multivariateGaussianPDFReal m S x‖ ≤
      (2 * Real.pi) ^ (-(Fintype.card (Fin p) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
  rw [Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg m S x),
    congr_fun (multivariateGaussianPDFReal_def m S) x]
  have hconst :
      0 ≤ (2 * Real.pi) ^ (-(Fintype.card (Fin p) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
    have hdet : 0 < S.det := hS.det_pos
    positivity
  have hquad : 0 ≤ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := by
    set z : EuclideanSpace ℝ (Fin p) := x - m
    have hSinv : S⁻¹.PosSemidef := hS.inv.posSemidef
    have happly : (S⁻¹.toEuclideanLin z).ofLp = S⁻¹.mulVec z.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) S⁻¹ z
    have hinner : ⟪z, S⁻¹.toEuclideanLin z⟫ = star z.ofLp ⬝ᵥ S⁻¹.mulVec z.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, happly, star_trivial, dotProduct_comm]
    rw [hinner]
    exact hSinv.dotProduct_mulVec_nonneg z.ofLp
  have hexp : Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  exact mul_le_of_le_one_right hconst hexp

private lemma integrable_multivariateGaussianPDFReal_of_posDef {p : ℕ}
    (m : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    Integrable (multivariateGaussianPDFReal m S)
      (volume : Measure (EuclideanSpace ℝ (Fin p))) := by
  refine ⟨(measurable_multivariateGaussianPDFReal m S).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (multivariateGaussianPDFReal_nonneg m S))]
  have huniv : (multivariateGaussian m S) Set.univ = 1 := measure_univ
  rw [multivariateGaussian_eq_withDensity hS m, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at huniv
  have hpdf :
      (fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal m S x)) =
        multivariateGaussianPDF m S :=
    (multivariateGaussianPDF_def m S).symm
  rw [hpdf, huniv]
  exact ENNReal.one_lt_top

private lemma convolution_multivariateGaussianPDFReal_eq {p : ℕ}
    {Γ V_i : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef) (hV : V_i.PosDef)
    (y_i : EuclideanSpace ℝ (Fin p)) :
    ConvolutionExists (multivariateGaussianPDFReal y_i V_i)
        (multivariateGaussianPDFReal 0 Γ) (ContinuousLinearMap.mul ℝ ℝ) volume ∧
      (multivariateGaussianPDFReal y_i V_i ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        multivariateGaussianPDFReal 0 Γ) =
        multivariateGaussianPDFReal y_i (Γ + V_i) := by
  let f := multivariateGaussianPDFReal y_i V_i
  let g := multivariateGaussianPDFReal 0 Γ
  let C : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin p) : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2)
  have hf_int : Integrable f volume :=
    integrable_multivariateGaussianPDFReal_of_posDef y_i hV
  have hg_cont : Continuous g := continuous_multivariateGaussianPDFReal_fin 0 Γ
  have hg_bound : ∀ x, ‖g x‖ ≤ C :=
    norm_multivariateGaussianPDFReal_le_of_posDef 0 hΓ
  have hconv : ConvolutionExists f g (ContinuousLinearMap.mul ℝ ℝ) volume :=
    convolutionExists_of_integrable_of_ae_norm_le (ContinuousLinearMap.mul ℝ ℝ) hf_int
      hg_cont.aestronglyMeasurable (.of_forall hg_bound)
  have hconv_cont : Continuous (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) :=
    BddAbove.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℝ)
      ⟨C, Set.forall_mem_range.mpr hg_bound⟩ hf_int hg_cont
  have hf0 : 0 ≤ f := multivariateGaussianPDFReal_nonneg y_i V_i
  have hg0 : 0 ≤ g := multivariateGaussianPDFReal_nonneg 0 Γ
  have hmeas_conv :
      volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∗
          volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) =
        volume.withDensity (fun x ↦
          ENNReal.ofReal ((f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x)) :=
    conv_withDensity_ofReal_eq_withDensity_convolution
      (measurable_multivariateGaussianPDFReal y_i V_i)
      (measurable_multivariateGaussianPDFReal 0 Γ) hf0 hg0 (.of_forall hconv)
  have hsum_posDef : (Γ + V_i).PosDef := hΓ.add hV
  have hwd_eq :
      volume.withDensity (fun x ↦
          ENNReal.ofReal ((f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x)) =
        volume.withDensity (fun x ↦
          ENNReal.ofReal (multivariateGaussianPDFReal y_i (Γ + V_i) x)) := by
    rw [← hmeas_conv]
    have hpdf_f : (fun x ↦ ENNReal.ofReal (f x)) = multivariateGaussianPDF y_i V_i :=
      (multivariateGaussianPDF_def y_i V_i).symm
    have hpdf_g : (fun x ↦ ENNReal.ofReal (g x)) = multivariateGaussianPDF 0 Γ :=
      (multivariateGaussianPDF_def 0 Γ).symm
    have hpdf_sum :
        (fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal y_i (Γ + V_i) x)) =
          multivariateGaussianPDF y_i (Γ + V_i) :=
      (multivariateGaussianPDF_def y_i (Γ + V_i)).symm
    rw [hpdf_f, hpdf_g, hpdf_sum,
      ← multivariateGaussian_eq_withDensity hV y_i,
      ← multivariateGaussian_eq_withDensity hΓ 0,
      multivariateGaussian_conv_multivariateGaussian y_i 0 hV.posSemidef hΓ.posSemidef,
      add_zero, add_comm V_i Γ,
      multivariateGaussian_eq_withDensity hsum_posDef y_i]
  refine ⟨hconv, ?_⟩
  refine continuous_eq_of_withDensity_ofReal_eq hconv_cont
    (continuous_multivariateGaussianPDFReal_fin y_i (Γ + V_i))
    (fun x ↦ ?_) (multivariateGaussianPDFReal_nonneg y_i (Γ + V_i)) hwd_eq
  rw [convolution_def]
  exact integral_nonneg fun θ ↦ mul_nonneg (hf0 θ) (hg0 (x - θ))

/-- Integrability of the joint observation-and-approximation Gaussian likelihood
$\theta \mapsto \phi_p(v_i; \theta, \Gamma) \phi_p(y_i; \theta, V_i)$ against the improper flat
prior density $1$ on `EuclideanSpace ℝ (Fin p)` for positive-definite $\Gamma$ and $V_i$. -/
theorem integrable_improper_flat_prior_multivariateGaussian {p : ℕ}
    {Γ V_i : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef) (hV : V_i.PosDef)
    (v_i y_i : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun θ : EuclideanSpace ℝ (Fin p) ↦
      multivariateGaussianPDFReal θ Γ v_i * multivariateGaussianPDFReal θ V_i y_i) volume := by
  have hconv := ((convolution_multivariateGaussianPDFReal_eq hΓ hV y_i).1 v_i).integrable
  refine hconv.congr (.of_forall fun θ ↦ ?_)
  simp only [ContinuousLinearMap.mul_apply']
  rw [multivariateGaussianPDFReal_comm y_i V_i θ,
    ← multivariateGaussianPDFReal_sub_zero θ Γ v_i, mul_comm]

/-- Improper flat-prior marginalization: integrating out the unknown mapped ODE state
$\theta = \mathcal{O}(x(t_i))$ with flat prior weight $1$ from the joint Gaussian likelihood of
$(v_i, y_i)$ yields the exact centered Gaussian residual density with covariance $\Gamma + V_i$
evaluated at $v_i - y_i$. -/
theorem integral_improper_flat_prior_multivariateGaussian {p : ℕ}
    {Γ V_i : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef) (hV : V_i.PosDef)
    (v_i y_i : EuclideanSpace ℝ (Fin p)) :
    (∫ θ : EuclideanSpace ℝ (Fin p),
      multivariateGaussianPDFReal θ Γ v_i * multivariateGaussianPDFReal θ V_i y_i) =
      multivariateGaussianPDFReal 0 (Γ + V_i) (v_i - y_i) := by
  have h := congr_fun (convolution_multivariateGaussianPDFReal_eq hΓ hV y_i).2 v_i
  rw [convolution_def] at h
  rw [← multivariateGaussianPDFReal_sub_zero y_i (Γ + V_i) v_i, ← h]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  simp only [ContinuousLinearMap.mul_apply']
  rw [multivariateGaussianPDFReal_comm y_i V_i θ,
    ← multivariateGaussianPDFReal_sub_zero θ Γ v_i, mul_comm]

end ImproperFlatPrior

/-! ### 5. Diagonal covariance Loewner monotonicity reduction and non-vacuity witness -/

section DiagonalLoewner

/-- For real diagonal matrices on `Fin p`, positive semidefiniteness of the difference
$\mathrm{diag}(d_2) - \mathrm{diag}(d_1)$ is equivalent to entrywise dominance $d_1 \le d_2$. -/
theorem posSemidef_diagonal_sub_diagonal_iff {p : ℕ} {d₁ d₂ : Fin p → ℝ} :
    (Matrix.diagonal d₂ - Matrix.diagonal d₁).PosSemidef ↔ ∀ k : Fin p, d₁ k ≤ d₂ k := by
  have hsub : Matrix.diagonal d₂ - Matrix.diagonal d₁ = Matrix.diagonal (d₂ - d₁) := by
    ext j k
    by_cases h : j = k <;> simp [Matrix.diagonal, h]
  rw [hsub, Matrix.posSemidef_diagonal_iff]
  simp only [Pi.sub_apply, sub_nonneg]

/-- Under the Loewner partial order, $\mathrm{diag}(d_1) \preceq \mathrm{diag}(d_2)$ holds if and
only if $d_{1,k} \le d_{2,k}$ for every coordinate $k$. -/
theorem diagonal_le_diagonal_iff {p : ℕ} {d₁ d₂ : Fin p → ℝ} :
    Matrix.diagonal d₁ ≤ Matrix.diagonal d₂ ↔ ∀ k : Fin p, d₁ k ≤ d₂ k :=
  Matrix.le_iff.trans posSemidef_diagonal_sub_diagonal_iff

/-- A real diagonal matrix on `Fin p` is positive definite if and only if every diagonal entry is
strictly positive. -/
theorem posDef_diagonal_fin_iff {p : ℕ} {d : Fin p → ℝ} :
    (Matrix.diagonal d).PosDef ↔ ∀ k : Fin p, 0 < d k :=
  Matrix.posDef_diagonal_iff

/-- For diagonal covariances $\Gamma = \mathrm{diag}(\gamma)$ and
$\Sigma_i = \mathrm{diag}(\sigma_i)$ over $n \ge 1$ time points, the Loewner chain
$\Gamma \preceq \Sigma_0$ and $\Sigma_i \preceq \Sigma_j$ ($i \le j$) reduces to coordinatewise
initial dominance $\gamma_k \le \sigma_{0,k}$ and monotonicity $i \le j \implies
\sigma_{i,k} \le \sigma_{j,k}$. -/
theorem posSemidef_diagonal_chain_iff_monotone {n p : ℕ} [NeZero n]
    (γDiag : Fin p → ℝ) (σDiag : Fin n → Fin p → ℝ) :
    ((Matrix.diagonal (σDiag 0) - Matrix.diagonal γDiag).PosSemidef ∧
      ∀ i j : Fin n, i ≤ j →
        (Matrix.diagonal (σDiag j) - Matrix.diagonal (σDiag i)).PosSemidef) ↔
      ∀ k : Fin p, γDiag k ≤ σDiag 0 k ∧ Monotone (fun i ↦ σDiag i k) := by
  simp only [posSemidef_diagonal_sub_diagonal_iff, Monotone]
  constructor
  · rintro ⟨h0, hmono⟩ k
    exact ⟨h0 k, fun i j hij ↦ hmono i j hij k⟩
  · intro h
    exact ⟨fun k ↦ (h k).1, fun i j hij k ↦ (h k).2 hij⟩

/-- Equivalent formulation of `posSemidef_diagonal_chain_iff_monotone` recording dominance
$\gamma_k \le \sigma_{i,k}$ at every time index $i$ alongside coordinatewise monotonicity. -/
theorem posSemidef_diagonal_chain_iff_forall_le_and_monotone {n p : ℕ} [NeZero n]
    (γDiag : Fin p → ℝ) (σDiag : Fin n → Fin p → ℝ) :
    ((Matrix.diagonal (σDiag 0) - Matrix.diagonal γDiag).PosSemidef ∧
      ∀ i j : Fin n, i ≤ j →
        (Matrix.diagonal (σDiag j) - Matrix.diagonal (σDiag i)).PosSemidef) ↔
      ∀ k : Fin p, (∀ i : Fin n, γDiag k ≤ σDiag i k) ∧ Monotone (fun i ↦ σDiag i k) := by
  rw [posSemidef_diagonal_chain_iff_monotone]
  refine forall_congr' fun k ↦ ?_
  constructor
  · rintro ⟨h0, hmono⟩
    exact ⟨fun i ↦ h0.trans (hmono (Fin.zero_le i)), hmono⟩
  · rintro ⟨hall, hmono⟩
    exact ⟨hall 0, hmono⟩

/-- Loewner-order formulation of the diagonal covariance monotonicity chain
$\Gamma \preceq \Sigma_0$ and `Monotone (fun i ↦ Σ i)`. -/
theorem diagonal_loewner_chain_iff_monotone {n p : ℕ} [NeZero n]
    (γDiag : Fin p → ℝ) (σDiag : Fin n → Fin p → ℝ) :
    (Matrix.diagonal γDiag ≤ Matrix.diagonal (σDiag 0) ∧
      Monotone (fun i ↦ Matrix.diagonal (σDiag i))) ↔
      ∀ k : Fin p, γDiag k ≤ σDiag 0 k ∧ Monotone (fun i ↦ σDiag i k) := by
  simp only [Matrix.le_iff, Monotone]
  exact posSemidef_diagonal_chain_iff_monotone γDiag σDiag

/-- Strict positivity of the noise variances $\gamma_k > 0$ propagates along a diagonal Loewner
chain to guarantee positive definiteness of every total covariance matrix
$\mathrm{diag}(\sigma_i)$. -/
theorem posDef_diagonal_of_posSemidef_chain {n p : ℕ} [NeZero n]
    {γDiag : Fin p → ℝ} {σDiag : Fin n → Fin p → ℝ}
    (hγ : ∀ k : Fin p, 0 < γDiag k)
    (h0 : (Matrix.diagonal (σDiag 0) - Matrix.diagonal γDiag).PosSemidef)
    (hmono : ∀ i j : Fin n, i ≤ j →
      (Matrix.diagonal (σDiag j) - Matrix.diagonal (σDiag i)).PosSemidef)
    (i : Fin n) :
    (Matrix.diagonal (σDiag i)).PosDef := by
  have hall :=
    (posSemidef_diagonal_chain_iff_forall_le_and_monotone γDiag σDiag).mp ⟨h0, hmono⟩
  exact Matrix.posDef_diagonal_iff.mpr fun k ↦ lt_of_lt_of_le (hγ k) ((hall k).1 i)

end DiagonalLoewner

/-- Intended-domain non-vacuity witness on $n = 3$ unevenly spaced observation times and $p = 2$
observed state coordinates: instantiates a genuine linear autonomous ODE trajectory on
`EuclideanSpace ℝ (Fin 2)`, strictly increasing unevenly spaced observation times, mutually
independent Gaussian observation noises and monotonically accumulating diagonal discretization
errors, positive-definite Loewner-monotone residual covariances, and the exact joint residual
product law weighted by `jointResidualLikelihood`. -/
theorem exists_autonomousODE_observation_residual_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2))
      (x : ℝ → EuclideanSpace ℝ (Fin 2))
      (t : Fin 3 → ℝ)
      (obsOp : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (γDiag : Fin 2 → ℝ)
      (vDiag σDiag : Fin 3 → Fin 2 → ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (v e err xApprox : Fin 3 → Ω → EuclideanSpace ℝ (Fin 2)),
      x₀ ≠ 0 ∧
      IsAutonomousODESolution f 0 x₀ x ∧
      IsObservationTimeGrid 0 t ∧
      t 1 - t 0 ≠ t 2 - t 1 ∧
      IsProbabilityMeasure P ∧
      (∀ k : Fin 2, 0 < γDiag k) ∧
      (∀ i : Fin 3, (Matrix.diagonal (σDiag i)).PosDef) ∧
      (Matrix.diagonal (σDiag 0) - Matrix.diagonal γDiag).PosSemidef ∧
      (∀ i j : Fin 3, i ≤ j →
        (Matrix.diagonal (σDiag j) - Matrix.diagonal (σDiag i)).PosSemidef) ∧
      iIndepFun (Sum.elim e err) P ∧
      (∀ i : Fin 3, HasLaw (e i) (multivariateGaussian 0 (Matrix.diagonal γDiag)) P) ∧
      (∀ i : Fin 3, HasLaw (err i) (multivariateGaussian 0 (Matrix.diagonal (vDiag i))) P) ∧
      (∀ i ω, v i ω = noisyObservation obsOp x t (fun j ↦ e j ω) i) ∧
      (∀ i ω, err i ω = obsDiscretizationError obsOp x t (fun j ↦ xApprox j ω) i) ∧
      HasLaw (fun ω i ↦ obsResidual (fun j ↦ v j ω) obsOp (fun j ↦ xApprox j ω) i)
        ((volume : Measure (Fin 3 → EuclideanSpace ℝ (Fin 2))).withDensity
          (fun r ↦ ENNReal.ofReal
            (jointResidualLikelihood (fun i ↦ Matrix.diagonal (σDiag i)) r))) P := by
  let V := EuclideanSpace ℝ (Fin 2)
  let f : V → V := fun u ↦ (-1 : ℝ) • u
  let x₀ : V := WithLp.toLp 2 ![1, 2]
  let x : ℝ → V := fun s ↦ Real.exp ((-1 : ℝ) * (s - 0)) • x₀
  let t : Fin 3 → ℝ := ![1, 2, 4]
  let obsOp : V → V := id
  let γDiag : Fin 2 → ℝ := ![1 / 2, 1]
  let vDiag : Fin 3 → Fin 2 → ℝ := fun i _ ↦ ((i : ℝ) + 1) * (1 / 2 : ℝ)
  let σDiag : Fin 3 → Fin 2 → ℝ := fun i k ↦ γDiag k + vDiag i k
  let Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal γDiag
  let V_cov : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ Matrix.diagonal (vDiag i)
  let μ_all : Fin 3 ⊕ Fin 3 → Measure V :=
    Sum.elim (fun _ ↦ multivariateGaussian 0 Γ) (fun i ↦ multivariateGaussian 0 (V_cov i))
  let Ω := (Fin 3 ⊕ Fin 3) → V
  let P : Measure Ω := Measure.pi μ_all
  let e : Fin 3 → Ω → V := fun i ω ↦ ω (Sum.inl i)
  let err : Fin 3 → Ω → V := fun i ω ↦ ω (Sum.inr i)
  let v : Fin 3 → Ω → V := fun i ω ↦ x (t i) + e i ω
  let xApprox : Fin 3 → Ω → V := fun i ω ↦ x (t i) - err i ω
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have hval := congrArg (fun u : V ↦ u.ofLp 0) h0
    norm_num [x₀] at hval
  have hode : IsAutonomousODESolution f 0 x₀ x :=
    isAutonomousODESolution_exp_smul (-1 : ℝ) 0 x₀
  have hgrid : IsObservationTimeGrid 0 t := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> norm_num [t]
    · fin_cases i <;> fin_cases j <;> revert hij <;> norm_num [t]
  have huneven : t 1 - t 0 ≠ t 2 - t 1 := by norm_num [t]
  have hγ_pos : ∀ k : Fin 2, 0 < γDiag k := fun k ↦ by fin_cases k <;> norm_num [γDiag]
  have hv_nonneg : ∀ i : Fin 3, ∀ k : Fin 2, 0 ≤ vDiag i k := fun i _ ↦ by
    dsimp only [vDiag]
    positivity
  have h0_psd : (Matrix.diagonal (σDiag 0) - Matrix.diagonal γDiag).PosSemidef := by
    rw [posSemidef_diagonal_sub_diagonal_iff]
    intro k
    dsimp only [σDiag]
    linarith [hv_nonneg 0 k]
  have hmono_psd : ∀ i j : Fin 3, i ≤ j →
      (Matrix.diagonal (σDiag j) - Matrix.diagonal (σDiag i)).PosSemidef := by
    intro i j hij
    rw [posSemidef_diagonal_sub_diagonal_iff]
    intro k
    dsimp only [σDiag, vDiag]
    have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    linarith
  have hσ_pd : ∀ i : Fin 3, (Matrix.diagonal (σDiag i)).PosDef :=
    posDef_diagonal_of_posSemidef_chain hγ_pos h0_psd hmono_psd
  have hμ_all_prob : ∀ s : Fin 3 ⊕ Fin 3, IsProbabilityMeasure (μ_all s) :=
    fun s ↦ by cases s <;> dsimp only [μ_all, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have hindep : iIndepFun (Sum.elim e err) P := by
    have hpi : iIndepFun (fun (s : Fin 3 ⊕ Fin 3) (ω : Ω) ↦ ω s) P :=
      iIndepFun_pi (X := fun _ ↦ (id : V → V)) fun _ ↦ aemeasurable_id
    exact hpi.congr fun s ↦ by cases s <;> rfl
  have he_law : ∀ i : Fin 3, HasLaw (e i) (multivariateGaussian 0 Γ) P :=
    fun i ↦ (measurePreserving_eval μ_all (Sum.inl i)).hasLaw
  have herr_law : ∀ i : Fin 3, HasLaw (err i) (multivariateGaussian 0 (V_cov i)) P :=
    fun i ↦ (measurePreserving_eval μ_all (Sum.inr i)).hasLaw
  have hΓ_psd : Γ.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun k ↦ (hγ_pos k).le
  have hV_psd : ∀ i : Fin 3, (V_cov i).PosSemidef :=
    fun i ↦ Matrix.posSemidef_diagonal_iff.mpr (hv_nonneg i)
  have hres_law : HasLaw (fun ω i ↦ v i ω - obsOp (xApprox i ω))
      (Measure.pi fun i ↦ multivariateGaussian 0 (Γ + V_cov i)) P :=
    hasLaw_pi_obsResidual (obsOp := obsOp) (x := x) (t := t) hindep he_law herr_law hΓ_psd hV_psd
      (fun _ _ ↦ rfl) (fun i ω ↦ by simp [obsOp, xApprox])
  have hsum_diag : ∀ i : Fin 3, Γ + V_cov i = Matrix.diagonal (σDiag i) := by
    intro i
    rw [← Matrix.diagonal_add]
  refine ⟨f, x₀, x, t, obsOp, γDiag, vDiag, σDiag, Ω, inferInstance, P, v, e, err, xApprox,
    hx₀_ne, hode, hgrid, huneven, inferInstance, hγ_pos, hσ_pd, h0_psd, hmono_psd,
    hindep, he_law, herr_law, (fun _ _ ↦ rfl),
    (fun i ω ↦ by simp [obsDiscretizationError_apply, obsOp, xApprox]), ?_⟩
  simp_rw [hsum_diag] at hres_law
  rw [pi_multivariateGaussian_eq_withDensity_jointResidualLikelihood hσ_pd] at hres_law
  exact hres_law

end Papers.arxiv_2411_08338
