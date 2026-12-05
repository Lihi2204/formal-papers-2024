module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Le,
   "Generative Modeling with Diffusion", arXiv:2412.10948 (v1),
   https://arxiv.org/abs/2412.10948. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.10948/README.md.
-/

public import «Papers».arxiv_2412_10948.ReverseDiffusion
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Affine

import PaperLib.Optimization.NonlinearProgramming.MeritFunction

/-!
# Diffusion Model Parameterizations, MSE Training, and Reverse Generation

This module formalizes Section 3 (`\label{training_section}`) of Justin Le,
*"Generative Modeling with Diffusion"*, `arXiv:2412.10948v1`, covering alternative posterior-mean
parameterizations, forward trajectory simulation and mean-square error (MSE) training
(Algorithm 1), and reverse diffusion sample generation (Algorithm 2).

## Main declarations

* **Section 3.1 (Noise Inversion and Mean Parameterizations)**:
  * `Papers.«arxiv-2412.10948».reconstructX0FromNoise`, `reconstructX0FromNoise_def`,
    `reconstructX0FromNoise_apply`, `reconstructX0FromNoise_forward_eq`.
  * `Papers.«arxiv-2412.10948».exactNoiseTarget`, `exactNoiseTarget_def`,
    `exactNoiseTarget_apply`, `exactNoiseTarget_forward_eq`,
    `exactNoiseTarget_reconstructX0FromNoise`, `reconstructX0FromNoise_exactNoiseTarget`.
  * `Papers.«arxiv-2412.10948».predictedMeanFromX0`, `predictedMeanFromX0_def`,
    `predictedMeanFromX0_apply`, `predictedMeanFromX0_zero`.
  * `Papers.«arxiv-2412.10948».predictedMeanFromNoise`, `predictedMeanFromNoise_def`,
    `predictedMeanFromNoise_apply`, `reversePosteriorMean_eq_predictedMeanFromNoise`,
    `predictedMeanFromX0_eq_predictedMeanFromNoise`,
    `norm_reversePosteriorMean_sub_predictedMeanFromNoise`,
    `dist_reversePosteriorMean_predictedMeanFromNoise`, `hasLaw_exactNoiseTarget_forward`.
* **Section 3.2 (Forward Trajectory, MSE Loss, and Algorithm 1)**:
  * `Papers.«arxiv-2412.10948».forwardTrajectory`, `forwardTrajectory_def`,
    `forwardTrajectory_zero`, `forwardTrajectory_succ`, `forwardTrajectory_eq_gamma_add_noise`,
    `exactNoiseTarget_forwardTrajectory`, `forwardTrajectory_eq_forwardChainMulti`,
    `hasLaw_forwardTrajectory`, `condDistrib_forwardTrajectory_reverse`.
  * `Papers.«arxiv-2412.10948».diffusionMSELoss`, `diffusionMSELoss_def`,
    `diffusionMSELoss_apply`, `diffusionMSELoss_nonneg`, `diffusionMSELoss_eq_zero_iff`,
    `hasFDerivAt_diffusionMSELoss`, `differentiableAt_diffusionMSELoss`,
    `hasGradientAt_diffusionMSELoss`, `gradient_diffusionMSELoss`.
  * `Papers.«arxiv-2412.10948».gradientDescentStep`, `gradientDescentStep_def`,
    `gradientDescentStep_apply`, `hasDerivAt_gradientDescentStep_ray`,
    `gradientDescentStep_loss_le`.
* **Section 3.3 (Reverse Diffusion Generation and Algorithm 2)**:
  * `Papers.«arxiv-2412.10948».reverseGeneratingStep`, `reverseGeneratingStep_def`,
    `reverseGeneratingStep_apply`, `hasLaw_reverseGeneratingStep`.
  * `Papers.«arxiv-2412.10948».reverseTrajectory`, `reverseTrajectory_def`,
    `reverseTrajectory_numSteps`, `reverseTrajectory_step`, `reverseTrajectory_exact_oracle_mean`,
    `reverseTrajectory_zero_of_one_step`, `reverseTrajectory_zero_exact_noise`,
    `example_training_and_generation_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.10948v1`):
* Section 3.1 (`\eqref{x_0_with_eps}`, `\eqref{mu_with_eps}`, `\eqref{mu_theta_with_x0}`,
  `\eqref{mu_theta_with_eps}`): noise inversion and equivalent posterior-mean parameterizations.
* Section 3.2 (`\label{sec:train}`, Algorithm 1 `\label{training_algo}`, `\eqref{eps_0_exact}`,
  `\eqref{MSE}`): discrete forward trajectory simulation, exact cumulative noise targets, MSE
  objective, and gradient descent step.
* Section 3.3 (`\label{sec:generate}`, Algorithm 2 `\label{generating_algo}`): reverse diffusion
  sampling recursion, oracle reconstruction at $n = 0$, and Gaussian step law.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace Gradient NNReal

namespace Papers.arxiv_2412_10948

/-! ### Section 3.1: Noise Inversion and Equivalent Mean Parameterizations -/

section MeanParameterizations

variable {E : Type*}

/-- Signal reconstruction $x_0 = \gamma_m^{-1}(x_m - \beta_m \varepsilon_0)$ from state $x_m$ and
cumulative noise $\varepsilon_0$ at discrete step $m$. -/
def reconstructX0FromNoise [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (m : ℕ) (x_m eps₀ : E) : E :=
  (G.gamma m)⁻¹ • (x_m - G.beta m • eps₀)

/-- Definitional function equality for `reconstructX0FromNoise`. -/
theorem reconstructX0FromNoise_def [AddCommGroup E] [Module ℝ E] (G : TimeGrid) :
    reconstructX0FromNoise (E := E) G =
      fun m x_m eps₀ ↦ (G.gamma m)⁻¹ • (x_m - G.beta m • eps₀) := rfl

/-- Pointwise evaluation of `reconstructX0FromNoise`. -/
@[simp, grind =]
theorem reconstructX0FromNoise_apply [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (m : ℕ) (x_m eps₀ : E) :
    reconstructX0FromNoise G m x_m eps₀ = (G.gamma m)⁻¹ • (x_m - G.beta m • eps₀) := rfl

/-- Exact recovery of $x_0$ from the forward relation $x_m = \gamma_m x_0 + \beta_m \varepsilon_0$
at every step $m$. -/
theorem reconstructX0FromNoise_forward_eq [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (m : ℕ) {x_m x₀ eps₀ : E}
    (hx : x_m = G.gamma m • x₀ + G.beta m • eps₀) :
    reconstructX0FromNoise G m x_m eps₀ = x₀ := by
  have hγ : G.gamma m ≠ 0 := (G.gamma_pos m).ne'
  rw [reconstructX0FromNoise_apply, hx, add_sub_cancel_right, inv_smul_smul₀ hγ]

/-- Exact cumulative noise target $\varepsilon_0 = \beta_m^{-1}(x_m - \gamma_m x_0)$ solving
$x_m = \gamma_m x_0 + \beta_m \varepsilon_0$ for $\varepsilon_0$ at step $m$. -/
def exactNoiseTarget [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (m : ℕ) (x_m x₀ : E) : E :=
  (G.beta m)⁻¹ • (x_m - G.gamma m • x₀)

/-- Definitional function equality for `exactNoiseTarget`. -/
theorem exactNoiseTarget_def [AddCommGroup E] [Module ℝ E] (G : TimeGrid) :
    exactNoiseTarget (E := E) G =
      fun m x_m x₀ ↦ (G.beta m)⁻¹ • (x_m - G.gamma m • x₀) := rfl

/-- Pointwise evaluation of `exactNoiseTarget`. -/
@[simp, grind =]
theorem exactNoiseTarget_apply [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (m : ℕ) (x_m x₀ : E) :
    exactNoiseTarget G m x_m x₀ = (G.beta m)⁻¹ • (x_m - G.gamma m • x₀) := rfl

/-- Exact recovery of $\varepsilon_0$ from $x_m = \gamma_m x_0 + \beta_m \varepsilon_0$ when
$1 \le m \le N$. -/
theorem exactNoiseTarget_forward_eq [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) {m : ℕ} (hm₀ : 0 < m) (hm : m ≤ G.numSteps) {x_m x₀ eps₀ : E}
    (hx : x_m = G.gamma m • x₀ + G.beta m • eps₀) :
    exactNoiseTarget G m x_m x₀ = eps₀ := by
  have hβ : G.beta m ≠ 0 := (G.beta_pos hm₀ hm).ne'
  rw [exactNoiseTarget_apply, hx, add_sub_cancel_left, inv_smul_smul₀ hβ]

/-- Mutual inversion: solving for the exact noise target of a reconstructed signal recovers the
input noise $\varepsilon_0$ when $1 \le m \le N$. -/
theorem exactNoiseTarget_reconstructX0FromNoise [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) {m : ℕ} (hm₀ : 0 < m) (hm : m ≤ G.numSteps) (x_m eps₀ : E) :
    exactNoiseTarget G m x_m (reconstructX0FromNoise G m x_m eps₀) = eps₀ := by
  have hγ : G.gamma m ≠ 0 := (G.gamma_pos m).ne'
  have hβ : G.beta m ≠ 0 := (G.beta_pos hm₀ hm).ne'
  rw [reconstructX0FromNoise_apply, exactNoiseTarget_apply, smul_inv_smul₀ hγ, sub_sub_cancel,
    inv_smul_smul₀ hβ]

/-- Mutual inversion: reconstructing $x_0$ from the exact noise target recovers $x_0$ when
$1 \le m \le N$. -/
theorem reconstructX0FromNoise_exactNoiseTarget [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) {m : ℕ} (hm₀ : 0 < m) (hm : m ≤ G.numSteps) (x_m x₀ : E) :
    reconstructX0FromNoise G m x_m (exactNoiseTarget G m x_m x₀) = x₀ := by
  have hγ : G.gamma m ≠ 0 := (G.gamma_pos m).ne'
  have hβ : G.beta m ≠ 0 := (G.beta_pos hm₀ hm).ne'
  rw [exactNoiseTarget_apply, reconstructX0FromNoise_apply, smul_inv_smul₀ hβ, sub_sub_cancel,
    inv_smul_smul₀ hγ]

/-- Model-predicted reverse posterior mean via initial-state prediction $(\hat{x}_0)_\theta$
(Method 2). -/
def predictedMeanFromX0 [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) (x_next x0_hat : E) : E :=
  reversePosteriorMean G n hn x_next x0_hat

/-- Definitional function equality for `predictedMeanFromX0`. -/
theorem predictedMeanFromX0_def [AddCommGroup E] [Module ℝ E] (G : TimeGrid) :
    predictedMeanFromX0 (E := E) G = reversePosteriorMean (E := E) G := rfl

/-- Pointwise evaluation of `predictedMeanFromX0`. -/
@[simp, grind =]
theorem predictedMeanFromX0_apply [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) (x_next x0_hat : E) :
    predictedMeanFromX0 G n hn x_next x0_hat =
      reversePosteriorMean G n hn x_next x0_hat := rfl

/-- At $n = 0$, Method 2 returns the predicted initial state $(\hat{x}_0)_\theta$. -/
theorem predictedMeanFromX0_zero [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (hn : 0 < G.numSteps) (x_next x0_hat : E) :
    predictedMeanFromX0 G 0 hn x_next x0_hat = x0_hat :=
  reversePosteriorMean_zero G hn x_next x0_hat

/-- Model-predicted reverse posterior mean via cumulative noise prediction $\varepsilon_\theta$
(Method 3):
$\hat{\mu}_\theta(x_{n+1}, t_{n+1}) = \gamma(\Delta t_{n+1})^{-1}(x_{n+1} -
\frac{\beta(\Delta t_{n+1})^2}{\beta_{n+1}} \varepsilon_\theta)$. -/
def predictedMeanFromNoise [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) (x_next eps_hat : E) : E :=
  (G.stepGamma n hn)⁻¹ • (x_next - (G.stepBeta n hn ^ 2 / G.beta (n + 1)) • eps_hat)

/-- Definitional function equality for `predictedMeanFromNoise`. -/
theorem predictedMeanFromNoise_def [AddCommGroup E] [Module ℝ E] (G : TimeGrid) :
    predictedMeanFromNoise (E := E) G = fun n hn x_next eps_hat ↦
      (G.stepGamma n hn)⁻¹ • (x_next - (G.stepBeta n hn ^ 2 / G.beta (n + 1)) • eps_hat) := rfl

/-- Pointwise evaluation of `predictedMeanFromNoise`. -/
@[simp, grind =]
theorem predictedMeanFromNoise_apply [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) (x_next eps_hat : E) :
    predictedMeanFromNoise G n hn x_next eps_hat =
      (G.stepGamma n hn)⁻¹ • (x_next - (G.stepBeta n hn ^ 2 / G.beta (n + 1)) • eps_hat) := rfl

/-- Algebraic equivalence of Method 2 (`predictedMeanFromX0`) and Method 3
(`predictedMeanFromNoise`) under the change of variables
$(\hat{x}_0)_\theta = \gamma_{n+1}^{-1}(x_{n+1} - \beta_{n+1}\varepsilon_\theta)$. -/
theorem predictedMeanFromX0_eq_predictedMeanFromNoise [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) (x_next eps_hat : E) :
    predictedMeanFromX0 G n hn x_next (reconstructX0FromNoise G (n + 1) x_next eps_hat) =
      predictedMeanFromNoise G n hn x_next eps_hat := by
  rw [predictedMeanFromX0_apply, reversePosteriorMean_apply, reconstructX0FromNoise_apply,
    predictedMeanFromNoise_apply]
  have hγs : G.stepGamma n hn ≠ 0 := (G.stepGamma_pos n hn).ne'
  have hγn : G.gamma n ≠ 0 := (G.gamma_pos n).ne'
  have hβ1 : G.beta (n + 1) ≠ 0 := (G.beta_pos (Nat.succ_pos n) (Nat.succ_le_of_lt hn)).ne'
  have hγsucc : G.gamma (n + 1) = G.gamma n * G.stepGamma n hn := G.gamma_succ hn
  have hβsucc : G.beta n ^ 2 * G.stepGamma n hn ^ 2 + G.stepBeta n hn ^ 2 = G.beta (n + 1) ^ 2 :=
    G.beta_sq_succ hn
  have hc1 : G.stepGamma n hn * G.beta n ^ 2 / G.beta (n + 1) ^ 2 +
      G.gamma n * G.stepBeta n hn ^ 2 / G.beta (n + 1) ^ 2 * (G.gamma (n + 1))⁻¹ =
      (G.stepGamma n hn)⁻¹ := by
    rw [hγsucc]
    field_simp [hγs, hγn, hβ1]
    linarith [hβsucc]
  have hc2 : G.gamma n * G.stepBeta n hn ^ 2 / G.beta (n + 1) ^ 2 *
      ((G.gamma (n + 1))⁻¹ * G.beta (n + 1)) =
      (G.stepGamma n hn)⁻¹ * (G.stepBeta n hn ^ 2 / G.beta (n + 1)) := by
    rw [hγsucc]
    field_simp [hγs, hγn, hβ1]
  simp only [smul_sub, smul_smul, ← add_sub_assoc, ← add_smul, hc1, hc2]

/-- Noise-parameterized form of the true reverse posterior mean: when
$x_{n+1} = \gamma_{n+1} x_0 + \beta_{n+1} \varepsilon_0$, the true posterior mean equals
`predictedMeanFromNoise` evaluated at $\varepsilon_0$. -/
theorem reversePosteriorMean_eq_predictedMeanFromNoise [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) {x_next x₀ eps₀ : E}
    (hx : x_next = G.gamma (n + 1) • x₀ + G.beta (n + 1) • eps₀) :
    reversePosteriorMean G n hn x_next x₀ = predictedMeanFromNoise G n hn x_next eps₀ := by
  have hx0 : x₀ = reconstructX0FromNoise G (n + 1) x_next eps₀ :=
    (reconstructX0FromNoise_forward_eq G (n + 1) hx).symm
  rw [hx0, ← predictedMeanFromX0_def]
  exact predictedMeanFromX0_eq_predictedMeanFromNoise G n hn x_next eps₀

/-- Exact norm proportionality between posterior-mean error and noise-prediction error:
$\|\overline{\mu}(x_{n+1}, x_0, t_{n+1}) - \hat{\mu}_\theta(x_{n+1}, t_{n+1})\| =
\frac{\beta(\Delta t_{n+1})^2}{\gamma(\Delta t_{n+1})\beta_{n+1}}
\|\varepsilon_0 - \varepsilon_\theta\|$. -/
theorem norm_reversePosteriorMean_sub_predictedMeanFromNoise [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) (x_next x₀ eps_hat : E) :
    ‖reversePosteriorMean G n hn x_next x₀ - predictedMeanFromNoise G n hn x_next eps_hat‖ =
      (G.stepBeta n hn ^ 2 / (G.stepGamma n hn * G.beta (n + 1))) *
        ‖exactNoiseTarget G (n + 1) x_next x₀ - eps_hat‖ := by
  have hx0 := reconstructX0FromNoise_exactNoiseTarget G (Nat.succ_pos n)
    (Nat.succ_le_of_lt hn) x_next x₀
  have htrue : reversePosteriorMean G n hn x_next x₀ =
      predictedMeanFromNoise G n hn x_next (exactNoiseTarget G (n + 1) x_next x₀) := by
    conv_lhs => rw [← hx0]
    rw [← predictedMeanFromX0_def]
    exact predictedMeanFromX0_eq_predictedMeanFromNoise G n hn x_next _
  rw [htrue, predictedMeanFromNoise_apply, predictedMeanFromNoise_apply, ← smul_sub]
  have hsub : x_next - (G.stepBeta n hn ^ 2 / G.beta (n + 1)) •
        exactNoiseTarget G (n + 1) x_next x₀ -
      (x_next - (G.stepBeta n hn ^ 2 / G.beta (n + 1)) • eps_hat) =
      -((G.stepBeta n hn ^ 2 / G.beta (n + 1)) •
        (exactNoiseTarget G (n + 1) x_next x₀ - eps_hat)) := by
    rw [sub_sub_sub_cancel_left, ← smul_sub, ← smul_neg, neg_sub]
  rw [hsub, smul_neg, norm_neg, smul_smul, norm_smul, Real.norm_eq_abs]
  have hpos : 0 < (G.stepGamma n hn)⁻¹ * (G.stepBeta n hn ^ 2 / G.beta (n + 1)) := by
    have hγ : 0 < G.stepGamma n hn := G.stepGamma_pos n hn
    have hβs : 0 < G.stepBeta n hn := G.stepBeta_pos n hn
    have hβ1 : 0 < G.beta (n + 1) := G.beta_pos (Nat.succ_pos n) (Nat.succ_le_of_lt hn)
    positivity
  rw [abs_of_pos hpos]
  congr 1
  ring

/-- Distance version of `norm_reversePosteriorMean_sub_predictedMeanFromNoise`: minimizing distance
between $\varepsilon_\theta$ and $\varepsilon_0$ is proportional to minimizing distance between
$\hat{\mu}_\theta$ and $\overline{\mu}$. -/
theorem dist_reversePosteriorMean_predictedMeanFromNoise [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) (x_next x₀ eps_hat : E) :
    dist (reversePosteriorMean G n hn x_next x₀) (predictedMeanFromNoise G n hn x_next eps_hat) =
      (G.stepBeta n hn ^ 2 / (G.stepGamma n hn * G.beta (n + 1))) *
        dist (exactNoiseTarget G (n + 1) x_next x₀) eps_hat := by
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_reversePosteriorMean_sub_predictedMeanFromNoise G n hn x_next x₀ eps_hat

/-- Unconditional standard-normal law of $\varepsilon_0$ (Section 3.1): even for an arbitrary
(unknown) initial random vector $\mathbf{X}_0$, when
$\mathbf{X}_{n+1} = \gamma_{n+1}\mathbf{X}_0 + \beta_{n+1}\mathbf{Z}$ with
$\mathbf{Z} \sim \mathcal{N}(\mathbf{0}, \mathbf{I})$, the exact noise target
$\varepsilon_0(\mathbf{X}_{n+1}, \mathbf{X}_0, t_{n+1})$ has law $\mathcal{N}(\mathbf{0},
\mathbf{I})$. -/
theorem hasLaw_exactNoiseTarget_forward {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (G : TimeGrid) {n : ℕ} (hn : n < G.numSteps) {X₀ Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    HasLaw
      (fun ω ↦ exactNoiseTarget G (n + 1)
        (G.gamma (n + 1) • X₀ ω + G.beta (n + 1) • Z ω) (X₀ ω))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) P := by
  have heq :
      (fun ω ↦ exactNoiseTarget G (n + 1)
        (G.gamma (n + 1) • X₀ ω + G.beta (n + 1) • Z ω) (X₀ ω)) = Z := by
    ext ω
    exact exactNoiseTarget_forward_eq G (Nat.succ_pos n) (Nat.succ_le_of_lt hn) rfl
  rwa [heq]

end MeanParameterizations

/-! ### Section 3.2: Forward Trajectory Simulation, MSE Loss, and Algorithm 1 -/

section TrainingObjective

variable {E Θ : Type*}

/-- Deterministic forward trajectory simulation $X_0 = x_0$ and
$X_{n+1} = \gamma(\Delta t_{n+1}) X_n + \beta(\Delta t_{n+1}) \varepsilon_{n+1}$ for $n < N$,
frozen at $X_N$ for $n \ge N$. -/
def forwardTrajectory [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (x₀ : E) (eps : Fin G.numSteps → E) : ℕ → E
  | 0 => x₀
  | n + 1 =>
    if hn : n < G.numSteps then
      G.stepGamma n hn • forwardTrajectory G x₀ eps n + G.stepBeta n hn • eps ⟨n, hn⟩
    else
      forwardTrajectory G x₀ eps n

/-- Definitional unfolding of `forwardTrajectory` at a step index $n$. -/
theorem forwardTrajectory_def [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (x₀ : E) (eps : Fin G.numSteps → E) (n : ℕ) :
    forwardTrajectory G x₀ eps n =
      match n with
      | 0 => x₀
      | m + 1 =>
        if hm : m < G.numSteps then
          G.stepGamma m hm • forwardTrajectory G x₀ eps m + G.stepBeta m hm • eps ⟨m, hm⟩
        else
          forwardTrajectory G x₀ eps m := by
  cases n <;> rfl

/-- Initial condition $X_0 = x_0$ of `forwardTrajectory`. -/
@[simp, grind =]
theorem forwardTrajectory_zero [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (x₀ : E) (eps : Fin G.numSteps → E) :
    forwardTrajectory G x₀ eps 0 = x₀ := rfl

/-- One-step recursion $X_{n+1} = \gamma(\Delta t_{n+1}) X_n + \beta(\Delta t_{n+1}) \varepsilon_n$
for $n < N$. -/
@[simp, grind =]
theorem forwardTrajectory_succ [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (x₀ : E) (eps : Fin G.numSteps → E) {n : ℕ} (hn : n < G.numSteps) :
    forwardTrajectory G x₀ eps (n + 1) =
      G.stepGamma n hn • forwardTrajectory G x₀ eps n + G.stepBeta n hn • eps ⟨n, hn⟩ := by
  simp [forwardTrajectory, hn]

/-- Closed-form cumulative expansion of `forwardTrajectory` for $n \le N$:
$X_n = \gamma_n x_0 + \sum_{k < n} \frac{\gamma_n}{\gamma_{k+1}} \beta(\Delta t_{k+1})
\varepsilon_{k+1}$, where $\frac{\gamma_n}{\gamma_{k+1}} =
\prod_{j=k+1}^{n-1} \gamma(\Delta t_{j+1})$. -/
theorem forwardTrajectory_eq_gamma_add_noise [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (x₀ : E) (eps : Fin G.numSteps → E) {n : ℕ} (hn : n ≤ G.numSteps) :
    forwardTrajectory G x₀ eps n =
      G.gamma n • x₀ +
        ∑ i : Fin G.numSteps,
          if (i : ℕ) < n then
            ((G.gamma n / G.gamma ((i : ℕ) + 1)) * G.stepBeta i i.2) • eps i
          else 0 := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    have hm : m < G.numSteps := Nat.lt_of_succ_le hn
    rw [forwardTrajectory_succ G x₀ eps hm, ih (Nat.le_of_lt hm), smul_add, smul_smul,
      mul_comm (G.stepGamma m hm) (G.gamma m), ← G.gamma_succ hm, add_assoc]
    congr 1
    rw [Finset.smul_sum]
    have hsingle : G.stepBeta m hm • eps ⟨m, hm⟩ =
        ∑ i : Fin G.numSteps,
          if i = ⟨m, hm⟩ then G.stepBeta m hm • eps ⟨m, hm⟩ else 0 := by
      simp
    rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hlt : (i : ℕ) < m
    · have hne : i ≠ ⟨m, hm⟩ := fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_lt hlt)
      have hlt1 : (i : ℕ) < m + 1 := Nat.lt_succ_of_lt hlt
      have hγi : G.gamma ((i : ℕ) + 1) ≠ 0 := (G.gamma_pos _).ne'
      simp only [hlt, hne, hlt1, ↓reduceIte, add_zero, smul_smul]
      congr 1
      rw [G.gamma_succ hm]
      field_simp [hγi]
    · by_cases heq : (i : ℕ) = m
      · have hi : i = ⟨m, hm⟩ := Fin.ext heq
        subst hi
        have hγm : G.gamma (m + 1) ≠ 0 := (G.gamma_pos _).ne'
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self, smul_zero, zero_add]
        rw [div_self hγm, one_mul]
      · have hne : i ≠ ⟨m, hm⟩ := fun h ↦ heq (congrArg Fin.val h)
        have hlt1 : ¬((i : ℕ) < m + 1) := by omega
        simp [hlt, hne, hlt1]

/-- Exact cumulative noise target $\varepsilon_0(X_{n+1}, x_0, t_{n+1})$ along `forwardTrajectory`
expressed as a weighted sum of step noises $\varepsilon_1, \ldots, \varepsilon_{n+1}$. -/
theorem exactNoiseTarget_forwardTrajectory [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (x₀ : E) (eps : Fin G.numSteps → E) {n : ℕ} (hn : n < G.numSteps) :
    exactNoiseTarget G (n + 1) (forwardTrajectory G x₀ eps (n + 1)) x₀ =
      (G.beta (n + 1))⁻¹ •
        ∑ i : Fin G.numSteps,
          if (i : ℕ) < n + 1 then
            ((G.gamma (n + 1) / G.gamma ((i : ℕ) + 1)) * G.stepBeta i i.2) • eps i
          else 0 := by
  rw [exactNoiseTarget_apply, forwardTrajectory_eq_gamma_add_noise G x₀ eps (Nat.succ_le_of_lt hn),
    add_sub_cancel_left]

/-- Exact pathwise coincidence between Algorithm 1's deterministic `forwardTrajectory` driven by a
realization of innovations $Z$ and Section 2.2's stochastic Markov chain `forwardChainMulti`. -/
theorem forwardTrajectory_eq_forwardChainMulti {d : ℕ} {Ω : Type*} (G : TimeGrid)
    (x₀ : EuclideanSpace ℝ (Fin d)) (Z : Fin G.numSteps → Ω → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (ω : Ω) :
    forwardTrajectory G x₀ (fun i ↦ Z i ω) n = forwardChainMulti G x₀ Z n ω := by
  induction n with
  | zero => rfl
  | succ m ih =>
    by_cases hm : m < G.numSteps
    · rw [forwardTrajectory_succ G x₀ _ hm, forwardChainMulti_succ G x₀ Z hm ω, ih]
      rfl
    · rw [forwardTrajectory_def, forwardChainMulti_def]
      simp only [hm, ↓reduceDIte]
      exact ih

/-- Distributional marginal law of Algorithm 1's forward trajectory driven by i.i.d.\ standard
Gaussian innovations: $\mathbf{X}_n \sim \mathcal{N}(\gamma_n x_0, \beta_n^2 \mathbf{I})$ for all
$n \le N$. -/
theorem hasLaw_forwardTrajectory {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (G : TimeGrid) (x₀ : EuclideanSpace ℝ (Fin d))
    {Z : Fin G.numSteps → Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (hind : iIndepFun Z P)
    {n : ℕ} (hn : n ≤ G.numSteps) :
    HasLaw (fun ω ↦ forwardTrajectory G x₀ (fun i ↦ Z i ω) n)
      (multivariateGaussian (G.gamma n • x₀)
        (G.beta n ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have heq : (fun ω ↦ forwardTrajectory G x₀ (fun i ↦ Z i ω) n) =
      forwardChainMulti G x₀ Z n :=
    funext fun ω ↦ forwardTrajectory_eq_forwardChainMulti G x₀ Z n ω
  rw [heq]
  exact hasLaw_forwardChainMulti G x₀ hZ hind hn

/-- Reverse conditional distribution along Algorithm 1's stochastic forward trajectory: for
$1 \le n < N$, the regular conditional distribution of $\mathbf{X}_n$ given $\mathbf{X}_{n+1}$
agrees almost everywhere with `reverseGaussianKernel G n hn x₀`. -/
theorem condDistrib_forwardTrajectory_reverse {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (G : TimeGrid) {n : ℕ} (hn₁ : 1 ≤ n)
    (hn : n < G.numSteps) (x₀ : EuclideanSpace ℝ (Fin d))
    {Z : Fin G.numSteps → Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (hind : iIndepFun Z P) :
    condDistrib (fun ω ↦ forwardTrajectory G x₀ (fun i ↦ Z i ω) n)
      (fun ω ↦ forwardTrajectory G x₀ (fun i ↦ Z i ω) (n + 1)) P
      =ᵐ[P.map (fun ω ↦ forwardTrajectory G x₀ (fun i ↦ Z i ω) (n + 1))]
      reverseGaussianKernel G n hn x₀ := by
  have hn_eq : (fun ω ↦ forwardTrajectory G x₀ (fun i ↦ Z i ω) n) =
      forwardChainMulti G x₀ Z n :=
    funext fun ω ↦ forwardTrajectory_eq_forwardChainMulti G x₀ Z n ω
  have hsucc_eq : (fun ω ↦ forwardTrajectory G x₀ (fun i ↦ Z i ω) (n + 1)) =
      forwardChainMulti G x₀ Z (n + 1) :=
    funext fun ω ↦ forwardTrajectory_eq_forwardChainMulti G x₀ Z (n + 1) ω
  rw [hn_eq, hsucc_eq]
  exact condDistrib_forwardChainMulti_reverse G hn₁ hn x₀ hZ hind

/-- Mean-square error (MSE) diffusion training objective (Algorithm 1):
$L[\theta] = \frac{1}{N} \sum_{i=0}^{N-1}
\|\varepsilon_0(x_{i+1}, x_0, t_{i+1}) - \varepsilon_\theta(x_{i+1}, t_{i+1})\|^2$. -/
def diffusionMSELoss [SeminormedAddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (x₀ : E) (xPath : Fin G.numSteps → E) (epsModel : Θ → E → ℝ → E) (θ : Θ) : ℝ :=
  (1 / (G.numSteps : ℝ)) *
    ∑ i : Fin G.numSteps,
      ‖exactNoiseTarget G ((i : ℕ) + 1) (xPath i) x₀ -
        epsModel θ (xPath i) (G.timePoint ((i : ℕ) + 1))‖ ^ 2

/-- Definitional function equality for `diffusionMSELoss`. -/
theorem diffusionMSELoss_def [SeminormedAddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (x₀ : E) (xPath : Fin G.numSteps → E) (epsModel : Θ → E → ℝ → E) :
    diffusionMSELoss G x₀ xPath epsModel = fun θ ↦
      (1 / (G.numSteps : ℝ)) *
        ∑ i : Fin G.numSteps,
          ‖exactNoiseTarget G ((i : ℕ) + 1) (xPath i) x₀ -
            epsModel θ (xPath i) (G.timePoint ((i : ℕ) + 1))‖ ^ 2 := rfl

/-- Pointwise evaluation of `diffusionMSELoss`. -/
@[simp, grind =]
theorem diffusionMSELoss_apply [SeminormedAddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (x₀ : E) (xPath : Fin G.numSteps → E) (epsModel : Θ → E → ℝ → E) (θ : Θ) :
    diffusionMSELoss G x₀ xPath epsModel θ =
      (1 / (G.numSteps : ℝ)) *
        ∑ i : Fin G.numSteps,
          ‖exactNoiseTarget G ((i : ℕ) + 1) (xPath i) x₀ -
            epsModel θ (xPath i) (G.timePoint ((i : ℕ) + 1))‖ ^ 2 := rfl

/-- Nonnegativity of `diffusionMSELoss` for all parameters $\theta$. -/
theorem diffusionMSELoss_nonneg [SeminormedAddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (x₀ : E) (xPath : Fin G.numSteps → E) (epsModel : Θ → E → ℝ → E) (θ : Θ) :
    0 ≤ diffusionMSELoss G x₀ xPath epsModel θ := by
  rw [diffusionMSELoss_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- For $N \ge 1$, the MSE loss vanishes if and only if the model matches the exact noise target
at every discrete time step. -/
theorem diffusionMSELoss_eq_zero_iff [NormedAddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (hN : 0 < G.numSteps) (x₀ : E) (xPath : Fin G.numSteps → E)
    (epsModel : Θ → E → ℝ → E) (θ : Θ) :
    diffusionMSELoss G x₀ xPath epsModel θ = 0 ↔
      ∀ i : Fin G.numSteps,
        epsModel θ (xPath i) (G.timePoint ((i : ℕ) + 1)) =
          exactNoiseTarget G ((i : ℕ) + 1) (xPath i) x₀ := by
  rw [diffusionMSELoss_apply, mul_eq_zero]
  have hinv : (1 : ℝ) / (G.numSteps : ℝ) ≠ 0 := by positivity
  simp only [hinv, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i)
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hi
    exact hi.symm
  · rw [h i, sub_self, norm_zero, sq, zero_mul]

/-- Fréchet derivative of `diffusionMSELoss` with respect to model parameters $\theta$. -/
theorem hasFDerivAt_diffusionMSELoss [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (G : TimeGrid) (x₀ : E) (xPath : Fin G.numSteps → E) (epsModel : Θ → E → ℝ → E) {θ : Θ}
    {deps : Fin G.numSteps → Θ →L[ℝ] E}
    (hdiff : ∀ i : Fin G.numSteps,
      HasFDerivAt (fun θ' ↦ epsModel θ' (xPath i) (G.timePoint ((i : ℕ) + 1))) (deps i) θ) :
    HasFDerivAt (diffusionMSELoss G x₀ xPath epsModel)
      ((1 / (G.numSteps : ℝ)) •
        ∑ i : Fin G.numSteps,
          (-2 : ℝ) •
            (innerSL ℝ
              (exactNoiseTarget G ((i : ℕ) + 1) (xPath i) x₀ -
                epsModel θ (xPath i) (G.timePoint ((i : ℕ) + 1)))).comp (deps i))
      θ := by
  rw [diffusionMSELoss_def]
  have hsum : HasFDerivAt
      (fun θ' ↦ ∑ i : Fin G.numSteps,
        ‖exactNoiseTarget G ((i : ℕ) + 1) (xPath i) x₀ -
          epsModel θ' (xPath i) (G.timePoint ((i : ℕ) + 1))‖ ^ 2)
      (∑ i : Fin G.numSteps,
        (-2 : ℝ) •
          (innerSL ℝ
            (exactNoiseTarget G ((i : ℕ) + 1) (xPath i) x₀ -
              epsModel θ (xPath i) (G.timePoint ((i : ℕ) + 1)))).comp (deps i))
      θ := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin G.numSteps)),
        HasFDerivAt
          (fun θ' ↦ ‖exactNoiseTarget G ((i : ℕ) + 1) (xPath i) x₀ -
            epsModel θ' (xPath i) (G.timePoint ((i : ℕ) + 1))‖ ^ 2)
          ((-2 : ℝ) •
            (innerSL ℝ
              (exactNoiseTarget G ((i : ℕ) + 1) (xPath i) x₀ -
                epsModel θ (xPath i) (G.timePoint ((i : ℕ) + 1)))).comp (deps i))
          θ := by
      intro i _
      have hsub := (hdiff i).const_sub (exactNoiseTarget G ((i : ℕ) + 1) (xPath i) x₀)
      convert hsub.norm_sq using 1
      ext v
      simp [two_mul]
    have hsum' := HasFDerivAt.sum hterm
    have hfn : (∑ i : Fin G.numSteps, fun θ' ↦
          ‖exactNoiseTarget G ((i : ℕ) + 1) (xPath i) x₀ -
            epsModel θ' (xPath i) (G.timePoint ((i : ℕ) + 1))‖ ^ 2) =
        fun θ' ↦ ∑ i : Fin G.numSteps,
          ‖exactNoiseTarget G ((i : ℕ) + 1) (xPath i) x₀ -
            epsModel θ' (xPath i) (G.timePoint ((i : ℕ) + 1))‖ ^ 2 := by
      ext θ'
      simp [Finset.sum_apply]
    rwa [hfn] at hsum'
  exact hsum.const_mul ((1 : ℝ) / (G.numSteps : ℝ))

/-- Differentiability of `diffusionMSELoss` at $\theta$ whenever each step prediction
$\theta' \mapsto \varepsilon_{\theta'}(x_{i+1}, t_{i+1})$ is differentiable at $\theta$. -/
theorem differentiableAt_diffusionMSELoss [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (G : TimeGrid) (x₀ : E) (xPath : Fin G.numSteps → E) (epsModel : Θ → E → ℝ → E) {θ : Θ}
    (hdiff : ∀ i : Fin G.numSteps,
      DifferentiableAt ℝ (fun θ' ↦ epsModel θ' (xPath i) (G.timePoint ((i : ℕ) + 1))) θ) :
    DifferentiableAt ℝ (diffusionMSELoss G x₀ xPath epsModel) θ :=
  (hasFDerivAt_diffusionMSELoss G x₀ xPath epsModel
    (fun i ↦ (hdiff i).hasFDerivAt)).differentiableAt

/-- Hilbert-space gradient of `diffusionMSELoss` with respect to parameters $\theta \in \Theta$. -/
theorem hasGradientAt_diffusionMSELoss [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (G : TimeGrid) (x₀ : E) (xPath : Fin G.numSteps → E) (epsModel : Θ → E → ℝ → E) {θ : Θ}
    {deps : Fin G.numSteps → Θ →L[ℝ] E}
    (hdiff : ∀ i : Fin G.numSteps,
      HasFDerivAt (fun θ' ↦ epsModel θ' (xPath i) (G.timePoint ((i : ℕ) + 1))) (deps i) θ) :
    HasGradientAt (diffusionMSELoss G x₀ xPath epsModel)
      ((InnerProductSpace.toDual ℝ Θ).symm
        ((1 / (G.numSteps : ℝ)) •
          ∑ i : Fin G.numSteps,
            (-2 : ℝ) •
              (innerSL ℝ
                (exactNoiseTarget G ((i : ℕ) + 1) (xPath i) x₀ -
                  epsModel θ (xPath i) (G.timePoint ((i : ℕ) + 1)))).comp (deps i)))
      θ :=
  hasFDerivAt_iff_hasGradientAt.mp (hasFDerivAt_diffusionMSELoss G x₀ xPath epsModel hdiff)

/-- Explicit formula for `∇ (diffusionMSELoss G x₀ xPath epsModel) θ` on a Hilbert parameter
space $\Theta$. -/
theorem gradient_diffusionMSELoss [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (G : TimeGrid) (x₀ : E) (xPath : Fin G.numSteps → E) (epsModel : Θ → E → ℝ → E) {θ : Θ}
    {deps : Fin G.numSteps → Θ →L[ℝ] E}
    (hdiff : ∀ i : Fin G.numSteps,
      HasFDerivAt (fun θ' ↦ epsModel θ' (xPath i) (G.timePoint ((i : ℕ) + 1))) (deps i) θ) :
    ∇ (diffusionMSELoss G x₀ xPath epsModel) θ =
      (1 / (G.numSteps : ℝ)) •
        ∑ i : Fin G.numSteps,
          (-2 : ℝ) •
            (InnerProductSpace.toDual ℝ Θ).symm
              ((innerSL ℝ
                (exactNoiseTarget G ((i : ℕ) + 1) (xPath i) x₀ -
                  epsModel θ (xPath i) (G.timePoint ((i : ℕ) + 1)))).comp (deps i)) := by
  rw [(hasGradientAt_diffusionMSELoss G x₀ xPath epsModel hdiff).gradient]
  simp only [map_smul, map_sum]

/-- One step of gradient descent $\theta' = \theta - \eta \nabla L(\theta)$ on a real Hilbert
parameter space $\Theta$ with learning rate $\eta \in \mathbb{R}$. -/
def gradientDescentStep [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (L : Θ → ℝ) (η : ℝ) (θ : Θ) : Θ :=
  θ - η • ∇ L θ

/-- Definitional function equality for `gradientDescentStep`. -/
theorem gradientDescentStep_def [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (L : Θ → ℝ) (η : ℝ) :
    gradientDescentStep L η = fun θ ↦ θ - η • ∇ L θ := rfl

/-- Pointwise evaluation of `gradientDescentStep`. -/
@[simp, grind =]
theorem gradientDescentStep_apply [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (L : Θ → ℝ) (η : ℝ) (θ : Θ) :
    gradientDescentStep L η θ = θ - η • ∇ L θ := rfl

/-- Directional derivative of the objective along the gradient descent ray
$\eta \mapsto L(\theta - \eta \nabla L(\theta))$ at $\eta = 0$ equals
$-\|\nabla L(\theta)\|^2 \le 0$. -/
theorem hasDerivAt_gradientDescentStep_ray
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {L : Θ → ℝ} {θ : Θ} (hL : DifferentiableAt ℝ L θ) :
    HasDerivAt (fun η : ℝ ↦ L (gradientDescentStep L η θ)) (-‖∇ L θ‖ ^ 2) 0 := by
  have hlin : HasDerivAt (fun η : ℝ ↦ η • ∇ L θ) (∇ L θ) 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (∇ L θ)
  have hray : HasDerivAt (fun η : ℝ ↦ gradientDescentStep L η θ) (-∇ L θ) 0 := by
    simp only [gradientDescentStep_apply]
    exact hlin.const_sub θ
  have hθ0 : gradientDescentStep L 0 θ = θ := by simp
  have hf : HasFDerivAt L (InnerProductSpace.toDual ℝ Θ (∇ L θ)) (gradientDescentStep L 0 θ) := by
    rw [hθ0]
    exact hasGradientAt_iff_hasFDerivAt.mp hL.hasGradientAt
  have hcomp := hf.comp_hasDerivAt 0 hray
  have hval : (InnerProductSpace.toDual ℝ Θ (∇ L θ)) (-∇ L θ) = -‖∇ L θ‖ ^ 2 := by
    rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]
  rw [hval] at hcomp
  exact hcomp

/-- Smooth gradient descent decrease bound: if $\nabla L$ is $K$-Lipschitz, then
$L(\theta - \eta \nabla L(\theta)) \le L(\theta) - \eta(1 - \frac{K \eta}{2})\|\nabla L(\theta)\|^2$
for all $\eta \ge 0$. -/
theorem gradientDescentStep_loss_le
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {L : Θ → ℝ} {K : ℝ≥0} {η : ℝ} (hη : 0 ≤ η) (hdiff : Differentiable ℝ L)
    (hlip : LipschitzWith K (∇ L)) (θ : Θ) :
    L (gradientDescentStep L η θ) ≤
      L θ - η * (1 - (K : ℝ) * η / 2) * ‖∇ L θ‖ ^ 2 := by
  have hdesc := Optimization.descent_lemma_of_lipschitzOnWith_gradient
    (f := L) (S := Set.univ) (x := θ) (d := -∇ L θ) (α := η) (L := K)
    convex_univ hη (Set.mem_univ _) (Set.mem_univ _) (fun z _ ↦ hdiff z)
    (hlip.lipschitzOnWith)
  have hstep : θ + η • -∇ L θ = gradientDescentStep L η θ := by
    rw [gradientDescentStep_apply, smul_neg, sub_eq_add_neg]
  rw [hstep, inner_neg_right, real_inner_self_eq_norm_sq, norm_neg] at hdesc
  linarith

end TrainingObjective

/-! ### Section 3.3: Reverse Diffusion Sampling and Algorithm 2 -/

section ReverseGeneration

variable {E : Type*}

/-- Single reverse generating transition step (Algorithm 2):
$x_n = \hat{\mu}_\theta(x_{n+1}, t_{n+1}) + \overline{\sigma}_n z_n$. -/
def reverseGeneratingStep [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (epsModel : E → ℝ → E) (n : ℕ) (hn : n < G.numSteps) (x_next z : E) : E :=
  predictedMeanFromNoise G n hn x_next (epsModel x_next (G.timePoint (n + 1))) +
    reversePosteriorStd G n hn • z

/-- Definitional function equality for `reverseGeneratingStep`. -/
theorem reverseGeneratingStep_def [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (epsModel : E → ℝ → E) :
    reverseGeneratingStep G epsModel = fun n hn x_next z ↦
      predictedMeanFromNoise G n hn x_next (epsModel x_next (G.timePoint (n + 1))) +
        reversePosteriorStd G n hn • z := rfl

/-- Pointwise evaluation of `reverseGeneratingStep`. -/
@[simp, grind =]
theorem reverseGeneratingStep_apply [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (epsModel : E → ℝ → E) (n : ℕ) (hn : n < G.numSteps) (x_next z : E) :
    reverseGeneratingStep G epsModel n hn x_next z =
      predictedMeanFromNoise G n hn x_next (epsModel x_next (G.timePoint (n + 1))) +
        reversePosteriorStd G n hn • z := rfl

/-- Distributional Gaussian law of one Algorithm 2 reverse transition step on
`EuclideanSpace ℝ (Fin d)`: when $Z \sim \mathcal{N}(\mathbf{0}, \mathbf{I})$, the generated state
$\hat{\mu}_\theta(x_{n+1}, t_{n+1}) + \overline{\sigma}_n Z$ has law
$\mathcal{N}(\hat{\mu}_\theta(x_{n+1}, t_{n+1}), \overline{\sigma}_n^2 \mathbf{I})$. -/
theorem hasLaw_reverseGeneratingStep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    (G : TimeGrid) (epsModel : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (hn : n < G.numSteps) (x_next : EuclideanSpace ℝ (Fin d))
    {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    HasLaw (fun ω ↦ reverseGeneratingStep G epsModel n hn x_next (Z ω))
      (multivariateGaussian
        (predictedMeanFromNoise G n hn x_next (epsModel x_next (G.timePoint (n + 1))))
        (reversePosteriorVariance G n hn • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  let m := predictedMeanFromNoise G n hn x_next (epsModel x_next (G.timePoint (n + 1)))
  let σ := reversePosteriorStd G n hn
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ m + σ • z) := by fun_prop
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ m + σ • z) := hcont.measurable
  refine ⟨hmeas.comp_aemeasurable hZ.aemeasurable, ?_⟩
  have hmap : P.map (fun ω ↦ m + σ • Z ω) =
      (P.map Z).map (fun z ↦ m + σ • z) :=
    (hmeas.aemeasurable.map_map_of_aemeasurable hZ.aemeasurable).symm
  simp only [reverseGeneratingStep_apply]
  rw [hmap, hZ.map_eq, ← ProbabilityTheory.multivariateGaussian_zero_one,
    TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one m σ,
    smul_zero, add_zero, reversePosteriorStd_sq]

/-- Reverse diffusion generating rollout (Algorithm 2), stepping downward from $x_N$ at index $N$
to $x_0$ at index $0$ via $x_n = \hat{\mu}_\theta(x_{n+1}, t_{n+1}) + \overline{\sigma}_n z_n$
(and equal to $x_N$ for $n \ge N$). -/
def reverseTrajectory [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (epsModel : E → ℝ → E) (xN : E) (z : Fin G.numSteps → E) (n : ℕ) : E :=
  if hn : n < G.numSteps then
    reverseGeneratingStep G epsModel n hn
      (reverseTrajectory G epsModel xN z (n + 1)) (z ⟨n, hn⟩)
  else
    xN
termination_by G.numSteps - n
decreasing_by omega

/-- Definitional function equality for `reverseTrajectory` in terms of step-wise downward
recursion from $x_N$. -/
theorem reverseTrajectory_def [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (epsModel : E → ℝ → E) (xN : E) (z : Fin G.numSteps → E) (n : ℕ) :
    reverseTrajectory G epsModel xN z n =
      if hn : n < G.numSteps then
        reverseGeneratingStep G epsModel n hn
          (reverseTrajectory G epsModel xN z (n + 1)) (z ⟨n, hn⟩)
      else xN := by
  rw [reverseTrajectory]

/-- At step $N$, `reverseTrajectory` starts at the initial standard-normal sample $x_N$. -/
@[simp, grind =]
theorem reverseTrajectory_numSteps [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (epsModel : E → ℝ → E) (xN : E) (z : Fin G.numSteps → E) :
    reverseTrajectory G epsModel xN z G.numSteps = xN := by
  rw [reverseTrajectory_def]
  simp

/-- Downward recurrence of `reverseTrajectory` for $n < N$ (Algorithm 2, lines 338--344):
$x_n = \hat{\mu}_\theta(x_{n+1}, t_{n+1}) + \overline{\sigma}_n z_n$. -/
@[simp, grind =]
theorem reverseTrajectory_step [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (epsModel : E → ℝ → E) (xN : E) (z : Fin G.numSteps → E)
    {n : ℕ} (hn : n < G.numSteps) :
    reverseTrajectory G epsModel xN z n =
      predictedMeanFromNoise G n hn (reverseTrajectory G epsModel xN z (n + 1))
        (epsModel (reverseTrajectory G epsModel xN z (n + 1)) (G.timePoint (n + 1))) +
        reversePosteriorStd G n hn • z ⟨n, hn⟩ := by
  rw [reverseTrajectory_def]
  simp [hn]

/-- When the noise model $\varepsilon_\theta$ matches the exact noise target
$\varepsilon_0(x_{n+1}, x_0, t_{n+1})$ at step $n < N$, `reverseTrajectory` steps with the exact
posterior mean $\overline{\mu}(x_{n+1}, x_0, t_{n+1})$. -/
theorem reverseTrajectory_exact_oracle_mean [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (epsModel : E → ℝ → E) (xN x₀ : E) (z : Fin G.numSteps → E)
    {n : ℕ} (hn : n < G.numSteps)
    (horacle : epsModel (reverseTrajectory G epsModel xN z (n + 1)) (G.timePoint (n + 1)) =
      exactNoiseTarget G (n + 1) (reverseTrajectory G epsModel xN z (n + 1)) x₀) :
    reverseTrajectory G epsModel xN z n =
      reversePosteriorMean G n hn (reverseTrajectory G epsModel xN z (n + 1)) x₀ +
        reversePosteriorStd G n hn • z ⟨n, hn⟩ := by
  rw [reverseTrajectory_step G epsModel xN z hn, horacle]
  congr 1
  have hx : reverseTrajectory G epsModel xN z (n + 1) =
      G.gamma (n + 1) • x₀ +
        G.beta (n + 1) •
          exactNoiseTarget G (n + 1) (reverseTrajectory G epsModel xN z (n + 1)) x₀ := by
    have hβ : G.beta (n + 1) ≠ 0 := (G.beta_pos (Nat.succ_pos n) (Nat.succ_le_of_lt hn)).ne'
    rw [exactNoiseTarget_apply, smul_inv_smul₀ hβ, add_sub_cancel]
  exact (reversePosteriorMean_eq_predictedMeanFromNoise G n hn hx).symm

/-- For a one-step grid ($N = 1$), the generated sample $x_0$ equals the noise-predicted mean at
$x_1 = x_N$ because $\overline{\sigma}_0 = 0$. -/
theorem reverseTrajectory_zero_of_one_step [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (hN : G.numSteps = 1) (epsModel : E → ℝ → E) (xN : E)
    (z : Fin G.numSteps → E) :
    reverseTrajectory G epsModel xN z 0 =
      predictedMeanFromNoise G 0 (by omega) xN (epsModel xN (G.timePoint 1)) := by
  have h0 : 0 < G.numSteps := by omega
  have h1 : reverseTrajectory G epsModel xN z 1 = xN := by
    simpa [hN] using reverseTrajectory_numSteps G epsModel xN z
  rw [reverseTrajectory_step G epsModel xN z h0, reversePosteriorStd_zero G h0, zero_smul, add_zero]
  simp only [h1]

/-- At the final reverse step $n = 0$ ($N \ge 1$), if the noise model matches the exact noise
target $\varepsilon_0(x_1, x_0, t_1)$, Algorithm 2 recovers $x_0$ identically regardless of $x_1$
and $z_0$ (since $\overline{\sigma}_0 = 0$ and $\overline{\mu}(x_1, x_0, t_1) = x_0$). -/
theorem reverseTrajectory_zero_exact_noise [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (hn : 0 < G.numSteps) (epsModel : E → ℝ → E) (xN x₀ : E)
    (z : Fin G.numSteps → E)
    (horacle : epsModel (reverseTrajectory G epsModel xN z 1) (G.timePoint 1) =
      exactNoiseTarget G 1 (reverseTrajectory G epsModel xN z 1) x₀) :
    reverseTrajectory G epsModel xN z 0 = x₀ := by
  rw [reverseTrajectory_exact_oracle_mean G epsModel xN x₀ z hn horacle,
    reversePosteriorMean_zero G hn _ x₀, reversePosteriorStd_zero G hn, zero_smul, add_zero]

/-- Joint non-vacuity witness on `exampleTimeGrid` in $\mathbb{R}^2$: instantiates Algorithm 1's
MSE objective with strict gradient-descent decrease (`hasFDerivAt_diffusionMSELoss`,
`gradient_diffusionMSELoss`, `gradientDescentStep_loss_le`), stochastic forward trajectory
marginal law (`hasLaw_forwardTrajectory`), reverse conditional posterior
(`condDistrib_forwardTrajectory_reverse`), Algorithm 2 reverse step law
(`hasLaw_reverseGeneratingStep`), and exact $n = 0$ reconstruction
(`reverseTrajectory_zero_exact_noise`). -/
theorem example_training_and_generation_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let G := exampleTimeGrid
    let x₀ : E := WithLp.toLp 2 ![3, 4]
    let eps : Fin G.numSteps → E := fun _ ↦ WithLp.toLp 2 ![1, -1]
    let xPath : Fin G.numSteps → E := fun i ↦ forwardTrajectory G x₀ eps (i.1 + 1)
    let epsModel : E → E → ℝ → E := fun θ x t ↦ θ + (t / 10) • x
    let L : E → ℝ := diffusionMSELoss G x₀ xPath epsModel
    (∃ θ₀ : E, Differentiable ℝ L ∧ L (gradientDescentStep L (1 / 2) θ₀) < L θ₀) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (Z : Fin G.numSteps → Ω → E),
      HasLaw (fun ω ↦ forwardTrajectory G x₀ (fun i ↦ Z i ω) 2)
        (multivariateGaussian (G.gamma 2 • x₀)
          (G.beta 2 ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P ∧
      condDistrib (fun ω ↦ forwardTrajectory G x₀ (fun i ↦ Z i ω) 1)
        (fun ω ↦ forwardTrajectory G x₀ (fun i ↦ Z i ω) 2) P
        =ᵐ[P.map (fun ω ↦ forwardTrajectory G x₀ (fun i ↦ Z i ω) 2)]
        reverseGaussianKernel G 1 (by decide) x₀ ∧
      HasLaw (fun ω ↦ reverseGeneratingStep G (epsModel x₀) 1 (by decide) x₀ (Z ⟨1, by decide⟩ ω))
        (multivariateGaussian
          (predictedMeanFromNoise G 1 (by decide) x₀ (epsModel x₀ x₀ (G.timePoint 2)))
          (reversePosteriorVariance G 1 (by decide) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P) ∧
    (∀ xN z,
      let oracle : E → ℝ → E := fun x t ↦
        if t = G.timePoint 1 then exactNoiseTarget G 1 x x₀ else 0
      reverseTrajectory G oracle xN z 0 = x₀) := by
  intro E G x₀ eps xPath epsModel L
  have hx0_ne : x₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : E ↦ v 0) h
    norm_num [x₀] at h0
  refine ⟨?_, ?_, ?_⟩
  · have hfderiv : ∀ (θ : E) (i : Fin G.numSteps),
        HasFDerivAt (fun θ' ↦ epsModel θ' (xPath i) (G.timePoint (i.1 + 1)))
          (ContinuousLinearMap.id ℝ E) θ := fun θ i ↦
      (hasFDerivAt_id θ).add_const ((G.timePoint (i.1 + 1) / 10) • xPath i)
    have hdiff : Differentiable ℝ L := fun θ ↦
      differentiableAt_diffusionMSELoss G x₀ xPath epsModel
        (fun i ↦ (hfderiv θ i).differentiableAt)
    have hdual : ∀ v : E, (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ v) = v := fun v ↦
      (InnerProductSpace.toDual ℝ E).symm_apply_eq.mpr <| by
        ext w; simp [InnerProductSpace.toDual_apply_apply]
    let r : Fin G.numSteps → E := fun i ↦
      exactNoiseTarget G ((i : ℕ) + 1) (xPath i) x₀ - ((G.timePoint ((i : ℕ) + 1) / 10) • xPath i)
    let rAvg : E := (1 / (G.numSteps : ℝ)) • ∑ i : Fin G.numSteps, r i
    have hgrad_eq : ∀ θ : E, ∇ L θ = (2 : ℝ) • (θ - rAvg) := fun θ ↦ by
      have hg := gradient_diffusionMSELoss G x₀ xPath epsModel (hfderiv θ)
      have hres : ∀ i : Fin G.numSteps,
          exactNoiseTarget G ((i : ℕ) + 1) (xPath i) x₀ -
            epsModel θ (xPath i) (G.timePoint ((i : ℕ) + 1)) = r i - θ := fun i ↦ by
        simp only [r, epsModel]
        abel
      rw [hg]
      simp only [ContinuousLinearMap.comp_id, hres, hdual]
      have hsum :
          ∑ i : Fin G.numSteps, (-2 : ℝ) • (r i - θ) =
            (2 : ℝ) • ((G.numSteps : ℝ) • θ - ∑ i : Fin G.numSteps, r i) := by
        calc
          ∑ i : Fin G.numSteps, (-2 : ℝ) • (r i - θ)
            = ∑ i : Fin G.numSteps, (2 : ℝ) • (θ - r i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [neg_smul, ← smul_neg, neg_sub]
          _ = (2 : ℝ) • ∑ i : Fin G.numSteps, (θ - r i) := (Finset.smul_sum).symm
          _ = (2 : ℝ) • (∑ _ : Fin G.numSteps, θ - ∑ i : Fin G.numSteps, r i) := by
              rw [Finset.sum_sub_distrib]
          _ = (2 : ℝ) • ((G.numSteps : ℝ) • θ - ∑ i : Fin G.numSteps, r i) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                ← Nat.cast_smul_eq_nsmul ℝ]
      rw [hsum]
      have hN : (G.numSteps : ℝ) = 4 := by simp [G, exampleTimeGrid]
      simp only [hN, rAvg, smul_sub, smul_smul]
      norm_num
    have hlip : LipschitzWith (2 : ℝ≥0) (∇ L) :=
      lipschitzWith_iff_dist_le_mul.mpr fun θ₁ θ₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, hgrad_eq θ₁, hgrad_eq θ₂, ← smul_sub,
          show (θ₁ - rAvg) - (θ₂ - rAvg) = θ₁ - θ₂ from by abel,
          norm_smul, Real.norm_ofNat]
        norm_num
    let θ₀ : E := rAvg + x₀
    have hgrad0 : ∇ L θ₀ = (2 : ℝ) • x₀ := by
      rw [hgrad_eq θ₀, show θ₀ - rAvg = x₀ from add_sub_cancel_left rAvg x₀]
    have hgrad0_ne : ∇ L θ₀ ≠ 0 := by
      rw [hgrad0]
      exact smul_ne_zero two_ne_zero hx0_ne
    have hle := gradientDescentStep_loss_le (K := 2) (η := 1 / 2) (by norm_num) hdiff hlip θ₀
    have hcoeff : (1 : ℝ) / 2 * (1 - ((2 : ℝ≥0) : ℝ) * (1 / 2) / 2) = 1 / 4 := by norm_num
    rw [hcoeff] at hle
    have hnorm_pos : 0 < ‖∇ L θ₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgrad0_ne)
    exact ⟨θ₀, hdiff, by linarith⟩
  · obtain ⟨_, hdisc⟩ := exists_forwardOUMulti_and_chain_witness x₀
    rcases hdisc with ⟨Ω, _, P, Z, hP, hZ, hindZ, _⟩
    exact ⟨Ω, inferInstance, P, hP, Z,
      hasLaw_forwardTrajectory G x₀ hZ hindZ (by decide),
      condDistrib_forwardTrajectory_reverse G le_rfl (by decide) x₀ hZ hindZ,
      hasLaw_reverseGeneratingStep G (epsModel x₀) 1 (by decide) x₀ (hZ ⟨1, by decide⟩)⟩
  · intro xN z oracle
    refine reverseTrajectory_zero_exact_noise G (by decide) oracle xN x₀ z ?_
    simp [oracle]

end ReverseGeneration

end Papers.arxiv_2412_10948
