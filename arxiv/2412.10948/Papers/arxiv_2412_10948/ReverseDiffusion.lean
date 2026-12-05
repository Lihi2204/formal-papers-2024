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

public import «Papers».arxiv_2412_10948.ForwardRecursion
public import «Papers».arxiv_2412_10948.Schedule
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Discretized Reverse Diffusion Posterior and Bayes Gaussian Disintegration

This module formalizes Section 2.3 (`\label{prop:reverse_prop}`, `\eqref{density_equation}`,
`\eqref{true_mu_equation}`, `\eqref{std_equation}`, `\label{fig:reverse_sketch}`) and Appendix C
(`\label{sec:reverse_proof}`) of Justin Le, *"Generative Modeling with Diffusion"*,
`arXiv:2412.10948v1`.

## Main declarations

* **Posterior parameters**:
  * `Papers.«arxiv-2412.10948».reversePosteriorVariance`, `reversePosteriorVariance_def`,
    `reversePosteriorVariance_apply`, `reversePosteriorVariance_nonneg`,
    `reversePosteriorVariance_pos`, `reversePosteriorVariance_zero`.
  * `Papers.«arxiv-2412.10948».reversePosteriorStd`, `reversePosteriorStd_def`,
    `reversePosteriorStd_apply`, `reversePosteriorStd_nonneg`, `reversePosteriorStd_pos`,
    `reversePosteriorStd_sq`, `reversePosteriorStd_eq_div`, `reversePosteriorStd_zero`.
  * `Papers.«arxiv-2412.10948».reversePosteriorMean1D`, `reversePosteriorMean1D_def`,
    `reversePosteriorMean1D_apply`, `reversePosteriorMean1D_zero`.
  * `Papers.«arxiv-2412.10948».reversePosteriorMean`, `reversePosteriorMean_def`,
    `reversePosteriorMean_apply`, `reversePosteriorMean_eq_reversePosteriorMean1D`,
    `reversePosteriorMean_zero`.
* **Completing the square and Bayes Gaussian density identity**:
  * `Papers.«arxiv-2412.10948».reverse_quadratic_completion_1d`,
    `Papers.«arxiv-2412.10948».reverse_quadratic_completion_norm`.
  * `Papers.«arxiv-2412.10948».gaussianPDFReal_mul_reverse`,
    `Papers.«arxiv-2412.10948».bayes_gaussianPDFReal_reverse`,
    `Papers.«arxiv-2412.10948».isotropicGaussianPDFReal_mul_reverse`,
    `Papers.«arxiv-2412.10948».bayes_isotropicGaussianPDFReal_reverse`.
* **Forward marginal, joint density, conditional disintegration, and reverse sampling**:
  * `Papers.«arxiv-2412.10948».hasLaw_forwardStep_marginal_1d`,
    `Papers.«arxiv-2412.10948».hasLaw_forwardStep_marginal`.
  * `Papers.«arxiv-2412.10948».joint_density_forward_reverse_1d`,
    `Papers.«arxiv-2412.10948».joint_density_forward_reverse_multi`.
  * `Papers.«arxiv-2412.10948».reverseGaussianKernel1D`, `reverseGaussianKernel1D_apply`,
    `reverseGaussianKernel1D_zero`, `Papers.«arxiv-2412.10948».reverseGaussianKernel`,
    `reverseGaussianKernel_apply`, `reverseGaussianKernel_zero`,
    `Papers.«arxiv-2412.10948».condDistrib_reverse_eq_gaussian_1d`,
    `Papers.«arxiv-2412.10948».condDistrib_reverse_eq_gaussian`,
    `Papers.«arxiv-2412.10948».condDistrib_reverse_zero_eq_dirac_1d`,
    `Papers.«arxiv-2412.10948».condDistrib_reverse_zero_eq_dirac`,
    `Papers.«arxiv-2412.10948».condDistrib_reverse_zero_eq_reverseGaussianKernel_1d`,
    `Papers.«arxiv-2412.10948».condDistrib_reverse_zero_eq_reverseGaussianKernel`,
    `Papers.«arxiv-2412.10948».condDistrib_forwardOUMulti_reverse`,
    `Papers.«arxiv-2412.10948».condDistrib_forwardChainMulti_reverse`.
  * `Papers.«arxiv-2412.10948».hasLaw_reverseSampleStep_1d`,
    `Papers.«arxiv-2412.10948».hasLaw_reverseSampleStep`,
    `Papers.«arxiv-2412.10948».example_reverse_disintegration_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.10948v1`):
* Section 2.3 (`\label{prop:reverse_prop}`, `\eqref{density_equation}`,
  `\eqref{true_mu_equation}`, `\eqref{std_equation}`, `\label{fig:reverse_sketch}`):
  posterior mean $\overline{\mu}$, posterior variance $\overline{\sigma}_n^2$, conditional Gaussian
  distribution $\rho(x_n \mid x_{n+1}, x_0) \sim
  \mathcal{N}(\overline{\mu}, \overline{\sigma}_n^2)$, boundary behavior at $n = 0$, and reverse
  sampling step $\overline{\mu} + \overline{\sigma}_n z$.
* Appendix C (`\label{sec:reverse_proof}`):
  completing the square in the Gaussian exponent and exact Bayes density factorization.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2412_10948

/-! ### Posterior Mean and Variance Parameters -/

section PosteriorParameters

/-- Posterior variance
$\overline{\sigma}_n^2 = \frac{\beta(\Delta t_{n+1})^2 \beta_n^2}{\beta_{n+1}^2}$
of the discretized reverse diffusion step at index $n < N$. -/
def reversePosteriorVariance (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) : ℝ :=
  (G.stepBeta n hn ^ 2 * G.beta n ^ 2) / G.beta (n + 1) ^ 2

/-- Definitional function equality for `reversePosteriorVariance`. -/
theorem reversePosteriorVariance_def (G : TimeGrid) :
    reversePosteriorVariance G =
      fun n hn ↦ (G.stepBeta n hn ^ 2 * G.beta n ^ 2) / G.beta (n + 1) ^ 2 := rfl

/-- Pointwise evaluation of `reversePosteriorVariance`. -/
@[simp, grind =]
theorem reversePosteriorVariance_apply (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) :
    reversePosteriorVariance G n hn =
      (G.stepBeta n hn ^ 2 * G.beta n ^ 2) / G.beta (n + 1) ^ 2 := rfl

/-- Nonnegativity $\overline{\sigma}_n^2 \ge 0$ for all $n < N$. -/
theorem reversePosteriorVariance_nonneg (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) :
    0 ≤ reversePosteriorVariance G n hn := by
  rw [reversePosteriorVariance_apply]
  positivity

/-- Strict positivity $\overline{\sigma}_n^2 > 0$ for $1 \le n < N$. -/
theorem reversePosteriorVariance_pos (G : TimeGrid) {n : ℕ} (hn₁ : 1 ≤ n) (hn : n < G.numSteps) :
    0 < reversePosteriorVariance G n hn := by
  rw [reversePosteriorVariance_apply]
  have hstep : 0 < G.stepBeta n hn := G.stepBeta_pos n hn
  have hβn : 0 < G.beta n := G.beta_pos hn₁ hn.le
  have hβsucc : 0 < G.beta (n + 1) := G.beta_pos (Nat.succ_pos n) (Nat.succ_le_of_lt hn)
  positivity

/-- Boundary identity $\overline{\sigma}_0^2 = 0$ at $n = 0$. -/
theorem reversePosteriorVariance_zero (G : TimeGrid) (hn : 0 < G.numSteps) :
    reversePosteriorVariance G 0 hn = 0 := by
  rw [reversePosteriorVariance_apply, G.beta_zero]
  ring

/-- Posterior standard deviation $\overline{\sigma}_n = \sqrt{\overline{\sigma}_n^2}$ of the
discretized reverse diffusion step at index $n < N$. -/
def reversePosteriorStd (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) : ℝ :=
  Real.sqrt (reversePosteriorVariance G n hn)

/-- Definitional function equality for `reversePosteriorStd`. -/
theorem reversePosteriorStd_def (G : TimeGrid) :
    reversePosteriorStd G = fun n hn ↦ Real.sqrt (reversePosteriorVariance G n hn) := rfl

/-- Pointwise evaluation of `reversePosteriorStd`. -/
@[simp, grind =]
theorem reversePosteriorStd_apply (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) :
    reversePosteriorStd G n hn = Real.sqrt (reversePosteriorVariance G n hn) := rfl

/-- Nonnegativity $\overline{\sigma}_n \ge 0$ for all $n < N$. -/
theorem reversePosteriorStd_nonneg (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) :
    0 ≤ reversePosteriorStd G n hn :=
  Real.sqrt_nonneg _

/-- Strict positivity $\overline{\sigma}_n > 0$ for $1 \le n < N$. -/
theorem reversePosteriorStd_pos (G : TimeGrid) {n : ℕ} (hn₁ : 1 ≤ n) (hn : n < G.numSteps) :
    0 < reversePosteriorStd G n hn :=
  Real.sqrt_pos.mpr (reversePosteriorVariance_pos G hn₁ hn)

/-- Square identity $\overline{\sigma}_n^2 = \text{reversePosteriorVariance } G\, n\, hn$. -/
theorem reversePosteriorStd_sq (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) :
    reversePosteriorStd G n hn ^ 2 = reversePosteriorVariance G n hn :=
  Real.sq_sqrt (reversePosteriorVariance_nonneg G n hn)

/-- Explicit closed-form formula $\overline{\sigma}_n =
\frac{\beta(\Delta t_{n+1}) \beta_n}{\beta_{n+1}}$ for all $n < N$. -/
theorem reversePosteriorStd_eq_div (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) :
    reversePosteriorStd G n hn = (G.stepBeta n hn * G.beta n) / G.beta (n + 1) := by
  rw [reversePosteriorStd_apply, reversePosteriorVariance_apply]
  have hnum : 0 ≤ G.stepBeta n hn * G.beta n :=
    mul_nonneg (G.stepBeta_pos n hn).le (G.beta_nonneg n)
  have hden : 0 < G.beta (n + 1) := G.beta_pos (Nat.succ_pos n) (Nat.succ_le_of_lt hn)
  have hdiv : (G.stepBeta n hn ^ 2 * G.beta n ^ 2) / G.beta (n + 1) ^ 2 =
      ((G.stepBeta n hn * G.beta n) / G.beta (n + 1)) ^ 2 := by ring
  rw [hdiv, Real.sqrt_sq (div_nonneg hnum hden.le)]

/-- Boundary identity $\overline{\sigma}_0 = 0$ at $n = 0$. -/
theorem reversePosteriorStd_zero (G : TimeGrid) (hn : 0 < G.numSteps) :
    reversePosteriorStd G 0 hn = 0 := by
  rw [reversePosteriorStd_apply, reversePosteriorVariance_zero G hn, Real.sqrt_zero]

/-- Scalar posterior mean
$\overline{\mu} = \frac{\gamma(\Delta t_{n+1}) \beta_n^2}{\beta_{n+1}^2} x_{n+1} +
\frac{\gamma_n \beta(\Delta t_{n+1})^2}{\beta_{n+1}^2} x_0$ in one dimension. -/
def reversePosteriorMean1D (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) (x_next x₀ : ℝ) : ℝ :=
  (G.stepGamma n hn * G.beta n ^ 2 / G.beta (n + 1) ^ 2) * x_next +
    (G.gamma n * G.stepBeta n hn ^ 2 / G.beta (n + 1) ^ 2) * x₀

/-- Definitional function equality for `reversePosteriorMean1D`. -/
theorem reversePosteriorMean1D_def (G : TimeGrid) :
    reversePosteriorMean1D G = fun n hn x_next x₀ ↦
      (G.stepGamma n hn * G.beta n ^ 2 / G.beta (n + 1) ^ 2) * x_next +
        (G.gamma n * G.stepBeta n hn ^ 2 / G.beta (n + 1) ^ 2) * x₀ := rfl

/-- Pointwise evaluation of `reversePosteriorMean1D`. -/
@[simp, grind =]
theorem reversePosteriorMean1D_apply (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps)
    (x_next x₀ : ℝ) :
    reversePosteriorMean1D G n hn x_next x₀ =
      (G.stepGamma n hn * G.beta n ^ 2 / G.beta (n + 1) ^ 2) * x_next +
        (G.gamma n * G.stepBeta n hn ^ 2 / G.beta (n + 1) ^ 2) * x₀ := rfl

/-- Vector posterior mean
$\overline{\mu} = \frac{\gamma(\Delta t_{n+1}) \beta_n^2}{\beta_{n+1}^2} \cdot x_{n+1} +
\frac{\gamma_n \beta(\Delta t_{n+1})^2}{\beta_{n+1}^2} \cdot x_0$ on any real module `E`. -/
def reversePosteriorMean {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) (x_next x₀ : E) : E :=
  (G.stepGamma n hn * G.beta n ^ 2 / G.beta (n + 1) ^ 2) • x_next +
    (G.gamma n * G.stepBeta n hn ^ 2 / G.beta (n + 1) ^ 2) • x₀

/-- Definitional function equality for `reversePosteriorMean`. -/
theorem reversePosteriorMean_def {E : Type*} [AddCommGroup E] [Module ℝ E] (G : TimeGrid) :
    reversePosteriorMean (E := E) G = fun n hn x_next x₀ ↦
      (G.stepGamma n hn * G.beta n ^ 2 / G.beta (n + 1) ^ 2) • x_next +
        (G.gamma n * G.stepBeta n hn ^ 2 / G.beta (n + 1) ^ 2) • x₀ := rfl

/-- Pointwise evaluation of `reversePosteriorMean`. -/
@[simp, grind =]
theorem reversePosteriorMean_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) (x_next x₀ : E) :
    reversePosteriorMean G n hn x_next x₀ =
      (G.stepGamma n hn * G.beta n ^ 2 / G.beta (n + 1) ^ 2) • x_next +
        (G.gamma n * G.stepBeta n hn ^ 2 / G.beta (n + 1) ^ 2) • x₀ := rfl

/-- Agreement of `reversePosteriorMean` on $\mathbb{R}$ with `reversePosteriorMean1D`. -/
theorem reversePosteriorMean_eq_reversePosteriorMean1D (G : TimeGrid) (n : ℕ)
    (hn : n < G.numSteps) (x_next x₀ : ℝ) :
    reversePosteriorMean G n hn x_next x₀ = reversePosteriorMean1D G n hn x_next x₀ := by
  simp [smul_eq_mul]

/-- Boundary identity $\overline{\mu}(x_1, x_0, t_1) = x_0$ at $n = 0$ on any real module `E`. -/
theorem reversePosteriorMean_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : TimeGrid) (hn : 0 < G.numSteps) (x_next x₀ : E) :
    reversePosteriorMean G 0 hn x_next x₀ = x₀ := by
  have hβ1 : G.beta 1 ^ 2 = G.stepBeta 0 hn ^ 2 := by
    have h := G.beta_sq_succ hn
    rw [G.beta_zero] at h
    linarith
  have hβpos : 0 < G.beta 1 := G.beta_pos (Nat.succ_pos 0) hn
  have hβne : G.beta 1 ^ 2 ≠ 0 := pow_ne_zero 2 hβpos.ne'
  rw [reversePosteriorMean_apply, G.beta_zero, G.gamma_zero, ← hβ1]
  have hc1 : G.stepGamma 0 hn * 0 ^ 2 / G.beta 1 ^ 2 = 0 := by ring
  have hc2 : 1 * G.beta 1 ^ 2 / G.beta 1 ^ 2 = 1 := by
    rw [one_mul]
    exact div_self hβne
  rw [hc1, hc2, zero_smul, one_smul, zero_add]

/-- Scalar boundary identity $\overline{\mu}(x_1, x_0, t_1) = x_0$ at $n = 0$. -/
theorem reversePosteriorMean1D_zero (G : TimeGrid) (hn : 0 < G.numSteps) (x_next x₀ : ℝ) :
    reversePosteriorMean1D G 0 hn x_next x₀ = x₀ := by
  rw [← reversePosteriorMean_eq_reversePosteriorMean1D]
  exact reversePosteriorMean_zero G hn x_next x₀

end PosteriorParameters

/-! ### Appendix C: Completing the Square and Exact Gaussian Bayes Identity -/

section CompletingTheSquare

/-- Scalar completing-the-square identity (Appendix C):
$\frac{(x_{n+1} - \gamma(\Delta t_{n+1}) x_n)^2}{\beta(\Delta t_{n+1})^2} +
\frac{(x_n - \gamma_n x_0)^2}{\beta_n^2} =
\frac{(x_n - \overline{\mu})^2}{\overline{\sigma}_n^2} +
\frac{(x_{n+1} - \gamma_{n+1} x_0)^2}{\beta_{n+1}^2}$
for $1 \le n < N$. -/
theorem reverse_quadratic_completion_1d (G : TimeGrid) {n : ℕ} (hn₁ : 1 ≤ n)
    (hn : n < G.numSteps) (x_n x_next x₀ : ℝ) :
    (x_next - G.stepGamma n hn * x_n) ^ 2 / G.stepBeta n hn ^ 2 +
        (x_n - G.gamma n * x₀) ^ 2 / G.beta n ^ 2 =
      (x_n - reversePosteriorMean1D G n hn x_next x₀) ^ 2 /
          reversePosteriorVariance G n hn +
        (x_next - G.gamma (n + 1) * x₀) ^ 2 / G.beta (n + 1) ^ 2 := by
  have hsβ : G.stepBeta n hn ≠ 0 := (G.stepBeta_pos n hn).ne'
  have hβn : G.beta n ≠ 0 := (G.beta_pos hn₁ hn.le).ne'
  have hβsucc : G.beta (n + 1) ≠ 0 :=
    (G.beta_pos (Nat.succ_pos n) (Nat.succ_le_of_lt hn)).ne'
  have hγsucc : G.gamma (n + 1) = G.gamma n * G.stepGamma n hn := G.gamma_succ hn
  have hsemigroup : G.beta (n + 1) ^ 2 =
      G.beta n ^ 2 * G.stepGamma n hn ^ 2 + G.stepBeta n hn ^ 2 :=
    (G.beta_sq_succ hn).symm
  rw [reversePosteriorMean1D_apply, reversePosteriorVariance_apply, hγsucc]
  field_simp [hsβ, hβn, hβsucc]
  rw [hsemigroup]
  ring

/-- Norm completing-the-square identity on any real inner product space `E` (Appendix C):
$\frac{\|x_{n+1} - \gamma(\Delta t_{n+1}) x_n\|^2}{\beta(\Delta t_{n+1})^2} +
\frac{\|x_n - \gamma_n x_0\|^2}{\beta_n^2} =
\frac{\|x_n - \overline{\mu}\|^2}{\overline{\sigma}_n^2} +
\frac{\|x_{n+1} - \gamma_{n+1} x_0\|^2}{\beta_{n+1}^2}$
for $1 \le n < N$. -/
theorem reverse_quadratic_completion_norm {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : TimeGrid) {n : ℕ} (hn₁ : 1 ≤ n) (hn : n < G.numSteps)
    (x_n x_next x₀ : E) :
    ‖x_next - G.stepGamma n hn • x_n‖ ^ 2 / G.stepBeta n hn ^ 2 +
        ‖x_n - G.gamma n • x₀‖ ^ 2 / G.beta n ^ 2 =
      ‖x_n - reversePosteriorMean G n hn x_next x₀‖ ^ 2 /
          reversePosteriorVariance G n hn +
        ‖x_next - G.gamma (n + 1) • x₀‖ ^ 2 / G.beta (n + 1) ^ 2 := by
  have hsβ : G.stepBeta n hn ≠ 0 := (G.stepBeta_pos n hn).ne'
  have hβn : G.beta n ≠ 0 := (G.beta_pos hn₁ hn.le).ne'
  have hβsucc : G.beta (n + 1) ≠ 0 :=
    (G.beta_pos (Nat.succ_pos n) (Nat.succ_le_of_lt hn)).ne'
  have hγsucc : G.gamma (n + 1) = G.gamma n * G.stepGamma n hn := G.gamma_succ hn
  have hsemigroup : G.beta (n + 1) ^ 2 =
      G.beta n ^ 2 * G.stepGamma n hn ^ 2 + G.stepBeta n hn ^ 2 :=
    (G.beta_sq_succ hn).symm
  let a : ℝ := G.stepGamma n hn * G.beta n ^ 2 / G.beta (n + 1) ^ 2
  let b : ℝ := G.gamma n * G.stepBeta n hn ^ 2 / G.beta (n + 1) ^ 2
  have hnorm1 : ‖x_next - G.stepGamma n hn • x_n‖ ^ 2 =
      ‖x_next‖ ^ 2 - 2 * G.stepGamma n hn * ⟪x_n, x_next⟫ +
        G.stepGamma n hn ^ 2 * ‖x_n‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm x_n x_next]
    ring
  have hnorm2 : ‖x_n - G.gamma n • x₀‖ ^ 2 =
      ‖x_n‖ ^ 2 - 2 * G.gamma n * ⟪x_n, x₀⟫ + G.gamma n ^ 2 * ‖x₀‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    ring
  have hnorm3 : ‖x_n - reversePosteriorMean G n hn x_next x₀‖ ^ 2 =
      ‖x_n‖ ^ 2 - 2 * a * ⟪x_n, x_next⟫ - 2 * b * ⟪x_n, x₀⟫ +
        a ^ 2 * ‖x_next‖ ^ 2 + 2 * a * b * ⟪x_next, x₀⟫ + b ^ 2 * ‖x₀‖ ^ 2 := by
    rw [reversePosteriorMean_apply, norm_sub_sq_real, norm_add_sq_real,
      inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs]
    dsimp only [a, b]
    ring
  have hnorm4 : ‖x_next - G.gamma (n + 1) • x₀‖ ^ 2 =
      ‖x_next‖ ^ 2 - 2 * (G.gamma n * G.stepGamma n hn) * ⟪x_next, x₀⟫ +
        (G.gamma n * G.stepGamma n hn) ^ 2 * ‖x₀‖ ^ 2 := by
    rw [hγsucc, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right]
    ring
  rw [hnorm1, hnorm2, hnorm3, hnorm4, reversePosteriorVariance_apply]
  dsimp only [a, b]
  field_simp [hsβ, hβn, hβsucc]
  rw [hsemigroup]
  ring

/-- Scalar Bayes Gaussian density factorization (`\label{sec:reverse_proof}`):
$p_{\mathcal{N}(\gamma(\Delta t_{n+1}) x_n, \beta(\Delta t_{n+1})^2)}(x_{n+1}) \,
p_{\mathcal{N}(\gamma_n x_0, \beta_n^2)}(x_n) =
p_{\mathcal{N}(\gamma_{n+1} x_0, \beta_{n+1}^2)}(x_{n+1}) \,
p_{\mathcal{N}(\overline{\mu}, \overline{\sigma}_n^2)}(x_n)$ for $1 \le n < N$. -/
theorem gaussianPDFReal_mul_reverse (G : TimeGrid) {n : ℕ} (hn₁ : 1 ≤ n) (hn : n < G.numSteps)
    (x_n x_next x₀ : ℝ) :
    gaussianPDFReal (G.stepGamma n hn * x_n) (G.stepBeta n hn ^ 2).toNNReal x_next *
        gaussianPDFReal (G.gamma n * x₀) (G.beta n ^ 2).toNNReal x_n =
      gaussianPDFReal (G.gamma (n + 1) * x₀) (G.beta (n + 1) ^ 2).toNNReal x_next *
        gaussianPDFReal (reversePosteriorMean1D G n hn x_next x₀)
          (reversePosteriorVariance G n hn).toNNReal x_n := by
  have hsβ : 0 < G.stepBeta n hn := G.stepBeta_pos n hn
  have hβn : 0 < G.beta n := G.beta_pos hn₁ hn.le
  have hβsucc : 0 < G.beta (n + 1) := G.beta_pos (Nat.succ_pos n) (Nat.succ_le_of_lt hn)
  have hσ : 0 < reversePosteriorVariance G n hn := reversePosteriorVariance_pos G hn₁ hn
  simp only [gaussianPDFReal_def, Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ hσ.le]
  have hquad := reverse_quadratic_completion_1d G hn₁ hn x_n x_next x₀
  have hexp :
      rexp (-(x_next - G.stepGamma n hn * x_n) ^ 2 / (2 * G.stepBeta n hn ^ 2)) *
        rexp (-(x_n - G.gamma n * x₀) ^ 2 / (2 * G.beta n ^ 2)) =
      rexp (-(x_next - G.gamma (n + 1) * x₀) ^ 2 / (2 * G.beta (n + 1) ^ 2)) *
        rexp (-(x_n - reversePosteriorMean1D G n hn x_next x₀) ^ 2 /
          (2 * reversePosteriorVariance G n hn)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hdiv2 : ∀ u v : ℝ, -u / (2 * v) = -(u / v) / 2 := fun u v ↦ by ring
    rw [hdiv2, hdiv2, hdiv2, hdiv2]
    linarith [hquad]
  have hsqrt_step : √(2 * π * G.stepBeta n hn ^ 2) = √(2 * π) * G.stepBeta n hn := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hsβ.le]
  have hsqrt_n : √(2 * π * G.beta n ^ 2) = √(2 * π) * G.beta n := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hβn.le]
  have hsqrt_succ : √(2 * π * G.beta (n + 1) ^ 2) = √(2 * π) * G.beta (n + 1) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hβsucc.le]
  have hsqrt_σ : √(2 * π * reversePosteriorVariance G n hn) =
      √(2 * π) * ((G.stepBeta n hn * G.beta n) / G.beta (n + 1)) := by
    rw [Real.sqrt_mul (by positivity), ← reversePosteriorStd_apply, reversePosteriorStd_eq_div]
  have hpref :
      (√(2 * π * G.stepBeta n hn ^ 2))⁻¹ * (√(2 * π * G.beta n ^ 2))⁻¹ =
        (√(2 * π * G.beta (n + 1) ^ 2))⁻¹ *
          (√(2 * π * reversePosteriorVariance G n hn))⁻¹ := by
    rw [hsqrt_step, hsqrt_n, hsqrt_succ, hsqrt_σ]
    have hπ : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hπ, hsβ.ne', hβn.ne', hβsucc.ne']
  calc
    (√(2 * π * G.stepBeta n hn ^ 2))⁻¹ *
        rexp (-(x_next - G.stepGamma n hn * x_n) ^ 2 / (2 * G.stepBeta n hn ^ 2)) *
      ((√(2 * π * G.beta n ^ 2))⁻¹ *
        rexp (-(x_n - G.gamma n * x₀) ^ 2 / (2 * G.beta n ^ 2)))
      = ((√(2 * π * G.stepBeta n hn ^ 2))⁻¹ * (√(2 * π * G.beta n ^ 2))⁻¹) *
          (rexp (-(x_next - G.stepGamma n hn * x_n) ^ 2 / (2 * G.stepBeta n hn ^ 2)) *
            rexp (-(x_n - G.gamma n * x₀) ^ 2 / (2 * G.beta n ^ 2))) := by ring
    _ = ((√(2 * π * G.beta (n + 1) ^ 2))⁻¹ *
          (√(2 * π * reversePosteriorVariance G n hn))⁻¹) *
          (rexp (-(x_next - G.gamma (n + 1) * x₀) ^ 2 / (2 * G.beta (n + 1) ^ 2)) *
            rexp (-(x_n - reversePosteriorMean1D G n hn x_next x₀) ^ 2 /
              (2 * reversePosteriorVariance G n hn))) := by rw [hpref, hexp]
    _ = (√(2 * π * G.beta (n + 1) ^ 2))⁻¹ *
          rexp (-(x_next - G.gamma (n + 1) * x₀) ^ 2 / (2 * G.beta (n + 1) ^ 2)) *
        ((√(2 * π * reversePosteriorVariance G n hn))⁻¹ *
          rexp (-(x_n - reversePosteriorMean1D G n hn x_next x₀) ^ 2 /
            (2 * reversePosteriorVariance G n hn))) := by ring

/-- Exact 1D Bayes Gaussian density ratio (`\label{sec:reverse_proof}`):
$\frac{p(x_{n+1} \mid x_n) p(x_n \mid x_0)}{p(x_{n+1} \mid x_0)} =
p_{\mathcal{N}(\overline{\mu}, \overline{\sigma}_n^2)}(x_n)$ for $1 \le n < N$. -/
theorem bayes_gaussianPDFReal_reverse (G : TimeGrid) {n : ℕ} (hn₁ : 1 ≤ n) (hn : n < G.numSteps)
    (x_n x_next x₀ : ℝ) :
    (gaussianPDFReal (G.stepGamma n hn * x_n) (G.stepBeta n hn ^ 2).toNNReal x_next *
        gaussianPDFReal (G.gamma n * x₀) (G.beta n ^ 2).toNNReal x_n) /
      gaussianPDFReal (G.gamma (n + 1) * x₀) (G.beta (n + 1) ^ 2).toNNReal x_next =
      gaussianPDFReal (reversePosteriorMean1D G n hn x_next x₀)
        (reversePosteriorVariance G n hn).toNNReal x_n := by
  have hβsucc : 0 < G.beta (n + 1) := G.beta_pos (Nat.succ_pos n) (Nat.succ_le_of_lt hn)
  have hvar_ne : (G.beta (n + 1) ^ 2).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (pow_pos hβsucc 2)).ne'
  have hden_pos :
      0 < gaussianPDFReal (G.gamma (n + 1) * x₀) (G.beta (n + 1) ^ 2).toNNReal x_next :=
    gaussianPDFReal_pos _ _ _ hvar_ne
  rw [gaussianPDFReal_mul_reverse G hn₁ hn x_n x_next x₀, mul_div_cancel_left₀ _ hden_pos.ne']

/-- Closed-form evaluation of `multivariateGaussianPDFReal` for an isotropic covariance
$v \mathbf{I}$ with $v > 0$ on `EuclideanSpace ℝ ι`. -/
private theorem multivariateGaussianPDFReal_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {v : ℝ} (hv : 0 < v) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m (v • (1 : Matrix ι ι ℝ)) x =
      (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (v ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) *
        rexp (-(‖x - m‖ ^ 2 / v) / 2) := by
  have _ : Invertible v := invertibleOfNonzero hv.ne'
  have hinv : (v • (1 : Matrix ι ι ℝ))⁻¹ = v⁻¹ • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.inv_smul _ _ (by simp)]
    simp [invOf_eq_inv]
  have hquad : ⟪x - m, (v • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (x - m)⟫ =
      ‖x - m‖ ^ 2 / v := by
    rw [hinv]
    simp [real_inner_smul_right, div_eq_inv_mul]
  simp only [multivariateGaussianPDFReal_def, Matrix.det_smul, Matrix.det_one, mul_one, hquad,
    neg_div]

/-- Multivariate isotropic Bayes Gaussian density factorization (`\label{sec:reverse_proof}`):
$p_{\mathcal{N}(\gamma(\Delta t_{n+1}) x_n, \beta(\Delta t_{n+1})^2 \mathbf{I})}(x_{n+1}) \,
p_{\mathcal{N}(\gamma_n x_0, \beta_n^2 \mathbf{I})}(x_n) =
p_{\mathcal{N}(\gamma_{n+1} x_0, \beta_{n+1}^2 \mathbf{I})}(x_{n+1}) \,
p_{\mathcal{N}(\overline{\mu}, \overline{\sigma}_n^2 \mathbf{I})}(x_n)$
on `EuclideanSpace ℝ ι` (including `EuclideanSpace ℝ (Fin d)`) for $1 \le n < N$. -/
theorem isotropicGaussianPDFReal_mul_reverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : TimeGrid) {n : ℕ} (hn₁ : 1 ≤ n) (hn : n < G.numSteps)
    (x_n x_next x₀ : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal (G.stepGamma n hn • x_n)
        (G.stepBeta n hn ^ 2 • (1 : Matrix ι ι ℝ)) x_next *
      multivariateGaussianPDFReal (G.gamma n • x₀)
        (G.beta n ^ 2 • (1 : Matrix ι ι ℝ)) x_n =
    multivariateGaussianPDFReal (G.gamma (n + 1) • x₀)
        (G.beta (n + 1) ^ 2 • (1 : Matrix ι ι ℝ)) x_next *
      multivariateGaussianPDFReal (reversePosteriorMean G n hn x_next x₀)
        (reversePosteriorVariance G n hn • (1 : Matrix ι ι ℝ)) x_n := by
  have hsβ : 0 < G.stepBeta n hn ^ 2 := pow_pos (G.stepBeta_pos n hn) 2
  have hβn : 0 < G.beta n ^ 2 := pow_pos (G.beta_pos hn₁ hn.le) 2
  have hβsucc : 0 < G.beta (n + 1) ^ 2 :=
    pow_pos (G.beta_pos (Nat.succ_pos n) (Nat.succ_le_of_lt hn)) 2
  have hσ : 0 < reversePosteriorVariance G n hn := reversePosteriorVariance_pos G hn₁ hn
  rw [multivariateGaussianPDFReal_smul_one _ hsβ,
    multivariateGaussianPDFReal_smul_one _ hβn,
    multivariateGaussianPDFReal_smul_one _ hβsucc,
    multivariateGaussianPDFReal_smul_one _ hσ]
  have hquad := reverse_quadratic_completion_norm G hn₁ hn x_n x_next x₀
  have hexp :
      rexp (-(‖x_next - G.stepGamma n hn • x_n‖ ^ 2 / G.stepBeta n hn ^ 2) / 2) *
        rexp (-(‖x_n - G.gamma n • x₀‖ ^ 2 / G.beta n ^ 2) / 2) =
      rexp (-(‖x_next - G.gamma (n + 1) • x₀‖ ^ 2 / G.beta (n + 1) ^ 2) / 2) *
        rexp (-(‖x_n - reversePosteriorMean G n hn x_next x₀‖ ^ 2 /
          reversePosteriorVariance G n hn) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    linarith [hquad]
  have hprod_var :
      G.stepBeta n hn ^ 2 * G.beta n ^ 2 =
        G.beta (n + 1) ^ 2 * reversePosteriorVariance G n hn := by
    rw [reversePosteriorVariance_apply, mul_div_cancel₀ _ hβsucc.ne']
  have hdet_prod :
      (G.stepBeta n hn ^ 2) ^ Fintype.card ι * (G.beta n ^ 2) ^ Fintype.card ι =
        (G.beta (n + 1) ^ 2) ^ Fintype.card ι *
          (reversePosteriorVariance G n hn) ^ Fintype.card ι := by
    rw [← mul_pow (G.stepBeta n hn ^ 2) (G.beta n ^ 2) (Fintype.card ι),
      ← mul_pow (G.beta (n + 1) ^ 2) (reversePosteriorVariance G n hn) (Fintype.card ι),
      hprod_var]
  have hrpow :
      ((G.stepBeta n hn ^ 2) ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) *
        ((G.beta n ^ 2) ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) =
      ((G.beta (n + 1) ^ 2) ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) *
        ((reversePosteriorVariance G n hn) ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) := by
    rw [← Real.mul_rpow (pow_nonneg hsβ.le _) (pow_nonneg hβn.le _),
      ← Real.mul_rpow (pow_nonneg hβsucc.le _) (pow_nonneg hσ.le _), hdet_prod]
  set c : ℝ := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2)
  calc
    c * ((G.stepBeta n hn ^ 2) ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) *
        rexp (-(‖x_next - G.stepGamma n hn • x_n‖ ^ 2 / G.stepBeta n hn ^ 2) / 2) *
      (c * ((G.beta n ^ 2) ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) *
        rexp (-(‖x_n - G.gamma n • x₀‖ ^ 2 / G.beta n ^ 2) / 2))
      = c * c * (((G.stepBeta n hn ^ 2) ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) *
          ((G.beta n ^ 2) ^ Fintype.card ι) ^ (-(1 : ℝ) / 2)) *
        (rexp (-(‖x_next - G.stepGamma n hn • x_n‖ ^ 2 / G.stepBeta n hn ^ 2) / 2) *
          rexp (-(‖x_n - G.gamma n • x₀‖ ^ 2 / G.beta n ^ 2) / 2)) := by ring
    _ = c * c * (((G.beta (n + 1) ^ 2) ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) *
          ((reversePosteriorVariance G n hn) ^ Fintype.card ι) ^ (-(1 : ℝ) / 2)) *
        (rexp (-(‖x_next - G.gamma (n + 1) • x₀‖ ^ 2 / G.beta (n + 1) ^ 2) / 2) *
          rexp (-(‖x_n - reversePosteriorMean G n hn x_next x₀‖ ^ 2 /
            reversePosteriorVariance G n hn) / 2)) := by rw [hrpow, hexp]
    _ = c * ((G.beta (n + 1) ^ 2) ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) *
          rexp (-(‖x_next - G.gamma (n + 1) • x₀‖ ^ 2 / G.beta (n + 1) ^ 2) / 2) *
        (c * ((reversePosteriorVariance G n hn) ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) *
          rexp (-(‖x_n - reversePosteriorMean G n hn x_next x₀‖ ^ 2 /
            reversePosteriorVariance G n hn) / 2)) := by ring

/-- Exact multivariate Bayes Gaussian density ratio (`\label{sec:reverse_proof}`):
$\frac{p(x_{n+1} \mid x_n) \, p(x_n \mid x_0)}{p(x_{n+1} \mid x_0)} =
p_{\mathcal{N}(\overline{\mu}, \overline{\sigma}_n^2 \mathbf{I})}(x_n)$
on `EuclideanSpace ℝ (Fin d)` for $1 \le n < N$. -/
theorem bayes_isotropicGaussianPDFReal_reverse {d : ℕ} (G : TimeGrid) {n : ℕ} (hn₁ : 1 ≤ n)
    (hn : n < G.numSteps) (x_n x_next x₀ : EuclideanSpace ℝ (Fin d)) :
    (multivariateGaussianPDFReal (G.stepGamma n hn • x_n)
        (G.stepBeta n hn ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) x_next *
      multivariateGaussianPDFReal (G.gamma n • x₀)
        (G.beta n ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) x_n) /
      multivariateGaussianPDFReal (G.gamma (n + 1) • x₀)
        (G.beta (n + 1) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) x_next =
    multivariateGaussianPDFReal (reversePosteriorMean G n hn x_next x₀)
      (reversePosteriorVariance G n hn • (1 : Matrix (Fin d) (Fin d) ℝ)) x_n := by
  have hβsucc : 0 < G.beta (n + 1) ^ 2 :=
    pow_pos (G.beta_pos (Nat.succ_pos n) (Nat.succ_le_of_lt hn)) 2
  have hposDef : (G.beta (n + 1) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hβsucc
  have hden_pos :
      0 < multivariateGaussianPDFReal (G.gamma (n + 1) • x₀)
        (G.beta (n + 1) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) x_next :=
    multivariateGaussianPDFReal_pos hposDef.det_pos _ _
  rw [isotropicGaussianPDFReal_mul_reverse G hn₁ hn x_n x_next x₀,
    mul_div_cancel_left₀ _ hden_pos.ne']

end CompletingTheSquare

/-! ### Section 2.3: Forward Marginal, Joint Density, Conditional Kernel & Reverse Sampling -/

section ForwardAndReverseDisintegration

/-- Measurable shear equivalence $(x, u) \mapsto (x, c \cdot x + u)$ on $E \times E$ with inverse
$(x, y) \mapsto (x, y - c \cdot x)$. -/
private def linearShearEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (c : ℝ) :
    (E × E) ≃ᵐ (E × E) where
  toEquiv :=
    { toFun := fun p ↦ (p.1, c • p.1 + p.2)
      invFun := fun p ↦ (p.1, p.2 - c • p.1)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }
  measurable_toFun :=
    measurable_fst.prodMk ((measurable_fst.const_smul c).add measurable_snd)
  measurable_invFun :=
    measurable_fst.prodMk (measurable_snd.sub (measurable_fst.const_smul c))

/-- Product-measure preservation of `linearShearEquiv` on $E \times E$ for any translation-invariant
s-finite measure $\mu$. -/
private theorem map_linearShearEquiv_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [SFinite μ] [μ.IsAddLeftInvariant] (c : ℝ) :
    (μ.prod μ).map (linearShearEquiv (E := E) c) = μ.prod μ := by
  have hg : Measurable (Function.uncurry fun x y : E ↦ c • x + y) :=
    (measurable_fst.const_smul c).add measurable_snd
  have hpres : MeasurePreserving
      (fun p : E × E ↦ (id p.1, c • p.1 + p.2)) (μ.prod μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).skew_product hg
      (Filter.Eventually.of_forall fun x ↦ map_add_left_eq_self μ (c • x))
  exact hpres.map_eq

/-- 1D forward-step marginal law: if $X_n \sim \mathcal{N}(\gamma_n x_0, \beta_n^2)$ and
$Z_{n+1} \sim \mathcal{N}(0, 1)$ is independent of $X_n$, then
$X_{n+1} = \gamma(\Delta t_{n+1}) X_n + \beta(\Delta t_{n+1}) Z_{n+1} \sim
\mathcal{N}(\gamma_{n+1} x_0, \beta_{n+1}^2)$ for all $n < N$. -/
theorem hasLaw_forwardStep_marginal_1d {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) (x₀ : ℝ) {X_n Z_next : Ω → ℝ}
    (hX : HasLaw X_n (gaussianReal (G.gamma n * x₀) (G.beta n ^ 2).toNNReal) P)
    (hZ : HasLaw Z_next (gaussianReal 0 1) P)
    (hind : IndepFun X_n Z_next P) :
    HasLaw (fun ω ↦ G.stepGamma n hn * X_n ω + G.stepBeta n hn * Z_next ω)
      (gaussianReal (G.gamma (n + 1) * x₀) (G.beta (n + 1) ^ 2).toNNReal) P := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hU : HasLaw (fun ω ↦ G.stepGamma n hn * X_n ω)
      (gaussianReal (G.stepGamma n hn * (G.gamma n * x₀))
        (NNReal.mk (G.stepGamma n hn ^ 2) (sq_nonneg _) * (G.beta n ^ 2).toNNReal)) P :=
    gaussianReal_const_mul hX (G.stepGamma n hn)
  have hV : HasLaw (fun ω ↦ G.stepBeta n hn * Z_next ω)
      (gaussianReal (G.stepBeta n hn * 0)
        (NNReal.mk (G.stepBeta n hn ^ 2) (sq_nonneg _) * 1)) P :=
    gaussianReal_const_mul hZ (G.stepBeta n hn)
  have hindUV : IndepFun (fun ω ↦ G.stepGamma n hn * X_n ω)
      (fun ω ↦ G.stepBeta n hn * Z_next ω) P :=
    hind.comp (by fun_prop) (by fun_prop)
  have hsum := hindUV.hasLaw_add hU hV
  rw [gaussianReal_conv_gaussianReal] at hsum
  have hmean : G.stepGamma n hn * (G.gamma n * x₀) + G.stepBeta n hn * 0 =
      G.gamma (n + 1) * x₀ := by
    rw [G.gamma_succ hn]
    ring
  have hvar : NNReal.mk (G.stepGamma n hn ^ 2) (sq_nonneg _) * (G.beta n ^ 2).toNNReal +
      NNReal.mk (G.stepBeta n hn ^ 2) (sq_nonneg _) * 1 =
      (G.beta (n + 1) ^ 2).toNNReal := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_mk,
      Real.coe_toNNReal _ (sq_nonneg _)]
    have h := G.beta_sq_succ hn
    linarith
  rw [hmean, hvar] at hsum
  exact hsum

/-- Multivariate forward-step marginal law on `EuclideanSpace ℝ (Fin d)`: if
$X_n \sim \mathcal{N}(\gamma_n x_0, \beta_n^2 \mathbf{I})$ and
$Z_{n+1} \sim \mathcal{N}(\mathbf{0}, \mathbf{I})$ is independent of $X_n$, then
$X_{n+1} = \gamma(\Delta t_{n+1}) X_n + \beta(\Delta t_{n+1}) Z_{n+1} \sim
\mathcal{N}(\gamma_{n+1} x_0, \beta_{n+1}^2 \mathbf{I})$ for all $n < N$
(including $n = 0$). -/
theorem hasLaw_forwardStep_marginal {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) (x₀ : EuclideanSpace ℝ (Fin d))
    {X_n Z_next : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : HasLaw X_n
      (multivariateGaussian (G.gamma n • x₀) (G.beta n ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    (hZ : HasLaw Z_next (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P)
    (hind : IndepFun X_n Z_next P) :
    HasLaw (fun ω ↦ G.stepGamma n hn • X_n ω + G.stepBeta n hn • Z_next ω)
      (multivariateGaussian (G.gamma (n + 1) • x₀)
        (G.beta (n + 1) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hpsd_n : (G.beta n ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg _)
  have hU_map :
      (multivariateGaussian (G.gamma n • x₀)
        (G.beta n ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))).map
          (fun x ↦ G.stepGamma n hn • x) =
        multivariateGaussian (G.stepGamma n hn • (G.gamma n • x₀))
          (G.stepGamma n hn ^ 2 • (G.beta n ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
    simpa [zero_add] using
      map_add_smul_multivariateGaussian (G.gamma n • x₀) hpsd_n 0 (G.stepGamma n hn)
  have hV_map :
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (1 : Matrix (Fin d) (Fin d) ℝ)).map (fun z ↦ G.stepBeta n hn • z) =
        multivariateGaussian 0 (G.stepBeta n hn ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    simpa [zero_add] using
      map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        Matrix.PosSemidef.one 0 (G.stepBeta n hn)
  have hU : HasLaw (fun ω ↦ G.stepGamma n hn • X_n ω)
      (multivariateGaussian (G.stepGamma n hn • (G.gamma n • x₀))
        (G.stepGamma n hn ^ 2 • (G.beta n ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)))) P :=
    HasLaw.fun_comp (Y := fun x ↦ G.stepGamma n hn • x) ⟨by fun_prop, hU_map⟩ hX
  have hV : HasLaw (fun ω ↦ G.stepBeta n hn • Z_next ω)
      (multivariateGaussian 0 (G.stepBeta n hn ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P :=
    HasLaw.fun_comp (Y := fun z ↦ G.stepBeta n hn • z) ⟨by fun_prop, hV_map⟩ hZ
  have hindUV : IndepFun (fun ω ↦ G.stepGamma n hn • X_n ω)
      (fun ω ↦ G.stepBeta n hn • Z_next ω) P :=
    hind.comp (by fun_prop) (by fun_prop)
  have hsum := hindUV.hasLaw_add hU hV
  have hpsd_U :
      (G.stepGamma n hn ^ 2 • (G.beta n ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))).PosSemidef :=
    hpsd_n.smul (sq_nonneg _)
  have hpsd_V : (G.stepBeta n hn ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg _)
  rw [multivariateGaussian_conv_multivariateGaussian _ _ hpsd_U hpsd_V] at hsum
  have hmean : G.stepGamma n hn • (G.gamma n • x₀) + 0 = G.gamma (n + 1) • x₀ := by
    rw [add_zero, smul_smul, mul_comm, ← G.gamma_succ hn]
  have hcov : G.stepGamma n hn ^ 2 • (G.beta n ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) +
      G.stepBeta n hn ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) =
      G.beta (n + 1) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [smul_smul, ← add_smul, mul_comm (G.stepGamma n hn ^ 2), G.beta_sq_succ hn]
  rw [hmean, hcov] at hsum
  exact hsum

/-- 1D joint forward-reverse density presentation: for $1 \le n < N$, the joint distribution of
$(X_n, X_{n+1})$ has density
$p(x_{n+1} \mid x_n) p(x_n \mid x_0) =
p(x_{n+1} \mid x_0) \, p_{\mathcal{N}(\overline{\mu}(x_{n+1}, x_0), \overline{\sigma}_n^2)}(x_n)$
with respect to product Lebesgue measure on $\mathbb{R} \times \mathbb{R}$. -/
theorem joint_density_forward_reverse_1d {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (G : TimeGrid) {n : ℕ} (hn₁ : 1 ≤ n) (hn : n < G.numSteps) (x₀ : ℝ) {X_n Z_next : Ω → ℝ}
    (hX : HasLaw X_n (gaussianReal (G.gamma n * x₀) (G.beta n ^ 2).toNNReal) P)
    (hZ : HasLaw Z_next (gaussianReal 0 1) P)
    (hind : IndepFun X_n Z_next P) :
    P.map (fun ω ↦ (X_n ω, G.stepGamma n hn * X_n ω + G.stepBeta n hn * Z_next ω)) =
      ((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity (fun p ↦
        ENNReal.ofReal
          (gaussianPDFReal (G.gamma (n + 1) * x₀) (G.beta (n + 1) ^ 2).toNNReal p.2 *
            gaussianPDFReal (reversePosteriorMean1D G n hn p.2 x₀)
              (reversePosteriorVariance G n hn).toNNReal p.1)) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hsβ : 0 < G.stepBeta n hn := G.stepBeta_pos n hn
  have hβn : 0 < G.beta n := G.beta_pos hn₁ hn.le
  have hVn : (G.beta n ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (pow_pos hβn 2)).ne'
  have hVs : (G.stepBeta n hn ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (pow_pos hsβ 2)).ne'
  have hW : HasLaw (fun ω ↦ G.stepBeta n hn * Z_next ω)
      (gaussianReal 0 (G.stepBeta n hn ^ 2).toNNReal) P := by
    have h := gaussianReal_const_mul hZ (G.stepBeta n hn)
    have hm : G.stepBeta n hn * 0 = 0 := mul_zero _
    have hv : NNReal.mk (G.stepBeta n hn ^ 2) (sq_nonneg _) * 1 =
        (G.stepBeta n hn ^ 2).toNNReal := by
      apply NNReal.coe_injective
      simp [Real.coe_toNNReal _ (sq_nonneg _)]
    rwa [hm, hv] at h
  have hindXW : IndepFun X_n (fun ω ↦ G.stepBeta n hn * Z_next ω) P :=
    hind.comp measurable_id (by fun_prop)
  have hprodLaw := hindXW.hasLaw_prod hX hW
  have hcomp :
      (fun ω ↦ (X_n ω, G.stepGamma n hn * X_n ω + G.stepBeta n hn * Z_next ω)) =
        (linearShearEquiv (E := ℝ) (G.stepGamma n hn)) ∘
          (fun ω ↦ (X_n ω, G.stepBeta n hn * Z_next ω)) := by
    funext ω
    simp [linearShearEquiv, smul_eq_mul]
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hprodLaw.aemeasurable,
    hprodLaw.map_eq, gaussianReal_of_var_ne_zero _ hVn, gaussianReal_of_var_ne_zero _ hVs,
    MeasureTheory.prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    MeasurableEquiv.map_withDensity, map_linearShearEquiv_prod]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  have hsymm1 : ((linearShearEquiv (E := ℝ) (G.stepGamma n hn)).symm p).1 = p.1 := rfl
  have hsymm2 : ((linearShearEquiv (E := ℝ) (G.stepGamma n hn)).symm p).2 =
      p.2 - G.stepGamma n hn * p.1 := by
    simp [linearShearEquiv, smul_eq_mul]
  simp only [hsymm1, hsymm2, gaussianPDF_def]
  have hshift :
      gaussianPDFReal 0 (G.stepBeta n hn ^ 2).toNNReal (p.2 - G.stepGamma n hn * p.1) =
        gaussianPDFReal (G.stepGamma n hn * p.1) (G.stepBeta n hn ^ 2).toNNReal p.2 := by
    rw [gaussianPDFReal_sub, zero_add]
  rw [hshift, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    mul_comm (gaussianPDFReal (G.gamma n * x₀) _ p.1),
    gaussianPDFReal_mul_reverse G hn₁ hn p.1 p.2 x₀]

/-- Multivariate joint forward-reverse density presentation on `EuclideanSpace ℝ (Fin d)`:
for $1 \le n < N$, the joint distribution of $(X_n, X_{n+1})$ has density
$p(x_{n+1} \mid x_n) \, p(x_n \mid x_0) =
p(x_{n+1} \mid x_0) \,
p_{\mathcal{N}(\overline{\mu}(x_{n+1}, x_0), \overline{\sigma}_n^2 \mathbf{I})}(x_n)$
with respect to product Lebesgue measure. -/
theorem joint_density_forward_reverse_multi {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (G : TimeGrid) {n : ℕ} (hn₁ : 1 ≤ n) (hn : n < G.numSteps)
    (x₀ : EuclideanSpace ℝ (Fin d)) {X_n Z_next : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : HasLaw X_n
      (multivariateGaussian (G.gamma n • x₀) (G.beta n ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    (hZ : HasLaw Z_next (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P)
    (hind : IndepFun X_n Z_next P) :
    P.map (fun ω ↦ (X_n ω, G.stepGamma n hn • X_n ω + G.stepBeta n hn • Z_next ω)) =
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d)))).withDensity (fun p ↦
          ENNReal.ofReal
            (multivariateGaussianPDFReal (G.gamma (n + 1) • x₀)
                (G.beta (n + 1) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) p.2 *
              multivariateGaussianPDFReal (reversePosteriorMean G n hn p.2 x₀)
                (reversePosteriorVariance G n hn • (1 : Matrix (Fin d) (Fin d) ℝ)) p.1)) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hsβ : 0 < G.stepBeta n hn ^ 2 := pow_pos (G.stepBeta_pos n hn) 2
  have hβn : 0 < G.beta n ^ 2 := pow_pos (G.beta_pos hn₁ hn.le) 2
  have hpd_n : (G.beta n ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hβn
  have hpd_s : (G.stepBeta n hn ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hsβ
  have hW_map :
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (1 : Matrix (Fin d) (Fin d) ℝ)).map (fun z ↦ G.stepBeta n hn • z) =
        multivariateGaussian 0 (G.stepBeta n hn ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    simpa [zero_add] using
      map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        Matrix.PosSemidef.one 0 (G.stepBeta n hn)
  have hW : HasLaw (fun ω ↦ G.stepBeta n hn • Z_next ω)
      (multivariateGaussian 0 (G.stepBeta n hn ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P :=
    HasLaw.fun_comp (Y := fun z ↦ G.stepBeta n hn • z) ⟨by fun_prop, hW_map⟩ hZ
  have hindXW : IndepFun X_n (fun ω ↦ G.stepBeta n hn • Z_next ω) P :=
    hind.comp measurable_id (by fun_prop)
  have hprodLaw := hindXW.hasLaw_prod hX hW
  have hcomp :
      (fun ω ↦ (X_n ω, G.stepGamma n hn • X_n ω + G.stepBeta n hn • Z_next ω)) =
        (linearShearEquiv (E := EuclideanSpace ℝ (Fin d)) (G.stepGamma n hn)) ∘
          (fun ω ↦ (X_n ω, G.stepBeta n hn • Z_next ω)) := by
    funext ω
    rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hprodLaw.aemeasurable,
    hprodLaw.map_eq, multivariateGaussian_eq_withDensity hpd_n,
    multivariateGaussian_eq_withDensity hpd_s,
    MeasureTheory.prod_withDensity (measurable_multivariateGaussianPDF _ _)
      (measurable_multivariateGaussianPDF _ _),
    MeasurableEquiv.map_withDensity, map_linearShearEquiv_prod]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  have hsymm1 :
      ((linearShearEquiv (E := EuclideanSpace ℝ (Fin d)) (G.stepGamma n hn)).symm p).1 = p.1 :=
    rfl
  have hsymm2 :
      ((linearShearEquiv (E := EuclideanSpace ℝ (Fin d)) (G.stepGamma n hn)).symm p).2 =
        p.2 - G.stepGamma n hn • p.1 := rfl
  simp only [hsymm1, hsymm2, multivariateGaussianPDF_def]
  have hshift :
      multivariateGaussianPDFReal 0 (G.stepBeta n hn ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))
          (p.2 - G.stepGamma n hn • p.1) =
        multivariateGaussianPDFReal (G.stepGamma n hn • p.1)
          (G.stepBeta n hn ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) p.2 := by
    simp only [multivariateGaussianPDFReal_def, sub_zero]
  rw [hshift, ← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _),
    mul_comm (multivariateGaussianPDFReal (G.gamma n • x₀) _ p.1),
    isotropicGaussianPDFReal_mul_reverse G hn₁ hn p.1 p.2 x₀]

/-- 1D reverse posterior Markov kernel
$x_{n+1} \mapsto \mathcal{N}(\overline{\mu}(x_{n+1}, x_0, t_{n+1}), \overline{\sigma}_n^2)$. -/
def reverseGaussianKernel1D (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) (x₀ : ℝ) :
    Kernel ℝ ℝ where
  toFun x_next := gaussianReal (reversePosteriorMean1D G n hn x_next x₀)
    (reversePosteriorVariance G n hn).toNNReal
  measurable' := by
    have hm : Measurable (fun x_next ↦ reversePosteriorMean1D G n hn x_next x₀) := by
      rw [funext fun x_next ↦ reversePosteriorMean1D_apply G n hn x_next x₀]
      fun_prop
    exact measurable_gaussianReal.comp (hm.prodMk measurable_const)

/-- Definitional function equality for `reverseGaussianKernel1D`. -/
theorem reverseGaussianKernel1D_def (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) (x₀ : ℝ) :
    (reverseGaussianKernel1D G n hn x₀ : ℝ → Measure ℝ) =
      fun x_next ↦ gaussianReal (reversePosteriorMean1D G n hn x_next x₀)
        (reversePosteriorVariance G n hn).toNNReal := rfl

/-- Pointwise evaluation of `reverseGaussianKernel1D`. -/
@[simp, grind =]
theorem reverseGaussianKernel1D_apply (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps)
    (x₀ x_next : ℝ) :
    reverseGaussianKernel1D G n hn x₀ x_next =
      gaussianReal (reversePosteriorMean1D G n hn x_next x₀)
        (reversePosteriorVariance G n hn).toNNReal := rfl

/-- `reverseGaussianKernel1D` is a Markov kernel. -/
instance instIsMarkovKernelReverseGaussianKernel1D (G : TimeGrid) (n : ℕ)
    (hn : n < G.numSteps) (x₀ : ℝ) :
    IsMarkovKernel (reverseGaussianKernel1D G n hn x₀) where
  isProbabilityMeasure x_next := by
    rw [reverseGaussianKernel1D_apply]
    infer_instance

/-- Multivariate reverse posterior Markov kernel
$x_{n+1} \mapsto \mathcal{N}(\overline{\mu}(x_{n+1}, x_0, t_{n+1}),
\overline{\sigma}_n^2 \mathbf{I})$ on `EuclideanSpace ℝ (Fin d)`. -/
def reverseGaussianKernel {d : ℕ} (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) where
  toFun x_next := multivariateGaussian (reversePosteriorMean G n hn x_next x₀)
    (reversePosteriorVariance G n hn • (1 : Matrix (Fin d) (Fin d) ℝ))
  measurable' := by
    have hm : Measurable (fun x_next ↦ reversePosteriorMean G n hn x_next x₀) := by
      rw [funext fun x_next ↦ reversePosteriorMean_apply G n hn x_next x₀]
      fun_prop
    exact measurable_multivariateGaussian.comp (hm.prodMk measurable_const)

/-- Definitional function equality for `reverseGaussianKernel`. -/
theorem reverseGaussianKernel_def {d : ℕ} (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (reverseGaussianKernel G n hn x₀ :
        EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) =
      fun x_next ↦ multivariateGaussian (reversePosteriorMean G n hn x_next x₀)
        (reversePosteriorVariance G n hn • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

/-- Pointwise evaluation of `reverseGaussianKernel`. -/
@[simp, grind =]
theorem reverseGaussianKernel_apply {d : ℕ} (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps)
    (x₀ x_next : EuclideanSpace ℝ (Fin d)) :
    reverseGaussianKernel G n hn x₀ x_next =
      multivariateGaussian (reversePosteriorMean G n hn x_next x₀)
        (reversePosteriorVariance G n hn • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

/-- `reverseGaussianKernel` is a Markov kernel. -/
instance instIsMarkovKernelReverseGaussianKernel {d : ℕ} (G : TimeGrid) (n : ℕ)
    (hn : n < G.numSteps) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsMarkovKernel (reverseGaussianKernel G n hn x₀) where
  isProbabilityMeasure x_next := by
    rw [reverseGaussianKernel_apply]
    infer_instance

/-- At $n = 0$, `reverseGaussianKernel` reduces pointwise to the Dirac mass $\delta_{x_0}$. -/
theorem reverseGaussianKernel_zero {d : ℕ} (G : TimeGrid) (hn : 0 < G.numSteps)
    (x₀ x_next : EuclideanSpace ℝ (Fin d)) :
    reverseGaussianKernel G 0 hn x₀ x_next = Measure.dirac x₀ := by
  rw [reverseGaussianKernel_apply, reversePosteriorMean_zero G hn x_next x₀,
    reversePosteriorVariance_zero G hn, zero_smul, multivariateGaussian_zero_right]

/-- At $n = 0$, `reverseGaussianKernel1D` reduces pointwise to the Dirac mass $\delta_{x_0}$. -/
theorem reverseGaussianKernel1D_zero (G : TimeGrid) (hn : 0 < G.numSteps) (x₀ x_next : ℝ) :
    reverseGaussianKernel1D G 0 hn x₀ x_next = Measure.dirac x₀ := by
  rw [reverseGaussianKernel1D_apply, reversePosteriorMean1D_zero G hn x_next x₀,
    reversePosteriorVariance_zero G hn, Real.toNNReal_zero, gaussianReal_zero_var]

/-- Proposition 2 (`\label{prop:reverse_prop}`, 1D): for $1 \le n < N$, the regular conditional
distribution of $X_n$ given $X_{n+1}$ (with initial state $x_0$) is almost everywhere equal to
`reverseGaussianKernel1D G n hn x₀`, i.e.,
$x_{n+1} \mapsto \mathcal{N}(\overline{\mu}(x_{n+1}, x_0), \overline{\sigma}_n^2)$. -/
theorem condDistrib_reverse_eq_gaussian_1d {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (G : TimeGrid) {n : ℕ} (hn₁ : 1 ≤ n) (hn : n < G.numSteps) (x₀ : ℝ)
    {X_n Z_next : Ω → ℝ}
    (hX : HasLaw X_n (gaussianReal (G.gamma n * x₀) (G.beta n ^ 2).toNNReal) P)
    (hZ : HasLaw Z_next (gaussianReal 0 1) P)
    (hind : IndepFun X_n Z_next P) :
    condDistrib X_n (fun ω ↦ G.stepGamma n hn * X_n ω + G.stepBeta n hn * Z_next ω) P
      =ᵐ[P.map (fun ω ↦ G.stepGamma n hn * X_n ω + G.stepBeta n hn * Z_next ω)]
      reverseGaussianKernel1D G n hn x₀ := by
  let X_next : Ω → ℝ := fun ω ↦ G.stepGamma n hn * X_n ω + G.stepBeta n hn * Z_next ω
  have hX_ae : AEMeasurable X_n P := hX.aemeasurable
  have hZ_ae : AEMeasurable Z_next P := hZ.aemeasurable
  have hXnext_ae : AEMeasurable X_next P := by fun_prop
  refine condDistrib_ae_eq_of_measure_eq_compProd hXnext_ae hX_ae ?_
  have hmarg := hasLaw_forwardStep_marginal_1d G n hn x₀ hX hZ hind
  have hβsucc : 0 < G.beta (n + 1) := G.beta_pos (Nat.succ_pos n) (Nat.succ_le_of_lt hn)
  have hVsucc : (G.beta (n + 1) ^ 2).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (pow_pos hβsucc 2)).ne'
  have hσ : 0 < reversePosteriorVariance G n hn := reversePosteriorVariance_pos G hn₁ hn
  have hVσ : (reversePosteriorVariance G n hn).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr hσ).ne'
  let g : ℝ → ℝ → ℝ≥0∞ := fun x_next x_n ↦
    gaussianPDF (reversePosteriorMean1D G n hn x_next x₀)
      (reversePosteriorVariance G n hn).toNNReal x_n
  have hg_meas : Measurable (Function.uncurry g) := by
    have hmean_meas : Measurable fun p : ℝ × ℝ ↦ reversePosteriorMean1D G n hn p.1 x₀ := by
      rw [funext fun p : ℝ × ℝ ↦ reversePosteriorMean1D_apply G n hn p.1 x₀]
      fun_prop
    exact measurable_uncurry_gaussianPDF.comp
      (hmean_meas.prodMk (measurable_const.prodMk measurable_snd))
  have hker_eq :
      reverseGaussianKernel1D G n hn x₀ =
        Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ)) g := by
    ext x_next : 1
    rw [reverseGaussianKernel1D_apply, gaussianReal_of_var_ne_zero _ hVσ,
      Kernel.withDensity_apply _ hg_meas, Kernel.const_apply]
  have _ : IsSFiniteKernel (Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ)) g) :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ gaussianPDF_ne_top
  have hrhs :
      P.map X_next ⊗ₘ reverseGaussianKernel1D G n hn x₀ =
        ((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity (fun p ↦
          ENNReal.ofReal
            (gaussianPDFReal (G.gamma (n + 1) * x₀) (G.beta (n + 1) ^ 2).toNNReal p.1 *
              gaussianPDFReal (reversePosteriorMean1D G n hn p.1 x₀)
                (reversePosteriorVariance G n hn).toNNReal p.2)) := by
    rw [hmarg.map_eq, gaussianReal_of_var_ne_zero _ hVsucc, hker_eq,
      Measure.withDensity_compProd_withDensity (measurable_gaussianPDF _ _) hg_meas,
      Measure.compProd_const]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [g, gaussianPDF_def, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  have hswap_joint :
      P.map (fun ω ↦ (X_next ω, X_n ω)) =
        (P.map (fun ω ↦ (X_n ω, X_next ω))).map MeasurableEquiv.prodComm := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hX_ae.prodMk hXnext_ae)]
    rfl
  rw [hrhs, hswap_joint, joint_density_forward_reverse_1d G hn₁ hn x₀ hX hZ hind,
    MeasurableEquiv.map_withDensity]
  have hvol_swap :
      ((volume : Measure ℝ).prod (volume : Measure ℝ)).map MeasurableEquiv.prodComm =
        (volume : Measure ℝ).prod (volume : Measure ℝ) := Measure.prod_swap
  rw [hvol_swap]
  rfl

/-- Proposition 2 (`\label{prop:reverse_prop}`, multivariate on `EuclideanSpace ℝ (Fin d)`):
for $1 \le n < N$, the regular conditional distribution of $X_n$ given $X_{n+1}$
(with initial state $x_0$) is almost everywhere equal to `reverseGaussianKernel G n hn x₀`, i.e.,
$x_{n+1} \mapsto \mathcal{N}(\overline{\mu}(x_{n+1}, x_0), \overline{\sigma}_n^2 \mathbf{I})$. -/
theorem condDistrib_reverse_eq_gaussian {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (G : TimeGrid) {n : ℕ} (hn₁ : 1 ≤ n) (hn : n < G.numSteps)
    (x₀ : EuclideanSpace ℝ (Fin d)) {X_n Z_next : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : HasLaw X_n
      (multivariateGaussian (G.gamma n • x₀) (G.beta n ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    (hZ : HasLaw Z_next (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P)
    (hind : IndepFun X_n Z_next P) :
    condDistrib X_n (fun ω ↦ G.stepGamma n hn • X_n ω + G.stepBeta n hn • Z_next ω) P
      =ᵐ[P.map (fun ω ↦ G.stepGamma n hn • X_n ω + G.stepBeta n hn • Z_next ω)]
      reverseGaussianKernel G n hn x₀ := by
  let E := EuclideanSpace ℝ (Fin d)
  let X_next : Ω → E := fun ω ↦ G.stepGamma n hn • X_n ω + G.stepBeta n hn • Z_next ω
  have hX_ae : AEMeasurable X_n P := hX.aemeasurable
  have hZ_ae : AEMeasurable Z_next P := hZ.aemeasurable
  have hXnext_ae : AEMeasurable X_next P := by fun_prop
  refine condDistrib_ae_eq_of_measure_eq_compProd hXnext_ae hX_ae ?_
  have hmarg := hasLaw_forwardStep_marginal G n hn x₀ hX hZ hind
  have hβsucc : 0 < G.beta (n + 1) ^ 2 :=
    pow_pos (G.beta_pos (Nat.succ_pos n) (Nat.succ_le_of_lt hn)) 2
  have hpd_succ : (G.beta (n + 1) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hβsucc
  have hσ : 0 < reversePosteriorVariance G n hn := reversePosteriorVariance_pos G hn₁ hn
  have hpd_σ : (reversePosteriorVariance G n hn • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hσ
  let g : E → E → ℝ≥0∞ := fun x_next x_n ↦
    multivariateGaussianPDF (reversePosteriorMean G n hn x_next x₀)
      (reversePosteriorVariance G n hn • (1 : Matrix (Fin d) (Fin d) ℝ)) x_n
  have hg_meas : Measurable (Function.uncurry g) := by
    have hreal : Function.uncurry g = fun p : E × E ↦
        ENNReal.ofReal ((2 * π) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
          ((reversePosteriorVariance G n hn) ^ Fintype.card (Fin d)) ^ (-(1 : ℝ) / 2) *
          rexp (-(‖p.2 - reversePosteriorMean G n hn p.1 x₀‖ ^ 2 /
            reversePosteriorVariance G n hn) / 2)) := by
      funext ⟨x_next, x_n⟩
      simp only [Function.uncurry_apply_pair, g, multivariateGaussianPDF_def,
        multivariateGaussianPDFReal_smul_one _ hσ]
    rw [hreal]
    have hmean_meas : Measurable fun p : E × E ↦ reversePosteriorMean G n hn p.1 x₀ := by
      rw [funext fun p : E × E ↦ reversePosteriorMean_apply G n hn p.1 x₀]
      fun_prop
    have hdiff : Measurable fun p : E × E ↦ p.2 - reversePosteriorMean G n hn p.1 x₀ :=
      measurable_snd.sub hmean_meas
    fun_prop
  have hker_eq :
      reverseGaussianKernel G n hn x₀ =
        Kernel.withDensity (Kernel.const E (volume : Measure E)) g := by
    ext x_next : 1
    rw [reverseGaussianKernel_apply, multivariateGaussian_eq_withDensity hpd_σ,
      Kernel.withDensity_apply _ hg_meas, Kernel.const_apply]
  have _ : IsSFiniteKernel (Kernel.withDensity (Kernel.const E (volume : Measure E)) g) :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ multivariateGaussianPDF_ne_top _ _ _
  have hrhs :
      P.map X_next ⊗ₘ reverseGaussianKernel G n hn x₀ =
        ((volume : Measure E).prod (volume : Measure E)).withDensity (fun p ↦
          ENNReal.ofReal
            (multivariateGaussianPDFReal (G.gamma (n + 1) • x₀)
                (G.beta (n + 1) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) p.1 *
              multivariateGaussianPDFReal (reversePosteriorMean G n hn p.1 x₀)
                (reversePosteriorVariance G n hn • (1 : Matrix (Fin d) (Fin d) ℝ)) p.2)) := by
    rw [hmarg.map_eq, multivariateGaussian_eq_withDensity hpd_succ, hker_eq,
      Measure.withDensity_compProd_withDensity (measurable_multivariateGaussianPDF _ _) hg_meas,
      Measure.compProd_const]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [g, multivariateGaussianPDF_def,
      ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _)]
  have hswap_joint :
      P.map (fun ω ↦ (X_next ω, X_n ω)) =
        (P.map (fun ω ↦ (X_n ω, X_next ω))).map MeasurableEquiv.prodComm := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hX_ae.prodMk hXnext_ae)]
    rfl
  rw [hrhs, hswap_joint, joint_density_forward_reverse_multi G hn₁ hn x₀ hX hZ hind,
    MeasurableEquiv.map_withDensity]
  have hvol_swap :
      ((volume : Measure E).prod (volume : Measure E)).map MeasurableEquiv.prodComm =
        (volume : Measure E).prod (volume : Measure E) := Measure.prod_swap
  rw [hvol_swap]
  rfl

/-- Boundary case $n = 0$ (1D, Section 2.3 lines 243–244): when $X_0 \sim \mathcal{N}(\gamma_0 x_0,
\beta_0^2) = \delta_{x_0}$, the conditional distribution of $X_0$ given $X_1$ agrees almost
everywhere with `reverseGaussianKernel1D G 0 hn x₀` (the constant Dirac kernel $x_1 \mapsto
\delta_{x_0}$). -/
theorem condDistrib_reverse_zero_eq_dirac_1d {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (G : TimeGrid) (hn : 0 < G.numSteps) (x₀ : ℝ) {X₀ Z₁ : Ω → ℝ}
    (hX : HasLaw X₀ (gaussianReal (G.gamma 0 * x₀) (G.beta 0 ^ 2).toNNReal) P)
    (hZ : HasLaw Z₁ (gaussianReal 0 1) P) :
    condDistrib X₀ (fun ω ↦ G.stepGamma 0 hn * X₀ ω + G.stepBeta 0 hn * Z₁ ω) P
      =ᵐ[P.map (fun ω ↦ G.stepGamma 0 hn * X₀ ω + G.stepBeta 0 hn * Z₁ ω)]
      Kernel.const ℝ (Measure.dirac x₀) := by
  have hdirac : gaussianReal (G.gamma 0 * x₀) (G.beta 0 ^ 2).toNNReal = Measure.dirac x₀ := by
    rw [G.gamma_zero, one_mul, G.beta_zero, zero_pow two_ne_zero, Real.toNNReal_zero,
      gaussianReal_zero_var]
  rw [hdirac] at hX
  have hae : X₀ =ᵐ[P] fun _ ↦ x₀ := hX.ae_eq_of_dirac
  let X₁ : Ω → ℝ := fun ω ↦ G.stepGamma 0 hn * X₀ ω + G.stepBeta 0 hn * Z₁ ω
  have hX_ae : AEMeasurable X₀ P := hX.aemeasurable
  have hZ_ae : AEMeasurable Z₁ P := hZ.aemeasurable
  have hX₁_ae : AEMeasurable X₁ P := by fun_prop
  rw [condDistrib_congr_left hae]
  filter_upwards [condDistrib_const hX₁_ae x₀] with x₁ hx₁
  rw [hx₁, Kernel.deterministic_apply, Kernel.const_apply]

/-- Boundary case $n = 0$ (1D): `condDistrib` of $X_0$ given $X_1$ agrees almost everywhere
with `reverseGaussianKernel1D G 0 hn x₀`. -/
theorem condDistrib_reverse_zero_eq_reverseGaussianKernel_1d {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (G : TimeGrid) (hn : 0 < G.numSteps) (x₀ : ℝ)
    {X₀ Z₁ : Ω → ℝ}
    (hX : HasLaw X₀ (gaussianReal (G.gamma 0 * x₀) (G.beta 0 ^ 2).toNNReal) P)
    (hZ : HasLaw Z₁ (gaussianReal 0 1) P) :
    condDistrib X₀ (fun ω ↦ G.stepGamma 0 hn * X₀ ω + G.stepBeta 0 hn * Z₁ ω) P
      =ᵐ[P.map (fun ω ↦ G.stepGamma 0 hn * X₀ ω + G.stepBeta 0 hn * Z₁ ω)]
      reverseGaussianKernel1D G 0 hn x₀ := by
  filter_upwards [condDistrib_reverse_zero_eq_dirac_1d G hn x₀ hX hZ] with x₁ hx₁
  rw [hx₁, Kernel.const_apply, reverseGaussianKernel1D_zero]

/-- Boundary case $n = 0$ (`\label{prop:reverse_prop}` extension, lines 243–244, multivariate on
`EuclideanSpace ℝ (Fin d)`): when $X_0 \sim \mathcal{N}(\gamma_0 x_0, \beta_0^2 \mathbf{I}) =
\delta_{x_0}$, the conditional distribution of $X_0$ given $X_1$ agrees almost everywhere with
the constant Dirac kernel $x_1 \mapsto \delta_{x_0}$ (which equals
`reverseGaussianKernel G 0 hn x₀`). -/
theorem condDistrib_reverse_zero_eq_dirac {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (G : TimeGrid) (hn : 0 < G.numSteps)
    (x₀ : EuclideanSpace ℝ (Fin d)) {X₀ Z₁ : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : HasLaw X₀
      (multivariateGaussian (G.gamma 0 • x₀) (G.beta 0 ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    (hZ : HasLaw Z₁ (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P) :
    condDistrib X₀ (fun ω ↦ G.stepGamma 0 hn • X₀ ω + G.stepBeta 0 hn • Z₁ ω) P
      =ᵐ[P.map (fun ω ↦ G.stepGamma 0 hn • X₀ ω + G.stepBeta 0 hn • Z₁ ω)]
      Kernel.const (EuclideanSpace ℝ (Fin d)) (Measure.dirac x₀) := by
  have hdirac :
      multivariateGaussian (G.gamma 0 • x₀) (G.beta 0 ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        Measure.dirac x₀ := by
    rw [G.gamma_zero, one_smul, G.beta_zero, zero_pow two_ne_zero, zero_smul,
      multivariateGaussian_zero_right]
  rw [hdirac] at hX
  have hae : X₀ =ᵐ[P] fun _ ↦ x₀ := hX.ae_eq_of_dirac
  let X₁ : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ G.stepGamma 0 hn • X₀ ω + G.stepBeta 0 hn • Z₁ ω
  have hX_ae : AEMeasurable X₀ P := hX.aemeasurable
  have hZ_ae : AEMeasurable Z₁ P := hZ.aemeasurable
  have hX₁_ae : AEMeasurable X₁ P := by fun_prop
  rw [condDistrib_congr_left hae]
  filter_upwards [condDistrib_const hX₁_ae x₀] with x₁ hx₁
  rw [hx₁, Kernel.deterministic_apply, Kernel.const_apply]

/-- Boundary case $n = 0$ on `EuclideanSpace ℝ (Fin d)`: `condDistrib` of $X_0$ given $X_1$
agrees almost everywhere with `reverseGaussianKernel G 0 hn x₀`. -/
theorem condDistrib_reverse_zero_eq_reverseGaussianKernel {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (G : TimeGrid) (hn : 0 < G.numSteps)
    (x₀ : EuclideanSpace ℝ (Fin d)) {X₀ Z₁ : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : HasLaw X₀
      (multivariateGaussian (G.gamma 0 • x₀) (G.beta 0 ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    (hZ : HasLaw Z₁ (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P) :
    condDistrib X₀ (fun ω ↦ G.stepGamma 0 hn • X₀ ω + G.stepBeta 0 hn • Z₁ ω) P
      =ᵐ[P.map (fun ω ↦ G.stepGamma 0 hn • X₀ ω + G.stepBeta 0 hn • Z₁ ω)]
      reverseGaussianKernel G 0 hn x₀ := by
  filter_upwards [condDistrib_reverse_zero_eq_dirac G hn x₀ hX hZ] with x₁ hx₁
  rw [hx₁, Kernel.const_apply, reverseGaussianKernel_zero]

private theorem condDistrib_reverse_eq_gaussian_of_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (G : TimeGrid) {n : ℕ} (hn₁ : 1 ≤ n)
    (hn : n < G.numSteps) (x₀ : EuclideanSpace ℝ (Fin d))
    {X_n X_next Z_next : Ω → EuclideanSpace ℝ (Fin d)}
    (hsucc : ∀ ω, X_next ω = G.stepGamma n hn • X_n ω + G.stepBeta n hn • Z_next ω)
    (hX : HasLaw X_n
      (multivariateGaussian (G.gamma n • x₀) (G.beta n ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    (hZ : HasLaw Z_next (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hind : IndepFun Z_next X_n P) :
    condDistrib X_n X_next P =ᵐ[P.map X_next] reverseGaussianKernel G n hn x₀ := by
  have hXnext : X_next = fun ω ↦ G.stepGamma n hn • X_n ω + G.stepBeta n hn • Z_next ω :=
    funext hsucc
  have hZ' : HasLaw Z_next (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P := by
    rwa [multivariateGaussian_zero_one]
  rw [hXnext]
  exact condDistrib_reverse_eq_gaussian G hn₁ hn x₀ hX hZ' hind.symm

/-- Proposition 2 (`\label{prop:reverse_prop}`) instantiated along the continuous-time
Ornstein--Uhlenbeck trajectory `forwardOUMulti`: for $1 \le n < N$, the conditional distribution
of $\mathbf{X}_{t_n}$ given $\mathbf{X}_{t_{n+1}}$ equals `reverseGaussianKernel G n hn x₀`
almost everywhere. -/
theorem condDistrib_forwardOUMulti_reverse {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hindB : iIndepFun (fun i ω t ↦ B i t ω) P)
    (G : TimeGrid) {n : ℕ} (hn₁ : 1 ≤ n) (hn : n < G.numSteps)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    condDistrib (fun ω ↦ forwardOUMulti x₀ B (G.timePoint n).toNNReal ω)
      (fun ω ↦ forwardOUMulti x₀ B (G.timePoint (n + 1)).toNNReal ω) P
      =ᵐ[P.map (fun ω ↦ forwardOUMulti x₀ B (G.timePoint (n + 1)).toNNReal ω)]
      reverseGaussianKernel G n hn x₀ := by
  obtain ⟨hstep, hZ_raw, hind⟩ := forwardOUMulti_grid_step_decomposition hB hindB G x₀ hn
  have hX_raw := hasLaw_forwardOUMulti hB hindB x₀ (G.timePoint n).toNNReal
  have htime : ((G.timePoint n).toNNReal : ℝ) = G.timePoint n :=
    Real.coe_toNNReal _ (G.timePoint_nonneg n)
  have hmean : gammaSchedule ((G.timePoint n).toNNReal : ℝ) • x₀ = G.gamma n • x₀ := by
    rw [htime]; rfl
  have hcov :
      betaSchedule ((G.timePoint n).toNNReal : ℝ) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) =
        G.beta n ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [htime]; rfl
  rw [hmean, hcov] at hX_raw
  have hind_n :=
    hind.comp measurable_id (measurable_pi_apply (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)))
  dsimp only [Function.comp_def, id_eq] at hind_n
  exact condDistrib_reverse_eq_gaussian_of_eq G hn₁ hn x₀ hstep hX_raw hZ_raw hind_n

/-- Proposition 2 (`\label{prop:reverse_prop}`) instantiated along the discrete forward Markov
chain `forwardChainMulti`: for $1 \le n < N$, the conditional distribution of $\mathbf{X}_n$
given $\mathbf{X}_{n+1}$ equals `reverseGaussianKernel G n hn x₀` almost everywhere. -/
theorem condDistrib_forwardChainMulti_reverse {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (G : TimeGrid) {n : ℕ} (hn₁ : 1 ≤ n)
    (hn : n < G.numSteps) (x₀ : EuclideanSpace ℝ (Fin d))
    {Z : Fin G.numSteps → Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (hind : iIndepFun Z P) :
    condDistrib (forwardChainMulti G x₀ Z n) (forwardChainMulti G x₀ Z (n + 1)) P
      =ᵐ[P.map (forwardChainMulti G x₀ Z (n + 1))]
      reverseGaussianKernel G n hn x₀ := by
  let X_n : Ω → EuclideanSpace ℝ (Fin d) := forwardChainMulti G x₀ Z n
  let Z_next : Ω → EuclideanSpace ℝ (Fin d) := Z ⟨n, hn⟩
  have hX : HasLaw X_n
      (multivariateGaussian (G.gamma n • x₀) (G.beta n ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P :=
    hasLaw_forwardChainMulti G x₀ hZ hind hn.le
  have hind_step : IndepFun X_n Z_next P :=
    indepFun_forwardChainMulti_step G x₀ (fun i ↦ (hZ i).aemeasurable) hind hn
  have hZn : HasLaw Z_next (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P := by
    rw [multivariateGaussian_zero_one]
    exact hZ ⟨n, hn⟩
  have hsucc : forwardChainMulti G x₀ Z (n + 1) =
      fun ω ↦ G.stepGamma n hn • X_n ω + G.stepBeta n hn • Z_next ω :=
    funext fun ω ↦ forwardChainMulti_succ G x₀ Z hn ω
  have hres := condDistrib_reverse_eq_gaussian G hn₁ hn x₀ hX hZn hind_step
  rwa [hsucc]

/-- Reverse sampling step (`\label{fig:reverse_sketch}`, 1D): for any $n < N$ (including $n = 0$),
sampling $Z \sim \mathcal{N}(0, 1)$ and forming
$\overline{\mu}(x_{n+1}, x_0) + \overline{\sigma}_n Z$ produces law
$\mathcal{N}(\overline{\mu}(x_{n+1}, x_0), \overline{\sigma}_n^2)$. -/
theorem hasLaw_reverseSampleStep_1d {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) (x_next x₀ : ℝ) {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ reversePosteriorMean1D G n hn x_next x₀ + reversePosteriorStd G n hn * Z ω)
      (gaussianReal (reversePosteriorMean1D G n hn x_next x₀)
        (reversePosteriorVariance G n hn).toNNReal) P := by
  have hmul := gaussianReal_const_mul hZ (reversePosteriorStd G n hn)
  have hadd := gaussianReal_const_add hmul (reversePosteriorMean1D G n hn x_next x₀)
  have hmean : reversePosteriorStd G n hn * 0 + reversePosteriorMean1D G n hn x_next x₀ =
      reversePosteriorMean1D G n hn x_next x₀ := by ring
  have hvar :
      NNReal.mk (reversePosteriorStd G n hn ^ 2) (sq_nonneg _) * 1 =
        (reversePosteriorVariance G n hn).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, NNReal.coe_one, mul_one, NNReal.coe_mk, reversePosteriorStd_sq G n hn,
      Real.coe_toNNReal _ (reversePosteriorVariance_nonneg G n hn)]
  rwa [hmean, hvar] at hadd

/-- Reverse sampling step (`\label{fig:reverse_sketch}`, multivariate on
`EuclideanSpace ℝ (Fin d)`): for any $n < N$ (including $n = 0$), sampling
$Z \sim \mathcal{N}(\mathbf{0}, \mathbf{I})$ and forming
$\overline{\mu}(x_{n+1}, x_0) + \overline{\sigma}_n Z$ produces law
$\mathcal{N}(\overline{\mu}(x_{n+1}, x_0), \overline{\sigma}_n^2 \mathbf{I})$. -/
theorem hasLaw_reverseSampleStep {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) (x_next x₀ : EuclideanSpace ℝ (Fin d))
    {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : HasLaw Z (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P) :
    HasLaw (fun ω ↦ reversePosteriorMean G n hn x_next x₀ + reversePosteriorStd G n hn • Z ω)
      (multivariateGaussian (reversePosteriorMean G n hn x_next x₀)
        (reversePosteriorVariance G n hn • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  let μbar := reversePosteriorMean G n hn x_next x₀
  have hmap :
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (1 : Matrix (Fin d) (Fin d) ℝ)).map
          (fun z ↦ μbar + reversePosteriorStd G n hn • z) =
        multivariateGaussian μbar
          (reversePosteriorVariance G n hn • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    have h := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      Matrix.PosSemidef.one μbar (reversePosteriorStd G n hn)
    rw [smul_zero, add_zero, reversePosteriorStd_sq G n hn] at h
    exact h
  have hf_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
      μbar + reversePosteriorStd G n hn • z) :=
    measurable_const.add (measurable_id.const_smul (reversePosteriorStd G n hn))
  exact HasLaw.fun_comp
    (Y := fun z : EuclideanSpace ℝ (Fin d) ↦ μbar + reversePosteriorStd G n hn • z)
    ⟨hf_meas.aemeasurable, hmap⟩ hZ

/-- Joint non-vacuity witness on `exampleTimeGrid` in $\mathbb{R}^2$ (`n = 1 < 4`): both the
continuous-time OU trajectory (`condDistrib_forwardOUMulti_reverse`) and the discrete forward
chain (`condDistrib_forwardChainMulti_reverse`, `hasLaw_reverseSampleStep`) jointly realize the
reverse Gaussian posterior kernel `reverseGaussianKernel exampleTimeGrid 1 _ x₀`. -/
theorem example_reverse_disintegration_witness (x₀ x_next : EuclideanSpace ℝ (Fin 2)) :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (B : Fin 2 → ℝ≥0 → Ω → ℝ),
      condDistrib (fun ω ↦ forwardOUMulti x₀ B (exampleTimeGrid.timePoint 1).toNNReal ω)
        (fun ω ↦ forwardOUMulti x₀ B (exampleTimeGrid.timePoint 2).toNNReal ω) P
        =ᵐ[P.map (fun ω ↦ forwardOUMulti x₀ B (exampleTimeGrid.timePoint 2).toNNReal ω)]
        reverseGaussianKernel exampleTimeGrid 1 (by decide) x₀) ∧
    (∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
        (Z : Fin exampleTimeGrid.numSteps → Ω' → EuclideanSpace ℝ (Fin 2)),
      condDistrib (forwardChainMulti exampleTimeGrid x₀ Z 1)
        (forwardChainMulti exampleTimeGrid x₀ Z 2) P'
        =ᵐ[P'.map (forwardChainMulti exampleTimeGrid x₀ Z 2)]
        reverseGaussianKernel exampleTimeGrid 1 (by decide) x₀ ∧
      HasLaw
        (fun ω ↦ reversePosteriorMean exampleTimeGrid 1 (by decide) x_next x₀ +
          reversePosteriorStd exampleTimeGrid 1 (by decide) • Z ⟨1, by decide⟩ ω)
        (multivariateGaussian (reversePosteriorMean exampleTimeGrid 1 (by decide) x_next x₀)
          (reversePosteriorVariance exampleTimeGrid 1 (by decide) •
            (1 : Matrix (Fin 2) (Fin 2) ℝ))) P') := by
  obtain ⟨hcont, hdisc⟩ := exists_forwardOUMulti_and_chain_witness x₀
  constructor
  · rcases hcont with ⟨Ω, _, P, B, _, hP, hB, hindB, _⟩
    exact ⟨Ω, inferInstance, P, hP, B,
      condDistrib_forwardOUMulti_reverse hB hindB exampleTimeGrid le_rfl (by decide) x₀⟩
  · rcases hdisc with ⟨Ω', _, P', Z, hP', hZ, hindZ, _⟩
    have hZ1 : HasLaw (Z ⟨1, by decide⟩)
        (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) P' := by
      rw [multivariateGaussian_zero_one]
      exact hZ ⟨1, by decide⟩
    exact ⟨Ω', inferInstance, P', hP', Z,
      condDistrib_forwardChainMulti_reverse exampleTimeGrid le_rfl (by decide) x₀ hZ hindZ,
      hasLaw_reverseSampleStep exampleTimeGrid 1 (by decide) x_next x₀ hZ1⟩

end ForwardAndReverseDisintegration

end Papers.arxiv_2412_10948
