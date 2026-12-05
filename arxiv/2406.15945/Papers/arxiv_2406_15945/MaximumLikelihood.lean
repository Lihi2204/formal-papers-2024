module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Xiaodan Shao, Hongyu Li,
   Bruno Clerckx, Rui Zhang, "Full-Space Wireless Sensing Enabled by Multi-Sector Intelligent
   Surfaces", arXiv:2406.15945 (v1), https://arxiv.org/abs/2406.15945. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2406_15945.SteeringSignalModel

/-!
# Maximum-Likelihood Estimation for Multi-Sector IS Self-Sensing

This module formalizes the Section III.A maximum-likelihood (ML) angle and path-loss estimator for
full-space wireless sensing enabled by multi-sector intelligent surfaces (IS), together with the
supporting complex polarization and finite Cauchy-Schwarz inequalities.

## Main declarations

* `Papers.arxiv_2406_15945.complex_norm_sq_eq`, `star_mul_self_eq_ofReal_norm_sq`,
  `self_mul_star_eq_ofReal_norm_sq`, `norm_add_sq_complex`, `norm_sub_sq_complex`,
  `sum_mul_sq_le_sum_sq_mul_sum_sq`, `norm_sum_star_mul_sq_le`:
  Complex norm polarization identities and finite real/complex Cauchy-Schwarz inequalities.
* `Papers.arxiv_2406_15945.mlResidualNormSq`, `logLikelihood`, `printedLogLikelihoodSqTypo`,
  `mlExpandedObjective`, `mlResidualNormSq_eq_add_mlExpandedObjective`, `mlAlphaHat`,
  `mlConcentratedObjective`, `mlResidualNormSq_at_mlAlphaHat`, `mlResidualNormSq_orthog_decomp`,
  `mlResidualNormSq_mlAlphaHat_le`, `mlResidualNormSq_eq_at_mlAlphaHat_iff`,
  `logLikelihood_le_at_mlAlphaHat_iff`:
  Log-likelihood function, concentrated ML path-loss estimator $\hat{\alpha}$, and orthogonal
  projection decomposition of the ML residual objective.

## Source correspondence

* Section III, Section III.A:
  `\label{eq_LogL}`, `\label{eq_MLE}`:
  log-likelihood and concentrated ML estimator.

## Formalization Notes

* In Section III.A `\label{eq_LogL}` (arXiv:2406.15945v1, line 276), the normalization factor of
  the $N_{\mathrm{I}} N_{\mathrm{S}}$-dimensional complex Gaussian log-likelihood prints
  $-(N_{\mathrm{I}} N_{\mathrm{S}})^2 \log(\pi \sigma^2)$ (`printedLogLikelihoodSqTypo`) instead
  of $-N_{\mathrm{I}} N_{\mathrm{S}} \log(\pi \sigma^2)$ (`logLikelihood`). The repaired
  formula matches `Real.log (TauCeti.Probability.properComplexGaussianPDFReal ...)`
  (`StatisticalCramerRao.lean`), which also establishes the discrepancy at $N_{\mathrm{I}} = 2$,
  $N_{\mathrm{S}} = 1$, $\sigma^2 = 1$.
-/

@[expose] public section

namespace Papers.arxiv_2406_15945

open scoped Matrix ComplexConjugate

/-! ### Algebraic and Cauchy-Schwarz Helpers -/

/-- Squared norm of a complex number $z \in \mathbb{C}$ in terms of its real and imaginary parts:
$\|z\|^2 = (\mathfrak{R} z)^2 + (\mathfrak{I} z)^2$. -/
theorem complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Product of a complex conjugate and itself equals the real squared norm coerced to $\mathbb{C}$:
$\bar{z} z = \|z\|^2$. -/
theorem star_mul_self_eq_ofReal_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, complex_norm_sq_eq]
    ring
  · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_im]
    ring

/-- Product of a complex number and its conjugate equals the real squared norm coerced to
$\mathbb{C}$: $z \bar{z} = \|z\|^2$. -/
theorem self_mul_star_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, star_mul_self_eq_ofReal_norm_sq]

/-- Polarization identity for the squared norm of a sum of two complex numbers:
$\|z + w\|^2 = \|z\|^2 + \|w\|^2 + 2 \mathfrak{R}\{\bar{z} w\}$. -/
theorem norm_add_sq_complex (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (star z * w).re := by
  simp only [complex_norm_sq_eq, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Polarization identity for the squared norm of a difference of two complex numbers:
$\|z - w\|^2 = \|z\|^2 - 2 \mathfrak{R}\{\bar{z} w\} + \|w\|^2$. -/
theorem norm_sub_sq_complex (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * (star z * w).re + ‖w‖ ^ 2 := by
  simp only [complex_norm_sq_eq, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Finite real Cauchy-Schwarz inequality:
$\left(\sum_i a_i b_i\right)^2 \le \left(\sum_i a_i^2\right) \left(\sum_i b_i^2\right)$. -/
theorem sum_mul_sq_le_sum_sq_mul_sum_sq {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (∑ i : ι, a i * b i) ^ 2 ≤ (∑ i : ι, (a i) ^ 2) * (∑ i : ι, (b i) ^ 2) := by
  have h_nonneg : 0 ≤ ∑ i : ι, ∑ j : ι, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h_expand :
      (∑ i : ι, ∑ j : ι, (a i * b j - a j * b i) ^ 2) =
        2 * ((∑ i : ι, (a i) ^ 2) * (∑ i : ι, (b i) ^ 2) - (∑ i : ι, a i * b i) ^ 2) := by
    have h_term : ∀ i j : ι,
        (a i * b j - a j * b i) ^ 2 =
          (a i) ^ 2 * (b j) ^ 2 + (b i) ^ 2 * (a j) ^ 2 -
            2 * ((a i * b i) * (a j * b j)) := by
      intro i j; ring
    simp_rw [h_term, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  linarith

/-- Finite complex Cauchy-Schwarz inequality:
$\|\mathbf{u}^H \mathbf{v}\|^2 \le \|\mathbf{u}\|^2 \|\mathbf{v}\|^2$. -/
theorem norm_sum_star_mul_sq_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖∑ i : ι, star (u i) * v i‖ ^ 2 ≤
      (∑ i : ι, ‖u i‖ ^ 2) * (∑ i : ι, ‖v i‖ ^ 2) := by
  have h1 : ‖∑ i : ι, star (u i) * v i‖ ≤ ∑ i : ι, ‖u i‖ * ‖v i‖ := by
    calc ‖∑ i : ι, star (u i) * v i‖
        ≤ ∑ i : ι, ‖star (u i) * v i‖ := norm_sum_le _ _
      _ = ∑ i : ι, ‖u i‖ * ‖v i‖ := by simp_rw [norm_mul, norm_star]
  have h2 : ‖∑ i : ι, star (u i) * v i‖ ^ 2 ≤ (∑ i : ι, ‖u i‖ * ‖v i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact le_trans h2 (sum_mul_sq_le_sum_sq_mul_sum_sq (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖))

/-! ### Section III.A: Maximum-Likelihood Estimator -/

/-- Squared Euclidean residual norm $\|\mathbf{y} - \alpha \boldsymbol{\mu}(\theta)\|^2 =
\sum_i \|y_i - \alpha \mu_i\|^2$ of the vectorized received observation $\mathbf{y}$ against scaled
mean signal $\alpha \boldsymbol{\mu}(\theta)$. -/
noncomputable def mlResidualNormSq {ι : Type*} [Fintype ι] (y μ : ι → ℂ) (α : ℂ) : ℝ :=
  ∑ i : ι, ‖y i - α * μ i‖ ^ 2

/-- Definitional expansion of `mlResidualNormSq`. -/
theorem mlResidualNormSq_def {ι : Type*} [Fintype ι] (y μ : ι → ℂ) (α : ℂ) :
    mlResidualNormSq y μ α = ∑ i : ι, ‖y i - α * μ i‖ ^ 2 := rfl

/-- The squared residual norm `mlResidualNormSq` is always non-negative. -/
theorem mlResidualNormSq_nonneg {ι : Type*} [Fintype ι] (y μ : ι → ℂ) (α : ℂ) :
    0 ≤ mlResidualNormSq y μ α :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Gaussian log-likelihood function
$L(\mathbf{y}; \boldsymbol{\zeta}) = -N_{\mathrm{I}} N_{\mathrm{S}} \log(\pi \sigma^2) -
\frac{1}{\sigma^2} \|\mathbf{y} - \alpha \boldsymbol{\mu}(\theta)\|^2$ for estimating
$\boldsymbol{\zeta} = [\theta, \alpha]$ under circularly symmetric complex white Gaussian noise
$\mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I}_{N_{\mathrm{I}} N_{\mathrm{S}}})$. -/
noncomputable def logLikelihood {ι : Type*} [Fintype ι] (N_I N_S : ℕ) (σ_sq : ℝ)
    (y μ : ι → ℂ) (α : ℂ) : ℝ :=
  -(N_I * N_S : ℝ) * Real.log (Real.pi * σ_sq) - mlResidualNormSq y μ α / σ_sq

/-- Definitional expansion of `logLikelihood`. -/
theorem logLikelihood_def {ι : Type*} [Fintype ι] (N_I N_S : ℕ) (σ_sq : ℝ)
    (y μ : ι → ℂ) (α : ℂ) :
    logLikelihood N_I N_S σ_sq y μ α =
      -(N_I * N_S : ℝ) * Real.log (Real.pi * σ_sq) - mlResidualNormSq y μ α / σ_sq := rfl

/-- Printed log-likelihood variant from `\label{eq_LogL}` (line 276) containing the spurious
exponent $2$ on $N_{\mathrm{I}} N_{\mathrm{S}}$, writing
$-(N_{\mathrm{I}} N_{\mathrm{S}})^2 \log(\pi \sigma^2) - \frac{1}{\sigma^2} \|\mathbf{y} -
\alpha \boldsymbol{\mu}(\theta)\|^2$. -/
noncomputable def printedLogLikelihoodSqTypo {ι : Type*} [Fintype ι] (N_I N_S : ℕ) (σ_sq : ℝ)
    (y μ : ι → ℂ) (α : ℂ) : ℝ :=
  -((N_I * N_S : ℝ) ^ 2) * Real.log (Real.pi * σ_sq) - mlResidualNormSq y μ α / σ_sq

/-- Definitional expansion of `printedLogLikelihoodSqTypo`. -/
theorem printedLogLikelihoodSqTypo_def {ι : Type*} [Fintype ι] (N_I N_S : ℕ) (σ_sq : ℝ)
    (y μ : ι → ℂ) (α : ℂ) :
    printedLogLikelihoodSqTypo N_I N_S σ_sq y μ α =
      -((N_I * N_S : ℝ) ^ 2) * Real.log (Real.pi * σ_sq) -
        mlResidualNormSq y μ α / σ_sq := rfl

/-- For positive noise variance $\sigma^2 > 0$, maximizing the log-likelihood `logLikelihood` is
equivalent to minimizing the squared residual norm `mlResidualNormSq`. -/
theorem logLikelihood_le_iff_mlResidualNormSq_ge {ι : Type*} [Fintype ι] (N_I N_S : ℕ)
    (σ_sq : ℝ) (hσ : 0 < σ_sq) (y μ₁ μ₂ : ι → ℂ) (α₁ α₂ : ℂ) :
    logLikelihood N_I N_S σ_sq y μ₁ α₁ ≤ logLikelihood N_I N_S σ_sq y μ₂ α₂ ↔
      mlResidualNormSq y μ₂ α₂ ≤ mlResidualNormSq y μ₁ α₁ := by
  unfold logLikelihood
  rw [sub_le_sub_iff_left, div_le_div_iff_of_pos_right hσ]

/-- Expanded ML objective $-2 \mathfrak{R}\{\alpha \mathbf{y}^H \boldsymbol{\mu}(\theta)\} +
\|\alpha \boldsymbol{\mu}(\theta)\|^2$ obtained after dropping the constant observation energy
$\|\mathbf{y}\|^2$. -/
noncomputable def mlExpandedObjective {ι : Type*} [Fintype ι] (y μ : ι → ℂ) (α : ℂ) : ℝ :=
  -2 * (α * ∑ i : ι, star (y i) * μ i).re + ‖α‖ ^ 2 * ∑ i : ι, ‖μ i‖ ^ 2

/-- Definitional expansion of `mlExpandedObjective`. -/
theorem mlExpandedObjective_def {ι : Type*} [Fintype ι] (y μ : ι → ℂ) (α : ℂ) :
    mlExpandedObjective y μ α =
      -2 * (α * ∑ i : ι, star (y i) * μ i).re + ‖α‖ ^ 2 * ∑ i : ι, ‖μ i‖ ^ 2 := rfl

/-- Exact decomposition $\|\mathbf{y} - \alpha \boldsymbol{\mu}(\theta)\|^2 = \|\mathbf{y}\|^2 -
2 \mathfrak{R}\{\alpha \mathbf{y}^H \boldsymbol{\mu}(\theta)\} +
\|\alpha \boldsymbol{\mu}(\theta)\|^2$. -/
theorem mlResidualNormSq_eq_add_mlExpandedObjective {ι : Type*} [Fintype ι]
    (y μ : ι → ℂ) (α : ℂ) :
    mlResidualNormSq y μ α = (∑ i : ι, ‖y i‖ ^ 2) + mlExpandedObjective y μ α := by
  unfold mlResidualNormSq mlExpandedObjective
  have h_term : ∀ i : ι,
      ‖y i - α * μ i‖ ^ 2 =
        ‖y i‖ ^ 2 - 2 * (α * (star (y i) * μ i)).re + ‖α‖ ^ 2 * ‖μ i‖ ^ 2 := by
    intro i
    rw [norm_sub_sq_complex, norm_mul, mul_pow, mul_left_comm (star (y i)) α (μ i)]
  simp_rw [h_term, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Complex.re_sum, ← Finset.mul_sum]
  ring

/-- Maximum-likelihood path-loss estimator
$\hat{\alpha} = \frac{\boldsymbol{\mu}(\theta)^H \mathbf{y}}{\|\boldsymbol{\mu}(\theta)\|^2}$
for a given target angle parameter $\theta$. -/
noncomputable def mlAlphaHat {ι : Type*} [Fintype ι] (y μ : ι → ℂ) : ℂ :=
  (∑ i : ι, star (μ i) * y i) / ((∑ i : ι, ‖μ i‖ ^ 2 : ℝ) : ℂ)

/-- Definitional expansion of `mlAlphaHat`. -/
theorem mlAlphaHat_def {ι : Type*} [Fintype ι] (y μ : ι → ℂ) :
    mlAlphaHat y μ = (∑ i : ι, star (μ i) * y i) / ((∑ i : ι, ‖μ i‖ ^ 2 : ℝ) : ℂ) := rfl

/-- Concentrated maximum-likelihood angle objective
$\frac{|\boldsymbol{\mu}(\theta)^H \mathbf{y}|^2}{\|\boldsymbol{\mu}(\theta)\|^2}$ obtained by
substituting $\hat{\alpha}$ into the ML objective. -/
noncomputable def mlConcentratedObjective {ι : Type*} [Fintype ι] (y μ : ι → ℂ) : ℝ :=
  ‖∑ i : ι, star (μ i) * y i‖ ^ 2 / (∑ i : ι, ‖μ i‖ ^ 2)

/-- Definitional expansion of `mlConcentratedObjective`. -/
theorem mlConcentratedObjective_def {ι : Type*} [Fintype ι] (y μ : ι → ℂ) :
    mlConcentratedObjective y μ =
      ‖∑ i : ι, star (μ i) * y i‖ ^ 2 / (∑ i : ι, ‖μ i‖ ^ 2) := rfl

/-- The concentrated ML objective `mlConcentratedObjective` is always non-negative. -/
theorem mlConcentratedObjective_nonneg {ι : Type*} [Fintype ι] (y μ : ι → ℂ) :
    0 ≤ mlConcentratedObjective y μ :=
  div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- At the optimal path-loss estimate $\hat{\alpha} = \mathrm{mlAlphaHat}(y, \mu)$, the minimum
squared residual norm equals $\|\mathbf{y}\|^2 -
\frac{|\boldsymbol{\mu}(\theta)^H \mathbf{y}|^2}{\|\boldsymbol{\mu}(\theta)\|^2}$. -/
theorem mlResidualNormSq_at_mlAlphaHat {ι : Type*} [Fintype ι] (y μ : ι → ℂ)
    (hμ : 0 < ∑ i : ι, ‖μ i‖ ^ 2) :
    mlResidualNormSq y μ (mlAlphaHat y μ) =
      (∑ i : ι, ‖y i‖ ^ 2) - mlConcentratedObjective y μ := by
  rw [mlResidualNormSq_eq_add_mlExpandedObjective]
  unfold mlExpandedObjective mlAlphaHat mlConcentratedObjective
  set S : ℝ := ∑ i : ι, ‖μ i‖ ^ 2
  set C : ℂ := ∑ i : ι, star (μ i) * y i
  have hS_ne : S ≠ 0 := hμ.ne'
  have h_star_C : (∑ i : ι, star (y i) * μ i) = star C := by
    simp only [C, star_sum, star_mul, star_star]
  rw [h_star_C]
  have h_re : (C / (S : ℂ) * star C).re = ‖C‖ ^ 2 / S := by
    have h1 : C / (S : ℂ) * star C = ((‖C‖ ^ 2 / S : ℝ) : ℂ) := by
      rw [div_mul_eq_mul_div, self_mul_star_eq_ofReal_norm_sq, Complex.ofReal_div]
    rw [h1, Complex.ofReal_re]
  have h_norm : ‖C / (S : ℂ)‖ ^ 2 * S = ‖C‖ ^ 2 / S := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hμ.le, div_pow]
    field_simp [hS_ne]
  rw [h_re, h_norm]
  ring

/-- Orthogonal projection decomposition of the ML squared residual: for any $\alpha \in \mathbb{C}$,
$\|\mathbf{y} - \alpha \boldsymbol{\mu}(\theta)\|^2 =
\|\mathbf{y} - \hat{\alpha} \boldsymbol{\mu}(\theta)\|^2 +
\|\boldsymbol{\mu}(\theta)\|^2 \|\alpha - \hat{\alpha}\|^2$. -/
theorem mlResidualNormSq_orthog_decomp {ι : Type*} [Fintype ι] (y μ : ι → ℂ)
    (hμ : 0 < ∑ i : ι, ‖μ i‖ ^ 2) (α : ℂ) :
    mlResidualNormSq y μ α =
      mlResidualNormSq y μ (mlAlphaHat y μ) +
        (∑ i : ι, ‖μ i‖ ^ 2) * ‖α - mlAlphaHat y μ‖ ^ 2 := by
  rw [mlResidualNormSq_eq_add_mlExpandedObjective, mlResidualNormSq_at_mlAlphaHat y μ hμ]
  unfold mlExpandedObjective mlAlphaHat mlConcentratedObjective
  set S : ℝ := ∑ i : ι, ‖μ i‖ ^ 2
  set C : ℂ := ∑ i : ι, star (μ i) * y i
  have hS_ne : S ≠ 0 := hμ.ne'
  have h_star_C : (∑ i : ι, star (y i) * μ i) = star C := by
    simp only [C, star_sum, star_mul, star_star]
  rw [h_star_C]
  have h_diff :
      S * ‖α - C / (S : ℂ)‖ ^ 2 =
        ‖α‖ ^ 2 * S - 2 * (α * star C).re + ‖C‖ ^ 2 / S := by
    simp only [complex_norm_sq_eq, Complex.sub_re, Complex.sub_im, Complex.div_ofReal_re,
      Complex.div_ofReal_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    field_simp [hS_ne]
    ring
  linarith

/-- The ML path-loss estimator $\hat{\alpha} = \mathrm{mlAlphaHat}(y, \mu)$ minimizes
`mlResidualNormSq y μ α` over all $\alpha \in \mathbb{C}$. -/
theorem mlResidualNormSq_mlAlphaHat_le {ι : Type*} [Fintype ι] (y μ : ι → ℂ)
    (hμ : 0 < ∑ i : ι, ‖μ i‖ ^ 2) (α : ℂ) :
    mlResidualNormSq y μ (mlAlphaHat y μ) ≤ mlResidualNormSq y μ α := by
  rw [mlResidualNormSq_orthog_decomp y μ hμ α]
  linarith [mul_nonneg hμ.le (sq_nonneg ‖α - mlAlphaHat y μ‖)]

/-- Uniqueness of the ML path-loss minimizer: `mlResidualNormSq y μ α` attains its minimum
`mlResidualNormSq y μ (mlAlphaHat y μ)` if and only if $\alpha = \mathrm{mlAlphaHat}(y, \mu)$. -/
theorem mlResidualNormSq_eq_at_mlAlphaHat_iff {ι : Type*} [Fintype ι] (y μ : ι → ℂ)
    (hμ : 0 < ∑ i : ι, ‖μ i‖ ^ 2) (α : ℂ) :
    mlResidualNormSq y μ α = mlResidualNormSq y μ (mlAlphaHat y μ) ↔ α = mlAlphaHat y μ := by
  rw [mlResidualNormSq_orthog_decomp y μ hμ α]
  constructor
  · intro h
    have h_zero : (∑ i : ι, ‖μ i‖ ^ 2) * ‖α - mlAlphaHat y μ‖ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp h_zero with hS | h_norm
    · linarith
    · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h_norm))
  · intro h
    rw [h, sub_self, norm_zero, sq, mul_zero, mul_zero, add_zero]

/-- Minimizing the concentrated residual $\|\mathbf{y} - \hat{\alpha}\boldsymbol{\mu}(\theta)\|^2$
over $\theta$ is equivalent to maximizing the concentrated objective
$\frac{|\boldsymbol{\mu}(\theta)^H \mathbf{y}|^2}{\|\boldsymbol{\mu}(\theta)\|^2}$. -/
theorem mlResidualNormSq_at_mlAlphaHat_le_iff_mlConcentratedObjective_ge {ι : Type*} [Fintype ι]
    (y μ₁ μ₂ : ι → ℂ) (hμ₁ : 0 < ∑ i : ι, ‖μ₁ i‖ ^ 2) (hμ₂ : 0 < ∑ i : ι, ‖μ₂ i‖ ^ 2) :
    mlResidualNormSq y μ₁ (mlAlphaHat y μ₁) ≤ mlResidualNormSq y μ₂ (mlAlphaHat y μ₂) ↔
      mlConcentratedObjective y μ₂ ≤ mlConcentratedObjective y μ₁ := by
  rw [mlResidualNormSq_at_mlAlphaHat y μ₁ hμ₁, mlResidualNormSq_at_mlAlphaHat y μ₂ hμ₂]
  constructor <;> intro h <;> linarith

/-- Joint maximum-likelihood equivalence: when $\sigma^2 > 0$ and
$\|\boldsymbol{\mu}_1\|^2, \|\boldsymbol{\mu}_2\|^2 > 0$, maximizing the Gaussian
log-likelihood over $(\theta, \alpha)$ reduces to maximizing the concentrated objective
`mlConcentratedObjective` at $\hat{\alpha} = \mathrm{mlAlphaHat}(y, \mu)$. -/
theorem logLikelihood_le_at_mlAlphaHat_iff {ι : Type*} [Fintype ι] (N_I N_S : ℕ)
    (σ_sq : ℝ) (hσ : 0 < σ_sq) (y μ₁ μ₂ : ι → ℂ)
    (hμ₁ : 0 < ∑ i : ι, ‖μ₁ i‖ ^ 2) (hμ₂ : 0 < ∑ i : ι, ‖μ₂ i‖ ^ 2) :
    logLikelihood N_I N_S σ_sq y μ₂ (mlAlphaHat y μ₂) ≤
      logLikelihood N_I N_S σ_sq y μ₁ (mlAlphaHat y μ₁) ↔
        mlConcentratedObjective y μ₂ ≤ mlConcentratedObjective y μ₁ := by
  rw [logLikelihood_le_iff_mlResidualNormSq_ge N_I N_S σ_sq hσ,
    mlResidualNormSq_at_mlAlphaHat_le_iff_mlConcentratedObjective_ge y μ₁ μ₂ hμ₁ hμ₂]

end Papers.arxiv_2406_15945
