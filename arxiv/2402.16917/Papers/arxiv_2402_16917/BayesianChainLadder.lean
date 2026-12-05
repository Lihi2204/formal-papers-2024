module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rizky Reza Fauzi, Jerremy Joelnathan
   Stevanlim, "Bayesian Chain Ladder For Cumulative Run-Off Triangle Under Half-Normal
   Distribution Assumption", arXiv:2402.16917 (v1), https://arxiv.org/abs/2402.16917v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2402_16917.HalfNormal
public import Papers.arxiv_2402_16917.RunOffTriangle
public import TauCeti.MeasureTheory.Integral.Pi
public import TauCeti.Probability.Distributions.InverseGamma.Basic
public import TauCeti.Probability.Distributions.InverseGamma.Moments

/-!
# Bayesian Chain Ladder for Cumulative Run-Off Triangles under Half-Normal Assumptions

Formalizes the Half-Normal–Inverse-Gamma Bayesian Chain Ladder model from Sections 3.1 and 4
of Fauzi and Stevanlim (`arXiv:2402.16917v1`):
- conditional expectation $\mathbb{E}[S_{i,j} \mid S_{i,j-1}, \theta_j] = S_{i,j-1}\sqrt{\theta_j}$
  under $(S_{i,j} \mid S_{i,j-1}, \theta_j) \sim \mathrm{half.N}(\theta_j S_{i,j-1}^2)$
  (Equation (14));
- prior fractional moment $\mathbb{E}[\sqrt{\Theta_j}] =
  \frac{\Gamma(\alpha_j - 1/2)}{\Gamma(\alpha_j)}\sqrt{\beta_j}$ for
  $\Theta_j \sim \mathrm{inv.}\Gamma(\alpha_j, \beta_j)$ (Equation (15));
- joint prior density, run-off triangle likelihood, and exact Inverse-Gamma posterior conjugacy
  $\Theta_j \mid S \sim \mathrm{inv.}\Gamma(\alpha_j + \frac{1}{2}(n-j),
  \beta_j + \frac{1}{\pi}\sum_{i=1}^{n-j} S_{i,j}^2 / S_{i,j-1}^2)$ (Equations (16)–(19));
- closed-form Bayesian development factors
  $\hat{f}_j^B = \mathbb{E}[\sqrt{\Theta_j} \mid S]$, ultimate claims $\hat{S}_{i,n-1}^B$,
  outstanding claims $\hat{R}_i^B$, and total IBNR reserve $\hat{R}^B$ (Equations (20)–(23));
- empirical prior scale calibration $\beta_j$ matching $\mathbb{E}[\sqrt{\Theta_j}]^2$ to the
  column mean-square ratio (Equation (24)), plus a concrete `3 × 3` non-degenerate witness.

## Main declarations

* `Papers.arxiv_2402_16917.integral_sqrt_inverseGammaMeasure`: prior fractional moment
  $\mathbb{E}[\sqrt{\Theta}] = \frac{\Gamma(\alpha - 1/2)}{\Gamma(\alpha)} \sqrt{\beta}$.
* `Papers.arxiv_2402_16917.priorJointPDFReal`,
  `Papers.arxiv_2402_16917.triangleLikelihoodPDFReal`,
  `Papers.arxiv_2402_16917.posteriorShape`,
  `Papers.arxiv_2402_16917.posteriorScale`,
  `Papers.arxiv_2402_16917.posteriorJointPDFReal`: prior, likelihood, and conjugate posterior
  hyperparameters and densities.
* `Papers.arxiv_2402_16917.priorJointPDFReal_mul_triangleLikelihoodPDFReal`,
  `Papers.arxiv_2402_16917.posteriorMeasure_eq_reweighted_priorMeasure`: pointwise and
  measure-theoretic Inverse-Gamma conjugacy for the Half-Normal run-off triangle model.
* `Papers.arxiv_2402_16917.bayesianDevFactor`,
  `Papers.arxiv_2402_16917.bayesianDevFactor_eq_integral_sqrt`,
  `Papers.arxiv_2402_16917.bayesianUltimateClaim`,
  `Papers.arxiv_2402_16917.bayesianOutstandingClaim`,
  `Papers.arxiv_2402_16917.bayesianIBNRReserve`: Bayesian development factors and IBNR reserves.
* `Papers.arxiv_2402_16917.calibratedPriorScale`,
  `Papers.arxiv_2402_16917.integral_sqrt_inverseGammaMeasure_calibratedPriorScale`,
  `Papers.arxiv_2402_16917.exists_nondegenerate_bayesianChainLadder_witness`: empirical scale
  calibration and concrete non-vacuity witness.

## Source correspondence

* `main.tex` (`arXiv:2402.16917v1`), Section 3.1, Equations
  (14)–(23) (`lines 163-230`), and Section 4, Equation (24) (`lines 244-247`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2402_16917

/-- Conditional expectation under the Half-Normal transition model
$(S_{i,j} \mid S_{i,j-1} = s, \Theta_j = \theta) \sim \mathrm{half.N}(\theta s^2)$:
for $s > 0$ and $\theta > 0$, $\mathbb{E}[S_{i,j} \mid s, \theta] = s\sqrt{\theta}$
(Equation (14)). -/
theorem integral_id_halfNormalMeasure_mul_sq {s θ : ℝ} (hs : 0 < s) (hθ : 0 < θ) :
    ∫ x : ℝ, x ∂halfNormalMeasure (θ * s ^ 2) = s * √θ := by
  rw [integral_id_halfNormalMeasure (by positivity), sqrt_mul hθ.le, sqrt_sq hs.le, mul_comm]

/-- Prior expectation of $\sqrt{\Theta}$ under $\Theta \sim \mathrm{inv.}\Gamma(\alpha, \beta)$
for $\alpha > 1/2$ and $\beta > 0$ (Equation (15)):
$$\mathbb{E}[\sqrt{\Theta}] = \frac{\Gamma(\alpha - \frac{1}{2})}{\Gamma(\alpha)} \sqrt{\beta}.$$ -/
theorem integral_sqrt_inverseGammaMeasure {α β : ℝ} (hα : 1 / 2 < α) (hβ : 0 < β) :
    ∫ θ : ℝ, √θ ∂inverseGammaMeasure α β =
      Real.Gamma (α - 1 / 2) / Real.Gamma α * √β := by
  have hα0 : 0 < α := by linarith
  have h_ae : (fun θ : ℝ ↦ √θ) =ᵐ[inverseGammaMeasure α β] fun θ ↦ θ ^ ((1 : ℝ) / 2) := by
    filter_upwards [ae_pos_inverseGammaMeasure α β] with θ hθ
    exact sqrt_eq_rpow θ
  rw [integral_congr_ae h_ae,
    integral_rpow_inverseGammaMeasure hα0 hβ (q := 1 / 2) hα, ← sqrt_eq_rpow]
  ring

/-- For any random variable $\Theta$ with law $\mathrm{inv.}\Gamma(\alpha, \beta)$
($\alpha > 1/2$, $\beta > 0$),
$\mathbb{E}[\sqrt{\Theta}] = \frac{\Gamma(\alpha - 1/2)}{\Gamma(\alpha)}\sqrt{\beta}$. -/
theorem integral_sqrt_eq_of_hasLaw_inverseGammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Θ : Ω → ℝ} {α β : ℝ} (hα : 1 / 2 < α) (hβ : 0 < β)
    (hΘ : HasLaw Θ (inverseGammaMeasure α β) P) :
    ∫ u, √(Θ u) ∂P = Real.Gamma (α - 1 / 2) / Real.Gamma α * √β := by
  calc ∫ u, √(Θ u) ∂P
      = ∫ θ, √θ ∂(P.map Θ) := (integral_map hΘ.aemeasurable (by fun_prop)).symm
    _ = ∫ θ, √θ ∂inverseGammaMeasure α β := by rw [hΘ.map_eq]
    _ = Real.Gamma (α - 1 / 2) / Real.Gamma α * √β := integral_sqrt_inverseGammaMeasure hα hβ

/-- Joint prior density $\pi_\Theta(\theta) = \prod_{j=1}^{n-1} f_{\mathrm{inv.}\Gamma}(\theta_j;
\alpha_j, \beta_j)$ of independent Inverse-Gamma development parameters
$\Theta = (\Theta_1, \dots, \Theta_{n-1})$ (Equation (16)). -/
@[expose] def priorJointPDFReal {n : ℕ} (α β θ : Fin (n - 1) → ℝ) : ℝ :=
  ∏ j : Fin (n - 1), inverseGammaPDFReal (α j) (β j) (θ j)

theorem priorJointPDFReal_def {n : ℕ} (α β θ : Fin (n - 1) → ℝ) :
    priorJointPDFReal α β θ = ∏ j : Fin (n - 1), inverseGammaPDFReal (α j) (β j) (θ j) :=
  rfl

theorem priorJointPDFReal_nonneg {n : ℕ} (α β θ : Fin (n - 1) → ℝ) :
    0 ≤ priorJointPDFReal α β θ :=
  Finset.prod_nonneg fun j _ ↦ inverseGammaPDFReal_nonneg (α j) (β j) (θ j)

theorem measurable_priorJointPDFReal {n : ℕ} (α β : Fin (n - 1) → ℝ) :
    Measurable (priorJointPDFReal α β) := by
  unfold priorJointPDFReal
  fun_prop

/-- Expansion of the joint prior density on the positive orthant `(0, ∞)^{n-1}` (Equation (16)). -/
theorem priorJointPDFReal_of_pos {n : ℕ} {α β θ : Fin (n - 1) → ℝ}
    (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) (hθ : ∀ j, 0 < θ j) :
    priorJointPDFReal α β θ =
      (∏ j : Fin (n - 1), (β j) ^ (α j) / Real.Gamma (α j)) *
        ∏ j : Fin (n - 1), (θ j) ^ (-(α j) - 1) * Real.exp (-(β j) / θ j) := by
  rw [priorJointPDFReal_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [inverseGammaPDFReal_of_pos (hα j) (hβ j) (hθ j)]
  ring

/-- Column sum of squared ratios $\sum_{i=1}^{n-j} \frac{S_{i,j}^2}{S_{i,j-1}^2}$ for development
column `j.1 + 1` (`j : Fin (n - 1)`). -/
@[expose] def columnRatioSqSum {n : ℕ} (S : Fin n → Fin n → ℝ) (j : Fin (n - 1)) : ℝ :=
  ∑ i ∈ (Finset.range (n - (j.1 + 1))).attach,
    (S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j.1 + 1, by omega⟩) ^ 2 /
    (S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j.1, by omega⟩) ^ 2

theorem columnRatioSqSum_def {n : ℕ} (S : Fin n → Fin n → ℝ) (j : Fin (n - 1)) :
    columnRatioSqSum S j =
      ∑ i ∈ (Finset.range (n - (j.1 + 1))).attach,
        (S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j.1 + 1, by omega⟩) ^ 2 /
        (S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j.1, by omega⟩) ^ 2 :=
  rfl

theorem columnRatioSqSum_nonneg {n : ℕ} (S : Fin n → Fin n → ℝ) (j : Fin (n - 1)) :
    0 ≤ columnRatioSqSum S j :=
  Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Conditional likelihood density $f_{S \mid \Theta}(s \mid \theta)$ of the observed run-off
triangle under $(S_{i,j} \mid S_{i,j-1}, \theta_j) \sim \mathrm{half.N}(\theta_j S_{i,j-1}^2)$
(Equation (17)). -/
@[expose] def triangleLikelihoodPDFReal {n : ℕ} (S : Fin n → Fin n → ℝ)
    (θ : Fin (n - 1) → ℝ) : ℝ :=
  ∏ j : Fin (n - 1), ∏ i ∈ (Finset.range (n - (j.1 + 1))).attach,
    halfNormalPDFReal
      (θ j * (S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j.1, by omega⟩) ^ 2)
      (S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j.1 + 1, by omega⟩)

theorem triangleLikelihoodPDFReal_def {n : ℕ} (S : Fin n → Fin n → ℝ) (θ : Fin (n - 1) → ℝ) :
    triangleLikelihoodPDFReal S θ =
      ∏ j : Fin (n - 1), ∏ i ∈ (Finset.range (n - (j.1 + 1))).attach,
        halfNormalPDFReal
          (θ j * (S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j.1, by omega⟩) ^ 2)
          (S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j.1 + 1, by omega⟩) :=
  rfl

theorem triangleLikelihoodPDFReal_nonneg {n : ℕ} (S : Fin n → Fin n → ℝ)
    (θ : Fin (n - 1) → ℝ) :
    0 ≤ triangleLikelihoodPDFReal S θ :=
  Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ halfNormalPDFReal_nonneg _ _

theorem measurable_triangleLikelihoodPDFReal {n : ℕ} (S : Fin n → Fin n → ℝ) :
    Measurable (triangleLikelihoodPDFReal S) := by
  rw [funext (triangleLikelihoodPDFReal_def S)]
  refine Finset.measurable_fun_prod _ fun j _ ↦ Finset.measurable_fun_prod _ fun i _ ↦ ?_
  simp_rw [halfNormalPDFReal_def]
  have hinner : Measurable fun θ : Fin (n - 1) → ℝ ↦
      (((1 : ℝ),
        √(θ j * (S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j.1, by omega⟩) ^ 2 *
          π / 2)),
       S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j.1 + 1, by omega⟩) := by
    fun_prop
  exact measurable_uncurry_chiPDFReal.comp hinner

/-- Likelihood normalizing prefactor $\prod_{j=1}^{n-1} \prod_{i=1}^{n-j} \frac{2}{\pi S_{i,j-1}}$
independent of $\theta$. -/
@[expose] def likelihoodScalePrefactor {n : ℕ} (S : Fin n → Fin n → ℝ) : ℝ :=
  ∏ j : Fin (n - 1), ∏ i ∈ (Finset.range (n - (j.1 + 1))).attach,
    2 / (π * S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j.1, by omega⟩)

/-- Factorization of the run-off triangle conditional likelihood on the positive orthant
(Equation (17)):
$$f_{S \mid \Theta}(s \mid \theta) = \left(\prod_{j=1}^{n-1} \prod_{i=1}^{n-j}
\frac{2}{\pi S_{i,j-1}}\right) \prod_{j=1}^{n-1} \theta_j^{-\frac{1}{2}(n-j)}
\exp\left\{-\frac{1}{\pi\theta_j}\sum_{i=1}^{n-j} \frac{S_{i,j}^2}{S_{i,j-1}^2}\right\}.$$ -/
theorem triangleLikelihoodPDFReal_of_pos {n : ℕ} {S : Fin n → Fin n → ℝ}
    (hS : ∀ i j, inDevelopmentTriangle n i j → 0 < S i j)
    {θ : Fin (n - 1) → ℝ} (hθ : ∀ j, 0 < θ j) :
    triangleLikelihoodPDFReal S θ =
      likelihoodScalePrefactor S *
        ∏ j : Fin (n - 1),
          (θ j) ^ (-(((n - (j.1 + 1) : ℕ) : ℝ) / 2)) *
            Real.exp (-columnRatioSqSum S j / (π * θ j)) := by
  rw [triangleLikelihoodPDFReal_def, likelihoodScalePrefactor, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  set m : ℕ := n - (j.1 + 1)
  have hrow : ∀ i ∈ (Finset.range m).attach,
      halfNormalPDFReal
        (θ j * (S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j.1, by omega⟩) ^ 2)
        (S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j.1 + 1, by omega⟩) =
      (2 / (π * S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j.1, by omega⟩)) *
        ((θ j) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩
              ⟨j.1 + 1, by omega⟩) ^ 2 /
            (S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j.1, by omega⟩) ^ 2) /
            (π * θ j))) := by
    intro i _
    have hi' : i.1 < m := Finset.mem_range.mp i.2
    have hs0 : 0 < S ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ :=
      hS _ _ (by simp only [inDevelopmentTriangle_iff]; omega)
    have hs1 : 0 < S ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩ :=
      hS _ _ (by simp only [inDevelopmentTriangle_iff]; omega)
    rw [halfNormalPDFReal_of_pos (mul_pos (hθ j) (sq_pos_of_pos hs0)) hs1,
      sqrt_mul (hθ j).le, sqrt_sq hs0.le, sqrt_eq_rpow,
      rpow_neg (hθ j).le]
    have hexp : -(S ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩) ^ 2 /
        (θ j * (S ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) ^ 2 * π) =
        -((S ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩) ^ 2 /
          (S ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) ^ 2) / (π * θ j) := by
      field_simp [hs0.ne', (hθ j).ne', pi_ne_zero]
    rw [hexp]
    field_simp [hs0.ne', (hθ j).ne', pi_ne_zero]
  rw [Finset.prod_congr rfl hrow, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_attach, Finset.card_range, ← rpow_natCast,
    ← rpow_mul (hθ j).le, ← Real.exp_sum, columnRatioSqSum_def]
  simp_rw [neg_div]
  rw [Finset.sum_neg_distrib, Finset.sum_div]
  have hexp1 : -(1 / 2 : ℝ) * (m : ℝ) = -((m : ℝ) / 2) := by ring
  rw [hexp1]

/-- Conjugate posterior Inverse-Gamma shape parameter
$\alpha_j^* = \alpha_j + \frac{1}{2}(n - j)$ for development column `j.1 + 1` (Equation (19)). -/
@[expose] def posteriorShape (n : ℕ) (α : Fin (n - 1) → ℝ) (j : Fin (n - 1)) : ℝ :=
  α j + ((n - (j.1 + 1) : ℕ) : ℝ) / 2

theorem posteriorShape_def (n : ℕ) (α : Fin (n - 1) → ℝ) (j : Fin (n - 1)) :
    posteriorShape n α j = α j + ((n - (j.1 + 1) : ℕ) : ℝ) / 2 :=
  rfl

theorem posteriorShape_pos {n : ℕ} {α : Fin (n - 1) → ℝ} (hα : ∀ j, 0 < α j)
    (j : Fin (n - 1)) :
    0 < posteriorShape n α j := by
  rw [posteriorShape_def]
  have h1 := hα j
  positivity

/-- Because `1 ≤ n - (j.1 + 1)` for every `j : Fin (n - 1)`, the posterior shape satisfies
`1 / 2 < posteriorShape n α j` whenever `0 < α j`, guaranteeing that $\mathbb{E}[\sqrt{\Theta_j}
\mid S]$ is finite. -/
theorem one_half_lt_posteriorShape {n : ℕ} {α : Fin (n - 1) → ℝ} (hα : ∀ j, 0 < α j)
    (j : Fin (n - 1)) :
    1 / 2 < posteriorShape n α j := by
  rw [posteriorShape_def]
  have hm : (1 : ℝ) ≤ ((n - (j.1 + 1) : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ n - (j.1 + 1) by omega)
  linarith [hα j]

/-- Conjugate posterior Inverse-Gamma scale parameter
$\beta_j^* = \beta_j + \frac{1}{\pi}\sum_{i=1}^{n-j} \frac{S_{i,j}^2}{S_{i,j-1}^2}$
for development column `j.1 + 1` (Equation (19)). -/
@[expose] def posteriorScale {n : ℕ} (S : Fin n → Fin n → ℝ) (β : Fin (n - 1) → ℝ)
    (j : Fin (n - 1)) : ℝ :=
  β j + columnRatioSqSum S j / π

theorem posteriorScale_def {n : ℕ} (S : Fin n → Fin n → ℝ) (β : Fin (n - 1) → ℝ)
    (j : Fin (n - 1)) :
    posteriorScale S β j = β j + columnRatioSqSum S j / π :=
  rfl

theorem posteriorScale_pos {n : ℕ} (S : Fin n → Fin n → ℝ) {β : Fin (n - 1) → ℝ}
    (hβ : ∀ j, 0 < β j) (j : Fin (n - 1)) :
    0 < posteriorScale S β j := by
  rw [posteriorScale_def]
  have h1 := hβ j
  have h2 := columnRatioSqSum_nonneg S j
  positivity

/-- Joint posterior density $\pi_{\Theta \mid S}(\theta \mid s) = \prod_{j=1}^{n-1}
f_{\mathrm{inv.}\Gamma}(\theta_j; \alpha_j^*, \beta_j^*)$ (Equation (19)). -/
@[expose] def posteriorJointPDFReal {n : ℕ} (S : Fin n → Fin n → ℝ)
    (α β θ : Fin (n - 1) → ℝ) : ℝ :=
  ∏ j : Fin (n - 1), inverseGammaPDFReal (posteriorShape n α j) (posteriorScale S β j) (θ j)

theorem posteriorJointPDFReal_def {n : ℕ} (S : Fin n → Fin n → ℝ)
    (α β θ : Fin (n - 1) → ℝ) :
    posteriorJointPDFReal S α β θ =
      ∏ j : Fin (n - 1), inverseGammaPDFReal (posteriorShape n α j) (posteriorScale S β j) (θ j) :=
  rfl

theorem posteriorJointPDFReal_nonneg {n : ℕ} (S : Fin n → Fin n → ℝ)
    (α β θ : Fin (n - 1) → ℝ) :
    0 ≤ posteriorJointPDFReal S α β θ :=
  Finset.prod_nonneg fun _j _ ↦ inverseGammaPDFReal_nonneg _ _ _

/-- Exact marginal likelihood constant $C(s, \alpha, \beta)$ factoring
$\pi_\Theta(\theta) f_{S \mid \Theta}(s \mid \theta) =
C(s, \alpha, \beta) \pi_{\Theta \mid S}(\theta \mid s)$. -/
@[expose] def marginalLikelihoodConst {n : ℕ} (S : Fin n → Fin n → ℝ)
    (α β : Fin (n - 1) → ℝ) : ℝ :=
  likelihoodScalePrefactor S *
    ∏ j : Fin (n - 1),
      ((β j) ^ (α j) / Real.Gamma (α j)) /
        ((posteriorScale S β j) ^ (posteriorShape n α j) /
          Real.Gamma (posteriorShape n α j))

/-- Positivity of the marginal likelihood constant when observed development-triangle claims
and prior hyperparameters are strictly positive. -/
theorem marginalLikelihoodConst_pos {n : ℕ} {S : Fin n → Fin n → ℝ}
    (hS : ∀ i j, inDevelopmentTriangle n i j → 0 < S i j)
    {α β : Fin (n - 1) → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) :
    0 < marginalLikelihoodConst S α β := by
  rw [marginalLikelihoodConst, likelihoodScalePrefactor]
  refine mul_pos ?_ ?_
  · refine Finset.prod_pos fun j _ ↦ Finset.prod_pos fun i _ ↦ ?_
    have hi' : i.1 < n - (j.1 + 1) := Finset.mem_range.mp i.2
    have hs0 : 0 < S ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ :=
      hS _ _ (by simp only [inDevelopmentTriangle_iff]; omega)
    positivity
  · refine Finset.prod_pos fun j _ ↦ ?_
    have ha1 : 0 < Real.Gamma (α j) := Real.Gamma_pos_of_pos (hα j)
    have ha2 : 0 < Real.Gamma (posteriorShape n α j) :=
      Real.Gamma_pos_of_pos (posteriorShape_pos hα j)
    have hb1 : 0 < (β j) ^ (α j) := rpow_pos_of_pos (hβ j) _
    have hb2 : 0 < (posteriorScale S β j) ^ (posteriorShape n α j) :=
      rpow_pos_of_pos (posteriorScale_pos S hβ j) _
    positivity

/-- **Pointwise Half-Normal–Inverse-Gamma conjugacy identity (Equations (18)–(19))**:
for every parameter vector $\theta \in \mathbb{R}^{n-1}$, the joint prior-times-likelihood density
equals the marginal likelihood constant times the product Inverse-Gamma posterior density. -/
theorem priorJointPDFReal_mul_triangleLikelihoodPDFReal {n : ℕ} {S : Fin n → Fin n → ℝ}
    (hS : ∀ i j, inDevelopmentTriangle n i j → 0 < S i j)
    {α β : Fin (n - 1) → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j)
    (θ : Fin (n - 1) → ℝ) :
    priorJointPDFReal α β θ * triangleLikelihoodPDFReal S θ =
      marginalLikelihoodConst S α β * posteriorJointPDFReal S α β θ := by
  by_cases hθ : ∀ j, 0 < θ j
  · rw [priorJointPDFReal_of_pos hα hβ hθ, triangleLikelihoodPDFReal_of_pos hS hθ,
      posteriorJointPDFReal_def, marginalLikelihoodConst]
    have hpost :
        (∏ j : Fin (n - 1),
          inverseGammaPDFReal (posteriorShape n α j) (posteriorScale S β j) (θ j)) =
        (∏ j : Fin (n - 1),
          (posteriorScale S β j) ^ (posteriorShape n α j) /
            Real.Gamma (posteriorShape n α j)) *
        ∏ j : Fin (n - 1),
          (θ j) ^ (-posteriorShape n α j - 1) *
            Real.exp (-posteriorScale S β j / θ j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [inverseGammaPDFReal_of_pos (posteriorShape_pos hα j) (posteriorScale_pos S hβ j) (hθ j)]
      ring
    rw [hpost]
    have hconst_cancel :
        (∏ j : Fin (n - 1),
          ((β j) ^ (α j) / Real.Gamma (α j)) /
            ((posteriorScale S β j) ^ (posteriorShape n α j) /
              Real.Gamma (posteriorShape n α j))) *
        (∏ j : Fin (n - 1),
          (posteriorScale S β j) ^ (posteriorShape n α j) /
            Real.Gamma (posteriorShape n α j)) =
        ∏ j : Fin (n - 1), (β j) ^ (α j) / Real.Gamma (α j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hne : (posteriorScale S β j) ^ (posteriorShape n α j) /
          Real.Gamma (posteriorShape n α j) ≠ 0 := by
        have hg : 0 < Real.Gamma (posteriorShape n α j) :=
          Real.Gamma_pos_of_pos (posteriorShape_pos hα j)
        have hp : 0 < (posteriorScale S β j) ^ (posteriorShape n α j) :=
          rpow_pos_of_pos (posteriorScale_pos S hβ j) _
        positivity
      exact div_mul_cancel₀ _ hne
    have hkern :
        (∏ j : Fin (n - 1), (θ j) ^ (-(α j) - 1) * Real.exp (-(β j) / θ j)) *
        (∏ j : Fin (n - 1), (θ j) ^ (-(((n - (j.1 + 1) : ℕ) : ℝ) / 2)) *
          Real.exp (-columnRatioSqSum S j / (π * θ j))) =
        ∏ j : Fin (n - 1), (θ j) ^ (-posteriorShape n α j - 1) *
          Real.exp (-posteriorScale S β j / θ j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hrpow : (θ j) ^ (-(α j) - 1) * (θ j) ^ (-(((n - (j.1 + 1) : ℕ) : ℝ) / 2)) =
          (θ j) ^ (-posteriorShape n α j - 1) := by
        rw [← rpow_add (hθ j), posteriorShape_def]
        congr 1
        ring
      have hexp : Real.exp (-(β j) / θ j) * Real.exp (-columnRatioSqSum S j / (π * θ j)) =
          Real.exp (-posteriorScale S β j / θ j) := by
        rw [← Real.exp_add, posteriorScale_def]
        congr 1
        field_simp [(hθ j).ne', pi_ne_zero]
        ring
      calc ((θ j) ^ (-(α j) - 1) * Real.exp (-(β j) / θ j)) *
            ((θ j) ^ (-(((n - (j.1 + 1) : ℕ) : ℝ) / 2)) *
              Real.exp (-columnRatioSqSum S j / (π * θ j)))
          = ((θ j) ^ (-(α j) - 1) * (θ j) ^ (-(((n - (j.1 + 1) : ℕ) : ℝ) / 2))) *
              (Real.exp (-(β j) / θ j) * Real.exp (-columnRatioSqSum S j / (π * θ j))) := by ring
        _ = (θ j) ^ (-posteriorShape n α j - 1) * Real.exp (-posteriorScale S β j / θ j) := by
            rw [hrpow, hexp]
    calc ((∏ j, (β j) ^ (α j) / Real.Gamma (α j)) *
            ∏ j, (θ j) ^ (-(α j) - 1) * Real.exp (-(β j) / θ j)) *
          (likelihoodScalePrefactor S *
            ∏ j, (θ j) ^ (-(((n - (j.1 + 1) : ℕ) : ℝ) / 2)) *
              Real.exp (-columnRatioSqSum S j / (π * θ j)))
        = likelihoodScalePrefactor S *
            ((∏ j, (β j) ^ (α j) / Real.Gamma (α j)) *
              ((∏ j, (θ j) ^ (-(α j) - 1) * Real.exp (-(β j) / θ j)) *
                (∏ j, (θ j) ^ (-(((n - (j.1 + 1) : ℕ) : ℝ) / 2)) *
                  Real.exp (-columnRatioSqSum S j / (π * θ j))))) := by ring
      _ = likelihoodScalePrefactor S *
            (∏ j, (β j) ^ (α j) / Real.Gamma (α j)) *
            (∏ j, (θ j) ^ (-posteriorShape n α j - 1) *
              Real.exp (-posteriorScale S β j / θ j)) := by
            rw [hkern]; ring
      _ = likelihoodScalePrefactor S *
            ((∏ j, ((β j) ^ (α j) / Real.Gamma (α j)) /
              ((posteriorScale S β j) ^ (posteriorShape n α j) /
                Real.Gamma (posteriorShape n α j))) *
            (∏ j, (posteriorScale S β j) ^ (posteriorShape n α j) /
              Real.Gamma (posteriorShape n α j))) *
            (∏ j, (θ j) ^ (-posteriorShape n α j - 1) *
              Real.exp (-posteriorScale S β j / θ j)) := by
            rw [hconst_cancel]
      _ = _ := by ring
  · push Not at hθ
    rcases hθ with ⟨j₀, hj₀⟩
    have hprior0 : priorJointPDFReal α β θ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀)
        (inverseGammaPDFReal_of_nonpos hj₀ (α j₀) (β j₀))
    have hpost0 : posteriorJointPDFReal S α β θ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀)
        (inverseGammaPDFReal_of_nonpos hj₀ _ _)
    rw [hprior0, hpost0, zero_mul, mul_zero]

/-- Product prior measure $\bigotimes_{j=1}^{n-1} \mathrm{inv.}\Gamma(\alpha_j, \beta_j)$
on $\mathbb{R}^{n-1}$. -/
@[expose] def priorMeasure {n : ℕ} (α β : Fin (n - 1) → ℝ) : Measure (Fin (n - 1) → ℝ) :=
  Measure.pi fun j : Fin (n - 1) ↦ inverseGammaMeasure (α j) (β j)

/-- Product posterior measure $\bigotimes_{j=1}^{n-1} \mathrm{inv.}\Gamma(\alpha_j^*, \beta_j^*)$
on $\mathbb{R}^{n-1}$. -/
@[expose] def posteriorMeasure {n : ℕ} (S : Fin n → Fin n → ℝ)
    (α β : Fin (n - 1) → ℝ) : Measure (Fin (n - 1) → ℝ) :=
  Measure.pi fun j : Fin (n - 1) ↦
    inverseGammaMeasure (posteriorShape n α j) (posteriorScale S β j)

/-- `priorMeasure α β` is a probability measure whenever `0 < α j` and `0 < β j`. -/
theorem isProbabilityMeasure_priorMeasure {n : ℕ} {α β : Fin (n - 1) → ℝ}
    (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) :
    IsProbabilityMeasure (priorMeasure α β) := by
  have : ∀ j, IsProbabilityMeasure (inverseGammaMeasure (α j) (β j)) :=
    fun j ↦ isProbabilityMeasure_inverseGammaMeasure (hα j) (hβ j)
  unfold priorMeasure
  infer_instance

/-- `posteriorMeasure S α β` is a probability measure whenever `0 < α j` and `0 < β j`. -/
theorem isProbabilityMeasure_posteriorMeasure {n : ℕ} (S : Fin n → Fin n → ℝ)
    {α β : Fin (n - 1) → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) :
    IsProbabilityMeasure (posteriorMeasure S α β) := by
  have : ∀ j, IsProbabilityMeasure
      (inverseGammaMeasure (posteriorShape n α j) (posteriorScale S β j)) :=
    fun j ↦ isProbabilityMeasure_inverseGammaMeasure
      (posteriorShape_pos hα j) (posteriorScale_pos S hβ j)
  unfold posteriorMeasure
  infer_instance

private lemma measure_pi_withDensity_eq {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite (volume.withDensity (f i))] :
    (Measure.pi fun i ↦ volume.withDensity (f i)) =
      volume.withDensity (fun x : ι → ℝ ↦ ∏ i : ι, f i (x i)) := by
  classical
  refine Measure.pi_eq fun s hs ↦ ?_
  have hmeas_prod : Measurable (fun x : ι → ℝ ↦ ∏ i : ι, f i (x i)) := by fun_prop
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (univ.pi s).indicator (fun x : ι → ℝ ↦ ∏ i : ι, f i (x i)) =
      fun x : ι → ℝ ↦ ∏ i : ι, (s i).indicator (f i) (x i) := by
    funext x
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      simp only [mem_univ_pi] at hx
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [indicator_of_mem (hx i)]
    · rw [indicator_of_notMem hx]
      simp only [mem_univ_pi, not_forall] at hx
      rcases hx with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (indicator_of_notMem hi₀ _)).symm
  have hlint :
      ∫⁻ x : ι → ℝ, ∏ i : ι, (s i).indicator (f i) (x i) ∂Measure.pi (fun _ : ι ↦ volume) =
        ∏ i : ι, ∫⁻ y : ℝ, (s i).indicator (f i) y :=
    lintegral_fintype_prod_eq_prod (fun _ : ι ↦ (volume : Measure ℝ))
      (fun i ↦ (hf i).indicator (hs i))
  rw [hind]
  exact hlint.trans (Finset.prod_congr rfl fun i _ ↦ by
    rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i)])

/-- `priorMeasure α β` has Lebesgue density `ENNReal.ofReal (priorJointPDFReal α β θ)` on
`Fin (n - 1) → ℝ`. -/
theorem priorMeasure_eq_withDensity {n : ℕ} {α β : Fin (n - 1) → ℝ}
    (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) :
    priorMeasure α β =
      volume.withDensity (fun θ ↦ ENNReal.ofReal (priorJointPDFReal α β θ)) := by
  have : ∀ j, IsProbabilityMeasure (inverseGammaMeasure (α j) (β j)) :=
    fun j ↦ isProbabilityMeasure_inverseGammaMeasure (hα j) (hβ j)
  have : ∀ j, SigmaFinite (volume.withDensity (inverseGammaPDF (α j) (β j))) := by
    intro j
    rw [← inverseGammaMeasure_eq_withDensity]
    infer_instance
  rw [priorMeasure]
  simp_rw [inverseGammaMeasure_eq_withDensity]
  rw [measure_pi_withDensity_eq (fun j ↦ inverseGammaPDF (α j) (β j))
    (fun j ↦ measurable_inverseGammaPDF (α j) (β j))]
  congr 1
  funext θ
  rw [priorJointPDFReal_def]
  simp_rw [inverseGammaPDF_eq_ofReal]
  exact (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ inverseGammaPDFReal_nonneg _ _ _).symm

/-- `posteriorMeasure S α β` has Lebesgue density `ENNReal.ofReal (posteriorJointPDFReal S α β θ)`
on `Fin (n - 1) → ℝ`. -/
theorem posteriorMeasure_eq_withDensity {n : ℕ} (S : Fin n → Fin n → ℝ)
    {α β : Fin (n - 1) → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) :
    posteriorMeasure S α β =
      volume.withDensity (fun θ ↦ ENNReal.ofReal (posteriorJointPDFReal S α β θ)) := by
  have : ∀ j, IsProbabilityMeasure
      (inverseGammaMeasure (posteriorShape n α j) (posteriorScale S β j)) :=
    fun j ↦ isProbabilityMeasure_inverseGammaMeasure
      (posteriorShape_pos hα j) (posteriorScale_pos S hβ j)
  have : ∀ j, SigmaFinite (volume.withDensity
      (inverseGammaPDF (posteriorShape n α j) (posteriorScale S β j))) := by
    intro j
    rw [← inverseGammaMeasure_eq_withDensity]
    infer_instance
  rw [posteriorMeasure]
  simp_rw [inverseGammaMeasure_eq_withDensity]
  rw [measure_pi_withDensity_eq
    (fun j ↦ inverseGammaPDF (posteriorShape n α j) (posteriorScale S β j))
    (fun j ↦ measurable_inverseGammaPDF _ _)]
  congr 1
  funext θ
  rw [posteriorJointPDFReal_def]
  simp_rw [inverseGammaPDF_eq_ofReal]
  exact (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ inverseGammaPDFReal_nonneg _ _ _).symm

/-- **Measure-level Bayesian conjugacy (Equation (19))**: reweighting the product Inverse-Gamma
prior `priorMeasure α β` by the run-off triangle Half-Normal likelihood and normalizing by
`marginalLikelihoodConst S α β` yields `posteriorMeasure S α β`. -/
theorem posteriorMeasure_eq_reweighted_priorMeasure {n : ℕ} {S : Fin n → Fin n → ℝ}
    (hS : ∀ i j, inDevelopmentTriangle n i j → 0 < S i j)
    {α β : Fin (n - 1) → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) :
    (ENNReal.ofReal (marginalLikelihoodConst S α β))⁻¹ •
      (priorMeasure α β).withDensity
        (fun θ ↦ ENNReal.ofReal (triangleLikelihoodPDFReal S θ)) =
      posteriorMeasure S α β := by
  have hc : 0 < marginalLikelihoodConst S α β := marginalLikelihoodConst_pos hS hα hβ
  have hmeas_prior : Measurable (fun θ ↦ ENNReal.ofReal (priorJointPDFReal α β θ)) :=
    (measurable_priorJointPDFReal α β).ennreal_ofReal
  have hmeas_lik : Measurable (fun θ ↦ ENNReal.ofReal (triangleLikelihoodPDFReal S θ)) :=
    (measurable_triangleLikelihoodPDFReal S).ennreal_ofReal
  rw [priorMeasure_eq_withDensity hα hβ,
    ← withDensity_mul _ hmeas_prior hmeas_lik,
    posteriorMeasure_eq_withDensity S hα hβ]
  ext s hs
  simp only [smul_apply, smul_eq_mul, withDensity_apply _ hs]
  rw [← lintegral_const_mul _ (hmeas_prior.mul hmeas_lik)]
  refine setLIntegral_congr_fun hs (fun θ _ ↦ ?_)
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (priorJointPDFReal_nonneg α β θ),
    priorJointPDFReal_mul_triangleLikelihoodPDFReal hS hα hβ θ,
    ENNReal.ofReal_mul hc.le, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top,
    one_mul]

/-- Marginalizing `posteriorMeasure S α β` onto coordinate `j : Fin (n - 1)` yields
`inverseGammaMeasure (posteriorShape n α j) (posteriorScale S β j)` (Equation (19)). -/
theorem map_eval_posteriorMeasure {n : ℕ} (S : Fin n → Fin n → ℝ)
    {α β : Fin (n - 1) → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j)
    (j : Fin (n - 1)) :
    (posteriorMeasure S α β).map (fun θ ↦ θ j) =
      inverseGammaMeasure (posteriorShape n α j) (posteriorScale S β j) := by
  have : ∀ k, IsProbabilityMeasure
      (inverseGammaMeasure (posteriorShape n α k) (posteriorScale S β k)) :=
    fun k ↦ isProbabilityMeasure_inverseGammaMeasure
      (posteriorShape_pos hα k) (posteriorScale_pos S hβ k)
  exact (measurePreserving_eval
    (fun k : Fin (n - 1) ↦ inverseGammaMeasure (posteriorShape n α k) (posteriorScale S β k))
    j).map_eq

/-- The Bayesian development factor $\hat{f}_j^B$ for development year `j ∈ {1, ..., n - 1}`
(Equation (20)):
$$\hat{f}_j^B = \frac{\Gamma\left(\alpha_j + \frac{1}{2}(n - j - 1)\right)}
{\Gamma\left(\alpha_j + \frac{1}{2}(n - j)\right)}
\sqrt{\beta_j + \frac{1}{\pi}\sum_{i=1}^{n-j} \frac{S_{i,j}^2}{S_{i,j-1}^2}}.$$
Returns `0` for out-of-range indices `j = 0` or `n ≤ j`. -/
@[expose] def bayesianDevFactor {n : ℕ} (S : Fin n → Fin n → ℝ)
    (α β : Fin (n - 1) → ℝ) (j : ℕ) : ℝ :=
  if hj : 1 ≤ j ∧ j < n then
    let idx : Fin (n - 1) := ⟨j - 1, by omega⟩
    Real.Gamma (α idx + ((n - j - 1 : ℕ) : ℝ) / 2) /
      Real.Gamma (α idx + ((n - j : ℕ) : ℝ) / 2) *
      √(β idx + columnRatioSqSum S idx / π)
  else 0

theorem bayesianDevFactor_of_mem {n : ℕ} (S : Fin n → Fin n → ℝ)
    (α β : Fin (n - 1) → ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    bayesianDevFactor S α β j =
      let idx : Fin (n - 1) := ⟨j - 1, by omega⟩
      Real.Gamma (α idx + ((n - j - 1 : ℕ) : ℝ) / 2) /
        Real.Gamma (α idx + ((n - j : ℕ) : ℝ) / 2) *
        √(β idx + columnRatioSqSum S idx / π) :=
  dite_eq_left ⟨hj1, hjn⟩

theorem bayesianDevFactor_of_not_mem {n : ℕ} (S : Fin n → Fin n → ℝ)
    (α β : Fin (n - 1) → ℝ) {j : ℕ} (hj : ¬ (1 ≤ j ∧ j < n)) :
    bayesianDevFactor S α β j = 0 :=
  dite_eq_right hj

/-- **Main Bayes Estimator Theorem (Equation (20))**: for every `1 ≤ j < n`, `0 < α`, and
`0 < β`, the Bayesian development factor $\hat{f}_j^B$ equals the posterior expectation
$\mathbb{E}_{\Theta \mid S}[\sqrt{\Theta_j}]$ under `posteriorMeasure S α β`. -/
theorem bayesianDevFactor_eq_integral_sqrt {n : ℕ} (S : Fin n → Fin n → ℝ)
    {α β : Fin (n - 1) → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k)
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    ∫ θ : Fin (n - 1) → ℝ, √(θ ⟨j - 1, by omega⟩) ∂posteriorMeasure S α β =
      bayesianDevFactor S α β j := by
  set idx : Fin (n - 1) := ⟨j - 1, by omega⟩
  have hmeas : Measurable (fun θ : Fin (n - 1) → ℝ ↦ θ idx) := measurable_pi_apply idx
  have hmap : ∫ θ : Fin (n - 1) → ℝ, √(θ idx) ∂posteriorMeasure S α β =
      ∫ x : ℝ, √x ∂((posteriorMeasure S α β).map (fun θ ↦ θ idx)) :=
    (integral_map hmeas.aemeasurable (by fun_prop)).symm
  rw [hmap, map_eval_posteriorMeasure S hα hβ idx,
    integral_sqrt_inverseGammaMeasure (one_half_lt_posteriorShape hα idx)
      (posteriorScale_pos S hβ idx),
    bayesianDevFactor_of_mem S α β hj1 hjn]
  have hidx_succ : idx.1 + 1 = j := by simp [idx]; omega
  have hshape1 : posteriorShape n α idx - 1 / 2 = α idx + ((n - j - 1 : ℕ) : ℝ) / 2 := by
    rw [posteriorShape_def, hidx_succ]
    have hnat : ((n - j : ℕ) : ℝ) = ((n - j - 1 : ℕ) : ℝ) + 1 := by
      have : n - j = (n - j - 1) + 1 := by omega
      exact_mod_cast this
    rw [hnat]
    ring
  have hshape2 : posteriorShape n α idx = α idx + ((n - j : ℕ) : ℝ) / 2 := by
    rw [posteriorShape_def, hidx_succ]
  rw [hshape1, hshape2, posteriorScale_def]

/-- Positivity of Bayesian development factors whenever prior hyperparameters are strictly
positive. -/
theorem bayesianDevFactor_pos {n : ℕ} (S : Fin n → Fin n → ℝ)
    {α β : Fin (n - 1) → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k)
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    0 < bayesianDevFactor S α β j := by
  rw [bayesianDevFactor_of_mem S α β hj1 hjn]
  set idx : Fin (n - 1) := ⟨j - 1, by omega⟩
  have hg1 : 0 < Real.Gamma (α idx + ((n - j - 1 : ℕ) : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (by have := hα idx; positivity)
  have hg2 : 0 < Real.Gamma (α idx + ((n - j : ℕ) : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (by have := hα idx; positivity)
  have hscale : 0 < β idx + columnRatioSqSum S idx / π := by
    have := hβ idx
    have := columnRatioSqSum_nonneg S idx
    positivity
  positivity

/-- Bayesian ultimate claim forecast
$\hat{S}_{i,n-1}^B = S_{i,n-1-i} \prod_{j=n-i}^{n-1} \hat{f}_j^B$ for accident row `i : Fin n`
(Equation (21)). -/
@[expose] def bayesianUltimateClaim {n : ℕ} (S : Fin n → Fin n → ℝ)
    (α β : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  diagonalClaim S i * ∏ j ∈ Finset.Ico (n - i.1) n, bayesianDevFactor S α β j

theorem bayesianUltimateClaim_def {n : ℕ} (S : Fin n → Fin n → ℝ)
    (α β : Fin (n - 1) → ℝ) (i : Fin n) :
    bayesianUltimateClaim S α β i =
      diagonalClaim S i * ∏ j ∈ Finset.Ico (n - i.1) n, bayesianDevFactor S α β j :=
  rfl

/-- For the first accident row `i = 0`, the Bayesian ultimate claim forecast equals the observed
diagonal claim $S_{0,n-1}$. -/
@[simp]
theorem bayesianUltimateClaim_zero {n : ℕ} (hn : 0 < n) (S : Fin n → Fin n → ℝ)
    (α β : Fin (n - 1) → ℝ) :
    bayesianUltimateClaim S α β ⟨0, hn⟩ = S ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  simp [bayesianUltimateClaim_def, diagonalClaim_def]

/-- Bayesian outstanding claim forecast $\hat{R}_i^B = \hat{S}_{i,n-1}^B - S_{i,n-1-i}$
for accident row `i : Fin n` (Equation (22)). -/
@[expose] def bayesianOutstandingClaim {n : ℕ} (S : Fin n → Fin n → ℝ)
    (α β : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  bayesianUltimateClaim S α β i - diagonalClaim S i

theorem bayesianOutstandingClaim_def {n : ℕ} (S : Fin n → Fin n → ℝ)
    (α β : Fin (n - 1) → ℝ) (i : Fin n) :
    bayesianOutstandingClaim S α β i =
      bayesianUltimateClaim S α β i - diagonalClaim S i :=
  rfl

/-- For the first accident row `i = 0`, the Bayesian outstanding claim forecast is zero. -/
@[simp]
theorem bayesianOutstandingClaim_zero {n : ℕ} (hn : 0 < n) (S : Fin n → Fin n → ℝ)
    (α β : Fin (n - 1) → ℝ) :
    bayesianOutstandingClaim S α β ⟨0, hn⟩ = 0 := by
  simp [bayesianOutstandingClaim_def, diagonalClaim_def]

/-- Total Bayesian IBNR reserve $\hat{R}^B = \sum_{i=1}^{n-1} \hat{R}_i^B$ (Equation (23)). -/
@[expose] def bayesianIBNRReserve {n : ℕ} (S : Fin n → Fin n → ℝ)
    (α β : Fin (n - 1) → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.1), bayesianOutstandingClaim S α β i

theorem bayesianIBNRReserve_def {n : ℕ} (S : Fin n → Fin n → ℝ)
    (α β : Fin (n - 1) → ℝ) :
    bayesianIBNRReserve S α β =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.1), bayesianOutstandingClaim S α β i :=
  rfl

/-- Summing over `0 < i.1` coincides with summing over all `i : Fin n` because the `i = 0`
Bayesian outstanding claim vanishes. -/
theorem bayesianIBNRReserve_eq_sum_univ {n : ℕ} (S : Fin n → Fin n → ℝ)
    (α β : Fin (n - 1) → ℝ) :
    bayesianIBNRReserve S α β = ∑ i : Fin n, bayesianOutstandingClaim S α β i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [bayesianIBNRReserve_def]
  · rw [bayesianIBNRReserve_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n ↦ 0 < i.1)]
    have hzero : Finset.univ.filter (fun i : Fin n ↦ ¬ 0 < i.1) = {⟨0, hn⟩} := by
      ext i
      simp [Fin.ext_iff]
    rw [hzero, Finset.sum_singleton, bayesianOutstandingClaim_zero hn, add_zero]

/-- Positivity of Bayesian ultimate claim forecasts when observed development-triangle claims
and prior hyperparameters are strictly positive. -/
theorem bayesianUltimateClaim_pos {n : ℕ} {S : Fin n → Fin n → ℝ}
    (hS : ∀ i j, inDevelopmentTriangle n i j → 0 < S i j)
    {α β : Fin (n - 1) → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k) (i : Fin n) :
    0 < bayesianUltimateClaim S α β i := by
  rw [bayesianUltimateClaim_def]
  refine mul_pos (hS i _ (inDevelopmentTriangle_diagonal i)) ?_
  refine Finset.prod_pos fun j hj ↦ ?_
  have hj' := Finset.mem_Ico.mp hj
  exact bayesianDevFactor_pos S hα hβ (by omega) hj'.2

/-- Nonnegativity of the Bayesian IBNR reserve when diagonal claims are nonnegative and each
Bayesian development factor satisfies $\hat{f}_j^B \ge 1$. -/
theorem bayesianIBNRReserve_nonneg {n : ℕ} {S : Fin n → Fin n → ℝ}
    {α β : Fin (n - 1) → ℝ}
    (hdiag : ∀ i : Fin n, 0 ≤ diagonalClaim S i)
    (hf : ∀ j, 1 ≤ j → j < n → 1 ≤ bayesianDevFactor S α β j) :
    0 ≤ bayesianIBNRReserve S α β := by
  rw [bayesianIBNRReserve_def]
  refine Finset.sum_nonneg fun i hi ↦ ?_
  have hi_pos : 0 < i.1 := (Finset.mem_filter.mp hi).2
  rw [bayesianOutstandingClaim_def, bayesianUltimateClaim_def, sub_nonneg]
  have hprod : 1 ≤ ∏ j ∈ Finset.Ico (n - i.1) n, bayesianDevFactor S α β j := by
    have hmem : ∀ j ∈ Finset.Ico (n - i.1) n, 1 ≤ bayesianDevFactor S α β j := by
      intro j hj
      have hj' := Finset.mem_Ico.mp hj
      exact hf j (by omega) hj'.2
    generalize Finset.Ico (n - i.1) n = s at hmem ⊢
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 : 1 ≤ bayesianDevFactor S α β a := hmem a (Finset.mem_insert_self a s)
      have hs1 : 1 ≤ ∏ j ∈ s, bayesianDevFactor S α β j :=
        ih fun j hj ↦ hmem j (Finset.mem_insert_of_mem hj)
      nlinarith
  calc diagonalClaim S i = diagonalClaim S i * 1 := (mul_one _).symm
    _ ≤ diagonalClaim S i * ∏ j ∈ Finset.Ico (n - i.1) n, bayesianDevFactor S α β j :=
      mul_le_mul_of_nonneg_left hprod (hdiag i)

/-- Empirical prior scale hyperparameter (Equation (24)):
$$\beta_j = \frac{\Gamma^2(\alpha_j) \sum_{i=1}^{n-j} S_{i,j}^2}
{\Gamma^2(\alpha_j - \frac{1}{2}) \sum_{i=1}^{n-j} S_{i,j-1}^2}.$$ -/
@[expose] def calibratedPriorScale {n : ℕ} (S : Fin n → Fin n → ℝ)
    (α : Fin (n - 1) → ℝ) (j : Fin (n - 1)) : ℝ :=
  (Real.Gamma (α j) ^ 2 *
    ∑ i ∈ (Finset.range (n - (j.1 + 1))).attach,
      (S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j.1 + 1, by omega⟩) ^ 2) /
  (Real.Gamma (α j - 1 / 2) ^ 2 *
    ∑ i ∈ (Finset.range (n - (j.1 + 1))).attach,
      (S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j.1, by omega⟩) ^ 2)

/-- Positivity of `calibratedPriorScale` when `1 / 2 < α j` and observed development-triangle
claims are strictly positive. -/
theorem calibratedPriorScale_pos {n : ℕ} {S : Fin n → Fin n → ℝ}
    (hS : ∀ i j, inDevelopmentTriangle n i j → 0 < S i j)
    {α : Fin (n - 1) → ℝ} (hα : ∀ j, 1 / 2 < α j) (j : Fin (n - 1)) :
    0 < calibratedPriorScale S α j := by
  rw [calibratedPriorScale]
  have hne : ((Finset.range (n - (j.1 + 1))).attach).Nonempty :=
    ⟨⟨0, Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _⟩
  have hg1 : 0 < Real.Gamma (α j) := Real.Gamma_pos_of_pos (by linarith [hα j])
  have hg2 : 0 < Real.Gamma (α j - 1 / 2) := Real.Gamma_pos_of_pos (by linarith [hα j])
  have hnum : 0 < ∑ i ∈ (Finset.range (n - (j.1 + 1))).attach,
      (S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j.1 + 1, by omega⟩) ^ 2 := by
    refine Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hS _ _ ?_)) hne
    have hi' := Finset.mem_range.mp i.2
    simp only [inDevelopmentTriangle_iff]
    omega
  have hden : 0 < ∑ i ∈ (Finset.range (n - (j.1 + 1))).attach,
      (S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j.1, by omega⟩) ^ 2 := by
    refine Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hS _ _ ?_)) hne
    have hi' := Finset.mem_range.mp i.2
    simp only [inDevelopmentTriangle_iff]
    omega
  positivity

/-- **Prior calibration identity (Equations (15) & (24))**: setting
`β j = calibratedPriorScale S α j` for `1 / 2 < α j` matches the squared prior expectation
$\mathbb{E}[\sqrt{\Theta_j}]^2$ to the empirical ratio of column sum of squares
$\frac{\sum_{i=1}^{n-j} S_{i,j}^2}{\sum_{i=1}^{n-j} S_{i,j-1}^2}$. -/
theorem integral_sqrt_inverseGammaMeasure_calibratedPriorScale {n : ℕ} {S : Fin n → Fin n → ℝ}
    (hS : ∀ i j, inDevelopmentTriangle n i j → 0 < S i j)
    {α : Fin (n - 1) → ℝ} (hα : ∀ j, 1 / 2 < α j) (j : Fin (n - 1)) :
    (∫ θ : ℝ, √θ ∂inverseGammaMeasure (α j) (calibratedPriorScale S α j)) ^ 2 =
      (∑ i ∈ (Finset.range (n - (j.1 + 1))).attach,
        (S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j.1 + 1, by omega⟩) ^ 2) /
      (∑ i ∈ (Finset.range (n - (j.1 + 1))).attach,
        (S ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ ⟨j.1, by omega⟩) ^ 2) := by
  have hβ : 0 < calibratedPriorScale S α j := calibratedPriorScale_pos hS hα j
  rw [integral_sqrt_inverseGammaMeasure (hα j) hβ, mul_pow, div_pow, sq_sqrt hβ.le,
    calibratedPriorScale]
  have hg1 : Real.Gamma (α j) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hα j])).ne'
  have hg2 : Real.Gamma (α j - 1 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [hα j])).ne'
  have hsub : (α j * 2 - 1) / 2 = α j - 1 / 2 := by ring
  field_simp [hg1, hg2]
  rw [hsub, mul_div_mul_left _ _ hg2]

/-- Intended-domain non-vacuity witness: there exists a `3 × 3` run-off triangle with strictly
positive cumulative claims on the development triangle and positive Inverse-Gamma prior
parameters `(α, β)` such that the marginal likelihood constant, all Bayesian development
factors, and the total Bayesian IBNR reserve are strictly positive. -/
theorem exists_nondegenerate_bayesianChainLadder_witness :
    ∃ (S : Fin 3 → Fin 3 → ℝ) (α β : Fin 2 → ℝ),
      (∀ i j, inDevelopmentTriangle 3 i j → 0 < S i j) ∧
      (∀ j, 0 < α j) ∧
      (∀ j, 0 < β j) ∧
      0 < marginalLikelihoodConst S α β ∧
      (∀ j, 1 ≤ j → j < 3 → 0 < bayesianDevFactor S α β j) ∧
      0 < bayesianIBNRReserve S α β := by
  let S : Fin 3 → Fin 3 → ℝ := fun i j ↦ (i.1 + 1 : ℝ) * (j.1 + 1 : ℝ)
  let α : Fin 2 → ℝ := fun _ ↦ 2
  let β : Fin 2 → ℝ := fun _ ↦ 4
  have hS : ∀ i j, inDevelopmentTriangle 3 i j → 0 < S i j := by
    intro i j _
    simp only [S]
    positivity
  have hα : ∀ j, 0 < α j := fun _ ↦ by norm_num [α]
  have hβ : ∀ j, 0 < β j := fun _ ↦ by norm_num [β]
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  have hpi_le2 : √π ≤ 2 := (sqrt_le_sqrt pi_lt_four.le).trans_eq h4
  have hpi_ge43 : 4 / 3 ≤ √π := by
    have hpi3 : 3 ≤ π := pi_gt_three.le
    calc (4 / 3 : ℝ) = √((4 / 3) ^ 2) := (sqrt_sq (by norm_num)).symm
      _ ≤ √π := sqrt_le_sqrt (by norm_num; linarith)
  have hgamma52 : Real.Gamma (5 / 2 : ℝ) = (3 / 4 : ℝ) * √π := by
    have h1 : (5 / 2 : ℝ) = 3 / 2 + 1 := by norm_num
    have h2 : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num), h2, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hsqrt_ge : ∀ idx : Fin 2, 2 ≤ √(β idx + columnRatioSqSum S idx / π) := by
    intro idx
    rw [← h4]
    refine sqrt_le_sqrt ?_
    have hcol : 0 ≤ columnRatioSqSum S idx / π :=
      div_nonneg (columnRatioSqSum_nonneg S idx) pi_pos.le
    have hbeta : β idx = 4 := rfl
    linarith
  have hf1_ge : 1 ≤ bayesianDevFactor S α β 1 := by
    rw [bayesianDevFactor_of_mem S α β (by norm_num) (by norm_num)]
    set idx : Fin 2 := ⟨1 - 1, by omega⟩
    have hidx0 : idx = 0 := by ext; rfl
    rw [hidx0]
    norm_num [α]
    rw [hgamma52]
    have h0 := hsqrt_ge 0
    have hβ0 : β 0 = 4 := rfl
    rw [hβ0] at h0
    nlinarith
  have hf2_gt : 1 < bayesianDevFactor S α β 2 := by
    rw [bayesianDevFactor_of_mem S α β (by norm_num) (by norm_num)]
    set idx : Fin 2 := ⟨2 - 1, by omega⟩
    have hidx1 : idx = 1 := by ext; rfl
    rw [hidx1]
    norm_num [α]
    rw [hgamma52]
    have hpos : 0 < (3 / 4 : ℝ) * √π := by positivity
    have hinv_ge : 2 / 3 ≤ ((3 / 4 : ℝ) * √π)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hpos]
      norm_num
      linarith
    have hsqrt_gt : 2 < √(4 + columnRatioSqSum S 1 / π) := by
      rw [← h4]
      refine sqrt_lt_sqrt (by norm_num) ?_
      simp only [columnRatioSqSum_def, S]
      norm_num
      positivity
    nlinarith
  refine ⟨S, α, β, hS, hα, hβ, marginalLikelihoodConst_pos hS hα hβ,
    fun j hj1 hj3 ↦ bayesianDevFactor_pos S hα hβ hj1 hj3, ?_⟩
  rw [bayesianIBNRReserve_def]
  have hmem1 : (⟨1, by omega⟩ : Fin 3) ∈
      Finset.univ.filter (fun i : Fin 3 ↦ 0 < i.1) := by simp
  refine Finset.sum_pos' (fun i hi ↦ ?_) ⟨⟨1, by omega⟩, hmem1, ?_⟩
  · have hi_pos : 0 < i.1 := (Finset.mem_filter.mp hi).2
    rw [bayesianOutstandingClaim_def, bayesianUltimateClaim_def, sub_nonneg]
    have hprod : 1 ≤ ∏ j ∈ Finset.Ico (3 - i.1) 3, bayesianDevFactor S α β j := by
      have hmem : ∀ j ∈ Finset.Ico (3 - i.1) 3, 1 ≤ bayesianDevFactor S α β j := by
        intro j hj
        have hj' := Finset.mem_Ico.mp hj
        have hj_cases : j = 1 ∨ j = 2 := by omega
        rcases hj_cases with rfl | rfl
        · exact hf1_ge
        · exact hf2_gt.le
      generalize Finset.Ico (3 - i.1) 3 = s at hmem ⊢
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha1 : 1 ≤ bayesianDevFactor S α β a := hmem a (Finset.mem_insert_self a s)
        have hs1 : 1 ≤ ∏ j ∈ s, bayesianDevFactor S α β j :=
          ih fun j hj ↦ hmem j (Finset.mem_insert_of_mem hj)
        nlinarith
    calc diagonalClaim S i = diagonalClaim S i * 1 := (mul_one _).symm
      _ ≤ diagonalClaim S i * ∏ j ∈ Finset.Ico (3 - i.1) 3, bayesianDevFactor S α β j :=
        mul_le_mul_of_nonneg_left hprod (le_of_lt (hS i _ (inDevelopmentTriangle_diagonal i)))
  · rw [bayesianOutstandingClaim_def, bayesianUltimateClaim_def, sub_pos]
    have hico : Finset.Ico (3 - (⟨1, by omega⟩ : Fin 3).1) 3 = {2} := by decide
    rw [hico, Finset.prod_singleton]
    have hdiag_pos : 0 < diagonalClaim S ⟨1, by omega⟩ :=
      hS _ _ (inDevelopmentTriangle_diagonal ⟨1, by omega⟩)
    nlinarith

end Papers.arxiv_2402_16917
