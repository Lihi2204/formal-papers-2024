module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Boufelja Y., Anthony Quinn, Robert
   Shorten, "Randomized Transport Plans via Hierarchical Fully Probabilistic Design",
   arXiv:2408.02701 (v1), https://arxiv.org/abs/2408.02701. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2408_02701.GibbsDuality
public import Papers.arxiv_2408_02701.ParametricSimplex

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Stochastic Quasi-Newton Approximation of Optimal Kantorovich Potentials

Dual minimization objective, exact Gibbs expectation gradient and variance Hessian, BFGS
inverse-Hessian recursion, two-gradient quadratic line search, Monte Carlo expectation and
gradient estimators, Newton decrement stopping criterion, stochastic BFGS state transition, and
simplex Kullback–Leibler non-Lipschitz smoothness analysis for Hierarchical Fully Probabilistic
Design for Optimal Transport (`arXiv:2408.02701v1`) under standard Lean axioms.

## Main declarations

* `realGibbsPartitionIntegral`, `realPaperNormalizer`, `realGibbsHyperprior`,
  `kantorovichDualLoss`: real-potential extensions on `Fin 2 → ℝ` with `IsMinOn` / `IsMaxOn`
  equivalences against `paperDualObjective` and `repairedDualObjective`.
* `kantorovichDualGradient`, `hasFDerivAt_kantorovichDualLoss`,
  `deriv2_kantorovichDualLoss_line_eq_variance`, `convexOn_nonneg_kantorovichDualLoss`: exact
  Fréchet gradient, Gibbs risk-variance directional Hessian, and convexity of the dual loss.
* `bfgsPotentialStep`, `bfgsGradDiff`, `bfgsCurvatureScalar`, `bfgsSearchDirection`,
  `paper_bfgs_invHessian_eq_bfgsInvUpdate`: BFGS inverse-Hessian equivalence with
  `Optimization.bfgsInvUpdate`, strict descent, and `PosDef` preservation.
* `quadraticStepSize`, `twoGradCurvature`, `quadraticModel`, `quadraticModelGrad`,
  `isLeast_quadraticModel_ray_Icc`: two-gradient directional curvature identity, unconstrained vs.
  `[0, 1]`-constrained quadratic minimizer, and factor-of-2 equal-value root.
* `mcRiskEstimator`, `mcDualGradientEstimator`, `newtonDecrement`, `DualBfgsState`,
  `dualBfgsStep`, `dualBfgsSampleStep`: i.i.d. unbiasedness, `n_s⁻¹` variance scaling, Newton
  decrement, and algorithm state transition.
* `sqrt_mul_le_mul_of_one_le`, `sqrt_mul_lt_mul_of_one_lt`, `hasDerivAt_discreteKLDiv_binary`,
  `not_lipschitzOnWith_binary_kl_deriv`: sublinear `√(m n)` vs. `m n` scaling and non-Lipschitz
  gradient of the binary simplex KL potential on `(0, 1)`.

## Source correspondence

Read against `main.tex` (`arXiv:2408.02701v1`):
* `\label{Design_Kantorovitch_Potentials}`, `\label{eq:optimal_potentials}` (lines 787–797):
  `realGibbsPartitionIntegral`, `realPaperNormalizer`, `kantorovichDualLoss`,
  `isMinOn_kantorovichDualLoss_iff_isMaxOn_paperDualObjective`,
  `isMinOn_kantorovichDualLoss_iff_isMaxOn_repairedDualObjective`.
* `\label{gradient}` (lines 798–802): `exists_marginalKLRiskExtended_le_of_finite`,
  `kantorovichDualGradient`, `hasFDerivAt_kantorovichDualLoss`,
  `deriv2_kantorovichDualLoss_line_eq_variance`, `convexOn_nonneg_kantorovichDualLoss`.
* `\label{search_dir}` and inverse-Hessian recursion (lines 803–817):
  `bfgsPotentialStep`, `bfgsGradDiff`, `bfgsCurvatureScalar`, `bfgsSearchDirection`,
  `bfgsPotentialUpdate`, `paper_bfgs_invHessian_eq_bfgsInvUpdate`,
  `dotProduct_bfgsSearchDirection_lt_zero`, `bfgsInvUpdate_isSymm_mulVec_posDef`.
* `\label{eq:line_search}`, line 825, line 835 (lines 819–836):
  `quadraticStepSize`, `twoGradCurvature`, `twoGradCurvature_quadraticModelGrad_eq`,
  `quadraticStepSize_pos_and_stationary_and_decrease`, `quadraticModel_ray_eq_base_iff`,
  `isLeast_quadraticModel_ray_Icc`.
* `\label{expectation}`, line 844, `\label{algo:compute_kanto_algo}` (lines 838–872):
  `mcRiskEstimator`, `integral_mcRiskEstimator_pi`, `variance_mcRiskEstimator_pi`,
  `newtonDecrement`, `DualBfgsState`, `dualBfgsInit`, `dualBfgsStep`, `dualBfgsSampleStep`.
* `\label{rmk:computational_complexity}`, `\label{rmk:hmc_mixing_time}` (lines 873–878):
  `sqrt_mul_le_mul_of_one_le`, `sqrt_mul_lt_mul_of_one_lt`, `hasDerivAt_discreteKLDiv_binary`,
  `not_lipschitzOnWith_binary_kl_deriv`.

## Formalization Notes

* In line 825, solving `q(λ_t + ρ d_t) = q(λ_t)` yields `ρ = 0` or `ρ = 2 ρ_t^*`
  (`quadraticModel_ray_eq_base_iff`), whereas ray stationarity `d/dρ q(λ_t + ρ d_t) = 0` yields
  `\label{eq:optimal_step_size}` (`quadraticStepSize_pos_and_stationary_and_decrease`) and
  clamping to `[0, 1]` yields `min 1 ρ_t^*` (`isLeast_quadraticModel_ray_Icc`).
-/

public section
noncomputable section

namespace Papers.arxiv_2408_02701

open MeasureTheory InformationTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Matrix

private lemma dotProduct_fin_two (v w : Fin 2 → ℝ) : v ⬝ᵥ w = v 0 * w 0 + v 1 * w 1 := by
  simp [dotProduct, Fin.sum_univ_two]

/-! ### 1. Real-potential dual minimization objective and `IsMinOn` / `IsMaxOn` equivalence -/

section DualObjective

variable {ΩX ΩY : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]

private lemma marginalKLRisk_nonneg (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (π : ProbabilityMeasure (ΩX × ΩY)) (i : Fin 2) : 0 ≤ marginalKLRisk μ₀ ν₀ π i := by
  rw [marginalKLRisk_apply]; exact ENNReal.toReal_nonneg

/-- Unnormalized real-potential Gibbs weight `exp(-D_KL(π ‖ π_I) - ⟨λ, R(π)⟩)`. -/
def gibbsTiltWeight (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (lam : Fin 2 → ℝ) (π : ProbabilityMeasure (ΩX × ΩY)) : ℝ :=
  boltzmannWeight (klDiv (evalPlanKernel π) π_I) *
    Real.exp (-(lam 0 * marginalKLRisk μ₀ ν₀ π 0 + lam 1 * marginalKLRisk μ₀ ν₀ π 1))
theorem gibbsTiltWeight_def (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (lam : Fin 2 → ℝ) (π : ProbabilityMeasure (ΩX × ΩY)) : gibbsTiltWeight π_I μ₀ ν₀ lam π =
      boltzmannWeight (klDiv (evalPlanKernel π) π_I) *
        Real.exp (-(lam 0 * marginalKLRisk μ₀ ν₀ π 0 +
          lam 1 * marginalKLRisk μ₀ ν₀ π 1)) := by rfl

private lemma gibbsTiltWeight_nonneg (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX)
    (ν₀ : Measure ΩY) (lam : Fin 2 → ℝ) (π : ProbabilityMeasure (ΩX × ΩY)) :
    0 ≤ gibbsTiltWeight π_I μ₀ ν₀ lam π := by
  rw [gibbsTiltWeight_def]; exact mul_nonneg (boltzmannWeight_nonneg _) (Real.exp_pos _).le

@[simp] theorem gibbsTiltWeight_zero (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX)
    (ν₀ : Measure ΩY) (π : ProbabilityMeasure (ΩX × ΩY)) :
    gibbsTiltWeight π_I μ₀ ν₀ 0 π = boltzmannWeight (klDiv (evalPlanKernel π) π_I) := by
  simp [gibbsTiltWeight_def]

/-- Real-potential Gibbs partition integral extending `gibbsPartitionIntegral` to `Fin 2 → ℝ`. -/
def realGibbsPartitionIntegral (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (lam : Fin 2 → ℝ) : ℝ :=
  ∫ π, gibbsTiltWeight π_I μ₀ ν₀ lam π ∂S_I
theorem realGibbsPartitionIntegral_def (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) :
    realGibbsPartitionIntegral S_I π_I μ₀ ν₀ =
      fun lam ↦ ∫ π, gibbsTiltWeight π_I μ₀ ν₀ lam π ∂S_I := by rfl
@[simp] theorem realGibbsPartitionIntegral_apply (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (lam : Fin 2 → ℝ) :
    realGibbsPartitionIntegral S_I π_I μ₀ ν₀ lam =
      ∫ π, gibbsTiltWeight π_I μ₀ ν₀ lam π ∂S_I := by rfl
theorem realGibbsPartitionIntegral_zero (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) :
    realGibbsPartitionIntegral S_I π_I μ₀ ν₀ 0 =
      ∫ π, boltzmannWeight (klDiv (evalPlanKernel π) π_I) ∂S_I := by
  simp [realGibbsPartitionIntegral_apply]

/-- Real-potential extension of `paperNormalizer` carrying `exp(-1)` inside the integral. -/
def realPaperNormalizer (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (lam : Fin 2 → ℝ) : ℝ :=
  (∫ π, Real.exp (-1) * gibbsTiltWeight π_I μ₀ ν₀ lam π ∂S_I)⁻¹
theorem realPaperNormalizer_def (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (lam : Fin 2 → ℝ) :
    realPaperNormalizer S_I π_I μ₀ ν₀ lam =
      (∫ π, Real.exp (-1) * gibbsTiltWeight π_I μ₀ ν₀ lam π ∂S_I)⁻¹ := by rfl
theorem realPaperNormalizer_eq_exp_one_mul_inv (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (lam : Fin 2 → ℝ) :
    realPaperNormalizer S_I π_I μ₀ ν₀ lam =
      Real.exp 1 * (realGibbsPartitionIntegral S_I π_I μ₀ ν₀ lam)⁻¹ := by
  rw [realPaperNormalizer_def, realGibbsPartitionIntegral_apply, integral_const_mul, mul_inv,
    ← Real.exp_neg, neg_neg]

/-- Normalized real-potential Gibbs hyperprior `S_λ` on `ProbabilityMeasure (ΩX × ΩY)`. -/
def realGibbsHyperprior (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (lam : Fin 2 → ℝ) :
    Measure (ProbabilityMeasure (ΩX × ΩY)) :=
  S_I.withDensity fun π ↦
    ENNReal.ofReal ((realGibbsPartitionIntegral S_I π_I μ₀ ν₀ lam)⁻¹ *
      gibbsTiltWeight π_I μ₀ ν₀ lam π)
theorem realGibbsHyperprior_def (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (lam : Fin 2 → ℝ) :
    realGibbsHyperprior S_I π_I μ₀ ν₀ lam = S_I.withDensity fun π ↦
      ENNReal.ofReal ((realGibbsPartitionIntegral S_I π_I μ₀ ν₀ lam)⁻¹ *
        gibbsTiltWeight π_I μ₀ ν₀ lam π) := by rfl

/-- Whenever `0 < realGibbsPartitionIntegral S_I π_I μ₀ ν₀ lam` and the real Gibbs weight is
`S_I`-integrable, `realGibbsHyperprior S_I π_I μ₀ ν₀ lam` is a probability measure. -/
theorem isProbabilityMeasure_realGibbsHyperprior
    {S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} {π_I : Measure (ΩX × ΩY)}
    {μ₀ : Measure ΩX} {ν₀ : Measure ΩY} {lam : Fin 2 → ℝ}
    (hint : Integrable (gibbsTiltWeight π_I μ₀ ν₀ lam) S_I)
    (hZ : 0 < realGibbsPartitionIntegral S_I π_I μ₀ ν₀ lam) :
    IsProbabilityMeasure (realGibbsHyperprior S_I π_I μ₀ ν₀ lam) := by
  refine ⟨?_⟩
  rw [realGibbsHyperprior_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
      (Eventually.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr hZ.le)
        (gibbsTiltWeight_nonneg _ _ _ _ _)),
    integral_const_mul, ← realGibbsPartitionIntegral_apply, inv_mul_cancel₀ hZ.ne',
    ENNReal.ofReal_one]

/-- Dual minimization objective `ϱ(λ) = λ₁ η + λ₂ ζ - log(N(λ))` on `Fin 2 → ℝ`. -/
def kantorovichDualLoss (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (η ζ : ℝ) (lam : Fin 2 → ℝ) : ℝ :=
  (lam 0 * η + lam 1 * ζ) - Real.log (realPaperNormalizer S_I π_I μ₀ ν₀ lam)
theorem kantorovichDualLoss_def (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (η ζ : ℝ) :
    kantorovichDualLoss S_I π_I μ₀ ν₀ η ζ = fun lam ↦
      (lam 0 * η + lam 1 * ζ) - Real.log (realPaperNormalizer S_I π_I μ₀ ν₀ lam) := by rfl
@[simp] theorem kantorovichDualLoss_apply (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (η ζ : ℝ) (lam : Fin 2 → ℝ) :
    kantorovichDualLoss S_I π_I μ₀ ν₀ η ζ lam =
      (lam 0 * η + lam 1 * ζ) - Real.log (realPaperNormalizer S_I π_I μ₀ ν₀ lam) := by rfl

/-- Whenever `0 < realGibbsPartitionIntegral S_I π_I μ₀ ν₀ lam`, `kantorovichDualLoss` expands as
`(lam 0 * η + lam 1 * ζ) + Real.log (realGibbsPartitionIntegral S_I π_I μ₀ ν₀ lam) - 1`. -/
theorem kantorovichDualLoss_eq_add_log_sub_one
    {S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} {π_I : Measure (ΩX × ΩY)}
    {μ₀ : Measure ΩX} {ν₀ : Measure ΩY} {η ζ : ℝ} {lam : Fin 2 → ℝ}
    (hZ : 0 < realGibbsPartitionIntegral S_I π_I μ₀ ν₀ lam) :
    kantorovichDualLoss S_I π_I μ₀ ν₀ η ζ lam = (lam 0 * η + lam 1 * ζ) +
      Real.log (realGibbsPartitionIntegral S_I π_I μ₀ ν₀ lam) - 1 := by
  rw [kantorovichDualLoss_apply, realPaperNormalizer_eq_exp_one_mul_inv,
    Real.log_mul (Real.exp_pos 1).ne' (inv_pos.mpr hZ).ne', Real.log_exp, Real.log_inv]; ring

private lemma boltzmann_real_ae_eq_gibbsEnergyExtended
    {S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} {π_I : Measure (ΩX × ΩY)}
    {μ₀ : Measure ΩX} {ν₀ : Measure ΩY}
    (hR : ∀ᵐ π ∂S_I, klDiv (evalPlanKernel π) π_I ≠ ∞ →
      marginalKLRiskExtended μ₀ ν₀ π 0 ≠ ∞ ∧ marginalKLRiskExtended μ₀ ν₀ π 1 ≠ ∞)
    (lam : Fin 2 → ℝ≥0) :
    (fun π ↦ gibbsTiltWeight π_I μ₀ ν₀ (fun i ↦ (lam i : ℝ)) π) =ᵐ[S_I]
      fun π ↦ boltzmannWeight (gibbsEnergyExtended π_I μ₀ ν₀ lam π) := by
  filter_upwards [hR] with π hπ
  by_cases hd : klDiv (evalPlanKernel π) π_I = ∞
  · rw [gibbsTiltWeight, gibbsEnergyExtended_def, hd, top_add, top_add, boltzmannWeight_top,
      zero_mul]
  · obtain ⟨hr0, hr1⟩ := hπ hd
    have hm0 := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := lam 0)) hr0
    have hm1 := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := lam 1)) hr1
    have hne : gibbsEnergyExtended π_I μ₀ ν₀ lam π ≠ ∞ := by
      rw [gibbsEnergyExtended_def]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hd, hm0⟩, hm1⟩
    rw [gibbsTiltWeight, boltzmannWeight_of_ne_top hd, boltzmannWeight_of_ne_top hne,
      gibbsEnergyExtended_def, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hd, hm0⟩) hm1,
      ENNReal.toReal_add hd hm0, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.coe_toReal, marginalKLRisk_apply, marginalKLRisk_apply, ← Real.exp_add]
    congr 1; ring

/-- On `lam : Fin 2 → ℝ≥0`, `realGibbsPartitionIntegral` agrees with `gibbsPartitionIntegral`
whenever marginal KL risks are `S_I`-a.e. finite on `{π | klDiv (evalPlanKernel π) π_I ≠ ∞}`. -/
theorem realGibbsPartitionIntegral_coe_nnreal
    {S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} {π_I : Measure (ΩX × ΩY)}
    {μ₀ : Measure ΩX} {ν₀ : Measure ΩY}
    (hR : ∀ᵐ π ∂S_I, klDiv (evalPlanKernel π) π_I ≠ ∞ →
      marginalKLRiskExtended μ₀ ν₀ π 0 ≠ ∞ ∧ marginalKLRiskExtended μ₀ ν₀ π 1 ≠ ∞)
    (lam : Fin 2 → ℝ≥0) :
    realGibbsPartitionIntegral S_I π_I μ₀ ν₀ (fun i ↦ (lam i : ℝ)) =
      gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam := by
  rw [realGibbsPartitionIntegral_apply, gibbsPartitionIntegral_def]
  exact integral_congr_ae (boltzmann_real_ae_eq_gibbsEnergyExtended hR lam)

/-- On `lam : Fin 2 → ℝ≥0`, `realGibbsHyperprior` agrees with `gibbsHyperprior` under `S_I`-a.e.
finiteness of marginal KL risks on `{klDiv · π_I ≠ ∞}`. -/
theorem realGibbsHyperprior_coe_nnreal
    {S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} {π_I : Measure (ΩX × ΩY)}
    {μ₀ : Measure ΩX} {ν₀ : Measure ΩY}
    (hR : ∀ᵐ π ∂S_I, klDiv (evalPlanKernel π) π_I ≠ ∞ →
      marginalKLRiskExtended μ₀ ν₀ π 0 ≠ ∞ ∧ marginalKLRiskExtended μ₀ ν₀ π 1 ≠ ∞)
    (lam : Fin 2 → ℝ≥0) :
    realGibbsHyperprior S_I π_I μ₀ ν₀ (fun i ↦ (lam i : ℝ)) =
      gibbsHyperprior S_I π_I μ₀ ν₀ lam := by
  rw [realGibbsHyperprior_def, gibbsHyperprior_def, realGibbsPartitionIntegral_coe_nnreal hR lam]
  refine withDensity_congr_ae ?_
  filter_upwards [boltzmann_real_ae_eq_gibbsEnergyExtended hR lam] with π hπ
  exact congrArg (fun x ↦ ENNReal.ofReal ((gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam)⁻¹ * x)) hπ

/-- On `lam : Fin 2 → ℝ≥0`, `kantorovichDualLoss` equals `-paperDualObjective` whenever marginal
KL risks are `S_I`-a.e. finite on `{klDiv · π_I ≠ ∞}`. -/
theorem kantorovichDualLoss_coe_nnreal_eq_neg_paperDualObjective
    {S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} {π_I : Measure (ΩX × ΩY)}
    {μ₀ : Measure ΩX} {ν₀ : Measure ΩY} {η ζ : ℝ}
    (hR : ∀ᵐ π ∂S_I, klDiv (evalPlanKernel π) π_I ≠ ∞ →
      marginalKLRiskExtended μ₀ ν₀ π 0 ≠ ∞ ∧ marginalKLRiskExtended μ₀ ν₀ π 1 ≠ ∞)
    (lam : Fin 2 → ℝ≥0) :
    kantorovichDualLoss S_I π_I μ₀ ν₀ η ζ (fun i ↦ (lam i : ℝ)) =
      -paperDualObjective S_I π_I μ₀ ν₀ η ζ lam := by
  rw [kantorovichDualLoss_apply, paperDualObjective_def, realPaperNormalizer_eq_exp_one_mul_inv,
    paperNormalizer_eq_exp_one_mul_inv, realGibbsPartitionIntegral_coe_nnreal hR lam]
  ring

/-- When `0 < gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam`, `kantorovichDualLoss` on `lam` equals
`-repairedDualObjective ... lam - 1`. -/
theorem kantorovichDualLoss_coe_nnreal_eq_neg_repairedDualObjective_sub_one
    {S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} {π_I : Measure (ΩX × ΩY)}
    {μ₀ : Measure ΩX} {ν₀ : Measure ΩY} {η ζ : ℝ} {lam : Fin 2 → ℝ≥0}
    (hR : ∀ᵐ π ∂S_I, klDiv (evalPlanKernel π) π_I ≠ ∞ →
      marginalKLRiskExtended μ₀ ν₀ π 0 ≠ ∞ ∧ marginalKLRiskExtended μ₀ ν₀ π 1 ≠ ∞)
    (hZ : 0 < gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam) :
    kantorovichDualLoss S_I π_I μ₀ ν₀ η ζ (fun i ↦ (lam i : ℝ)) =
      -repairedDualObjective S_I π_I μ₀ ν₀ η ζ lam - 1 := by
  rw [kantorovichDualLoss_coe_nnreal_eq_neg_paperDualObjective hR lam,
    paperDualObjective_eq_repairedDualObjective_add_one hZ]
  ring

/-- Minimizing `kantorovichDualLoss` over `{lam : Fin 2 → ℝ | 0 ≤ lam 0 ∧ 0 ≤ lam 1}` is
equivalent to maximizing `paperDualObjective` over `Fin 2 → ℝ≥0`. -/
theorem isMinOn_kantorovichDualLoss_iff_isMaxOn_paperDualObjective
    {S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} {π_I : Measure (ΩX × ΩY)}
    {μ₀ : Measure ΩX} {ν₀ : Measure ΩY} {η ζ : ℝ}
    (hR : ∀ᵐ π ∂S_I, klDiv (evalPlanKernel π) π_I ≠ ∞ →
      marginalKLRiskExtended μ₀ ν₀ π 0 ≠ ∞ ∧ marginalKLRiskExtended μ₀ ν₀ π 1 ≠ ∞)
    (lam₀ : Fin 2 → ℝ≥0) :
    IsMinOn (kantorovichDualLoss S_I π_I μ₀ ν₀ η ζ)
        {lam : Fin 2 → ℝ | 0 ≤ lam 0 ∧ 0 ≤ lam 1} (fun i ↦ (lam₀ i : ℝ)) ↔
      IsMaxOn (paperDualObjective S_I π_I μ₀ ν₀ η ζ) Set.univ lam₀ := by
  rw [isMinOn_iff, isMaxOn_iff]
  refine ⟨fun hmin lam _ ↦ ?_, fun hmax v hv ↦ ?_⟩
  · have hle := hmin (fun i ↦ (lam i : ℝ)) ⟨NNReal.coe_nonneg _, NNReal.coe_nonneg _⟩
    rw [kantorovichDualLoss_coe_nnreal_eq_neg_paperDualObjective hR lam₀,
      kantorovichDualLoss_coe_nnreal_eq_neg_paperDualObjective hR lam] at hle; linarith
  · let lam : Fin 2 → ℝ≥0 := fun i ↦ ⟨v i, by fin_cases i; exacts [hv.1, hv.2]⟩
    have hv_eq : v = fun i ↦ (lam i : ℝ) := by ext i; rfl
    have hle := hmax lam (mem_univ lam)
    rw [hv_eq, kantorovichDualLoss_coe_nnreal_eq_neg_paperDualObjective hR lam₀,
      kantorovichDualLoss_coe_nnreal_eq_neg_paperDualObjective hR lam]; linarith

/-- Whenever `gibbsPartitionIntegral` is strictly positive everywhere on `Fin 2 → ℝ≥0`, maximizing
`paperDualObjective` is equivalent to maximizing `repairedDualObjective`, and both are equivalent
to minimizing `kantorovichDualLoss` on `{lam : Fin 2 → ℝ | 0 ≤ lam 0 ∧ 0 ≤ lam 1}`. -/
theorem isMinOn_kantorovichDualLoss_iff_isMaxOn_repairedDualObjective
    {S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} {π_I : Measure (ΩX × ΩY)}
    {μ₀ : Measure ΩX} {ν₀ : Measure ΩY} {η ζ : ℝ}
    (hR : ∀ᵐ π ∂S_I, klDiv (evalPlanKernel π) π_I ≠ ∞ →
      marginalKLRiskExtended μ₀ ν₀ π 0 ≠ ∞ ∧ marginalKLRiskExtended μ₀ ν₀ π 1 ≠ ∞)
    (hZ : ∀ lam : Fin 2 → ℝ≥0, 0 < gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam)
    (lam₀ : Fin 2 → ℝ≥0) :
    (IsMaxOn (paperDualObjective S_I π_I μ₀ ν₀ η ζ) Set.univ lam₀ ↔
        IsMaxOn (repairedDualObjective S_I π_I μ₀ ν₀ η ζ) Set.univ lam₀) ∧
      (IsMinOn (kantorovichDualLoss S_I π_I μ₀ ν₀ η ζ)
          {lam : Fin 2 → ℝ | 0 ≤ lam 0 ∧ 0 ≤ lam 1} (fun i ↦ (lam₀ i : ℝ)) ↔
        IsMaxOn (repairedDualObjective S_I π_I μ₀ ν₀ η ζ) Set.univ lam₀) := by
  have hiff : IsMaxOn (paperDualObjective S_I π_I μ₀ ν₀ η ζ) Set.univ lam₀ ↔
      IsMaxOn (repairedDualObjective S_I π_I μ₀ ν₀ η ζ) Set.univ lam₀ := by
    rw [isMaxOn_iff, isMaxOn_iff]
    constructor <;> intro h lam _ <;> have hle := h lam (mem_univ lam)
    · rw [paperDualObjective_eq_repairedDualObjective_add_one (hZ lam₀),
        paperDualObjective_eq_repairedDualObjective_add_one (hZ lam)] at hle; linarith
    · rw [paperDualObjective_eq_repairedDualObjective_add_one (hZ lam₀),
        paperDualObjective_eq_repairedDualObjective_add_one (hZ lam)]; linarith
  exact ⟨hiff, (isMinOn_kantorovichDualLoss_iff_isMaxOn_paperDualObjective hR lam₀).trans hiff⟩

end DualObjective

/-! ### 2. Exact dual gradient, covariance directional Hessian, and convexity -/

section DualGradientAndConvexity

variable {ΩX ΩY : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]

private lemma klDiv_le_ofReal_sum_neg_log {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {r : Measure α} [IsProbabilityMeasure r] (hr : ∀ a, r {a} ≠ 0)
    (p : Measure α) [IsProbabilityMeasure p] :
    klDiv p r ≤ ENNReal.ofReal (∑ a : α, -Real.log (r.real {a})) := by
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hr]
  simp only [probReal_univ, add_sub_cancel_right]
  refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun a _ ↦ ?_)
  have hrp : 0 < r.real {a} := ENNReal.toReal_pos (hr a) (measure_ne_top r {a})
  have hlr : Real.log (r.real {a}) ≤ 0 := Real.log_nonpos hrp.le measureReal_le_one
  rcases (measureReal_nonneg (μ := p) (s := {a})).eq_or_lt with hp0 | hp
  · rw [← hp0]; linarith
  · rw [Real.log_div hp.ne' hrp.ne', mul_sub]
    have h1 := mul_nonpos_of_nonneg_of_nonpos hp.le (Real.log_nonpos hp.le measureReal_le_one)
    have h2 : p.real {a} ≤ 1 := measureReal_le_one; nlinarith

/-- On finite factor spaces where `μ₀` and `ν₀` assign nonzero mass to every singleton, both
components of `marginalKLRiskExtended μ₀ ν₀ π` are uniformly bounded above across plans `π`. -/
theorem exists_marginalKLRiskExtended_le_of_finite
    [Finite ΩX] [MeasurableSingletonClass ΩX] [Finite ΩY] [MeasurableSingletonClass ΩY]
    {μ₀ : Measure ΩX} [IsProbabilityMeasure μ₀] {ν₀ : Measure ΩY} [IsProbabilityMeasure ν₀]
    (hμ₀ : ∀ x : ΩX, μ₀ {x} ≠ 0) (hν₀ : ∀ y : ΩY, ν₀ {y} ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ π : ProbabilityMeasure (ΩX × ΩY),
      marginalKLRiskExtended μ₀ ν₀ π 0 ≤ ENNReal.ofReal M ∧
        marginalKLRiskExtended μ₀ ν₀ π 1 ≤ ENNReal.ofReal M := by
  let _ := Fintype.ofFinite ΩX; let _ := Fintype.ofFinite ΩY
  set Mx := ∑ x : ΩX, -Real.log (μ₀.real {x}); set My := ∑ y : ΩY, -Real.log (ν₀.real {y})
  refine ⟨max (max Mx My) 0, le_max_right _ _, fun π ↦ ?_⟩
  have hx : klDiv (fstMarginalKernel π) μ₀ ≤ ENNReal.ofReal (max (max Mx My) 0) :=
    (klDiv_le_ofReal_sum_neg_log hμ₀ (fstMarginalKernel π)).trans
      (ENNReal.ofReal_le_ofReal ((le_max_left Mx My).trans (le_max_left _ 0)))
  have hy : klDiv (sndMarginalKernel π) ν₀ ≤ ENNReal.ofReal (max (max Mx My) 0) :=
    (klDiv_le_ofReal_sum_neg_log hν₀ (sndMarginalKernel π)).trans
      (ENNReal.ofReal_le_ofReal ((le_max_right Mx My).trans (le_max_left _ 0)))
  rw [fstMarginalKernel_apply] at hx; rw [sndMarginalKernel_apply] at hy
  exact ⟨by simpa using hx, by simpa using hy⟩

/-- Dual gradient vector `![η, ζ] - E_{S_λ}[R(π)] : Fin 2 → ℝ` of `kantorovichDualLoss`. -/
def kantorovichDualGradient (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (η ζ : ℝ) (lam : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![η, ζ] - fun i ↦ ∫ π, marginalKLRisk μ₀ ν₀ π i ∂realGibbsHyperprior S_I π_I μ₀ ν₀ lam
theorem kantorovichDualGradient_def (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (η ζ : ℝ) (lam : Fin 2 → ℝ) : kantorovichDualGradient S_I π_I μ₀ ν₀ η ζ lam =
      ![η, ζ] - fun i ↦ ∫ π, marginalKLRisk μ₀ ν₀ π i ∂realGibbsHyperprior S_I π_I μ₀ ν₀ lam :=
  by rfl
@[simp] theorem kantorovichDualGradient_apply (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (η ζ : ℝ) (lam : Fin 2 → ℝ) (i : Fin 2) :
    kantorovichDualGradient S_I π_I μ₀ ν₀ η ζ lam i =
      ![η, ζ] i - ∫ π, marginalKLRisk μ₀ ν₀ π i ∂realGibbsHyperprior S_I π_I μ₀ ν₀ lam := by rfl

/-- On `lam : Fin 2 → ℝ≥0`, `kantorovichDualGradient` evaluates expectations against
`gibbsHyperprior` whenever marginal KL risks are `S_I`-a.e. finite on `{klDiv · π_I ≠ ∞}`. -/
theorem kantorovichDualGradient_coe_nnreal
    {S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} {π_I : Measure (ΩX × ΩY)}
    {μ₀ : Measure ΩX} {ν₀ : Measure ΩY} {η ζ : ℝ}
    (hR : ∀ᵐ π ∂S_I, klDiv (evalPlanKernel π) π_I ≠ ∞ →
      marginalKLRiskExtended μ₀ ν₀ π 0 ≠ ∞ ∧ marginalKLRiskExtended μ₀ ν₀ π 1 ≠ ∞)
    (lam : Fin 2 → ℝ≥0) :
    kantorovichDualGradient S_I π_I μ₀ ν₀ η ζ (fun i ↦ (lam i : ℝ)) =
      ![η, ζ] - fun i ↦ ∫ π, marginalKLRisk μ₀ ν₀ π i ∂gibbsHyperprior S_I π_I μ₀ ν₀ lam := by
  rw [kantorovichDualGradient_def, realGibbsHyperprior_coe_nnreal hR lam]

/-- Linear functional `v ↦ g ⬝ᵥ v` on `Fin 2 → ℝ` packaged as a `ContinuousLinearMap`. -/
def finTwoDotCLM (g : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  g 0 • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
    g 1 • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
theorem finTwoDotCLM_def (g : Fin 2 → ℝ) :
    finTwoDotCLM g = g 0 • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
      g 1 • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2) := by rfl
@[simp] theorem finTwoDotCLM_apply (g v : Fin 2 → ℝ) : finTwoDotCLM g v = g ⬝ᵥ v := by
  rw [finTwoDotCLM_def, add_apply, smul_apply, smul_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, smul_eq_mul, dotProduct_fin_two]

private lemma norm_finTwoDotCLM_le (v : Fin 2 → ℝ) : ‖finTwoDotCLM v‖ ≤ |v 0| + |v 1| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [finTwoDotCLM_apply, Real.norm_eq_abs, dotProduct_fin_two]
  calc |v 0 * w 0 + v 1 * w 1| ≤ |v 0 * w 0| + |v 1 * w 1| := abs_add_le _ _
    _ = |v 0| * |w 0| + |v 1| * |w 1| := by rw [abs_mul, abs_mul]
    _ ≤ |v 0| * ‖w‖ + |v 1| * ‖w‖ := add_le_add
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm w 0) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm w 1) (abs_nonneg _))
    _ = (|v 0| + |v 1|) * ‖w‖ := by ring

private lemma realGibbsWeight_bdd_on_ball {π_I : Measure (ΩX × ΩY)} {μ₀ : Measure ΩX}
    {ν₀ : Measure ΩY} {M : ℝ} (lam₀ : Fin 2 → ℝ) {π : ProbabilityMeasure (ΩX × ΩY)}
    (hπ : klDiv (evalPlanKernel π) π_I ≠ ∞ →
      marginalKLRiskExtended μ₀ ν₀ π 0 ≤ ENNReal.ofReal M ∧
        marginalKLRiskExtended μ₀ ν₀ π 1 ≤ ENNReal.ofReal M)
    {lam : Fin 2 → ℝ} (hlam : lam ∈ Metric.ball lam₀ 1) :
    gibbsTiltWeight π_I μ₀ ν₀ lam π ≤ Real.exp ((‖lam₀‖ + 1) * (2 * max M 0)) ∧
    (klDiv (evalPlanKernel π) π_I ≠ ∞ →
      marginalKLRisk μ₀ ν₀ π 0 ≤ max M 0 ∧ marginalKLRisk μ₀ ν₀ π 1 ≤ max M 0) := by
  have hB : 0 ≤ max M 0 := le_max_right M 0
  have hR_le : klDiv (evalPlanKernel π) π_I ≠ ∞ →
      marginalKLRisk μ₀ ν₀ π 0 ≤ max M 0 ∧ marginalKLRisk μ₀ ν₀ π 1 ≤ max M 0 := fun hd ↦ by
    obtain ⟨h0, h1⟩ := hπ hd
    have h0' := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (h0.trans (ENNReal.ofReal_le_ofReal (le_max_left M 0)))
    have h1' := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (h1.trans (ENNReal.ofReal_le_ofReal (le_max_left M 0)))
    rw [ENNReal.toReal_ofReal hB, ← marginalKLRisk_apply] at h0' h1'; exact ⟨h0', h1'⟩
  refine ⟨?_, hR_le⟩
  by_cases hd : klDiv (evalPlanKernel π) π_I = ∞
  · rw [gibbsTiltWeight_def, hd, boltzmannWeight_top, zero_mul]; exact (Real.exp_pos _).le
  · obtain ⟨hr0, hr1⟩ := hR_le hd
    have hnorm : ‖lam‖ ≤ ‖lam₀‖ + 1 := by
      have hdist : ‖lam - lam₀‖ < 1 := by simpa [dist_eq_norm] using hlam
      linarith [norm_sub_norm_le lam lam₀]
    have hp0 : (-lam 0) * marginalKLRisk μ₀ ν₀ π 0 ≤ (‖lam₀‖ + 1) * max M 0 :=
      mul_le_mul ((neg_le_abs _).trans ((norm_le_pi_norm lam 0).trans hnorm)) hr0
        (marginalKLRisk_nonneg μ₀ ν₀ π 0) (by positivity)
    have hp1 : (-lam 1) * marginalKLRisk μ₀ ν₀ π 1 ≤ (‖lam₀‖ + 1) * max M 0 :=
      mul_le_mul ((neg_le_abs _).trans ((norm_le_pi_norm lam 1).trans hnorm)) hr1
        (marginalKLRisk_nonneg μ₀ ν₀ π 1) (by positivity)
    exact (mul_le_mul (boltzmannWeight_le_one _) (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)

section ParametricCalculus

variable [MeasurableSpace.CountablyGenerated ΩX] [MeasurableSpace.CountablyGenerated ΩY]
  {S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} [IsFiniteMeasure S_I]
  {π_I : Measure (ΩX × ΩY)} [IsFiniteMeasure π_I]
  {μ₀ : Measure ΩX} [IsFiniteMeasure μ₀] {ν₀ : Measure ΩY} [IsFiniteMeasure ν₀]

private lemma measurable_marginalKLRisk (i : Fin 2) :
    Measurable fun π : ProbabilityMeasure (ΩX × ΩY) ↦ marginalKLRisk μ₀ ν₀ π i := by
  simp_rw [marginalKLRisk_apply]; exact (measurable_marginalKLRiskExtended μ₀ ν₀ i).ennreal_toReal

private lemma measurable_realGibbsWeight (lam : Fin 2 → ℝ) :
    Measurable (gibbsTiltWeight π_I μ₀ ν₀ lam) :=
  (measurable_boltzmannWeight.comp (measurable_klDiv_evalPlanKernel π_I)).mul
    ((((measurable_marginalKLRisk 0).const_mul (lam 0)).add
      ((measurable_marginalKLRisk 1).const_mul (lam 1))).neg.exp)

private lemma integrable_gibbsTiltWeight_of_bdd {M : ℝ}
    (hR_bdd : ∀ᵐ π ∂S_I, klDiv (evalPlanKernel π) π_I ≠ ∞ →
      marginalKLRiskExtended μ₀ ν₀ π 0 ≤ ENNReal.ofReal M ∧
        marginalKLRiskExtended μ₀ ν₀ π 1 ≤ ENNReal.ofReal M)
    (lam : Fin 2 → ℝ) : Integrable (gibbsTiltWeight π_I μ₀ ν₀ lam) S_I :=
  (integrable_const (Real.exp ((‖lam‖ + 1) * (2 * max M 0)))).mono'
    (measurable_realGibbsWeight lam).aestronglyMeasurable (hR_bdd.mono fun π hπ ↦ by
      rw [Real.norm_of_nonneg (gibbsTiltWeight_nonneg _ _ _ _ _)]
      exact (realGibbsWeight_bdd_on_ball lam hπ (Metric.mem_ball_self zero_lt_one)).1)

/-- Convexity of `kantorovichDualLoss` on `{lam : Fin 2 → ℝ | 0 ≤ lam 0 ∧ 0 ≤ lam 1}` whenever
`realGibbsPartitionIntegral` is strictly positive on `{lam | 0 ≤ lam 0 ∧ 0 ≤ lam 1}`. -/
theorem convexOn_nonneg_kantorovichDualLoss (η ζ : ℝ)
    (hZ : ∀ lam ∈ {v : Fin 2 → ℝ | 0 ≤ v 0 ∧ 0 ≤ v 1},
      0 < realGibbsPartitionIntegral S_I π_I μ₀ ν₀ lam) :
    ConvexOn ℝ {lam : Fin 2 → ℝ | 0 ≤ lam 0 ∧ 0 ≤ lam 1}
      (kantorovichDualLoss S_I π_I μ₀ ν₀ η ζ) := by
  set D : Set (Fin 2 → ℝ) := {lam | 0 ≤ lam 0 ∧ 0 ≤ lam 1}
  have hD : Convex ℝ D := fun x hx y hy a b ha hb _ ↦
    ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩
  refine ⟨hD, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ D := hD hx hy ha hb hab
  have hZx := hZ x hx; have hZy := hZ y hy; have hZxy := hZ (a • x + b • y) hxy
  set F := gibbsTiltWeight π_I μ₀ ν₀
  have hF_int : ∀ {lam}, lam ∈ D → Integrable (F lam) S_I := fun {lam} hlam ↦
    (integrable_const (1 : ℝ)).mono' (measurable_realGibbsWeight lam).aestronglyMeasurable
      (Eventually.of_forall fun π ↦ by
        rw [Real.norm_of_nonneg (gibbsTiltWeight_nonneg _ _ _ _ _)]
        exact (mul_le_mul (boltzmannWeight_le_one _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (add_nonneg (mul_nonneg hlam.1 (marginalKLRisk_nonneg _ _ π 0))
            (mul_nonneg hlam.2 (marginalKLRisk_nonneg _ _ π 1)))))
          (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1))
  set Lx := Real.log (realGibbsPartitionIntegral S_I π_I μ₀ ν₀ x)
  set Ly := Real.log (realGibbsPartitionIntegral S_I π_I μ₀ ν₀ y)
  have hpt : ∀ π, Real.exp (-(a * Lx + b * Ly)) * F (a • x + b • y) π ≤
      (a * (realGibbsPartitionIntegral S_I π_I μ₀ ν₀ x)⁻¹) * F x π +
        (b * (realGibbsPartitionIntegral S_I π_I μ₀ ν₀ y)⁻¹) * F y π := fun π ↦ by
    set sx := -(x 0 * marginalKLRisk μ₀ ν₀ π 0 + x 1 * marginalKLRisk μ₀ ν₀ π 1) - Lx
    set sy := -(y 0 * marginalKLRisk μ₀ ν₀ π 0 + y 1 * marginalKLRisk μ₀ ν₀ π 1) - Ly
    set m := a * sx + b * sy
    have hconv : Real.exp m ≤ a * Real.exp sx + b * Real.exp sy := by
      have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (sx - m)) ha
      have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (sy - m)) hb
      have hsum1 : a * (sx - m + 1) + b * (sy - m + 1) = 1 := by
        dsimp only [m]; linear_combination (1 - (a * sx + b * sy)) * hab
      have hm := mul_le_mul_of_nonneg_left
        (by linarith : 1 ≤ a * Real.exp (sx - m) + b * Real.exp (sy - m)) (Real.exp_pos m).le
      rw [mul_one, mul_add, ← mul_assoc, mul_comm (Real.exp m) a, mul_assoc a, ← Real.exp_add,
        add_sub_cancel, ← mul_assoc, mul_comm (Real.exp m) b, mul_assoc b, ← Real.exp_add,
        add_sub_cancel] at hm; exact hm
    have hmul := mul_le_mul_of_nonneg_left hconv
      (boltzmannWeight_nonneg (klDiv (evalPlanKernel π) π_I))
    have hexp_x : Real.exp sx = (realGibbsPartitionIntegral S_I π_I μ₀ ν₀ x)⁻¹ *
        Real.exp (-(x 0 * marginalKLRisk μ₀ ν₀ π 0 + x 1 * marginalKLRisk μ₀ ν₀ π 1)) := by
      dsimp only [sx, Lx]; rw [sub_eq_neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hZx]
    have hexp_y : Real.exp sy = (realGibbsPartitionIntegral S_I π_I μ₀ ν₀ y)⁻¹ *
        Real.exp (-(y 0 * marginalKLRisk μ₀ ν₀ π 0 + y 1 * marginalKLRisk μ₀ ν₀ π 1)) := by
      dsimp only [sy, Ly]; rw [sub_eq_neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hZy]
    have hexp_xy : Real.exp m = Real.exp (-(a * Lx + b * Ly)) *
        Real.exp (-((a * x 0 + b * y 0) * marginalKLRisk μ₀ ν₀ π 0 +
          (a * x 1 + b * y 1) * marginalKLRisk μ₀ ν₀ π 1)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [m, sx, sy]; ring
    dsimp only [F]; simp only [gibbsTiltWeight_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hexp_xy, hexp_x, hexp_y] at hmul; linarith
  have hint := integral_mono (μ := S_I)
    (f := fun π ↦ Real.exp (-(a * Lx + b * Ly)) * F (a • x + b • y) π)
    (g := fun π ↦ (a * (realGibbsPartitionIntegral S_I π_I μ₀ ν₀ x)⁻¹) * F x π +
      (b * (realGibbsPartitionIntegral S_I π_I μ₀ ν₀ y)⁻¹) * F y π)
    ((hF_int hxy).const_mul _) (((hF_int hx).const_mul _).add ((hF_int hy).const_mul _)) hpt
  rw [integral_const_mul, integral_add ((hF_int hx).const_mul _) ((hF_int hy).const_mul _),
    integral_const_mul, integral_const_mul] at hint
  change Real.exp (-(a * Lx + b * Ly)) *
      realGibbsPartitionIntegral S_I π_I μ₀ ν₀ (a • x + b • y) ≤
    a * (realGibbsPartitionIntegral S_I π_I μ₀ ν₀ x)⁻¹ *
      realGibbsPartitionIntegral S_I π_I μ₀ ν₀ x +
    b * (realGibbsPartitionIntegral S_I π_I μ₀ ν₀ y)⁻¹ *
      realGibbsPartitionIntegral S_I π_I μ₀ ν₀ y at hint
  rw [mul_assoc a, inv_mul_cancel₀ hZx.ne', mul_one, mul_assoc b, inv_mul_cancel₀ hZy.ne',
    mul_one, hab] at hint
  have hZ_le : realGibbsPartitionIntegral S_I π_I μ₀ ν₀ (a • x + b • y) ≤
      Real.exp (a * Lx + b * Ly) := by
    have hm := mul_le_mul_of_nonneg_left hint (Real.exp_pos (a * Lx + b * Ly)).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hm
  have hlog := (Real.log_le_iff_le_exp hZxy).mpr hZ_le
  rw [kantorovichDualLoss_eq_add_log_sub_one hZxy, kantorovichDualLoss_eq_add_log_sub_one hZx,
    kantorovichDualLoss_eq_add_log_sub_one hZy]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith

/-- Under bounded marginal KL risks on `{klDiv · π_I ≠ ∞}`, positivity of
`realGibbsPartitionIntegral` at `0` implies positivity at every `lam : Fin 2 → ℝ`. -/
theorem realGibbsPartitionIntegral_pos_of_bdd {M : ℝ}
    (hR_bdd : ∀ᵐ π ∂S_I, klDiv (evalPlanKernel π) π_I ≠ ∞ →
      marginalKLRiskExtended μ₀ ν₀ π 0 ≤ ENNReal.ofReal M ∧
        marginalKLRiskExtended μ₀ ν₀ π 1 ≤ ENNReal.ofReal M)
    (hZ₀ : 0 < realGibbsPartitionIntegral S_I π_I μ₀ ν₀ 0) (lam : Fin 2 → ℝ) :
    0 < realGibbsPartitionIntegral S_I π_I μ₀ ν₀ lam := by
  set c := Real.exp (-((|lam 0| + |lam 1|) * max M 0))
  have hint0 := integrable_boltzmannWeight_comp (measurable_klDiv_evalPlanKernel π_I) (ν := S_I)
  have hint_lam := integrable_gibbsTiltWeight_of_bdd hR_bdd lam
  have hae_le : (fun π ↦ c * boltzmannWeight (klDiv (evalPlanKernel π) π_I)) ≤ᵐ[S_I]
      gibbsTiltWeight π_I μ₀ ν₀ lam := by
    filter_upwards [hR_bdd] with π hπ
    by_cases hd : klDiv (evalPlanKernel π) π_I = ∞
    · rw [gibbsTiltWeight_def, hd, boltzmannWeight_top, mul_zero, zero_mul]
    · obtain ⟨hr0, hr1⟩ :=
        (realGibbsWeight_bdd_on_ball lam hπ (Metric.mem_ball_self zero_lt_one)).2 hd
      have hp0 :=
        mul_le_mul (le_abs_self (lam 0)) hr0 (marginalKLRisk_nonneg _ _ π 0) (abs_nonneg _)
      have hp1 :=
        mul_le_mul (le_abs_self (lam 1)) hr1 (marginalKLRisk_nonneg _ _ π 1) (abs_nonneg _)
      rw [mul_comm c, gibbsTiltWeight_def]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
        (boltzmannWeight_nonneg _)
  have hle := integral_mono_ae (hint0.const_mul c) hint_lam hae_le
  rw [integral_const_mul, ← realGibbsPartitionIntegral_zero S_I π_I μ₀ ν₀,
    ← realGibbsPartitionIntegral_apply] at hle
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hZ₀) hle

private lemma integral_realGibbsHyperprior_eq {M : ℝ}
    (hR_bdd : ∀ᵐ π ∂S_I, klDiv (evalPlanKernel π) π_I ≠ ∞ →
      marginalKLRiskExtended μ₀ ν₀ π 0 ≤ ENNReal.ofReal M ∧
        marginalKLRiskExtended μ₀ ν₀ π 1 ≤ ENNReal.ofReal M)
    (lam : Fin 2 → ℝ) {g : ProbabilityMeasure (ΩX × ΩY) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ K : ℝ, ∀ᵐ π ∂S_I, klDiv (evalPlanKernel π) π_I ≠ ∞ → |g π| ≤ K) :
    Integrable (fun π ↦ g π * gibbsTiltWeight π_I μ₀ ν₀ lam π) S_I ∧
      (0 < realGibbsPartitionIntegral S_I π_I μ₀ ν₀ lam →
        ∫ π, g π ∂realGibbsHyperprior S_I π_I μ₀ ν₀ lam =
          (realGibbsPartitionIntegral S_I π_I μ₀ ν₀ lam)⁻¹ *
            ∫ π, g π * gibbsTiltWeight π_I μ₀ ν₀ lam π ∂S_I) := by
  obtain ⟨K, hK⟩ := hg_bdd; set W := gibbsTiltWeight π_I μ₀ ν₀ lam
  have hW_meas : Measurable W := measurable_realGibbsWeight lam
  have hgW_int : Integrable (fun π ↦ g π * W π) S_I := by
    refine (integrable_const (max K 0 * Real.exp ((‖lam‖ + 1) * (2 * max M 0)))).mono'
      (hg_meas.mul hW_meas).aestronglyMeasurable ?_
    filter_upwards [hR_bdd, hK] with π hπ hKπ
    by_cases hd : klDiv (evalPlanKernel π) π_I = ∞
    · dsimp only [W]; rw [gibbsTiltWeight_def, hd, boltzmannWeight_top, zero_mul, mul_zero,
        norm_zero]; exact mul_nonneg (le_max_right K 0) (Real.exp_pos _).le
    · have hw := (realGibbsWeight_bdd_on_ball lam hπ (Metric.mem_ball_self zero_lt_one)).1
      dsimp only [W]; rw [gibbsTiltWeight_def] at hw ⊢
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (boltzmannWeight_nonneg _) (Real.exp_pos _).le)]
      exact mul_le_mul ((hKπ hd).trans (le_max_left K 0)) hw
        (mul_nonneg (boltzmannWeight_nonneg _) (Real.exp_pos _).le) (le_max_right K 0)
  refine ⟨hgW_int, fun hZ ↦ ?_⟩
  have hd_meas : Measurable fun π ↦
      ENNReal.ofReal ((realGibbsPartitionIntegral S_I π_I μ₀ ν₀ lam)⁻¹ * W π) :=
    (hW_meas.const_mul _).ennreal_ofReal
  rw [realGibbsHyperprior_def, integral_withDensity_eq_integral_toReal_smul hd_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun π ↦ ?_); dsimp only
  have hnn : 0 ≤ (realGibbsPartitionIntegral S_I π_I μ₀ ν₀ lam)⁻¹ * W π :=
    mul_nonneg (inv_nonneg.mpr hZ.le) (gibbsTiltWeight_nonneg _ _ _ _ _)
  rw [smul_eq_mul, ENNReal.toReal_ofReal hnn]; dsimp only [W]; ring

private lemma integral_marginalKLRisk_realGibbsHyperprior {M : ℝ}
    (hR_bdd : ∀ᵐ π ∂S_I, klDiv (evalPlanKernel π) π_I ≠ ∞ →
      marginalKLRiskExtended μ₀ ν₀ π 0 ≤ ENNReal.ofReal M ∧
        marginalKLRiskExtended μ₀ ν₀ π 1 ≤ ENNReal.ofReal M)
    (lam : Fin 2 → ℝ) (i : Fin 2) :
    Integrable (fun π ↦ marginalKLRisk μ₀ ν₀ π i * gibbsTiltWeight π_I μ₀ ν₀ lam π) S_I ∧
      (0 < realGibbsPartitionIntegral S_I π_I μ₀ ν₀ lam →
        ∫ π, marginalKLRisk μ₀ ν₀ π i ∂realGibbsHyperprior S_I π_I μ₀ ν₀ lam =
          (realGibbsPartitionIntegral S_I π_I μ₀ ν₀ lam)⁻¹ *
            ∫ π, marginalKLRisk μ₀ ν₀ π i * gibbsTiltWeight π_I μ₀ ν₀ lam π ∂S_I) :=
  integral_realGibbsHyperprior_eq hR_bdd lam (measurable_marginalKLRisk i)
    ⟨max M 0, hR_bdd.mono fun π hπ hd ↦ by
      rw [abs_of_nonneg (marginalKLRisk_nonneg _ _ π i)]
      have hr := (realGibbsWeight_bdd_on_ball lam hπ (Metric.mem_ball_self zero_lt_one)).2 hd
      fin_cases i; exacts [hr.1, hr.2]⟩

/-- Fréchet differentiability of `realGibbsPartitionIntegral` under bounded marginal KL risk on
`{klDiv · π_I ≠ ∞}`. -/
theorem hasFDerivAt_realGibbsPartitionIntegral {M : ℝ}
    (hR_bdd : ∀ᵐ π ∂S_I, klDiv (evalPlanKernel π) π_I ≠ ∞ →
      marginalKLRiskExtended μ₀ ν₀ π 0 ≤ ENNReal.ofReal M ∧
        marginalKLRiskExtended μ₀ ν₀ π 1 ≤ ENNReal.ofReal M)
    (lam₀ : Fin 2 → ℝ) :
    HasFDerivAt (realGibbsPartitionIntegral S_I π_I μ₀ ν₀)
      (finTwoDotCLM fun i ↦ -∫ π, marginalKLRisk μ₀ ν₀ π i *
        gibbsTiltWeight π_I μ₀ ν₀ lam₀ π ∂S_I) lam₀ := by
  set B := max M 0; set F := gibbsTiltWeight π_I μ₀ ν₀
  set F' : (Fin 2 → ℝ) → ProbabilityMeasure (ΩX × ΩY) → ((Fin 2 → ℝ) →L[ℝ] ℝ) :=
    fun lam π ↦ -(F lam π • finTwoDotCLM (marginalKLRisk μ₀ ν₀ π))
  set C_bd : ℝ := Real.exp ((‖lam₀‖ + 1) * (2 * B)) * (2 * B)
  have hF_int : Integrable (F lam₀) S_I := integrable_gibbsTiltWeight_of_bdd hR_bdd lam₀
  have hF'_meas : Measurable (F' lam₀) := by
    have hclm : Measurable fun π ↦ finTwoDotCLM (marginalKLRisk μ₀ ν₀ π) := by
      simp_rw [finTwoDotCLM_def]
      exact ((measurable_marginalKLRisk 0).smul_const _).add
        ((measurable_marginalKLRisk 1).smul_const _)
    exact ((measurable_realGibbsWeight lam₀).smul hclm).neg
  have h_bound : ∀ᵐ π ∂S_I, ∀ lam ∈ Metric.ball lam₀ 1, ‖F' lam π‖ ≤ C_bd := by
    filter_upwards [hR_bdd] with π hπ lam hlam; dsimp only [F', F]
    rw [gibbsTiltWeight_def, norm_neg, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (boltzmannWeight_nonneg _) (Real.exp_pos _).le)]
    by_cases hd : klDiv (evalPlanKernel π) π_I = ∞
    · rw [hd, boltzmannWeight_top, zero_mul, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg zero_le_two (le_max_right M 0))
    · obtain ⟨hw, hr_imp⟩ := realGibbsWeight_bdd_on_ball lam₀ hπ hlam
      obtain ⟨hr0, hr1⟩ := hr_imp hd
      have hclm : ‖finTwoDotCLM (marginalKLRisk μ₀ ν₀ π)‖ ≤ 2 * B :=
        (norm_finTwoDotCLM_le _).trans (by
          rw [abs_of_nonneg (marginalKLRisk_nonneg _ _ π 0),
            abs_of_nonneg (marginalKLRisk_nonneg _ _ π 1)]; linarith)
      exact mul_le_mul hw hclm (norm_nonneg _) (Real.exp_pos _).le
  have h_diff : ∀ᵐ π ∂S_I, ∀ lam ∈ Metric.ball lam₀ 1, HasFDerivAt (F · π) (F' lam π) lam := by
    refine Eventually.of_forall fun π lam _ ↦ ?_
    have hlin : HasFDerivAt
        (fun v : Fin 2 → ℝ ↦ -(v 0 * marginalKLRisk μ₀ ν₀ π 0 + v 1 * marginalKLRisk μ₀ ν₀ π 1))
        (-finTwoDotCLM (marginalKLRisk μ₀ ν₀ π)) lam :=
      (finTwoDotCLM (marginalKLRisk μ₀ ν₀ π)).hasFDerivAt.neg.congr_of_eventuallyEq
        (Eventually.of_forall fun v ↦ by
          dsimp only [Pi.neg_apply]; rw [finTwoDotCLM_apply, dotProduct_fin_two]; ring)
    have hmul := hlin.exp.const_mul (boltzmannWeight (klDiv (evalPlanKernel π) π_I))
    dsimp only [F]; simp_rw [gibbsTiltWeight_def]
    convert hmul using 1; ext w
    simp only [F', F, gibbsTiltWeight_def, neg_apply, smul_apply, smul_eq_mul]; ring
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds lam₀ zero_lt_one)
    (Eventually.of_forall fun lam ↦ (measurable_realGibbsWeight lam).aestronglyMeasurable)
    hF_int hF'_meas.aestronglyMeasurable h_bound (integrable_const C_bd) h_diff
  have hF'_int : Integrable (F' lam₀) S_I :=
    (integrable_const C_bd).mono' hF'_meas.aestronglyMeasurable
      (h_bound.mono fun π hπ ↦ hπ lam₀ (Metric.mem_ball_self zero_lt_one))
  have hR_int : ∀ i : Fin 2, Integrable (fun π ↦ marginalKLRisk μ₀ ν₀ π i * F lam₀ π) S_I :=
    fun i ↦ (integral_marginalKLRisk_realGibbsHyperprior hR_bdd lam₀ i).1
  have hclm_eq : ∫ π, F' lam₀ π ∂S_I = finTwoDotCLM fun i ↦
      -∫ π, marginalKLRisk μ₀ ν₀ π i * F lam₀ π ∂S_I := by
    ext v; rw [ContinuousLinearMap.integral_apply hF'_int v, finTwoDotCLM_apply]
    have hpt : (fun π ↦ F' lam₀ π v) = fun π ↦
        (-v 0) * (marginalKLRisk μ₀ ν₀ π 0 * F lam₀ π) +
          (-v 1) * (marginalKLRisk μ₀ ν₀ π 1 * F lam₀ π) := by
      ext π; simp only [F', neg_apply, smul_apply, finTwoDotCLM_apply, dotProduct_fin_two,
        smul_eq_mul]; ring
    rw [hpt, integral_add ((hR_int 0).const_mul _) ((hR_int 1).const_mul _),
      integral_const_mul, integral_const_mul, dotProduct_fin_two]; ring
  rw [realGibbsPartitionIntegral_def]; exact hclm_eq ▸ hmain

/-- Exact Fréchet derivative of `kantorovichDualLoss`: under bounded marginal KL risk on
`{klDiv · π_I ≠ ∞}` and `0 < realGibbsPartitionIntegral S_I π_I μ₀ ν₀ lam₀`,
`∇_λ ϱ(λ₀) = ![η, ζ] - E_{S_{λ₀}}[R(π)]`. -/
theorem hasFDerivAt_kantorovichDualLoss {M : ℝ} (η ζ : ℝ)
    (hR_bdd : ∀ᵐ π ∂S_I, klDiv (evalPlanKernel π) π_I ≠ ∞ →
      marginalKLRiskExtended μ₀ ν₀ π 0 ≤ ENNReal.ofReal M ∧
        marginalKLRiskExtended μ₀ ν₀ π 1 ≤ ENNReal.ofReal M)
    {lam₀ : Fin 2 → ℝ} (hZ : 0 < realGibbsPartitionIntegral S_I π_I μ₀ ν₀ lam₀) :
    HasFDerivAt (kantorovichDualLoss S_I π_I μ₀ ν₀ η ζ)
      (finTwoDotCLM (kantorovichDualGradient S_I π_I μ₀ ν₀ η ζ lam₀)) lam₀ := by
  have hZ_deriv := hasFDerivAt_realGibbsPartitionIntegral hR_bdd lam₀
  have h_loc : kantorovichDualLoss S_I π_I μ₀ ν₀ η ζ =ᶠ[𝓝 lam₀]
      ((fun lam ↦ finTwoDotCLM ![η, ζ] lam - 1) +
        fun lam ↦ Real.log (realGibbsPartitionIntegral S_I π_I μ₀ ν₀ lam)) := by
    filter_upwards [hZ_deriv.continuousAt.eventually (lt_mem_nhds hZ)] with lam hlam
    dsimp only [Pi.add_apply]
    rw [kantorovichDualLoss_eq_add_log_sub_one hlam, finTwoDotCLM_apply, dotProduct_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hsum := (((finTwoDotCLM ![η, ζ]).hasFDerivAt.sub_const 1).add
    (hZ_deriv.log hZ.ne')).congr_of_eventuallyEq h_loc
  convert hsum using 1; ext v
  rw [finTwoDotCLM_apply, add_apply, smul_apply, finTwoDotCLM_apply, finTwoDotCLM_apply,
    dotProduct_fin_two, dotProduct_fin_two, dotProduct_fin_two, smul_eq_mul]
  simp only [kantorovichDualGradient_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    (integral_marginalKLRisk_realGibbsHyperprior hR_bdd lam₀ 0).2 hZ,
    (integral_marginalKLRisk_realGibbsHyperprior hR_bdd lam₀ 1).2 hZ]; ring

/-- Directional first derivative of `kantorovichDualLoss` along any direction `d : Fin 2 → ℝ`. -/
theorem hasDerivAt_kantorovichDualLoss_line {M : ℝ} (η ζ : ℝ)
    (hR_bdd : ∀ᵐ π ∂S_I, klDiv (evalPlanKernel π) π_I ≠ ∞ →
      marginalKLRiskExtended μ₀ ν₀ π 0 ≤ ENNReal.ofReal M ∧
        marginalKLRiskExtended μ₀ ν₀ π 1 ≤ ENNReal.ofReal M)
    {lam₀ : Fin 2 → ℝ} (d : Fin 2 → ℝ) {t : ℝ}
    (hZ : 0 < realGibbsPartitionIntegral S_I π_I μ₀ ν₀ (lam₀ + t • d)) :
    HasDerivAt (fun s : ℝ ↦ kantorovichDualLoss S_I π_I μ₀ ν₀ η ζ (lam₀ + s • d))
      (d ⬝ᵥ kantorovichDualGradient S_I π_I μ₀ ν₀ η ζ (lam₀ + t • d)) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ lam₀ + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add lam₀
  have hcomp := (hasFDerivAt_kantorovichDualLoss η ζ hR_bdd hZ).comp_hasDerivAt t hline
  rwa [finTwoDotCLM_apply, dotProduct_comm] at hcomp

/-- Second directional derivative of `kantorovichDualLoss` at `lam₀` along `d : Fin 2 → ℝ` equals
the Gibbs variance `Var_{S_{λ₀}}(d ⬝ᵥ R(π)) ≥ 0`. -/
theorem deriv2_kantorovichDualLoss_line_eq_variance {M : ℝ} (η ζ : ℝ)
    (hR_bdd : ∀ᵐ π ∂S_I, klDiv (evalPlanKernel π) π_I ≠ ∞ →
      marginalKLRiskExtended μ₀ ν₀ π 0 ≤ ENNReal.ofReal M ∧
        marginalKLRiskExtended μ₀ ν₀ π 1 ≤ ENNReal.ofReal M)
    {lam₀ : Fin 2 → ℝ} (d : Fin 2 → ℝ)
    (hZ : 0 < realGibbsPartitionIntegral S_I π_I μ₀ ν₀ lam₀) :
    HasDerivAt (fun t : ℝ ↦ deriv (fun s : ℝ ↦
        kantorovichDualLoss S_I π_I μ₀ ν₀ η ζ (lam₀ + s • d)) t)
      (ProbabilityTheory.variance (fun π ↦ d ⬝ᵥ marginalKLRisk μ₀ ν₀ π)
        (realGibbsHyperprior S_I π_I μ₀ ν₀ lam₀)) 0 ∧
      deriv^[2] (fun s : ℝ ↦ kantorovichDualLoss S_I π_I μ₀ ν₀ η ζ (lam₀ + s • d)) 0 =
        ProbabilityTheory.variance (fun π ↦ d ⬝ᵥ marginalKLRisk μ₀ ν₀ π)
          (realGibbsHyperprior S_I π_I μ₀ ν₀ lam₀) ∧
      0 ≤ deriv^[2] (fun s : ℝ ↦ kantorovichDualLoss S_I π_I μ₀ ν₀ η ζ (lam₀ + s • d)) 0 := by
  set B := max M 0; set K_d := (|d 0| + |d 1|) * B
  have hKd : 0 ≤ K_d := mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (le_max_right M 0)
  set X : ProbabilityMeasure (ΩX × ΩY) → ℝ := fun π ↦ d ⬝ᵥ marginalKLRisk μ₀ ν₀ π
  set F : ℝ → ProbabilityMeasure (ΩX × ΩY) → ℝ :=
    fun t π ↦ gibbsTiltWeight π_I μ₀ ν₀ (lam₀ + t • d) π
  have hX_meas : Measurable X := by
    simp_rw [X, dotProduct_fin_two]
    exact ((measurable_marginalKLRisk 0).const_mul _).add
      ((measurable_marginalKLRisk 1).const_mul _)
  have hX_bdd : ∀ᵐ π ∂S_I, klDiv (evalPlanKernel π) π_I ≠ ∞ → |X π| ≤ K_d := by
    filter_upwards [hR_bdd] with π hπ hd
    obtain ⟨hr0, hr1⟩ :=
      (realGibbsWeight_bdd_on_ball lam₀ hπ (Metric.mem_ball_self zero_lt_one)).2 hd
    dsimp only [X, K_d]; rw [dotProduct_fin_two]
    calc |d 0 * marginalKLRisk μ₀ ν₀ π 0 + d 1 * marginalKLRisk μ₀ ν₀ π 1|
        ≤ |d 0| * marginalKLRisk μ₀ ν₀ π 0 + |d 1| * marginalKLRisk μ₀ ν₀ π 1 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (marginalKLRisk_nonneg _ _ π 0),
            abs_of_nonneg (marginalKLRisk_nonneg _ _ π 1)]
      _ ≤ |d 0| * B + |d 1| * B := add_le_add
          (mul_le_mul_of_nonneg_left hr0 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hr1 (abs_nonneg _))
      _ = (|d 0| + |d 1|) * B := by ring
  set z : ℝ → ℝ := fun t ↦ realGibbsPartitionIntegral S_I π_I μ₀ ν₀ (lam₀ + t • d)
  set m₁ : ℝ → ℝ := fun t ↦ ∫ π, X π * F t π ∂S_I
  set m₂ : ℝ := ∫ π, X π ^ 2 * F 0 π ∂S_I
  have hz0_eq : lam₀ + (0 : ℝ) • d = lam₀ := by simp
  have hm1_eq : ∀ t : ℝ, m₁ t = d 0 * ∫ π, marginalKLRisk μ₀ ν₀ π 0 * F t π ∂S_I +
      d 1 * ∫ π, marginalKLRisk μ₀ ν₀ π 1 * F t π ∂S_I := fun t ↦ by
    have hi0 := (integral_marginalKLRisk_realGibbsHyperprior hR_bdd (lam₀ + t • d) 0).1
    have hi1 := (integral_marginalKLRisk_realGibbsHyperprior hR_bdd (lam₀ + t • d) 1).1
    dsimp only [m₁, X, F]; simp_rw [dotProduct_fin_two, add_mul, mul_assoc]
    rw [integral_add (hi0.const_mul _) (hi1.const_mul _), integral_const_mul, integral_const_mul]
  have hz_deriv : HasDerivAt z (-m₁ 0) 0 := by
    have hline : HasDerivAt (fun s : ℝ ↦ lam₀ + s • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add lam₀
    have hc := (hasFDerivAt_realGibbsPartitionIntegral hR_bdd
      (lam₀ + (0 : ℝ) • d)).comp_hasDerivAt 0 hline
    rw [finTwoDotCLM_apply, dotProduct_fin_two] at hc
    have hval : (-∫ π, marginalKLRisk μ₀ ν₀ π 0 * F 0 π ∂S_I) * d 0 +
        (-∫ π, marginalKLRisk μ₀ ν₀ π 1 * F 0 π ∂S_I) * d 1 = -m₁ 0 := by rw [hm1_eq 0]; ring
    exact hval ▸ hc
  set r_rad : ℝ := (‖d‖ + 1)⁻¹
  have hr_pos : 0 < r_rad := inv_pos.mpr (by positivity)
  have hball_t : ∀ t ∈ Metric.ball (0 : ℝ) r_rad, lam₀ + t • d ∈ Metric.ball lam₀ 1 := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc |t| * ‖d‖ ≤ |t| * (‖d‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < (‖d‖ + 1)⁻¹ * (‖d‖ + 1) := mul_lt_mul_of_pos_right ht (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  set C₂ := K_d ^ 2 * Real.exp ((‖lam₀‖ + 1) * (2 * B))
  have hm₁_int0 : Integrable (fun π ↦ X π * F 0 π) S_I := by
    simp_rw [F, hz0_eq]
    exact (integral_realGibbsHyperprior_eq hR_bdd lam₀ hX_meas ⟨K_d, hX_bdd⟩).1
  have hm₁_deriv : HasDerivAt m₁ (-m₂) 0 := by
    have hd_param := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Metric.ball (0 : ℝ) r_rad) (Metric.ball_mem_nhds 0 hr_pos)
      (Eventually.of_forall fun t ↦
        (hX_meas.mul (measurable_realGibbsWeight (lam₀ + t • d))).aestronglyMeasurable)
      hm₁_int0 (F' := fun t π ↦ -(X π ^ 2 * F t π))
      (((hX_meas.pow_const 2).mul
        (measurable_realGibbsWeight (lam₀ + (0 : ℝ) • d))).neg).aestronglyMeasurable
      (bound := fun _ ↦ C₂)
      (by
        filter_upwards [hR_bdd, hX_bdd] with π hπ hXπ t ht; rw [norm_neg]
        by_cases hd : klDiv (evalPlanKernel π) π_I = ∞
        · dsimp only [F]
          rw [gibbsTiltWeight_def, hd, boltzmannWeight_top, zero_mul, mul_zero, norm_zero]
          exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
        · have hw := (realGibbsWeight_bdd_on_ball lam₀ hπ (hball_t t ht)).1
          have hX2 : X π ^ 2 ≤ K_d ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hKd]; exact hXπ hd)
          dsimp only [F]; rw [gibbsTiltWeight_def] at hw ⊢
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
            (mul_nonneg (boltzmannWeight_nonneg _) (Real.exp_pos _).le))]
          exact mul_le_mul hX2 hw (mul_nonneg (boltzmannWeight_nonneg _) (Real.exp_pos _).le)
            (sq_nonneg _))
      (integrable_const C₂)
      (Eventually.of_forall fun π t _ ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦
            -((lam₀ + s • d) 0 * marginalKLRisk μ₀ ν₀ π 0 +
              (lam₀ + s • d) 1 * marginalKLRisk μ₀ ν₀ π 1)) (-X π) t := by
          have heq : (fun s : ℝ ↦ -((lam₀ + s • d) 0 * marginalKLRisk μ₀ ν₀ π 0 +
              (lam₀ + s • d) 1 * marginalKLRisk μ₀ ν₀ π 1)) =
              fun s : ℝ ↦ -(lam₀ 0 * marginalKLRisk μ₀ ν₀ π 0 +
                lam₀ 1 * marginalKLRisk μ₀ ν₀ π 1) + s * (-X π) := by
            ext s; dsimp only [X]; rw [dotProduct_fin_two]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [heq]; simpa using ((hasDerivAt_id t).mul_const (-X π)).const_add
            (-(lam₀ 0 * marginalKLRisk μ₀ ν₀ π 0 + lam₀ 1 * marginalKLRisk μ₀ ν₀ π 1))
        convert (hlin.exp.const_mul
          (boltzmannWeight (klDiv (evalPlanKernel π) π_I))).const_mul (X π) using 1
        · ext s; simp only [gibbsTiltWeight_def, Pi.mul_apply]
        · dsimp only [F]; rw [gibbsTiltWeight_def]; ring)).2
    rwa [integral_neg] at hd_param
  have hz0_pos : 0 < z 0 := by dsimp only [z]; rwa [hz0_eq]
  have hderiv_loc : (fun t : ℝ ↦ deriv (fun s : ℝ ↦
      kantorovichDualLoss S_I π_I μ₀ ν₀ η ζ (lam₀ + s • d)) t) =ᶠ[𝓝 0]
      fun t : ℝ ↦ d ⬝ᵥ ![η, ζ] - m₁ t / z t := by
    filter_upwards [hz_deriv.continuousAt.eventually (lt_mem_nhds hz0_pos)] with t ht
    rw [(hasDerivAt_kantorovichDualLoss_line η ζ hR_bdd d ht).deriv, dotProduct_fin_two,
      dotProduct_fin_two]
    have hi0 := integral_marginalKLRisk_realGibbsHyperprior hR_bdd (lam₀ + t • d) 0
    have hi1 := integral_marginalKLRisk_realGibbsHyperprior hR_bdd (lam₀ + t • d) 1
    simp only [kantorovichDualGradient_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hi0.2 ht, hi1.2 ht]
    rw [hm1_eq t, div_eq_inv_mul]; dsimp only [z, F]; ring
  have hquot := ((hasDerivAt_const (0 : ℝ) (d ⬝ᵥ ![η, ζ])).sub
    (hm₁_deriv.div hz_deriv hz0_pos.ne')).congr_of_eventuallyEq hderiv_loc
  set S_lam := realGibbsHyperprior S_I π_I μ₀ ν₀ lam₀
  have hF0_int : Integrable (gibbsTiltWeight π_I μ₀ ν₀ lam₀) S_I :=
    integrable_gibbsTiltWeight_of_bdd hR_bdd lam₀
  let _ : IsProbabilityMeasure S_lam := isProbabilityMeasure_realGibbsHyperprior hF0_int hZ
  have hnull_top : S_lam {π | klDiv (evalPlanKernel π) π_I = ∞} = 0 := by
    have hm_set : MeasurableSet {π : ProbabilityMeasure (ΩX × ΩY) |
        klDiv (evalPlanKernel π) π_I = ∞} :=
      (measurable_klDiv_evalPlanKernel π_I) (measurableSet_singleton ∞)
    rw [show S_lam = _ from realGibbsHyperprior_def S_I π_I μ₀ ν₀ lam₀,
      withDensity_apply _ hm_set,
      lintegral_eq_zero_iff (((measurable_realGibbsWeight lam₀).const_mul _).ennreal_ofReal)]
    filter_upwards [ae_restrict_mem hm_set] with π hπ
    have hπ' : klDiv (evalPlanKernel π) π_I = ∞ := hπ
    rw [gibbsTiltWeight_def, hπ', boltzmannWeight_top, zero_mul, mul_zero, ENNReal.ofReal_zero]
    rfl
  have hX_memLp : MemLp X 2 S_lam := by
    have hac : S_lam ≪ S_I := by
      rw [show S_lam = _ from realGibbsHyperprior_def S_I π_I μ₀ ν₀ lam₀]
      exact withDensity_absolutelyContinuous _ _
    have hnot_top : ∀ᵐ π ∂S_lam, klDiv (evalPlanKernel π) π_I ≠ ∞ := by
      simpa [ae_iff] using hnull_top
    refine MemLp.of_bound hX_meas.aestronglyMeasurable K_d ?_
    filter_upwards [hac.ae_le hX_bdd, hnot_top] with π hπ hd
    rw [Real.norm_eq_abs]; exact hπ hd
  have hEX : ∫ π, X π ∂S_lam = m₁ 0 / z 0 := by
    have h1 := (integral_realGibbsHyperprior_eq hR_bdd lam₀ hX_meas ⟨K_d, hX_bdd⟩).2 hZ
    dsimp only [S_lam, m₁, z, F] at h1 ⊢; simp_rw [hz0_eq]; rw [h1, div_eq_inv_mul]
  have hEX2 : ∫ π, (X ^ 2) π ∂S_lam = m₂ / z 0 := by
    have h2 := (integral_realGibbsHyperprior_eq hR_bdd lam₀ (hX_meas.pow_const 2)
      ⟨K_d ^ 2, hX_bdd.mono fun π hπ hd ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr (by rw [abs_of_nonneg hKd]; exact hπ hd)⟩).2 hZ
    dsimp only [Pi.pow_apply, S_lam, m₂, z, F] at h2 ⊢; simp_rw [hz0_eq]; rw [h2, div_eq_inv_mul]
  have hvar_val : 0 - (-m₂ * z 0 - m₁ 0 * -m₁ 0) / z 0 ^ 2 =
      ProbabilityTheory.variance X S_lam := by
    rw [ProbabilityTheory.variance_eq_sub hX_memLp, hEX, hEX2]; field_simp [hz0_pos.ne']; ring
  rw [hvar_val] at hquot
  have hd2 : deriv^[2] (fun s : ℝ ↦ kantorovichDualLoss S_I π_I μ₀ ν₀ η ζ (lam₀ + s • d)) 0 =
      ProbabilityTheory.variance X S_lam := by
    simpa [Function.iterate_succ, Function.iterate_zero] using hquot.deriv
  exact ⟨hquot, hd2, hd2.symm ▸ ProbabilityTheory.variance_nonneg _ _⟩

end ParametricCalculus

end DualGradientAndConvexity

/-! ### 3. BFGS inverse-Hessian recursion and strict descent search direction -/

section BfgsDualUpdates

/-- Kantorovich potential difference `s_t = λ_{t+1} - λ_t : Fin 2 → ℝ`. -/
def bfgsPotentialStep (lamCurr lamNext : Fin 2 → ℝ) : Fin 2 → ℝ := lamNext - lamCurr
theorem bfgsPotentialStep_def (lamCurr lamNext : Fin 2 → ℝ) :
    bfgsPotentialStep lamCurr lamNext = lamNext - lamCurr := by rfl
@[simp] theorem bfgsPotentialStep_apply (lamCurr lamNext : Fin 2 → ℝ) (i : Fin 2) :
    bfgsPotentialStep lamCurr lamNext i = lamNext i - lamCurr i := by rfl
/-- Dual gradient differential `n_t = g_{t+1} - g_t : Fin 2 → ℝ`. -/
def bfgsGradDiff (gCurr gNext : Fin 2 → ℝ) : Fin 2 → ℝ := gNext - gCurr
theorem bfgsGradDiff_def (gCurr gNext : Fin 2 → ℝ) :
    bfgsGradDiff gCurr gNext = gNext - gCurr := by rfl
@[simp] theorem bfgsGradDiff_apply (gCurr gNext : Fin 2 → ℝ) (i : Fin 2) :
    bfgsGradDiff gCurr gNext i = gNext i - gCurr i := by rfl
/-- Reciprocal curvature scalar `ς_t = (n_t ⬝ᵥ s_t)⁻¹`. -/
def bfgsCurvatureScalar (s n : Fin 2 → ℝ) : ℝ := (n ⬝ᵥ s)⁻¹
theorem bfgsCurvatureScalar_def (s n : Fin 2 → ℝ) : bfgsCurvatureScalar s n = (n ⬝ᵥ s)⁻¹ := by rfl
/-- Quasi-Newton search direction `d(λ_t) = -H_t g_t : Fin 2 → ℝ`. -/
def bfgsSearchDirection (H : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ) : Fin 2 → ℝ := -(H *ᵥ g)
theorem bfgsSearchDirection_def (H : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ) :
    bfgsSearchDirection H g = -(H *ᵥ g) := by rfl
@[simp] theorem bfgsSearchDirection_apply (H : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ)
    (i : Fin 2) : bfgsSearchDirection H g i = -(H *ᵥ g) i := by rfl
/-- BFGS potential iterate update `λ_{t+1} = λ_t - ρ_t H_t g_t`. -/
def bfgsPotentialUpdate (lam : Fin 2 → ℝ) (ρ : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ)
    (g : Fin 2 → ℝ) : Fin 2 → ℝ := lam - ρ • (H *ᵥ g)
theorem bfgsPotentialUpdate_def (lam : Fin 2 → ℝ) (ρ : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ)
    (g : Fin 2 → ℝ) : bfgsPotentialUpdate lam ρ H g = lam - ρ • (H *ᵥ g) := by rfl
theorem bfgsPotentialUpdate_eq_add_smul_searchDirection (lam : Fin 2 → ℝ) (ρ : ℝ)
    (H : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ) :
    bfgsPotentialUpdate lam ρ H g = lam + ρ • bfgsSearchDirection H g := by
  rw [bfgsPotentialUpdate_def, bfgsSearchDirection_def, smul_neg, sub_eq_add_neg]

/-- Exact algebraic equivalence between the rank-two inverse-Hessian recursion
`(I - ς_t s_t n_tᵀ) H_t (I - ς_t n_t s_tᵀ) + ς_t s_t s_tᵀ` and `Optimization.bfgsInvUpdate`. -/
theorem paper_bfgs_invHessian_eq_bfgsInvUpdate (H : Matrix (Fin 2) (Fin 2) ℝ) (s n : Fin 2 → ℝ) :
    (1 - bfgsCurvatureScalar s n • Matrix.vecMulVec s n) * H *
        (1 - bfgsCurvatureScalar s n • Matrix.vecMulVec n s) +
      bfgsCurvatureScalar s n • Matrix.vecMulVec s s = Optimization.bfgsInvUpdate H s n := by
  rw [Optimization.bfgsInvUpdate_def, bfgsCurvatureScalar_def, one_div]

/-- Whenever `H` is positive definite and `g ≠ 0`, `bfgsSearchDirection H g` is a strict descent
direction (`g ⬝ᵥ bfgsSearchDirection H g < 0`). -/
theorem dotProduct_bfgsSearchDirection_lt_zero
    {H : Matrix (Fin 2) (Fin 2) ℝ} {g : Fin 2 → ℝ} (hH : H.PosDef) (hg : g ≠ 0) :
    g ⬝ᵥ bfgsSearchDirection H g < 0 := by
  rw [bfgsSearchDirection_def, dotProduct_neg, neg_lt_zero]
  simpa using hH.dotProduct_mulVec_pos hg

/-- Symmetry preservation, inverse secant identity `H_{t+1} n_t = s_t`, and positive-definiteness
preservation of `Optimization.bfgsInvUpdate` under positive curvature `0 < n ⬝ᵥ s`. -/
theorem bfgsInvUpdate_isSymm_mulVec_posDef
    {H : Matrix (Fin 2) (Fin 2) ℝ} {s n : Fin 2 → ℝ} (hH : H.PosDef) (hns : 0 < n ⬝ᵥ s) :
    (Optimization.bfgsInvUpdate H s n).IsSymm ∧ Optimization.bfgsInvUpdate H s n *ᵥ n = s ∧
      (Optimization.bfgsInvUpdate H s n).PosDef :=
  ⟨Optimization.isSymm_bfgsInvUpdate hH.isHermitian.isSymm s n,
    Optimization.bfgsInvUpdate_mulVec H hns.ne', Optimization.posDef_bfgsInvUpdate hH hns⟩

end BfgsDualUpdates

/-! ### 4. Two-gradient quadratic line search -/

section QuadraticLineSearch

/-- Optimal quadratic step size `ρ^* = -(d ⬝ᵥ g) / curv`. -/
def quadraticStepSize (d g : Fin 2 → ℝ) (curv : ℝ) : ℝ := -(d ⬝ᵥ g) / curv
theorem quadraticStepSize_def (d g : Fin 2 → ℝ) (curv : ℝ) :
    quadraticStepSize d g curv = -(d ⬝ᵥ g) / curv := by rfl
/-- Two-gradient directional curvature estimator `d ⬝ᵥ (g₁ - g₀)`. -/
def twoGradCurvature (d g₀ g₁ : Fin 2 → ℝ) : ℝ := d ⬝ᵥ (g₁ - g₀)
theorem twoGradCurvature_def (d g₀ g₁ : Fin 2 → ℝ) :
    twoGradCurvature d g₀ g₁ = d ⬝ᵥ (g₁ - g₀) := by rfl
/-- Second-order Taylor quadratic model around `lam_t` with gradient `g₀` and Hessian `A`. -/
def quadraticModel (c : ℝ) (lam_t g₀ : Fin 2 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (lam : Fin 2 → ℝ) : ℝ :=
  c + g₀ ⬝ᵥ (lam - lam_t) + (1 / 2) * ((lam - lam_t) ⬝ᵥ (A *ᵥ (lam - lam_t)))
theorem quadraticModel_def (c : ℝ) (lam_t g₀ : Fin 2 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (lam : Fin 2 → ℝ) : quadraticModel c lam_t g₀ A lam =
      c + g₀ ⬝ᵥ (lam - lam_t) + (1 / 2) * ((lam - lam_t) ⬝ᵥ (A *ᵥ (lam - lam_t))) := by rfl
/-- Gradient vector `g₀ + A *ᵥ (lam - lam_t)` of `quadraticModel` for symmetric `A`. -/
def quadraticModelGrad (lam_t g₀ : Fin 2 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (lam : Fin 2 → ℝ) : Fin 2 → ℝ := g₀ + A *ᵥ (lam - lam_t)
theorem quadraticModelGrad_def (lam_t g₀ : Fin 2 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (lam : Fin 2 → ℝ) : quadraticModelGrad lam_t g₀ A lam = g₀ + A *ᵥ (lam - lam_t) := by rfl
@[simp] theorem quadraticModelGrad_base (lam_t g₀ : Fin 2 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    quadraticModelGrad lam_t g₀ A lam_t = g₀ := by simp [quadraticModelGrad_def]

/-- Exact Fréchet derivative of `quadraticModel` when `A` is symmetric. -/
theorem hasFDerivAt_quadraticModel (c : ℝ) (lam_t g₀ : Fin 2 → ℝ)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) (lam : Fin 2 → ℝ) :
    HasFDerivAt (quadraticModel c lam_t g₀ A)
      (finTwoDotCLM (quadraticModelGrad lam_t g₀ A lam)) lam := by
  have hsym : A 1 0 = A 0 1 := hA.apply 0 1
  have h0 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0 - lam_t 0)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) lam :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt (x := lam)).sub_const (lam_t 0)
  have h1 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 1 - lam_t 1)
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) lam :=
    ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).hasFDerivAt (x := lam)).sub_const (lam_t 1)
  have heq : quadraticModel c lam_t g₀ A = fun v : Fin 2 → ℝ ↦
      c + (g₀ 0 * (v 0 - lam_t 0) + g₀ 1 * (v 1 - lam_t 1)) +
        (1 / 2) * ((v 0 - lam_t 0) * (A 0 0 * (v 0 - lam_t 0) + A 0 1 * (v 1 - lam_t 1)) +
          (v 1 - lam_t 1) * (A 1 0 * (v 0 - lam_t 0) + A 1 1 * (v 1 - lam_t 1))) := by
    ext v; simp [quadraticModel_def, Matrix.mulVec]; ring
  rw [heq]
  convert ((((h0.const_mul (g₀ 0)).add (h1.const_mul (g₀ 1))).const_add c).add
    (((h0.mul ((h0.const_mul (A 0 0)).add (h1.const_mul (A 0 1)))).add
      (h1.mul ((h0.const_mul (A 1 0)).add (h1.const_mul (A 1 1))))).const_mul (1 / 2))) using 1
  ext w; simp [finTwoDotCLM_apply, quadraticModelGrad_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, hsym]; ring

/-- Exact two-gradient curvature identity: evaluating `quadraticModelGrad` at `lam_t` and
`lam_t + d` recovers the exact directional curvature `d ⬝ᵥ (A *ᵥ d)` without forming `A`. -/
theorem twoGradCurvature_quadraticModelGrad_eq (lam_t g₀ d : Fin 2 → ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    twoGradCurvature d (quadraticModelGrad lam_t g₀ A lam_t)
        (quadraticModelGrad lam_t g₀ A (lam_t + d)) = d ⬝ᵥ (A *ᵥ d) := by
  simp [twoGradCurvature_def, quadraticModelGrad_def]

/-- Univariate ray expansion and derivative of
`ρ ↦ quadraticModel c lam_t g₀ A (lam_t + ρ • d)`. -/
theorem hasDerivAt_quadraticModel_ray (c : ℝ) (lam_t g₀ d : Fin 2 → ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ρ : ℝ) :
    quadraticModel c lam_t g₀ A (lam_t + ρ • d) =
        c + ρ * (d ⬝ᵥ g₀) + (1 / 2) * ρ ^ 2 * (d ⬝ᵥ (A *ᵥ d)) ∧
      HasDerivAt (fun s : ℝ ↦ quadraticModel c lam_t g₀ A (lam_t + s • d))
        (d ⬝ᵥ g₀ + ρ * (d ⬝ᵥ (A *ᵥ d))) ρ := by
  have hray : ∀ s : ℝ, quadraticModel c lam_t g₀ A (lam_t + s • d) =
      c + s * (d ⬝ᵥ g₀) + (1 / 2) * s ^ 2 * (d ⬝ᵥ (A *ᵥ d)) := fun s ↦ by
    rw [quadraticModel_def, add_sub_cancel_left, dotProduct_smul, smul_dotProduct,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm g₀ d]; ring
  refine ⟨hray ρ, ?_⟩; simp_rw [hray]
  convert ((((hasDerivAt_id ρ).mul_const (d ⬝ᵥ g₀)).const_add c).add
    (((hasDerivAt_pow 2 ρ).const_mul (1 / 2)).mul_const (d ⬝ᵥ (A *ᵥ d)))) using 1
  · ext s; rfl
  · push_cast; ring

/-- Under strict descent `d ⬝ᵥ g₀ < 0` and positive directional curvature `0 < d ⬝ᵥ (A *ᵥ d)`,
`ρ^* = quadraticStepSize d g₀ (d ⬝ᵥ (A *ᵥ d))` is strictly positive, uniquely solves the ray
stationarity equation, and strictly decreases `quadraticModel`. -/
theorem quadraticStepSize_pos_and_stationary_and_decrease (c : ℝ) (lam_t g₀ d : Fin 2 → ℝ)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hdesc : d ⬝ᵥ g₀ < 0) (hcurv : 0 < d ⬝ᵥ (A *ᵥ d)) :
    let ρ_star := quadraticStepSize d g₀ (d ⬝ᵥ (A *ᵥ d))
    0 < ρ_star ∧
      (∀ ρ : ℝ, deriv (fun s ↦ quadraticModel c lam_t g₀ A (lam_t + s • d)) ρ = 0 ↔ ρ = ρ_star) ∧
      quadraticModel c lam_t g₀ A (lam_t + ρ_star • d) =
        quadraticModel c lam_t g₀ A lam_t - (d ⬝ᵥ g₀) ^ 2 / (2 * (d ⬝ᵥ (A *ᵥ d))) ∧
      quadraticModel c lam_t g₀ A (lam_t + ρ_star • d) < quadraticModel c lam_t g₀ A lam_t := by
  intro ρ_star
  have hbase : quadraticModel c lam_t g₀ A lam_t = c := by simp [quadraticModel_def]
  have hval : quadraticModel c lam_t g₀ A (lam_t + ρ_star • d) =
      c - (d ⬝ᵥ g₀) ^ 2 / (2 * (d ⬝ᵥ (A *ᵥ d))) := by
    rw [(hasDerivAt_quadraticModel_ray c lam_t g₀ d A ρ_star).1]
    dsimp only [ρ_star, quadraticStepSize]; field_simp [hcurv.ne']; ring
  refine ⟨div_pos (neg_pos.mpr hdesc) hcurv, fun ρ ↦ ?_, by rw [hval, hbase], ?_⟩
  · rw [(hasDerivAt_quadraticModel_ray c lam_t g₀ d A ρ).2.deriv]
    dsimp only [ρ_star, quadraticStepSize]
    exact ⟨fun h ↦ (eq_div_iff hcurv.ne').mpr (by linarith),
      fun h ↦ by rw [h, div_mul_cancel₀ _ hcurv.ne']; ring⟩
  · rw [hval, hbase]
    linarith [div_pos (sq_pos_of_ne_zero hdesc.ne) (by positivity : 0 < 2 * (d ⬝ᵥ (A *ᵥ d)))]

/-- Characterization of the equal-value equation `q(lam_t + ρ • d) = q(lam_t)`: its nonzero root
is `2 * quadraticStepSize d g₀ (d ⬝ᵥ (A *ᵥ d))`, twice the ray minimizer `ρ^*`. -/
theorem quadraticModel_ray_eq_base_iff (c : ℝ) (lam_t g₀ d : Fin 2 → ℝ)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hcurv : 0 < d ⬝ᵥ (A *ᵥ d)) (ρ : ℝ) :
    quadraticModel c lam_t g₀ A (lam_t + ρ • d) = quadraticModel c lam_t g₀ A lam_t ↔
      ρ = 0 ∨ ρ = 2 * quadraticStepSize d g₀ (d ⬝ᵥ (A *ᵥ d)) := by
  have hbase : quadraticModel c lam_t g₀ A lam_t = c := by simp [quadraticModel_def]
  rw [(hasDerivAt_quadraticModel_ray c lam_t g₀ d A ρ).1, hbase, quadraticStepSize_def]
  have hfac : c + ρ * (d ⬝ᵥ g₀) + 1 / 2 * ρ ^ 2 * (d ⬝ᵥ (A *ᵥ d)) = c ↔
      ρ * (d ⬝ᵥ g₀ + (1 / 2) * ρ * (d ⬝ᵥ (A *ᵥ d))) = 0 :=
    ⟨fun h ↦ by linarith [show ρ * (d ⬝ᵥ g₀ + (1 / 2) * ρ * (d ⬝ᵥ (A *ᵥ d))) =
      ρ * (d ⬝ᵥ g₀) + 1 / 2 * ρ ^ 2 * (d ⬝ᵥ (A *ᵥ d)) by ring],
     fun h ↦ by linarith [show ρ * (d ⬝ᵥ g₀ + (1 / 2) * ρ * (d ⬝ᵥ (A *ᵥ d))) =
      ρ * (d ⬝ᵥ g₀) + 1 / 2 * ρ ^ 2 * (d ⬝ᵥ (A *ᵥ d)) by ring]⟩
  rw [hfac, mul_eq_zero]
  exact or_congr Iff.rfl ⟨fun h ↦ by rw [mul_div_assoc', eq_div_iff hcurv.ne']; linarith,
    fun h ↦ by rw [h]; field_simp [hcurv.ne']; ring⟩

/-- Constrained `[0, 1]` quadratic optimization: `min 1 ρ^*` is the unique minimizer of
`ρ ↦ quadraticModel c lam_t g₀ A (lam_t + ρ • d)` on `Set.Icc 0 1`, and equals `ρ^*` iff
`-(d ⬝ᵥ g₀) ≤ d ⬝ᵥ (A *ᵥ d)`. -/
theorem isLeast_quadraticModel_ray_Icc (c : ℝ) (lam_t g₀ d : Fin 2 → ℝ)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hdesc : d ⬝ᵥ g₀ < 0) (hcurv : 0 < d ⬝ᵥ (A *ᵥ d)) :
    let ρ_star := quadraticStepSize d g₀ (d ⬝ᵥ (A *ᵥ d))
    let ρ_opt := min 1 ρ_star
    ρ_opt ∈ Set.Icc (0 : ℝ) 1 ∧
      IsLeast ((fun ρ : ℝ ↦ quadraticModel c lam_t g₀ A (lam_t + ρ • d)) '' Set.Icc (0 : ℝ) 1)
        (quadraticModel c lam_t g₀ A (lam_t + ρ_opt • d)) ∧
      (∀ ρ ∈ Set.Icc (0 : ℝ) 1,
        quadraticModel c lam_t g₀ A (lam_t + ρ • d) ≤
          quadraticModel c lam_t g₀ A (lam_t + ρ_opt • d) → ρ = ρ_opt) ∧
      (ρ_opt = ρ_star ↔ -(d ⬝ᵥ g₀) ≤ d ⬝ᵥ (A *ᵥ d)) := by
  intro ρ_star ρ_opt
  have hpos : 0 < ρ_star := div_pos (neg_pos.mpr hdesc) hcurv
  have hmem : ρ_opt ∈ Set.Icc 0 1 := ⟨le_min zero_le_one hpos.le, min_le_left 1 ρ_star⟩
  have hstrict : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ρ ≠ ρ_opt →
      quadraticModel c lam_t g₀ A (lam_t + ρ_opt • d) <
        quadraticModel c lam_t g₀ A (lam_t + ρ • d) := fun ρ hρ hne ↦ by
    rw [← sub_pos]
    have hdiff : quadraticModel c lam_t g₀ A (lam_t + ρ • d) -
        quadraticModel c lam_t g₀ A (lam_t + ρ_opt • d) =
        (1 / 2) * (d ⬝ᵥ (A *ᵥ d)) * ((ρ - ρ_opt) * (ρ + ρ_opt - 2 * ρ_star)) := by
      rw [(hasDerivAt_quadraticModel_ray c lam_t g₀ d A ρ).1,
        (hasDerivAt_quadraticModel_ray c lam_t g₀ d A ρ_opt).1]
      have hdg : d ⬝ᵥ g₀ = -ρ_star * (d ⬝ᵥ (A *ᵥ d)) := by
        dsimp only [ρ_star, quadraticStepSize]; field_simp [hcurv.ne']
      rw [hdg]; ring
    rw [hdiff]
    rcases le_total ρ_star 1 with hle1 | hgt1
    · have hopt : ρ_opt = ρ_star := min_eq_right hle1
      rw [hopt, show (ρ - ρ_star) * (ρ + ρ_star - 2 * ρ_star) = (ρ - ρ_star) ^ 2 by ring]
      exact mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr (hopt ▸ hne)))
    · have hopt : ρ_opt = 1 := min_eq_left hgt1
      have hlt1 : ρ < 1 := lt_of_le_of_ne hρ.2 (hopt ▸ hne)
      rw [hopt]
      exact mul_pos (by positivity) (mul_pos_of_neg_of_neg (sub_neg.mpr hlt1) (by linarith))
  refine ⟨hmem, ⟨⟨ρ_opt, hmem, rfl⟩, ?_⟩, fun ρ hρ hle ↦ ?_, ?_⟩
  · rintro _ ⟨ρ, hρ, rfl⟩; by_cases h : ρ = ρ_opt; · rw [h]
    · exact (hstrict ρ hρ h).le
  · by_contra hne; exact (hstrict ρ hρ hne).not_ge hle
  · dsimp only [ρ_opt, ρ_star, quadraticStepSize]; rw [min_eq_right_iff, div_le_one hcurv]

end QuadraticLineSearch

/-! ### 5. Monte Carlo gradient estimator, Newton decrement, and stochastic BFGS state -/

section MonteCarloAndAlgorithm

variable {ΩX ΩY : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]

private lemma integrable_and_integral_finset_sum {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ l ∈ s, Integrable (f l) μ) :
    Integrable (fun ω ↦ ∑ l ∈ s, f l ω) μ ∧
      ∫ ω, (∑ l ∈ s, f l ω) ∂μ = ∑ l ∈ s, ∫ ω, f l ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hint_s, hval_s⟩ := ih fun l hl ↦ hf l (Finset.mem_insert_of_mem hl)
    have hint_a := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨hint_a.add hint_s, by rw [integral_add hint_a hint_s, hval_s]⟩

/-- Empirical Monte Carlo estimator `(n_s)⁻¹ ∑_{l=1}^{n_s} R_i(π^{(l)})` of expected marginal KL
divergence from `n_s` realizations. -/
def mcRiskEstimator {n_s : ℕ} (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (samples : Fin n_s → ProbabilityMeasure (ΩX × ΩY)) (i : Fin 2) : ℝ :=
  (n_s : ℝ)⁻¹ * ∑ l : Fin n_s, marginalKLRisk μ₀ ν₀ (samples l) i
theorem mcRiskEstimator_def {n_s : ℕ} (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (samples : Fin n_s → ProbabilityMeasure (ΩX × ΩY)) : mcRiskEstimator μ₀ ν₀ samples =
      fun i ↦ (n_s : ℝ)⁻¹ * ∑ l : Fin n_s, marginalKLRisk μ₀ ν₀ (samples l) i := by rfl
@[simp] theorem mcRiskEstimator_apply {n_s : ℕ} (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (samples : Fin n_s → ProbabilityMeasure (ΩX × ΩY)) (i : Fin 2) :
    mcRiskEstimator μ₀ ν₀ samples i =
      (n_s : ℝ)⁻¹ * ∑ l : Fin n_s, marginalKLRisk μ₀ ν₀ (samples l) i := by rfl
/-- Monte Carlo dual gradient estimator `![η, ζ] - mcRiskEstimator μ₀ ν₀ samples`. -/
def mcDualGradientEstimator {n_s : ℕ} (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (η ζ : ℝ)
    (samples : Fin n_s → ProbabilityMeasure (ΩX × ΩY)) : Fin 2 → ℝ :=
  ![η, ζ] - mcRiskEstimator μ₀ ν₀ samples
theorem mcDualGradientEstimator_def {n_s : ℕ} (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (η ζ : ℝ)
    (samples : Fin n_s → ProbabilityMeasure (ΩX × ΩY)) :
    mcDualGradientEstimator μ₀ ν₀ η ζ samples = ![η, ζ] - mcRiskEstimator μ₀ ν₀ samples := by rfl
@[simp] theorem mcDualGradientEstimator_apply {n_s : ℕ} (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (η ζ : ℝ) (samples : Fin n_s → ProbabilityMeasure (ΩX × ΩY)) (i : Fin 2) :
    mcDualGradientEstimator μ₀ ν₀ η ζ samples i =
      ![η, ζ] i - mcRiskEstimator μ₀ ν₀ samples i := by rfl

/-- Unbiasedness of `mcRiskEstimator` under the `n_s`-fold i.i.d. product measure
`Measure.pi (fun _ : Fin n_s ↦ S)` for `0 < n_s`. -/
theorem integral_mcRiskEstimator_pi {n_s : ℕ} (hn : 0 < n_s)
    {S : Measure (ProbabilityMeasure (ΩX × ΩY))} [IsProbabilityMeasure S]
    (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (i : Fin 2)
    (hint : Integrable (fun π ↦ marginalKLRisk μ₀ ν₀ π i) S) :
    ∫ samples, mcRiskEstimator μ₀ ν₀ samples i ∂Measure.pi (fun _ : Fin n_s ↦ S) =
      ∫ π, marginalKLRisk μ₀ ν₀ π i ∂S := by
  have hsum := integrable_and_integral_finset_sum Finset.univ
    (μ := Measure.pi (fun _ : Fin n_s ↦ S))
    (f := fun l (samples : Fin n_s → ProbabilityMeasure (ΩX × ΩY)) ↦
      marginalKLRisk μ₀ ν₀ (samples l) i)
    fun l _ ↦ MeasureTheory.integrable_comp_eval (μ := fun _ : Fin n_s ↦ S) (i := l) hint
  simp_rw [mcRiskEstimator_apply]; rw [integral_const_mul, hsum.2]
  have heval : ∀ l : Fin n_s,
      (∫ samples : Fin n_s → ProbabilityMeasure (ΩX × ΩY),
        marginalKLRisk μ₀ ν₀ (samples l) i ∂Measure.pi (fun _ ↦ S)) =
      ∫ π, marginalKLRisk μ₀ ν₀ π i ∂S := fun l ↦
    MeasureTheory.integral_comp_eval (μ := fun _ : Fin n_s ↦ S) (i := l) hint.aestronglyMeasurable
  simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne') _

/-- Unbiasedness of `mcDualGradientEstimator` for `kantorovichDualGradient` under i.i.d. sampling
from `realGibbsHyperprior S_I π_I μ₀ ν₀ lam`. -/
theorem integral_mcDualGradientEstimator_pi {n_s : ℕ} (hn : 0 < n_s)
    {S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} {π_I : Measure (ΩX × ΩY)}
    {μ₀ : Measure ΩX} {ν₀ : Measure ΩY} (η ζ : ℝ) (lam : Fin 2 → ℝ) (i : Fin 2)
    [IsProbabilityMeasure (realGibbsHyperprior S_I π_I μ₀ ν₀ lam)]
    (hint : Integrable (fun π ↦ marginalKLRisk μ₀ ν₀ π i)
      (realGibbsHyperprior S_I π_I μ₀ ν₀ lam)) :
    ∫ samples, mcDualGradientEstimator μ₀ ν₀ η ζ samples i
        ∂Measure.pi (fun _ : Fin n_s ↦ realGibbsHyperprior S_I π_I μ₀ ν₀ lam) =
      kantorovichDualGradient S_I π_I μ₀ ν₀ η ζ lam i := by
  have hsum := integrable_and_integral_finset_sum Finset.univ
    (μ := Measure.pi (fun _ : Fin n_s ↦ realGibbsHyperprior S_I π_I μ₀ ν₀ lam))
    (f := fun l (samples : Fin n_s → ProbabilityMeasure (ΩX × ΩY)) ↦
      marginalKLRisk μ₀ ν₀ (samples l) i)
    fun l _ ↦ MeasureTheory.integrable_comp_eval
      (μ := fun _ : Fin n_s ↦ realGibbsHyperprior S_I π_I μ₀ ν₀ lam) (i := l) hint
  have hmc_int : Integrable (fun samples ↦ mcRiskEstimator μ₀ ν₀ samples i)
      (Measure.pi (fun _ : Fin n_s ↦ realGibbsHyperprior S_I π_I μ₀ ν₀ lam)) := by
    simp_rw [mcRiskEstimator_apply]; exact hsum.1.const_mul _
  simp_rw [mcDualGradientEstimator_apply]
  rw [integral_sub (integrable_const _) hmc_int, integral_const, probReal_univ, one_smul,
    integral_mcRiskEstimator_pi hn μ₀ ν₀ i hint, kantorovichDualGradient_apply]

/-- Exact `(n_s)⁻¹` variance scaling of `mcRiskEstimator` under i.i.d. sampling from `S`. -/
theorem variance_mcRiskEstimator_pi {n_s : ℕ} (hn : 0 < n_s)
    {S : Measure (ProbabilityMeasure (ΩX × ΩY))} [IsProbabilityMeasure S]
    (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (i : Fin 2)
    (hmem : MemLp (fun π ↦ marginalKLRisk μ₀ ν₀ π i) 2 S) :
    ProbabilityTheory.variance (fun samples ↦ mcRiskEstimator μ₀ ν₀ samples i)
        (Measure.pi (fun _ : Fin n_s ↦ S)) =
      (n_s : ℝ)⁻¹ * ProbabilityTheory.variance (fun π ↦ marginalKLRisk μ₀ ν₀ π i) S := by
  have hfn : (fun samples : Fin n_s → ProbabilityMeasure (ΩX × ΩY) ↦
      mcRiskEstimator μ₀ ν₀ samples i) =
      fun samples ↦ (n_s : ℝ)⁻¹ * ((∑ l : Fin n_s, fun ω :
        Fin n_s → ProbabilityMeasure (ΩX × ΩY) ↦ marginalKLRisk μ₀ ν₀ (ω l) i) samples) := by
    ext samples; simp [mcRiskEstimator_apply]
  rw [hfn, ProbabilityTheory.variance_const_mul,
    ProbabilityTheory.variance_sum_pi (μ := fun _ : Fin n_s ↦ S)
      (X := fun _ π ↦ marginalKLRisk μ₀ ν₀ π i) (fun _ ↦ hmem),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n_s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; field_simp [hn0]

/-- Squared inverse-Hessian gradient norm (Newton decrement) `g ⬝ᵥ (A_inv *ᵥ g)`. -/
def newtonDecrement (A_inv : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ) : ℝ := g ⬝ᵥ (A_inv *ᵥ g)
theorem newtonDecrement_def (A_inv : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ) :
    newtonDecrement A_inv g = g ⬝ᵥ (A_inv *ᵥ g) := by rfl
/-- When `A_inv` is positive semidefinite, `0 ≤ newtonDecrement A_inv g`. -/
theorem newtonDecrement_nonneg {A_inv : Matrix (Fin 2) (Fin 2) ℝ} (hA : A_inv.PosSemidef)
    (g : Fin 2 → ℝ) : 0 ≤ newtonDecrement A_inv g := by
  rw [newtonDecrement_def]; simpa using hA.dotProduct_mulVec_nonneg g
/-- When `A_inv` is positive definite, `newtonDecrement A_inv g` is nonnegative and vanishes iff
`g = 0`. -/
theorem newtonDecrement_eq_zero_iff {A_inv : Matrix (Fin 2) (Fin 2) ℝ} (hA : A_inv.PosDef)
    (g : Fin 2 → ℝ) :
    0 ≤ newtonDecrement A_inv g ∧ (newtonDecrement A_inv g = 0 ↔ g = 0) := by
  refine ⟨newtonDecrement_nonneg hA.posSemidef g,
    ⟨fun h0 ↦ ?_, fun hg ↦ by simp [newtonDecrement_def, hg]⟩⟩
  by_contra hne
  have hpos : 0 < newtonDecrement A_inv g := by
    rw [newtonDecrement_def]; simpa using hA.dotProduct_mulVec_pos hne
  exact hpos.ne' h0
/-- Relating Newton decrement to the BFGS search direction: `g ⬝ᵥ H g = -(g ⬝ᵥ (-H g))`. -/
theorem newtonDecrement_eq_neg_dotProduct_bfgsSearchDirection
    (H : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ) :
    newtonDecrement H g = -(g ⬝ᵥ bfgsSearchDirection H g) := by
  rw [newtonDecrement_def, bfgsSearchDirection_def, dotProduct_neg, neg_neg]

/-- State record of the stochastic BFGS dual Kantorovich solver at iteration `iter`. -/
structure DualBfgsState where
  /-- Iteration counter `t`. -/
  iter : ℕ
  /-- Current Kantorovich potential vector `λ_t : Fin 2 → ℝ`. -/
  potentials : Fin 2 → ℝ
  /-- Latest step size `ρ_t : ℝ`. -/
  stepSize : ℝ
  /-- Current BFGS inverse-Hessian approximation `H_t : Matrix (Fin 2) (Fin 2) ℝ`. -/
  invHessian : Matrix (Fin 2) (Fin 2) ℝ
  /-- Stopping error metric `err ∈ ℝ≥0∞` (`∞` at initialization). -/
  err : ℝ≥0∞
/-- Initial state `t = 1`, `λ_1 = lam₀`, `ρ_1 = 1`, `H_1 = I`, `err = ∞`. -/
def dualBfgsInit (lam₀ : Fin 2 → ℝ) : DualBfgsState := ⟨1, lam₀, 1, 1, ∞⟩
theorem dualBfgsInit_def (lam₀ : Fin 2 → ℝ) : dualBfgsInit lam₀ = ⟨1, lam₀, 1, 1, ∞⟩ := by rfl
/-- Unit-step BFGS lookahead potential `λ̌_{t+1} = λ_t - H_t g_t` for curvature estimation. -/
def dualBfgsLookahead (state : DualBfgsState) (gCurr : Fin 2 → ℝ) : Fin 2 → ℝ :=
  bfgsPotentialUpdate state.potentials 1 state.invHessian gCurr
theorem dualBfgsLookahead_def (state : DualBfgsState) (gCurr : Fin 2 → ℝ) :
    dualBfgsLookahead state gCurr =
      bfgsPotentialUpdate state.potentials 1 state.invHessian gCurr := by rfl
/-- Single-iteration BFGS and quadratic-step transition given gradients `gCurr` at
`state.potentials`, `gLookahead` at `dualBfgsLookahead state gCurr`, and `gNext` at the updated
potentials `λ_{t+1}`. -/
def dualBfgsStep (state : DualBfgsState) (gCurr gLookahead gNext : Fin 2 → ℝ) : DualBfgsState :=
  let d := bfgsSearchDirection state.invHessian gCurr
  let ρ_star := quadraticStepSize d gCurr (twoGradCurvature d gCurr gLookahead)
  let lamNext := bfgsPotentialUpdate state.potentials ρ_star state.invHessian gCurr
  let s := bfgsPotentialStep state.potentials lamNext
  let n := bfgsGradDiff gCurr gNext
  let HNext := Optimization.bfgsInvUpdate state.invHessian s n
  ⟨state.iter + 1, lamNext, ρ_star, HNext, ENNReal.ofReal (newtonDecrement HNext gNext)⟩
theorem dualBfgsStep_def (state : DualBfgsState) (gCurr gLookahead gNext : Fin 2 → ℝ) :
    dualBfgsStep state gCurr gLookahead gNext =
      let d := bfgsSearchDirection state.invHessian gCurr
      let ρ_star := quadraticStepSize d gCurr (twoGradCurvature d gCurr gLookahead)
      let lamNext := bfgsPotentialUpdate state.potentials ρ_star state.invHessian gCurr
      let s := bfgsPotentialStep state.potentials lamNext
      let n := bfgsGradDiff gCurr gNext
      let HNext := Optimization.bfgsInvUpdate state.invHessian s n
      ⟨state.iter + 1, lamNext, ρ_star, HNext,
        ENNReal.ofReal (newtonDecrement HNext gNext)⟩ := by rfl
/-- Sample-driven single iteration combining three Monte Carlo batches (current, lookahead, and
updated potentials) with `dualBfgsStep`. -/
def dualBfgsSampleStep {n_s : ℕ} (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (η ζ : ℝ)
    (state : DualBfgsState)
    (samplesCurr samplesLookahead samplesNext : Fin n_s → ProbabilityMeasure (ΩX × ΩY)) :
    DualBfgsState :=
  dualBfgsStep state (mcDualGradientEstimator μ₀ ν₀ η ζ samplesCurr)
    (mcDualGradientEstimator μ₀ ν₀ η ζ samplesLookahead)
    (mcDualGradientEstimator μ₀ ν₀ η ζ samplesNext)
theorem dualBfgsSampleStep_def {n_s : ℕ} (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (η ζ : ℝ)
    (state : DualBfgsState)
    (samplesCurr samplesLookahead samplesNext : Fin n_s → ProbabilityMeasure (ΩX × ΩY)) :
    dualBfgsSampleStep μ₀ ν₀ η ζ state samplesCurr samplesLookahead samplesNext =
      dualBfgsStep state (mcDualGradientEstimator μ₀ ν₀ η ζ samplesCurr)
        (mcDualGradientEstimator μ₀ ν₀ η ζ samplesLookahead)
        (mcDualGradientEstimator μ₀ ν₀ η ζ samplesNext) := by rfl

/-- The initial state `dualBfgsInit lam₀` has symmetric positive-definite inverse Hessian `I`, and
every `dualBfgsStep` with positive secant inner product preserves positive definiteness and
symmetry while advancing along `bfgsSearchDirection`. -/
theorem posDef_dualBfgsInit_and_step (lam₀ : Fin 2 → ℝ) (state : DualBfgsState)
    (gCurr gLookahead gNext : Fin 2 → ℝ) (hH : state.invHessian.PosDef) :
    (dualBfgsInit lam₀).invHessian.PosDef ∧
      let next := dualBfgsStep state gCurr gLookahead gNext
      let s := bfgsPotentialStep state.potentials next.potentials
      let n := bfgsGradDiff gCurr gNext
      s = next.stepSize • bfgsSearchDirection state.invHessian gCurr ∧
        (0 < n ⬝ᵥ s → next.invHessian.PosDef ∧ next.invHessian.IsSymm) := by
  refine ⟨Matrix.PosDef.one, ?_, fun hns ↦ ?_⟩
  · simp [dualBfgsStep_def, bfgsPotentialStep_def,
      bfgsPotentialUpdate_eq_add_smul_searchDirection]
  · exact ⟨Optimization.posDef_bfgsInvUpdate hH hns,
      Optimization.isSymm_bfgsInvUpdate hH.isHermitian.isSymm _ _⟩

end MonteCarloAndAlgorithm

/-! ### 6. Sublinear complexity comparison and non-Lipschitz simplex KL gradient -/

section ComplexityAndHmcRegularity

/-- For `1 ≤ m` and `1 ≤ n`, the HMC leapfrog scaling `√(m n)` is at most `m n`. -/
theorem sqrt_mul_le_mul_of_one_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Real.sqrt ((m : ℝ) * (n : ℝ)) ≤ (m : ℝ) * (n : ℝ) := by
  have hmn : (1 : ℝ) ≤ (m : ℝ) * (n : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

/-- Whenever `1 < m * n`, `√(m n)` is strictly smaller than `m n`. -/
theorem sqrt_mul_lt_mul_of_one_lt {m n : ℕ} (hmn : 1 < m * n) :
    Real.sqrt ((m : ℝ) * (n : ℝ)) < (m : ℝ) * (n : ℝ) := by
  have hgt : (1 : ℝ) < (m : ℝ) * (n : ℝ) := by exact_mod_cast hmn
  exact (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)

/-- Whenever `4 < m * n`, two HMC gradient-batch evaluations `2 √(m n)` remain strictly smaller
than a single `m n`-parameter pass. -/
theorem two_mul_sqrt_mul_lt_mul_of_four_lt {m n : ℕ} (hmn : 4 < m * n) :
    2 * Real.sqrt ((m : ℝ) * (n : ℝ)) < (m : ℝ) * (n : ℝ) := by
  have hgt : (4 : ℝ) < (m : ℝ) * (n : ℝ) := by exact_mod_cast hmn
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq : 2 * Real.sqrt ((m : ℝ) * (n : ℝ)) = Real.sqrt (4 * ((m : ℝ) * (n : ℝ))) := by
    conv_rhs => rw [Real.sqrt_mul (by norm_num), h4]
  rw [hsq]; exact (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)

/-- Exact derivative `log(p / p₀) - log((1 - p) / (1 - p₀))` of the binary open-simplex
Kullback–Leibler potential `p ↦ discreteKLDiv ![p, 1 - p] ![p₀, 1 - p₀]` on `Set.Ioo 0 1`. -/
theorem hasDerivAt_discreteKLDiv_binary {p₀ p : ℝ} (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ discreteKLDiv ![x, 1 - x] ![p₀, 1 - p₀])
      (Real.log (p / p₀) - Real.log ((1 - p) / (1 - p₀))) p := by
  have hp0_pos : 0 < p₀ := hp₀.1; have h1p0_pos : 0 < 1 - p₀ := sub_pos.mpr hp₀.2
  have hp_pos : 0 < p := hp.1; have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hfn : (fun x : ℝ ↦ discreteKLDiv ![x, 1 - x] ![p₀, 1 - p₀]) =
      (fun x : ℝ ↦ x * Real.log (x / p₀)) +
        fun x : ℝ ↦ (1 - x) * Real.log ((1 - x) / (1 - p₀)) := by
    ext x; rw [InformationTheory.discreteKLDiv_eq_sum, Fin.sum_univ_two]; simp
  rw [hfn]
  have hd1 : HasDerivAt (fun x : ℝ ↦ x * Real.log (x / p₀))
      (1 * Real.log (p / p₀) + p * ((1 / p₀) / (p / p₀))) p :=
    ((hasDerivAt_id p).mul (((hasDerivAt_id p).div_const p₀).log
      (div_pos hp_pos hp0_pos).ne')).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hd2_sub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p := (hasDerivAt_id p).const_sub 1
  have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - x) * Real.log ((1 - x) / (1 - p₀)))
      (-1 * Real.log ((1 - p) / (1 - p₀)) +
        (1 - p) * ((-1 / (1 - p₀)) / ((1 - p) / (1 - p₀)))) p :=
    (hd2_sub.mul ((hd2_sub.div_const (1 - p₀)).log
      (div_pos h1p_pos h1p0_pos).ne')).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  convert hd1.add hd2 using 1
  field_simp [hp0_pos.ne', h1p0_pos.ne', hp_pos.ne', h1p_pos.ne']; ring

/-- The derivative `p ↦ log(p / p₀) - log((1 - p) / (1 - p₀))` of the binary simplex KL potential
is not `K`-Lipschitz on `Set.Ioo 0 1` for any `K : ℝ≥0`, proving that Kullback–Leibler potentials
violate global Lipschitz-gradient smoothness on the open probability simplex. -/
theorem not_lipschitzOnWith_binary_kl_deriv {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1) (K : ℝ≥0) :
    ¬ LipschitzOnWith K (fun p : ℝ ↦ Real.log (p / p₀) - Real.log ((1 - p) / (1 - p₀)))
      (Set.Ioo (0 : ℝ) 1) := by
  intro hlip
  have hp0_pos : 0 < p₀ := hp₀.1; have h1p0_pos : 0 < 1 - p₀ := sub_pos.mpr hp₀.2
  set g : ℝ → ℝ := fun p ↦ Real.log (p / p₀) - Real.log ((1 - p) / (1 - p₀))
  set p : ℝ := (1 / 2) * Real.exp (-(K : ℝ) - 2)
  have hexp_lt : Real.exp (-(K : ℝ) - 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [NNReal.coe_nonneg K])
  have hp_pos : 0 < p := mul_pos (by norm_num) (Real.exp_pos _)
  have hp_lt_half : p < 1 / 2 := by dsimp only [p]; nlinarith
  have hdist := hlip.dist_le_mul (1 / 2) ⟨by norm_num, by norm_num⟩ p ⟨hp_pos, by linarith⟩
  have hdiff_val : g (1 / 2) - g p = Real.log ((1 - p) / p) := by
    dsimp only [g]; have h1p : 0 < 1 - p := by linarith
    rw [Real.log_div (by norm_num) hp0_pos.ne', show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      Real.log_div (by norm_num) h1p0_pos.ne', Real.log_div hp_pos.ne' hp0_pos.ne',
      Real.log_div h1p.ne' h1p0_pos.ne', Real.log_div h1p.ne' hp_pos.ne']; ring
  have hratio : Real.exp ((K : ℝ) + 2) < (1 - p) / p := by
    calc Real.exp ((K : ℝ) + 2) = (1 / 2) / ((1 / 2) * Real.exp (-(K : ℝ) - 2)) := by
          rw [div_mul_eq_div_div, div_self (by norm_num), one_div, ← Real.exp_neg]; congr 1; ring
      _ < (1 - p) / p := div_lt_div_of_pos_right (by linarith) hp_pos
  have hlog_gt : (K : ℝ) + 2 < g (1 / 2) - g p := by
    rw [hdiff_val, ← Real.log_exp ((K : ℝ) + 2)]; exact Real.log_lt_log (Real.exp_pos _) hratio
  have hdist_p : dist (1 / 2 : ℝ) p ≤ 1 := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
  have hdist_g : g (1 / 2) - g p ≤ dist (g (1 / 2)) (g p) := by
    rw [Real.dist_eq]; exact le_abs_self _
  have hK_le : (K : ℝ) * dist (1 / 2 : ℝ) p ≤ (K : ℝ) := by nlinarith [NNReal.coe_nonneg K]
  linarith

end ComplexityAndHmcRegularity

end Papers.arxiv_2408_02701
