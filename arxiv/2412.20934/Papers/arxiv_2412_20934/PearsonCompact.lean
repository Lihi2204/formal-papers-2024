module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarizadeh, "Optimal Diffusion
   Processes", arXiv:2412.20934 (v1), https://arxiv.org/abs/2412.20934, DOI:
   https://doi.org/10.1109/LCSYS.2018.2843172. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2412_20934.HypergeometricODE
public import Papers.arxiv_2412_20934.OptimalDiffusion

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Compact-Interval Pearson Diffusion Processes (Table 1, Rows 1–2)

This module formalizes Section 5.1, Rows 1–2 (the compact-support Pearson
diffusion processes: Hypergeometric/Beta and Jacobi) of Saber Jafarizadeh,
*Optimal Diffusion Processes*, `arXiv:2412.20934v1` (`Diffusion_Process_ArXiv_Format.tex`, lines
2573–2723), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Row 1 — Hypergeometric / Beta Process (`-1 < α`, `-1 < β`, `I = (0, 1)`)**: stationary density
   `betaDiffusionDensity α β`, first moment `(α + 1) / (α + β + 2)`, stationary variance
   `(α + 1) * (β + 1) / ((α + β + 2) ^ 2 * (α + β + 3))`, linear drift `betaDiffusionDrift α β`,
   volatility `betaDiffusionVolatility`, reversibility, average variance
   `(α + 1) * (β + 1) / ((α + β + 3) * (α + β + 2))`, optimality (`spectralGap = α + β + 2`), and
   hypergeometric eigenfunctions `betaDiffusionEigenfn n α β` solving the hypergeometric ODE and
   forming Sturm–Liouville and generator eigenpairs with eigenvalue `n * (n + α + β + 1)`.
2. **Row 2 — Jacobi Process (`-1 < α`, `-1 < β`, `I = (-1, 1)`)**: stationary density
   `jacobiDiffusionDensity α β` linked by affine pushforward `u ↦ 1 - 2 * u` to
   `betaMeasure (α + 1) (β + 1)`, first moment `(β - α) / (α + β + 2)`, stationary variance
   `4 * (α + 1) * (β + 1) / ((α + β + 2) ^ 2 * (α + β + 3))`, linear drift
   `jacobiDiffusionDrift α β`, volatility `jacobiDiffusionVolatility`, reversibility, average
   variance `4 * (α + 1) * (β + 1) / ((α + β + 3) * (α + β + 2))`, optimality
   (`spectralGap = α + β + 2`), and Jacobi eigenfunctions `jacobiDiffusionEigenfn n α β` (together
   with Pochhammer-normalized Jacobi polynomials `jacobiPoly n α β`) solving the Jacobi ODE and
   forming Sturm–Liouville and generator eigenpairs with eigenvalue `n * (n + α + β + 1)`.

## Main declarations

* **Row 1 (Beta / Hypergeometric Process)**: `Papers.arxiv_2412_20934.betaDiffusionDensity`,
  `Papers.arxiv_2412_20934.isStationaryDensityOn_betaDiffusionDensity`,
  `Papers.arxiv_2412_20934.stationaryMeasure_betaDiffusionDensity`,
  `Papers.arxiv_2412_20934.firstMoment_betaDiffusionDensity`,
  `Papers.arxiv_2412_20934.stationaryVariance_betaDiffusionDensity`,
  `Papers.arxiv_2412_20934.betaDiffusionDrift`,
  `Papers.arxiv_2412_20934.betaDiffusionVolatility`,
  `Papers.arxiv_2412_20934.isReversibleDiffusionOn_betaDiffusion`,
  `Papers.arxiv_2412_20934.averageVariance_betaDiffusion`,
  `Papers.arxiv_2412_20934.betaDiffusion_optimal`,
  `Papers.arxiv_2412_20934.betaDiffusionEigenfn`,
  `Papers.arxiv_2412_20934.betaDiffusionEigenfn_ode`,
  `Papers.arxiv_2412_20934.isSturmLiouvilleEigenpair_betaDiffusionEigenfn`,
  `Papers.arxiv_2412_20934.isGeneratorEigenpair_betaDiffusionEigenfn`.
* **Row 2 (Jacobi Process)**: `Papers.arxiv_2412_20934.jacobiDiffusionDensity`,
  `Papers.arxiv_2412_20934.isStationaryDensityOn_jacobiDiffusionDensity`,
  `Papers.arxiv_2412_20934.stationaryMeasure_jacobiDiffusionDensity`,
  `Papers.arxiv_2412_20934.firstMoment_jacobiDiffusionDensity`,
  `Papers.arxiv_2412_20934.stationaryVariance_jacobiDiffusionDensity`,
  `Papers.arxiv_2412_20934.jacobiDiffusionDrift`,
  `Papers.arxiv_2412_20934.jacobiDiffusionVolatility`,
  `Papers.arxiv_2412_20934.isReversibleDiffusionOn_jacobiDiffusion`,
  `Papers.arxiv_2412_20934.averageVariance_jacobiDiffusion`,
  `Papers.arxiv_2412_20934.jacobiDiffusion_optimal`,
  `Papers.arxiv_2412_20934.jacobiDiffusionEigenfn`,
  `Papers.arxiv_2412_20934.jacobiPoly`,
  `Papers.arxiv_2412_20934.jacobiDiffusionEigenfn_ode`,
  `Papers.arxiv_2412_20934.jacobiPoly_ode`,
  `Papers.arxiv_2412_20934.isSturmLiouvilleEigenpair_jacobiDiffusionEigenfn`,
  `Papers.arxiv_2412_20934.isGeneratorEigenpair_jacobiDiffusionEigenfn`,
  `Papers.arxiv_2412_20934.isSturmLiouvilleEigenpair_jacobiPoly`,
  `Papers.arxiv_2412_20934.isGeneratorEigenpair_jacobiPoly`.

## Source correspondence

* `Diffusion_Process_ArXiv_Format.tex`, Section 5.1:
  - Row 1 (Hypergeometric / Beta Process, lines 2573–2634)
  - Row 2 (Jacobi Process, lines 2638–2723)

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2412_20934

open Filter Finset MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal Topology Nat

/-! ### Shared Interval and Integrability Helpers -/

section CompactHelpers

private lemma openInterval_zero_one : openInterval (0 : EReal) (1 : EReal) = Set.Ioo 0 1 := by
  rw [← EReal.coe_zero, ← EReal.coe_one, openInterval_coe_coe]

private lemma openInterval_neg_one_one :
    openInterval (-1 : EReal) (1 : EReal) = Set.Ioo (-1) 1 := by
  rw [← EReal.coe_one, ← EReal.coe_neg, openInterval_coe_coe]

private lemma rightFilter_zero : rightFilter (0 : EReal) = nhdsWithin 0 (Set.Ioi 0) := by
  rw [← EReal.coe_zero, rightFilter_coe]

private lemma rightFilter_neg_one :
    rightFilter (-1 : EReal) = nhdsWithin (-1) (Set.Ioi (-1)) := by
  rw [← EReal.coe_one, ← EReal.coe_neg, rightFilter_coe]

private lemma leftFilter_one : leftFilter (1 : EReal) = nhdsWithin 1 (Set.Iio 1) := by
  rw [← EReal.coe_one, leftFilter_coe]

private lemma integrableOn_mul_of_continuous_Ioo {a b : ℝ} {w g : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Ioo a b)) (hg : Continuous g) :
    IntegrableOn (fun x ↦ w x * g x) (Set.Ioo a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  refine (hw_int.norm.const_mul C).mono'
    (hw_int.aestronglyMeasurable.mul hg.aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hle : ‖g x‖ ≤ C := hC x (Ioo_subset_Icc_self hx)
  rw [Real.norm_eq_abs] at hle ⊢
  calc
    |w x * g x| = |w x| * |g x| := abs_mul (w x) (g x)
    _ ≤ |w x| * C := mul_le_mul_of_nonneg_left hle (abs_nonneg (w x))
    _ = C * |w x| := mul_comm _ _

private lemma ascPochhammer_eval_pos (n : ℕ) {c : ℝ} (hc : 0 < c) :
    0 < (ascPochhammer ℝ n).eval c := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith)

end CompactHelpers

/-! ### 1. Row 1: Hypergeometric / Beta Process -/

section Row1Beta

/-- Stationary probability density of the Hypergeometric / Beta diffusion process on `(0, 1)`:
$\pi(x) = \frac{x^{\alpha}(1-x)^{\beta}}{B(\alpha+1, \beta+1)}$. -/
def betaDiffusionDensity (α β x : ℝ) : ℝ :=
  ProbabilityTheory.betaPDFReal (α + 1) (β + 1) x

/-- Definitional function equality for `betaDiffusionDensity`. -/
lemma betaDiffusionDensity_def (α β : ℝ) :
    betaDiffusionDensity α β = ProbabilityTheory.betaPDFReal (α + 1) (β + 1) := rfl

/-- Pointwise evaluation of `betaDiffusionDensity`. -/
@[simp, grind =] lemma betaDiffusionDensity_apply (α β x : ℝ) :
    betaDiffusionDensity α β x = ProbabilityTheory.betaPDFReal (α + 1) (β + 1) x := rfl

/-- Explicit power formula for `betaDiffusionDensity` on `(0, 1)`. -/
theorem betaDiffusionDensity_of_mem_Ioo {α β x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    betaDiffusionDensity α β x =
      x ^ α * (1 - x) ^ β / ProbabilityTheory.beta (α + 1) (β + 1) := by
  rw [betaDiffusionDensity_apply, ProbabilityTheory.betaPDFReal, ite_eq_left ⟨hx0, hx1⟩]
  have ha : α + 1 - 1 = α := by ring
  have hb : β + 1 - 1 = β := by ring
  rw [ha, hb, one_div]
  ring

/-- Vanishing of `betaDiffusionDensity` outside `(0, 1)`. -/
theorem betaDiffusionDensity_of_notMem_Ioo {α β x : ℝ} (hx : x ∉ Set.Ioo 0 1) :
    betaDiffusionDensity α β x = 0 := by
  rw [betaDiffusionDensity_apply, ProbabilityTheory.betaPDFReal,
    ite_eq_right (mt Set.mem_Ioo.mpr hx)]

private lemma isStationaryDensityOn_and_measure_beta {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    IsStationaryDensityOn 0 1 (betaDiffusionDensity α β) ∧
      stationaryMeasure 0 1 (betaDiffusionDensity α β) =
        ProbabilityTheory.betaMeasure (α + 1) (β + 1) := by
  have hα1 : 0 < α + 1 := by linarith
  have hβ1 : 0 < β + 1 := by linarith
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure (α + 1) (β + 1)) :=
    ProbabilityTheory.isProbabilityMeasureBeta hα1 hβ1
  have hμ : ProbabilityTheory.betaMeasure (α + 1) (β + 1) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (betaDiffusionDensity α β x)) :=
    TauCeti.Probability.betaMeasure_eq_withDensity_ofReal (α + 1) (β + 1)
  have hcont : ContinuousOn (betaDiffusionDensity α β) (openInterval 0 1) := by
    rw [openInterval_zero_one]
    have hc : ContinuousOn
        (fun x : ℝ ↦ x ^ α * (1 - x) ^ β / ProbabilityTheory.beta (α + 1) (β + 1))
        (Set.Ioo 0 1) :=
      ((continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt (Set.mem_Ioo.mp hx).1)).mul
        ((continuous_const.sub continuous_id).continuousOn.rpow_const fun x hx ↦
          Or.inl (sub_pos.mpr (Set.mem_Ioo.mp hx).2).ne')).div_const _
    exact hc.congr fun x hx ↦
      betaDiffusionDensity_of_mem_Ioo (Set.mem_Ioo.mp hx).1 (Set.mem_Ioo.mp hx).2
  have hpos : ∀ x ∈ openInterval 0 1, 0 < betaDiffusionDensity α β x := by
    intro x hx; rw [openInterval_zero_one] at hx
    exact ProbabilityTheory.betaPDFReal_pos hx.1 hx.2 hα1 hβ1
  have hoff : ∀ x ∉ openInterval 0 1, betaDiffusionDensity α β x = 0 := by
    intro x hx; rw [openInterval_zero_one] at hx
    exact betaDiffusionDensity_of_notMem_Ioo hx
  have hmem : MemLp id 2 (ProbabilityTheory.betaMeasure (α + 1) (β + 1)) := by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
    exact TauCeti.Probability.integrable_pow_betaMeasure hα1 hβ1 2
  have hlt : (0 : EReal) < (1 : EReal) := by
    rw [← EReal.coe_zero, ← EReal.coe_one, EReal.coe_lt_coe_iff]; norm_num
  exact isStationaryDensityOn_of_withDensity hlt hμ hcont hpos hoff hmem

/-- For `-1 < α` and `-1 < β`, `betaDiffusionDensity α β` is a stationary probability density on
`(0, 1)`. -/
theorem isStationaryDensityOn_betaDiffusionDensity {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    IsStationaryDensityOn 0 1 (betaDiffusionDensity α β) :=
  (isStationaryDensityOn_and_measure_beta hα hβ).1

/-- For `-1 < α` and `-1 < β`, the stationary measure of `betaDiffusionDensity α β` on `(0, 1)`
equals `ProbabilityTheory.betaMeasure (α + 1) (β + 1)`. -/
theorem stationaryMeasure_betaDiffusionDensity {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    stationaryMeasure 0 1 (betaDiffusionDensity α β) =
      ProbabilityTheory.betaMeasure (α + 1) (β + 1) :=
  (isStationaryDensityOn_and_measure_beta hα hβ).2

/-- First moment of the Beta diffusion stationary density (`-1 < α`, `-1 < β`):
`m₁ = (α + 1) / (α + β + 2)`. -/
theorem firstMoment_betaDiffusionDensity {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    firstMoment 0 1 (betaDiffusionDensity α β) = (α + 1) / (α + β + 2) := by
  obtain ⟨hπ, hμ⟩ := isStationaryDensityOn_and_measure_beta hα hβ
  rw [firstMoment_eq_integral hπ, hμ,
    TauCeti.Probability.integral_id_betaMeasure (by linarith) (by linarith)]
  ring_nf

/-- Stationary variance of the Beta diffusion stationary density (`-1 < α`, `-1 < β`):
`m₂ - m₁² = (α + 1) * (β + 1) / ((α + β + 2) ^ 2 * (α + β + 3))`. -/
theorem stationaryVariance_betaDiffusionDensity {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    stationaryVariance 0 1 (betaDiffusionDensity α β) =
      (α + 1) * (β + 1) / ((α + β + 2) ^ 2 * (α + β + 3)) := by
  obtain ⟨hπ, hμ⟩ := isStationaryDensityOn_and_measure_beta hα hβ
  rw [stationaryVariance_eq_variance hπ, hμ,
    TauCeti.Probability.variance_id_betaMeasure (by linarith) (by linarith)]
  ring_nf

/-- Drift coefficient $\mu(x) = (\alpha + 1) - x(\alpha + \beta + 2)$ of the Beta /
Hypergeometric diffusion process. -/
def betaDiffusionDrift (α β x : ℝ) : ℝ :=
  (α + 1) - x * (α + β + 2)

/-- Definitional function equality for `betaDiffusionDrift`. -/
lemma betaDiffusionDrift_def (α β : ℝ) :
    betaDiffusionDrift α β = fun x ↦ (α + 1) - x * (α + β + 2) := rfl

/-- Pointwise evaluation of `betaDiffusionDrift`. -/
@[simp, grind =] lemma betaDiffusionDrift_apply (α β x : ℝ) :
    betaDiffusionDrift α β x = (α + 1) - x * (α + β + 2) := rfl

/-- Volatility coefficient $\sigma(x) = \sqrt{2 x (1 - x)}$ of the Beta / Hypergeometric
diffusion process. -/
def betaDiffusionVolatility (x : ℝ) : ℝ :=
  Real.sqrt (2 * (x * (1 - x)))

/-- Definitional function equality for `betaDiffusionVolatility`. -/
lemma betaDiffusionVolatility_def :
    betaDiffusionVolatility = fun x ↦ Real.sqrt (2 * (x * (1 - x))) := rfl

/-- Pointwise evaluation of `betaDiffusionVolatility`. -/
@[simp, grind =] lemma betaDiffusionVolatility_apply (x : ℝ) :
    betaDiffusionVolatility x = Real.sqrt (2 * (x * (1 - x))) := rfl

private lemma half_sq_betaVolatility {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 / 2 : ℝ) * betaDiffusionVolatility x ^ 2 = x * (1 - x) := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  rw [betaDiffusionVolatility_apply, Real.sq_sqrt (by positivity)]; ring

private lemma half_sq_betaVolatility_mul_density {α β x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (1 / 2 : ℝ) * betaDiffusionVolatility x ^ 2 * betaDiffusionDensity α β x =
      (ProbabilityTheory.beta (α + 1) (β + 1))⁻¹ * (x ^ (α + 1) * (1 - x) ^ (β + 1)) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  rw [half_sq_betaVolatility hx0.le hx1.le, betaDiffusionDensity_of_mem_Ioo hx0 hx1, div_eq_mul_inv]
  have hx_pow : x * x ^ α = x ^ (α + 1) := by
    conv_lhs => lhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx0, add_comm]
  have h1x_pow : (1 - x) * (1 - x) ^ β = (1 - x) ^ (β + 1) := by
    conv_lhs => lhs; rw [← Real.rpow_one (1 - x)]
    rw [← Real.rpow_add h1x, add_comm]
  calc
    x * (1 - x) * (x ^ α * (1 - x) ^ β * (ProbabilityTheory.beta (α + 1) (β + 1))⁻¹)
      = (ProbabilityTheory.beta (α + 1) (β + 1))⁻¹ *
          ((x * x ^ α) * ((1 - x) * (1 - x) ^ β)) := by ring
    _ = (ProbabilityTheory.beta (α + 1) (β + 1))⁻¹ * (x ^ (α + 1) * (1 - x) ^ (β + 1)) := by
      rw [hx_pow, h1x_pow]

private lemma hasDerivAt_betaVarianceMulDensity {α β x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun y ↦ (1 / 2 : ℝ) * betaDiffusionVolatility y ^ 2 *
        betaDiffusionDensity α β y)
      (betaDiffusionDrift α β x * betaDiffusionDensity α β x) x := by
  let B : ℝ := ProbabilityTheory.beta (α + 1) (β + 1)
  have heq : (fun y ↦ (1 / 2 : ℝ) * betaDiffusionVolatility y ^ 2 * betaDiffusionDensity α β y)
      =ᶠ[𝓝 x] fun y ↦ B⁻¹ * (y ^ (α + 1) * (1 - y) ^ (β + 1)) := by
    refine eventuallyEq_of_mem (Ioo_mem_nhds hx0 hx1) fun y hy ↦ ?_
    exact half_sq_betaVolatility_mul_density hy.1 hy.2
  have hd := (TauCeti.hasDerivAt_rpow_mul_one_sub_rpow (α + 1) (β + 1)
    (Or.inl hx0.ne') (Or.inl hx1.ne)).const_mul B⁻¹
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have h1x_pow : (1 - x) ^ (β + 1) = (1 - x) * (1 - x) ^ β := by
    conv_rhs => lhs; rw [← Real.rpow_one (1 - x)]
    rw [← Real.rpow_add h1x, add_comm]
  have hx_pow : x ^ (α + 1) = x * x ^ α := by
    conv_rhs => lhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx0, add_comm]
  rw [betaDiffusionDrift_apply, betaDiffusionDensity_of_mem_Ioo hx0 hx1, div_eq_mul_inv,
    show α + 1 - 1 = α by ring, show β + 1 - 1 = β by ring, h1x_pow, hx_pow]
  dsimp only [B]
  ring

/-- For `-1 < α` and `-1 < β`, the Hypergeometric / Beta process is a reversible diffusion on
`(0, 1)`. -/
theorem isReversibleDiffusionOn_betaDiffusion {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    IsReversibleDiffusionOn 0 1 (betaDiffusionDrift α β) betaDiffusionVolatility
      (betaDiffusionDensity α β) := by
  have hπ := isStationaryDensityOn_betaDiffusionDensity hα hβ
  have hint_var : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * betaDiffusionVolatility x ^ 2 *
      betaDiffusionDensity α β x) (openInterval 0 1) := by
    have heq : ∀ x ∈ openInterval 0 1,
        (1 / 2 : ℝ) * betaDiffusionVolatility x ^ 2 * betaDiffusionDensity α β x =
          x * betaDiffusionDensity α β x - x ^ 2 * betaDiffusionDensity α β x := by
      intro x hx; rw [openInterval_zero_one] at hx
      rw [half_sq_betaVolatility hx.1.le hx.2.le]; ring
    exact ((integrableOn_id_mul_density hπ).sub hπ.integrableOn_sq_mul_pi).congr_fun
      (fun x hx ↦ (heq x hx).symm) (measurableSet_openInterval 0 1)
  have hcont_σ : ContinuousOn betaDiffusionVolatility (openInterval 0 1) :=
    (Real.continuous_sqrt.comp (continuous_const.mul
      (continuous_id.mul (continuous_const.sub continuous_id)))).continuousOn
  have hdb : ∀ x ∈ openInterval 0 1, HasDerivAt (fun y ↦ (1 / 2 : ℝ) *
      betaDiffusionVolatility y ^ 2 * betaDiffusionDensity α β y)
      (betaDiffusionDrift α β x * betaDiffusionDensity α β x) x := by
    intro x hx; rw [openInterval_zero_one] at hx
    exact hasDerivAt_betaVarianceMulDensity hx.1 hx.2
  have hlim_right : Tendsto (fun x ↦ (1 / 2 : ℝ) * betaDiffusionVolatility x ^ 2 *
      betaDiffusionDensity α β x) (rightFilter 0) (nhds 0) := by
    rw [rightFilter_zero]
    let B : ℝ := ProbabilityTheory.beta (α + 1) (β + 1)
    have hpow0 : Tendsto (fun x : ℝ ↦ x ^ (α + 1)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ x ^ (α + 1)) 0 :=
        (Real.continuous_rpow_const (by linarith : 0 ≤ α + 1)).continuousAt
      simpa [Real.zero_rpow (by linarith : α + 1 ≠ 0)] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    have hpow1 : Tendsto (fun x : ℝ ↦ (1 - x) ^ (β + 1)) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun x : ℝ ↦ (1 - x) ^ (β + 1)) 0 :=
        (Real.continuous_rpow_const (by linarith : 0 ≤ β + 1)).continuousAt.comp
          (continuous_const.sub continuous_id).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * betaDiffusionVolatility x ^ 2 *
        betaDiffusionDensity α β x) (𝓝[>] 0) (𝓝 (B⁻¹ * (0 * 1))) :=
      ((hpow0.mul hpow1).const_mul B⁻¹).congr'
        (eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) fun x hx ↦
          (half_sq_betaVolatility_mul_density hx.1 hx.2).symm)
    simpa using hlim
  have hlim_left : Tendsto (fun x ↦ (1 / 2 : ℝ) * betaDiffusionVolatility x ^ 2 *
      betaDiffusionDensity α β x) (leftFilter 1) (nhds 0) := by
    rw [leftFilter_one]
    let B : ℝ := ProbabilityTheory.beta (α + 1) (β + 1)
    have hpow0 : Tendsto (fun x : ℝ ↦ x ^ (α + 1)) (𝓝[<] 1) (𝓝 1) := by
      have hc : ContinuousAt (fun x : ℝ ↦ x ^ (α + 1)) 1 :=
        (Real.continuous_rpow_const (by linarith : 0 ≤ α + 1)).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hpow1 : Tendsto (fun x : ℝ ↦ (1 - x) ^ (β + 1)) (𝓝[<] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ (1 - x) ^ (β + 1)) 1 :=
        (Real.continuous_rpow_const (by linarith : 0 ≤ β + 1)).continuousAt.comp
          (continuous_const.sub continuous_id).continuousAt
      simpa [Real.zero_rpow (by linarith : β + 1 ≠ 0)] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * betaDiffusionVolatility x ^ 2 *
        betaDiffusionDensity α β x) (𝓝[<] 1) (𝓝 (B⁻¹ * (1 * 0))) :=
      ((hpow0.mul hpow1).const_mul B⁻¹).congr'
        (eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)) fun x hx ↦
          (half_sq_betaVolatility_mul_density hx.1 hx.2).symm)
    simpa using hlim
  exact ⟨hπ, hcont_σ, hint_var, hdb, hlim_right, hlim_left⟩

/-- Average variance of the Hypergeometric / Beta diffusion process (`-1 < α`, `-1 < β`):
$\frac{1}{2}\widehat{\sigma}^2 =
\frac{(\alpha + 1)(\beta + 1)}{(\alpha + \beta + 3)(\alpha + \beta + 2)}$. -/
theorem averageVariance_betaDiffusion {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    averageVariance 0 1 betaDiffusionVolatility (betaDiffusionDensity α β) =
      (α + 1) * (β + 1) / ((α + β + 3) * (α + β + 2)) := by
  have hπ := isStationaryDensityOn_betaDiffusionDensity hα hβ
  have heq : ∀ x ∈ openInterval 0 1,
      (1 / 2 : ℝ) * betaDiffusionVolatility x ^ 2 * betaDiffusionDensity α β x =
        x * betaDiffusionDensity α β x - x ^ 2 * betaDiffusionDensity α β x := by
    intro x hx; rw [openInterval_zero_one] at hx
    rw [half_sq_betaVolatility hx.1.le hx.2.le]; ring
  rw [averageVariance_def, setIntegral_congr_fun (measurableSet_openInterval 0 1) heq,
    integral_sub (integrableOn_id_mul_density hπ) hπ.integrableOn_sq_mul_pi,
    ← firstMoment_def, ← secondMoment_def]
  have hv := stationaryVariance_betaDiffusionDensity hα hβ
  rw [stationaryVariance_def, firstMoment_betaDiffusionDensity hα hβ] at hv
  have hm₂ : secondMoment 0 1 (betaDiffusionDensity α β) =
      (α + 1) * (β + 1) / ((α + β + 2) ^ 2 * (α + β + 3)) +
        ((α + 1) / (α + β + 2)) ^ 2 := by linarith
  rw [firstMoment_betaDiffusionDensity hα hβ, hm₂]
  have h2 : α + β + 2 ≠ 0 := by linarith
  have h3 : α + β + 3 ≠ 0 := by linarith
  field_simp [h2, h3]
  ring

/-- Optimality of the Hypergeometric / Beta diffusion process (`-1 < α`, `-1 < β`): spectral gap
$\lambda_1^* = \alpha + \beta + 2$, optimal drift
$\mu^*(x) = (\alpha + 1) - (\alpha + \beta + 2)x$, and optimal variance $V^*(x) = x(1 - x)$. -/
theorem betaDiffusion_optimal {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    let σ_hat_sq := 2 * ((α + 1) * (β + 1) / ((α + β + 3) * (α + β + 2)))
    spectralGap 0 1 betaDiffusionVolatility (betaDiffusionDensity α β) = α + β + 2 ∧
      optimalRate 0 1 (betaDiffusionDensity α β) σ_hat_sq = α + β + 2 ∧
      (∀ x ∈ openInterval 0 1, betaDiffusionDrift α β x =
        optimalDrift 0 1 (betaDiffusionDensity α β) σ_hat_sq x) ∧
      (∀ x ∈ openInterval 0 1, (1 / 2 : ℝ) * betaDiffusionVolatility x ^ 2 =
        optimalVarianceFn 0 1 (betaDiffusionDensity α β) σ_hat_sq x) := by
  intro σ_hat_sq
  have hrev := isReversibleDiffusionOn_betaDiffusion hα hβ
  have havg : averageVariance 0 1 betaDiffusionVolatility (betaDiffusionDensity α β) =
      σ_hat_sq / 2 := by
    dsimp only [σ_hat_sq]; rw [averageVariance_betaDiffusion hα hβ]; ring
  have hσ : 0 < σ_hat_sq := by
    dsimp only [σ_hat_sq]
    exact mul_pos two_pos (div_pos (mul_pos (by linarith) (by linarith))
      (mul_pos (by linarith) (by linarith)))
  obtain ⟨_, _, hpt, hgap1, hgap2⟩ := isOptimal_of_linear_drift hrev
    (a := -(α + β + 2)) (b := α + 1) (fun x _ ↦ by rw [betaDiffusionDrift_apply]; ring) havg hσ
  refine ⟨by linarith, by linarith, fun x hx ↦ (hpt x hx).1, fun x hx ↦ (hpt x hx).2⟩

/-- Hypergeometric eigenfunction
$\phi_n(x) = {}_2F_1(-n, n + \alpha + \beta + 1; \alpha + 1; x)$ of the Hypergeometric / Beta
diffusion process. -/
def betaDiffusionEigenfn (n : ℕ) (α β x : ℝ) : ℝ :=
  ₂F₁ (-(n : ℝ)) ((n : ℝ) + α + β + 1) (α + 1) x

/-- Definitional function equality for `betaDiffusionEigenfn`. -/
lemma betaDiffusionEigenfn_def (n : ℕ) (α β : ℝ) :
    betaDiffusionEigenfn n α β =
      fun x ↦ ₂F₁ (-(n : ℝ)) ((n : ℝ) + α + β + 1) (α + 1) x := rfl

/-- Pointwise evaluation of `betaDiffusionEigenfn`. -/
@[simp, grind =] lemma betaDiffusionEigenfn_apply (n : ℕ) (α β x : ℝ) :
    betaDiffusionEigenfn n α β x =
      ₂F₁ (-(n : ℝ)) ((n : ℝ) + α + β + 1) (α + 1) x := rfl

/-- Evaluation at `0`: `betaDiffusionEigenfn n α β 0 = 1`. -/
theorem betaDiffusionEigenfn_eval_zero (n : ℕ) (α β : ℝ) :
    betaDiffusionEigenfn n α β 0 = 1 := by
  rw [betaDiffusionEigenfn_apply, ordinaryHypergeometric_neg_nat_eq_sum, sum_eq_single 0]
  · simp
  · intro r _ hr; simp [zero_pow hr]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h

/-- Global `C^∞` smoothness of `betaDiffusionEigenfn n α β` on `ℝ`. -/
theorem contDiff_betaDiffusionEigenfn (n : ℕ) (α β : ℝ) :
    ContDiff ℝ ⊤ (betaDiffusionEigenfn n α β) :=
  contDiff_ordinaryHypergeometric_neg_nat n ((n : ℝ) + α + β + 1) (α + 1)

/-- Second-order hypergeometric differential equation on `ℝ` (`-1 < α`):
$x(1-x)\phi_n''(x) + [(\alpha+1) - (\alpha+\beta+2)x]\phi_n'(x) +
n(n+\alpha+\beta+1)\phi_n(x) = 0$. -/
theorem betaDiffusionEigenfn_ode (n : ℕ) {α : ℝ} (hα : -1 < α) (β x : ℝ) :
    x * (1 - x) * deriv (deriv (betaDiffusionEigenfn n α β)) x +
      ((α + 1) - (α + β + 2) * x) * deriv (betaDiffusionEigenfn n α β) x +
      (n : ℝ) * ((n : ℝ) + α + β + 1) * betaDiffusionEigenfn n α β x = 0 := by
  have hc : ∀ k < n, (α + 1) + (k : ℝ) ≠ 0 :=
    fun k _ ↦ by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have hode := ordinaryHypergeometric_neg_nat_ode n ((n : ℝ) + α + β + 1) hc x
  have h1 : (-(n : ℝ) + ((n : ℝ) + α + β + 1) + 1) = α + β + 2 := by ring
  simpa [betaDiffusionEigenfn_def, h1] using hode

/-- For `-1 < α` and `-1 < β`, `betaDiffusionEigenfn n α β` is a Sturm–Liouville eigenpair on
`(0, 1)` with eigenvalue `n * (n + α + β + 1)`. -/
theorem isSturmLiouvilleEigenpair_betaDiffusionEigenfn (n : ℕ) {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) :
    IsSturmLiouvilleEigenpair 0 1 betaDiffusionVolatility (betaDiffusionDensity α β)
      ((n : ℝ) * ((n : ℝ) + α + β + 1)) (betaDiffusionEigenfn n α β) := by
  have hπ := isStationaryDensityOn_betaDiffusionDensity hα hβ
  have hrev := isReversibleDiffusionOn_betaDiffusion hα hβ
  have hcd := contDiff_betaDiffusionEigenfn n α β
  have hφ_cont : Continuous (betaDiffusionEigenfn n α β) := hcd.continuous
  have hdφ_cont : Continuous (deriv (betaDiffusionEigenfn n α β)) :=
    hcd.continuous_deriv (by simp)
  have hd1_diff : Differentiable ℝ (deriv (betaDiffusionEigenfn n α β)) := by
    rw [← iteratedDeriv_one]
    exact hcd.differentiable_iteratedDeriv 1 (by norm_cast)
  have hode : ∀ x ∈ openInterval 0 1, HasDerivAt
      (fun y ↦ (1 / 2 : ℝ) * betaDiffusionVolatility y ^ 2 *
        betaDiffusionDensity α β y * deriv (betaDiffusionEigenfn n α β) y)
      (-((n : ℝ) * ((n : ℝ) + α + β + 1)) * betaDiffusionDensity α β x *
        betaDiffusionEigenfn n α β x) x := by
    intro x hx; rw [openInterval_zero_one] at hx
    have hprod :=
      (hasDerivAt_betaVarianceMulDensity (α := α) (β := β) hx.1 hx.2).mul (hd1_diff x).hasDerivAt
    have heq : betaDiffusionDrift α β x * betaDiffusionDensity α β x *
          deriv (betaDiffusionEigenfn n α β) x +
        (1 / 2 : ℝ) * betaDiffusionVolatility x ^ 2 * betaDiffusionDensity α β x *
          deriv (deriv (betaDiffusionEigenfn n α β)) x =
        -((n : ℝ) * ((n : ℝ) + α + β + 1)) * betaDiffusionDensity α β x *
          betaDiffusionEigenfn n α β x := by
      rw [half_sq_betaVolatility hx.1.le hx.2.le, betaDiffusionDrift_apply]
      have hode0 := betaDiffusionEigenfn_ode n hα β x
      linear_combination betaDiffusionDensity α β x * hode0
    rwa [heq] at hprod
  have hint_sq : IntegrableOn (fun x ↦ betaDiffusionDensity α β x *
      betaDiffusionEigenfn n α β x ^ 2) (openInterval 0 1) := by
    have hint := hπ.integrableOn_pi
    rw [openInterval_zero_one] at hint ⊢
    exact integrableOn_mul_of_continuous_Ioo hint (hφ_cont.pow 2)
  have hint_en : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * betaDiffusionVolatility x ^ 2 *
      betaDiffusionDensity α β x * deriv (betaDiffusionEigenfn n α β) x ^ 2)
      (openInterval 0 1) := by
    have hvar := hrev.integrableOn_variance
    rw [openInterval_zero_one] at hvar ⊢
    exact integrableOn_mul_of_continuous_Ioo hvar (hdφ_cont.pow 2)
  have hd_right : Tendsto (deriv (betaDiffusionEigenfn n α β)) (rightFilter 0)
      (nhds (deriv (betaDiffusionEigenfn n α β) 0)) := by
    rw [rightFilter_zero]
    exact (hdφ_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hd_left : Tendsto (deriv (betaDiffusionEigenfn n α β)) (leftFilter 1)
      (nhds (deriv (betaDiffusionEigenfn n α β) 1)) := by
    rw [leftFilter_one]
    exact (hdφ_cont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  have hφ_right : Tendsto (betaDiffusionEigenfn n α β) (rightFilter 0)
      (nhds (betaDiffusionEigenfn n α β 0)) := by
    rw [rightFilter_zero]
    exact (hφ_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hφ_left : Tendsto (betaDiffusionEigenfn n α β) (leftFilter 1)
      (nhds (betaDiffusionEigenfn n α β 1)) := by
    rw [leftFilter_one]
    exact (hφ_cont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  have hJ_right : Tendsto (fun x ↦ (1 / 2 : ℝ) * betaDiffusionVolatility x ^ 2 *
      betaDiffusionDensity α β x * deriv (betaDiffusionEigenfn n α β) x)
      (rightFilter 0) (nhds 0) := by
    simpa using hrev.tendsto_right_zero.mul hd_right
  have hJ_left : Tendsto (fun x ↦ (1 / 2 : ℝ) * betaDiffusionVolatility x ^ 2 *
      betaDiffusionDensity α β x * deriv (betaDiffusionEigenfn n α β) x)
      (leftFilter 1) (nhds 0) := by
    simpa using hrev.tendsto_left_zero.mul hd_left
  refine ⟨fun x _ ↦ (hcd.differentiable (by simp)) x, hode, hJ_right, hJ_left,
    by simpa using hφ_right.mul hJ_right, by simpa using hφ_left.mul hJ_left,
    hint_sq, hint_en, ?_⟩
  by_contra hall; push Not at hall
  have hlim1 : Tendsto (betaDiffusionEigenfn n α β) (𝓝[>] 0) (𝓝 1) := by
    rw [← betaDiffusionEigenfn_eval_zero n α β]
    exact (hφ_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto (betaDiffusionEigenfn n α β) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))
      fun x hx ↦ by rw [← openInterval_zero_one] at hx; exact (hall x hx).symm)
  exact zero_ne_one (tendsto_nhds_unique hlim0 hlim1)

/-- For `-1 < α` and `-1 < β`, `betaDiffusionEigenfn n α β` is a generator eigenpair on `(0, 1)`
with eigenvalue `n * (n + α + β + 1)`. -/
theorem isGeneratorEigenpair_betaDiffusionEigenfn (n : ℕ) {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) :
    IsGeneratorEigenpair 0 1 (betaDiffusionDrift α β) betaDiffusionVolatility
      (betaDiffusionDensity α β) ((n : ℝ) * ((n : ℝ) + α + β + 1))
      (betaDiffusionEigenfn n α β) := by
  refine isGeneratorEigenpair_of_isSturmLiouvilleEigenpair
    (isReversibleDiffusionOn_betaDiffusion hα hβ)
    (isSturmLiouvilleEigenpair_betaDiffusionEigenfn n hα hβ) fun x _ ↦ ?_
  rw [← iteratedDeriv_one]
  exact ((contDiff_betaDiffusionEigenfn n α β).differentiable_iteratedDeriv 1 (by norm_cast)) x

end Row1Beta

/-! ### 2. Row 2: Jacobi Process -/

section Row2Jacobi

/-- Stationary probability density of the Jacobi diffusion process on `(-1, 1)`:
$\pi(x) = \frac{(1-x)^{\alpha}(1+x)^{\beta}}{2^{\alpha+\beta+1} B(\alpha+1, \beta+1)}$. -/
def jacobiDiffusionDensity (α β x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ProbabilityTheory.betaPDFReal (α + 1) (β + 1) ((1 - x) / 2)

/-- Definitional function equality for `jacobiDiffusionDensity`. -/
lemma jacobiDiffusionDensity_def (α β : ℝ) :
    jacobiDiffusionDensity α β =
      fun x ↦ (1 / 2 : ℝ) * ProbabilityTheory.betaPDFReal (α + 1) (β + 1) ((1 - x) / 2) := rfl

/-- Pointwise evaluation of `jacobiDiffusionDensity`. -/
@[simp, grind =] lemma jacobiDiffusionDensity_apply (α β x : ℝ) :
    jacobiDiffusionDensity α β x =
      (1 / 2 : ℝ) * ProbabilityTheory.betaPDFReal (α + 1) (β + 1) ((1 - x) / 2) := rfl

/-- Explicit power formula for `jacobiDiffusionDensity` on `(-1, 1)`. -/
theorem jacobiDiffusionDensity_of_mem_Ioo {α β x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    jacobiDiffusionDensity α β x =
      (1 - x) ^ α * (1 + x) ^ β /
        ((2 : ℝ) ^ (α + β + 1) * ProbabilityTheory.beta (α + 1) (β + 1)) := by
  have hu0 : 0 < (1 - x) / 2 := by linarith
  have hu1 : (1 - x) / 2 < 1 := by linarith
  have h1x : 0 < 1 - x := by linarith
  have hpx : 0 < 1 + x := by linarith
  have hsub : 1 - (1 - x) / 2 = (1 + x) / 2 := by ring
  have h2pow : (2 : ℝ) ^ (α + β + 1) = (2 : ℝ) ^ α * (2 : ℝ) ^ β * 2 := by
    rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one]
  rw [jacobiDiffusionDensity_apply, ← betaDiffusionDensity_apply,
    betaDiffusionDensity_of_mem_Ioo hu0 hu1, hsub, Real.div_rpow h1x.le zero_le_two,
    Real.div_rpow hpx.le zero_le_two, h2pow]
  have h2a : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos two_pos α).ne'
  have h2b : (2 : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos two_pos β).ne'
  field_simp [h2a, h2b]

/-- Vanishing of `jacobiDiffusionDensity` outside `(-1, 1)`. -/
theorem jacobiDiffusionDensity_of_notMem_Ioo {α β x : ℝ} (hx : x ∉ Set.Ioo (-1 : ℝ) 1) :
    jacobiDiffusionDensity α β x = 0 := by
  have hnot : (1 - x) / 2 ∉ Set.Ioo (0 : ℝ) 1 := by
    rintro ⟨h0, h1⟩; exact hx ⟨by linarith, by linarith⟩
  rw [jacobiDiffusionDensity_apply, ProbabilityTheory.betaPDFReal,
    ite_eq_right (mt Set.mem_Ioo.mpr hnot), mul_zero]

private noncomputable def jacobiDiffusionMeasure (α β : ℝ) : Measure ℝ :=
  (ProbabilityTheory.betaMeasure (α + 1) (β + 1)).map (fun u ↦ 1 - 2 * u)

private lemma jacobiDiffusionMeasure_eq_withDensity {α β : ℝ} :
    jacobiDiffusionMeasure α β =
      volume.withDensity (fun x ↦ ENNReal.ofReal (jacobiDiffusionDensity α β x)) := by
  let T : ℝ → ℝ := fun u ↦ 1 - 2 * u
  let S : ℝ → ℝ := fun x ↦ (1 - x) / 2
  have hT_meas : Measurable T := measurable_const.sub (measurable_const_mul 2)
  have hS_meas : Measurable S := (measurable_const.sub measurable_id).div_const 2
  have hST : ∀ x : ℝ, T (S x) = x := fun x ↦ by dsimp [T, S]; ring
  have hvol_scale : volume.map S = ENNReal.ofReal 2 • volume := by
    refine Measure.ext fun t ht ↦ ?_
    have hS_eq : S = (fun y : ℝ ↦ (2⁻¹ : ℝ) * y) ∘ (fun x : ℝ ↦ 1 - x) := by
      ext x; dsimp [S]; ring
    rw [Measure.map_apply hS_meas ht, hS_eq, Set.preimage_comp]
    have ht1 : MeasurableSet ((fun y : ℝ ↦ (2⁻¹ : ℝ) * y) ⁻¹' t) :=
      (measurable_const_mul (2⁻¹ : ℝ)) ht
    have hsub_pres := (Measure.measurePreserving_sub_left volume (1 : ℝ)).measure_preimage
      ht1.nullMeasurableSet
    rw [hsub_pres, Real.volume_preimage_mul_left (by norm_num : (2⁻¹ : ℝ) ≠ 0),
      smul_apply, smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2⁻¹ : ℝ)⁻¹)]
    norm_num
  refine Measure.ext fun s hs ↦ ?_
  rw [jacobiDiffusionMeasure, Measure.map_apply hT_meas hs,
    TauCeti.Probability.betaMeasure_eq_withDensity_ofReal, withDensity_apply _ (hT_meas hs),
    withDensity_apply _ hs]
  let g : ℝ → ℝ≥0∞ := (T ⁻¹' s).indicator (ProbabilityTheory.betaPDF (α + 1) (β + 1))
  have hg_meas : Measurable g :=
    (ProbabilityTheory.measurable_betaPDFReal (α + 1) (β + 1)).ennreal_ofReal.indicator
      (hT_meas hs)
  have hswap : ∫⁻ u, g u = ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ x, g (S x) := by
    have hl := lintegral_map (μ := volume) hg_meas hS_meas
    rw [hvol_scale, lintegral_smul_measure] at hl
    rw [← hl, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.ofReal_one, one_mul]
  have hgx : ∀ x : ℝ, ENNReal.ofReal (1 / 2 : ℝ) * g (S x) =
      s.indicator (fun z ↦ ENNReal.ofReal (jacobiDiffusionDensity α β z)) x := by
    intro x
    by_cases hx : x ∈ s
    · have hSx : S x ∈ T ⁻¹' s := by simp only [Set.mem_preimage, hST, hx]
      simp [g, hx, hSx, ProbabilityTheory.betaPDF, jacobiDiffusionDensity_apply, S]
    · have hSx : S x ∉ T ⁻¹' s := by simp only [Set.mem_preimage, hST, hx, not_false_eq_true]
      simp [g, hx, hSx]
  calc
    ∫⁻ u in T ⁻¹' s, ENNReal.ofReal (ProbabilityTheory.betaPDFReal (α + 1) (β + 1) u)
      = ∫⁻ u, g u := (lintegral_indicator (hT_meas hs) _).symm
    _ = ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ x, g (S x) := hswap
    _ = ∫⁻ x, ENNReal.ofReal (1 / 2 : ℝ) * g (S x) :=
          (lintegral_const_mul _ (hg_meas.comp hS_meas)).symm
    _ = ∫⁻ x, s.indicator (fun z ↦ ENNReal.ofReal (jacobiDiffusionDensity α β z)) x := by
          simp_rw [hgx]
    _ = ∫⁻ x in s, ENNReal.ofReal (jacobiDiffusionDensity α β x) := lintegral_indicator hs _

private lemma jacobi_beta_setup {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    0 < α + 1 ∧ 0 < β + 1 ∧ Measurable (fun u : ℝ ↦ 1 - 2 * u) ∧
      IsProbabilityMeasure (ProbabilityTheory.betaMeasure (α + 1) (β + 1)) := by
  have hα1 : 0 < α + 1 := by linarith
  have hβ1 : 0 < β + 1 := by linarith
  exact ⟨hα1, hβ1, measurable_const.sub (measurable_const_mul 2),
    ProbabilityTheory.isProbabilityMeasureBeta hα1 hβ1⟩

private lemma isStationaryDensityOn_and_measure_jacobi {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    IsStationaryDensityOn (-1) 1 (jacobiDiffusionDensity α β) ∧
      stationaryMeasure (-1) 1 (jacobiDiffusionDensity α β) = jacobiDiffusionMeasure α β := by
  obtain ⟨hα1, hβ1, hT_meas, _⟩ := jacobi_beta_setup hα hβ
  have : IsProbabilityMeasure (jacobiDiffusionMeasure α β) :=
    ⟨by rw [jacobiDiffusionMeasure, Measure.map_apply hT_meas MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hcont : ContinuousOn (jacobiDiffusionDensity α β) (openInterval (-1) 1) := by
    rw [openInterval_neg_one_one]
    have hc : ContinuousOn
        (fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ β /
          ((2 : ℝ) ^ (α + β + 1) * ProbabilityTheory.beta (α + 1) (β + 1)))
        (Set.Ioo (-1) 1) :=
      (((continuous_const.sub continuous_id).continuousOn.rpow_const fun x hx ↦
        Or.inl (sub_pos.mpr (Set.mem_Ioo.mp hx).2).ne').mul
        ((continuous_const.add continuous_id).continuousOn.rpow_const fun x hx ↦
          Or.inl (by linarith [(Set.mem_Ioo.mp hx).1] : 1 + x ≠ 0))).div_const _
    exact hc.congr fun x hx ↦
      jacobiDiffusionDensity_of_mem_Ioo (Set.mem_Ioo.mp hx).1 (Set.mem_Ioo.mp hx).2
  have hpos : ∀ x ∈ openInterval (-1) 1, 0 < jacobiDiffusionDensity α β x := by
    intro x hx; rw [openInterval_neg_one_one] at hx
    rw [jacobiDiffusionDensity_of_mem_Ioo hx.1 hx.2]
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hpx : 0 < 1 + x := by linarith [hx.1]
    have hB : 0 < ProbabilityTheory.beta (α + 1) (β + 1) := ProbabilityTheory.beta_pos hα1 hβ1
    positivity
  have hoff : ∀ x ∉ openInterval (-1) 1, jacobiDiffusionDensity α β x = 0 := by
    intro x hx; rw [openInterval_neg_one_one] at hx
    exact jacobiDiffusionDensity_of_notMem_Ioo hx
  have hmem : MemLp id 2 (jacobiDiffusionMeasure α β) := by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable, jacobiDiffusionMeasure,
      integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable hT_meas.aemeasurable]
    have h0 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (ProbabilityTheory.betaMeasure (α + 1) (β + 1)) :=
      integrable_const 1
    have h1 := TauCeti.Probability.integrable_pow_betaMeasure hα1 hβ1 1
    have h2 := TauCeti.Probability.integrable_pow_betaMeasure hα1 hβ1 2
    have hsum : Integrable (((fun _ : ℝ ↦ (1 : ℝ)) - fun u : ℝ ↦ 4 * u ^ 1) +
        fun u : ℝ ↦ 4 * u ^ 2) (ProbabilityTheory.betaMeasure (α + 1) (β + 1)) :=
      (h0.sub (h1.const_mul 4)).add (h2.const_mul 4)
    refine hsum.congr (ae_of_all _ fun u ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply, pow_one, Function.comp_apply, id_eq]; ring
  have hlt : (-1 : EReal) < (1 : EReal) := by
    rw [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_lt_coe_iff]; norm_num
  exact isStationaryDensityOn_of_withDensity hlt jacobiDiffusionMeasure_eq_withDensity
    hcont hpos hoff hmem

/-- For `-1 < α` and `-1 < β`, `jacobiDiffusionDensity α β` is a stationary probability density on
`(-1, 1)`. -/
theorem isStationaryDensityOn_jacobiDiffusionDensity {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    IsStationaryDensityOn (-1) 1 (jacobiDiffusionDensity α β) :=
  (isStationaryDensityOn_and_measure_jacobi hα hβ).1

/-- For `-1 < α` and `-1 < β`, the stationary measure of `jacobiDiffusionDensity α β` on `(-1, 1)`
equals the pushforward of `betaMeasure (α + 1) (β + 1)` under `u ↦ 1 - 2 * u`. -/
theorem stationaryMeasure_jacobiDiffusionDensity {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    stationaryMeasure (-1) 1 (jacobiDiffusionDensity α β) =
      (ProbabilityTheory.betaMeasure (α + 1) (β + 1)).map (fun u ↦ 1 - 2 * u) :=
  (isStationaryDensityOn_and_measure_jacobi hα hβ).2

/-- First moment of the Jacobi diffusion stationary density (`-1 < α`, `-1 < β`):
`m₁ = (β - α) / (α + β + 2)`. -/
theorem firstMoment_jacobiDiffusionDensity {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    firstMoment (-1) 1 (jacobiDiffusionDensity α β) = (β - α) / (α + β + 2) := by
  obtain ⟨hα1, hβ1, hT_meas, _⟩ := jacobi_beta_setup hα hβ
  obtain ⟨hπ, hμ⟩ := isStationaryDensityOn_and_measure_jacobi hα hβ
  have h1 : Integrable (fun u : ℝ ↦ u) (ProbabilityTheory.betaMeasure (α + 1) (β + 1)) := by
    simpa using TauCeti.Probability.integrable_pow_betaMeasure hα1 hβ1 1
  rw [firstMoment_eq_integral hπ, hμ, jacobiDiffusionMeasure]
  change ∫ x : ℝ, id x ∂(ProbabilityTheory.betaMeasure (α + 1) (β + 1)).map
      (fun u ↦ 1 - 2 * u) = (β - α) / (α + β + 2)
  rw [integral_map hT_meas.aemeasurable measurable_id.aestronglyMeasurable]
  simp only [id_eq]
  rw [integral_sub (integrable_const 1) (h1.const_mul 2), integral_const, smul_eq_mul,
    probReal_univ, one_mul, integral_const_mul,
    TauCeti.Probability.integral_id_betaMeasure hα1 hβ1]
  have h2 : α + β + 2 ≠ 0 := by linarith
  field_simp [h2]; ring

/-- Stationary variance of the Jacobi diffusion stationary density (`-1 < α`, `-1 < β`):
`m₂ - m₁² = 4 * (α + 1) * (β + 1) / ((α + β + 2) ^ 2 * (α + β + 3))`. -/
theorem stationaryVariance_jacobiDiffusionDensity {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    stationaryVariance (-1) 1 (jacobiDiffusionDensity α β) =
      4 * (α + 1) * (β + 1) / ((α + β + 2) ^ 2 * (α + β + 3)) := by
  obtain ⟨hα1, hβ1, hT_meas, _⟩ := jacobi_beta_setup hα hβ
  obtain ⟨hπ, hμ⟩ := isStationaryDensityOn_and_measure_jacobi hα hβ
  have h1 : Integrable (fun u : ℝ ↦ u) (ProbabilityTheory.betaMeasure (α + 1) (β + 1)) := by
    simpa using TauCeti.Probability.integrable_pow_betaMeasure hα1 hβ1 1
  have h2 := TauCeti.Probability.integrable_pow_betaMeasure hα1 hβ1 2
  have hmem : MemLp id 2 (ProbabilityTheory.betaMeasure (α + 1) (β + 1)) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr h2
  have hEu2 : ∫ u : ℝ, u ^ 2 ∂ProbabilityTheory.betaMeasure (α + 1) (β + 1) =
      (α + 1) * (β + 1) / ((α + β + 2) ^ 2 * (α + β + 3)) +
        ((α + 1) / (α + β + 2)) ^ 2 := by
    have hv := TauCeti.Probability.variance_id_betaMeasure hα1 hβ1
    rw [variance_eq_sub hmem] at hv
    simp only [id_eq, Pi.pow_apply] at hv
    rw [TauCeti.Probability.integral_id_betaMeasure hα1 hβ1] at hv
    have hsum2 : α + 1 + (β + 1) = α + β + 2 := by ring
    have hsum3 : α + 1 + (β + 1) + 1 = α + β + 3 := by ring
    rw [hsum3, hsum2] at hv
    linarith
  have hm₂ : secondMoment (-1) 1 (jacobiDiffusionDensity α β) =
      4 * (α + 1) * (β + 1) / ((α + β + 2) ^ 2 * (α + β + 3)) +
        ((β - α) / (α + β + 2)) ^ 2 := by
    rw [secondMoment_eq_integral hπ, hμ, jacobiDiffusionMeasure]
    change ∫ x : ℝ, id x ^ 2 ∂(ProbabilityTheory.betaMeasure (α + 1) (β + 1)).map
        (fun u ↦ 1 - 2 * u) = _
    rw [integral_map hT_meas.aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable]
    simp only [id_eq]
    have hfun : (fun u : ℝ ↦ (1 - 2 * u) ^ 2) = fun u ↦ (1 - 4 * u) + 4 * u ^ 2 := by
      ext u; ring
    have h14 : Integrable (fun u : ℝ ↦ 1 - 4 * u)
        (ProbabilityTheory.betaMeasure (α + 1) (β + 1)) :=
      (integrable_const 1).sub (h1.const_mul 4)
    rw [hfun, integral_add h14 (h2.const_mul 4),
      integral_sub (integrable_const 1) (h1.const_mul 4), integral_const, smul_eq_mul,
      probReal_univ, one_mul, integral_const_mul, integral_const_mul,
      show (∫ u : ℝ, u ∂ProbabilityTheory.betaMeasure (α + 1) (β + 1)) =
        (α + 1) / (α + β + 2) by
        convert TauCeti.Probability.integral_id_betaMeasure hα1 hβ1 using 2; ring,
      hEu2]
    have hc2 : α + β + 2 ≠ 0 := by linarith
    have hc3 : α + β + 3 ≠ 0 := by linarith
    field_simp [hc2, hc3]; ring
  rw [stationaryVariance_def, hm₂, firstMoment_jacobiDiffusionDensity hα hβ]
  ring

/-- Drift coefficient $\mu(x) = (\beta - \alpha) - (\alpha + \beta + 2)x$ of the Jacobi
diffusion process. -/
def jacobiDiffusionDrift (α β x : ℝ) : ℝ :=
  (β - α) - (α + β + 2) * x

/-- Definitional function equality for `jacobiDiffusionDrift`. -/
lemma jacobiDiffusionDrift_def (α β : ℝ) :
    jacobiDiffusionDrift α β = fun x ↦ (β - α) - (α + β + 2) * x := rfl

/-- Pointwise evaluation of `jacobiDiffusionDrift`. -/
@[simp, grind =] lemma jacobiDiffusionDrift_apply (α β x : ℝ) :
    jacobiDiffusionDrift α β x = (β - α) - (α + β + 2) * x := rfl

/-- Volatility coefficient $\sigma(x) = \sqrt{2(1 - x^2)}$ of the Jacobi diffusion process. -/
def jacobiDiffusionVolatility (x : ℝ) : ℝ :=
  Real.sqrt (2 * (1 - x ^ 2))

/-- Definitional function equality for `jacobiDiffusionVolatility`. -/
lemma jacobiDiffusionVolatility_def :
    jacobiDiffusionVolatility = fun x ↦ Real.sqrt (2 * (1 - x ^ 2)) := rfl

/-- Pointwise evaluation of `jacobiDiffusionVolatility`. -/
@[simp, grind =] lemma jacobiDiffusionVolatility_apply (x : ℝ) :
    jacobiDiffusionVolatility x = Real.sqrt (2 * (1 - x ^ 2)) := rfl

private lemma half_sq_jacobiVolatility {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    (1 / 2 : ℝ) * jacobiDiffusionVolatility x ^ 2 = 1 - x ^ 2 := by
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith
  rw [jacobiDiffusionVolatility_apply, Real.sq_sqrt (by positivity)]; ring

private lemma half_sq_jacobiVolatility_mul_density {α β x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    (1 / 2 : ℝ) * jacobiDiffusionVolatility x ^ 2 * jacobiDiffusionDensity α β x =
      ((2 : ℝ) ^ (α + β + 1) * ProbabilityTheory.beta (α + 1) (β + 1))⁻¹ *
        ((1 - x) ^ (α + 1) * (1 + x) ^ (β + 1)) := by
  have h1x : 0 < 1 - x := by linarith
  have hpx : 0 < 1 + x := by linarith
  rw [half_sq_jacobiVolatility hx1.le hx2.le, jacobiDiffusionDensity_of_mem_Ioo hx1 hx2,
    div_eq_mul_inv]
  have ha : (1 - x) * (1 - x) ^ α = (1 - x) ^ (α + 1) := by
    conv_lhs => lhs; rw [← Real.rpow_one (1 - x)]
    rw [← Real.rpow_add h1x, show 1 + α = α + 1 by ring]
  have hb : (1 + x) * (1 + x) ^ β = (1 + x) ^ (β + 1) := by
    conv_lhs => lhs; rw [← Real.rpow_one (1 + x)]
    rw [← Real.rpow_add hpx, show 1 + β = β + 1 by ring]
  calc
    (1 - x ^ 2) * ((1 - x) ^ α * (1 + x) ^ β *
        ((2 : ℝ) ^ (α + β + 1) * ProbabilityTheory.beta (α + 1) (β + 1))⁻¹)
      = ((2 : ℝ) ^ (α + β + 1) * ProbabilityTheory.beta (α + 1) (β + 1))⁻¹ *
          (((1 - x) * (1 - x) ^ α) * ((1 + x) * (1 + x) ^ β)) := by ring
    _ = ((2 : ℝ) ^ (α + β + 1) * ProbabilityTheory.beta (α + 1) (β + 1))⁻¹ *
          ((1 - x) ^ (α + 1) * (1 + x) ^ (β + 1)) := by rw [ha, hb]

private lemma hasDerivAt_jacobiVarianceMulDensity {α β x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    HasDerivAt (fun y ↦ (1 / 2 : ℝ) * jacobiDiffusionVolatility y ^ 2 *
        jacobiDiffusionDensity α β y)
      (jacobiDiffusionDrift α β x * jacobiDiffusionDensity α β x) x := by
  let C₀ : ℝ := (2 : ℝ) ^ (α + β + 1) * ProbabilityTheory.beta (α + 1) (β + 1)
  have heq : (fun y ↦ (1 / 2 : ℝ) * jacobiDiffusionVolatility y ^ 2 *
        jacobiDiffusionDensity α β y) =ᶠ[𝓝 x]
      fun y ↦ C₀⁻¹ * ((1 - y) ^ (α + 1) * (1 + y) ^ (β + 1)) :=
    eventuallyEq_of_mem (Ioo_mem_nhds hx1 hx2) fun y hy ↦
      half_sq_jacobiVolatility_mul_density hy.1 hy.2
  have h1x : 0 < 1 - x := by linarith
  have hpx : 0 < 1 + x := by linarith
  have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hadd : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add (1 : ℝ)
  have hd1 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ (α + 1))
      ((α + 1) * (1 - x) ^ (α + 1 - 1) * -1) x :=
    (Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl h1x.ne')).comp x hsub
  have hd2 : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ (β + 1))
      ((β + 1) * (1 + x) ^ (β + 1 - 1) * 1) x :=
    (Real.hasDerivAt_rpow_const (p := β + 1) (Or.inl hpx.ne')).comp x hadd
  have hd := (hd1.mul hd2).const_mul C₀⁻¹
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  have ha : (1 - x) ^ (α + 1) = (1 - x) * (1 - x) ^ α := by
    conv_rhs => lhs; rw [← Real.rpow_one (1 - x)]
    rw [← Real.rpow_add h1x, show α + 1 = 1 + α by ring]
  have hb : (1 + x) ^ (β + 1) = (1 + x) * (1 + x) ^ β := by
    conv_rhs => lhs; rw [← Real.rpow_one (1 + x)]
    rw [← Real.rpow_add hpx, show β + 1 = 1 + β by ring]
  rw [jacobiDiffusionDrift_apply, jacobiDiffusionDensity_of_mem_Ioo hx1 hx2, div_eq_mul_inv,
    show α + 1 - 1 = α by ring, show β + 1 - 1 = β by ring, ha, hb]
  dsimp only [C₀]; ring

/-- For `-1 < α` and `-1 < β`, the Jacobi process is a reversible diffusion on `(-1, 1)`. -/
theorem isReversibleDiffusionOn_jacobiDiffusion {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    IsReversibleDiffusionOn (-1) 1 (jacobiDiffusionDrift α β) jacobiDiffusionVolatility
      (jacobiDiffusionDensity α β) := by
  have hπ := isStationaryDensityOn_jacobiDiffusionDensity hα hβ
  have hint_var : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * jacobiDiffusionVolatility x ^ 2 *
      jacobiDiffusionDensity α β x) (openInterval (-1) 1) := by
    have heq : ∀ x ∈ openInterval (-1) 1,
        (1 / 2 : ℝ) * jacobiDiffusionVolatility x ^ 2 * jacobiDiffusionDensity α β x =
          jacobiDiffusionDensity α β x - x ^ 2 * jacobiDiffusionDensity α β x := by
      intro x hx; rw [openInterval_neg_one_one] at hx
      rw [half_sq_jacobiVolatility hx.1.le hx.2.le]; ring
    exact (hπ.integrableOn_pi.sub hπ.integrableOn_sq_mul_pi).congr_fun
      (fun x hx ↦ (heq x hx).symm) (measurableSet_openInterval (-1) 1)
  have hcont_σ : ContinuousOn jacobiDiffusionVolatility (openInterval (-1) 1) :=
    (Real.continuous_sqrt.comp (continuous_const.mul
      (continuous_const.sub (continuous_pow 2)))).continuousOn
  have hdb : ∀ x ∈ openInterval (-1) 1, HasDerivAt (fun y ↦ (1 / 2 : ℝ) *
      jacobiDiffusionVolatility y ^ 2 * jacobiDiffusionDensity α β y)
      (jacobiDiffusionDrift α β x * jacobiDiffusionDensity α β x) x := by
    intro x hx; rw [openInterval_neg_one_one] at hx
    exact hasDerivAt_jacobiVarianceMulDensity hx.1 hx.2
  let C₀ : ℝ := (2 : ℝ) ^ (α + β + 1) * ProbabilityTheory.beta (α + 1) (β + 1)
  have hlim_right : Tendsto (fun x ↦ (1 / 2 : ℝ) * jacobiDiffusionVolatility x ^ 2 *
      jacobiDiffusionDensity α β x) (rightFilter (-1)) (nhds 0) := by
    rw [rightFilter_neg_one]
    have hpow1 : Tendsto (fun x : ℝ ↦ (1 - x) ^ (α + 1)) (𝓝[>] (-1))
        (nhds ((2 : ℝ) ^ (α + 1))) := by
      have hc : ContinuousAt (fun x : ℝ ↦ (1 - x) ^ (α + 1)) (-1) :=
        (Real.continuous_rpow_const (by linarith : 0 ≤ α + 1)).continuousAt.comp
          (continuous_const.sub continuous_id).continuousAt
      simpa [show (1 : ℝ) - (-1) = 2 by norm_num] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hpow2 : Tendsto (fun x : ℝ ↦ (1 + x) ^ (β + 1)) (𝓝[>] (-1)) (nhds 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ (1 + x) ^ (β + 1)) (-1) :=
        (Real.continuous_rpow_const (by linarith : 0 ≤ β + 1)).continuousAt.comp
          (continuous_const.add continuous_id).continuousAt
      simpa [show (1 : ℝ) + (-1) = 0 by norm_num, Real.zero_rpow (by linarith : β + 1 ≠ 0)] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * jacobiDiffusionVolatility x ^ 2 *
        jacobiDiffusionDensity α β x) (𝓝[>] (-1)) (𝓝 (C₀⁻¹ * ((2 : ℝ) ^ (α + 1) * 0))) :=
      ((hpow1.mul hpow2).const_mul C₀⁻¹).congr'
        (eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)) fun x hx ↦
          (half_sq_jacobiVolatility_mul_density hx.1 hx.2).symm)
    simpa using hlim
  have hlim_left : Tendsto (fun x ↦ (1 / 2 : ℝ) * jacobiDiffusionVolatility x ^ 2 *
      jacobiDiffusionDensity α β x) (leftFilter 1) (nhds 0) := by
    rw [leftFilter_one]
    have hpow1 : Tendsto (fun x : ℝ ↦ (1 - x) ^ (α + 1)) (𝓝[<] 1) (nhds 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ (1 - x) ^ (α + 1)) 1 :=
        (Real.continuous_rpow_const (by linarith : 0 ≤ α + 1)).continuousAt.comp
          (continuous_const.sub continuous_id).continuousAt
      simpa [Real.zero_rpow (by linarith : α + 1 ≠ 0)] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    have hpow2 : Tendsto (fun x : ℝ ↦ (1 + x) ^ (β + 1)) (𝓝[<] 1)
        (nhds ((2 : ℝ) ^ (β + 1))) := by
      have hc : ContinuousAt (fun x : ℝ ↦ (1 + x) ^ (β + 1)) 1 :=
        (Real.continuous_rpow_const (by linarith : 0 ≤ β + 1)).continuousAt.comp
          (continuous_const.add continuous_id).continuousAt
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * jacobiDiffusionVolatility x ^ 2 *
        jacobiDiffusionDensity α β x) (𝓝[<] 1) (𝓝 (C₀⁻¹ * (0 * (2 : ℝ) ^ (β + 1)))) :=
      ((hpow1.mul hpow2).const_mul C₀⁻¹).congr'
        (eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)) fun x hx ↦
          (half_sq_jacobiVolatility_mul_density hx.1 hx.2).symm)
    simpa using hlim
  exact ⟨hπ, hcont_σ, hint_var, hdb, hlim_right, hlim_left⟩

/-- Average variance of the Jacobi diffusion process (`-1 < α`, `-1 < β`):
$\frac{1}{2}\widehat{\sigma}^2 = \frac{4(\alpha+1)(\beta+1)}{(\alpha+\beta+3)(\alpha+\beta+2)}$. -/
theorem averageVariance_jacobiDiffusion {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    averageVariance (-1) 1 jacobiDiffusionVolatility (jacobiDiffusionDensity α β) =
      4 * (α + 1) * (β + 1) / ((α + β + 3) * (α + β + 2)) := by
  have hπ := isStationaryDensityOn_jacobiDiffusionDensity hα hβ
  have heq : ∀ x ∈ openInterval (-1) 1,
      (1 / 2 : ℝ) * jacobiDiffusionVolatility x ^ 2 * jacobiDiffusionDensity α β x =
        jacobiDiffusionDensity α β x - x ^ 2 * jacobiDiffusionDensity α β x := by
    intro x hx; rw [openInterval_neg_one_one] at hx
    rw [half_sq_jacobiVolatility hx.1.le hx.2.le]; ring
  rw [averageVariance_def, setIntegral_congr_fun (measurableSet_openInterval (-1) 1) heq,
    integral_sub hπ.integrableOn_pi hπ.integrableOn_sq_mul_pi, hπ.integral_eq_one,
    ← secondMoment_def]
  have hv := stationaryVariance_jacobiDiffusionDensity hα hβ
  rw [stationaryVariance_def, firstMoment_jacobiDiffusionDensity hα hβ] at hv
  have hm₂ : secondMoment (-1) 1 (jacobiDiffusionDensity α β) =
      4 * (α + 1) * (β + 1) / ((α + β + 2) ^ 2 * (α + β + 3)) +
        ((β - α) / (α + β + 2)) ^ 2 := by linarith
  rw [hm₂]
  have h2 : α + β + 2 ≠ 0 := by linarith
  have h3 : α + β + 3 ≠ 0 := by linarith
  field_simp [h2, h3]
  ring

/-- Optimality of the Jacobi diffusion process (`-1 < α`, `-1 < β`): spectral gap
$\lambda_1^* = \alpha + \beta + 2$, optimal drift
$\mu^*(x) = (\beta - \alpha) - (\alpha + \beta + 2)x$, and optimal variance
$V^*(x) = 1 - x^2$. -/
theorem jacobiDiffusion_optimal {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    let σ_hat_sq := 2 * (4 * (α + 1) * (β + 1) / ((α + β + 3) * (α + β + 2)))
    spectralGap (-1) 1 jacobiDiffusionVolatility (jacobiDiffusionDensity α β) = α + β + 2 ∧
      optimalRate (-1) 1 (jacobiDiffusionDensity α β) σ_hat_sq = α + β + 2 ∧
      (∀ x ∈ openInterval (-1) 1, jacobiDiffusionDrift α β x =
        optimalDrift (-1) 1 (jacobiDiffusionDensity α β) σ_hat_sq x) ∧
      (∀ x ∈ openInterval (-1) 1, (1 / 2 : ℝ) * jacobiDiffusionVolatility x ^ 2 =
        optimalVarianceFn (-1) 1 (jacobiDiffusionDensity α β) σ_hat_sq x) := by
  intro σ_hat_sq
  have hrev := isReversibleDiffusionOn_jacobiDiffusion hα hβ
  have havg : averageVariance (-1) 1 jacobiDiffusionVolatility (jacobiDiffusionDensity α β) =
      σ_hat_sq / 2 := by
    dsimp only [σ_hat_sq]; rw [averageVariance_jacobiDiffusion hα hβ]; ring
  have hσ : 0 < σ_hat_sq := by
    dsimp only [σ_hat_sq]
    have hnum : 0 < 4 * (α + 1) * (β + 1) := by nlinarith
    exact mul_pos two_pos (div_pos hnum (mul_pos (by linarith) (by linarith)))
  obtain ⟨_, _, hpt, hgap1, hgap2⟩ := isOptimal_of_linear_drift hrev
    (a := -(α + β + 2)) (b := β - α) (fun x _ ↦ by rw [jacobiDiffusionDrift_apply]; ring) havg hσ
  refine ⟨by linarith, by linarith, fun x hx ↦ (hpt x hx).1, fun x hx ↦ (hpt x hx).2⟩

/-- Hypergeometric Jacobi eigenfunction
$\phi_n(x) = {}_2F_1(-n, n + \alpha + \beta + 1; \alpha + 1; \frac{1 - x}{2})$. -/
def jacobiDiffusionEigenfn (n : ℕ) (α β x : ℝ) : ℝ :=
  ₂F₁ (-(n : ℝ)) ((n : ℝ) + α + β + 1) (α + 1) ((1 - x) / 2)

/-- Definitional function equality for `jacobiDiffusionEigenfn`. -/
lemma jacobiDiffusionEigenfn_def (n : ℕ) (α β : ℝ) :
    jacobiDiffusionEigenfn n α β =
      fun x ↦ ₂F₁ (-(n : ℝ)) ((n : ℝ) + α + β + 1) (α + 1) ((1 - x) / 2) := rfl

/-- Pointwise evaluation of `jacobiDiffusionEigenfn`. -/
@[simp, grind =] lemma jacobiDiffusionEigenfn_apply (n : ℕ) (α β x : ℝ) :
    jacobiDiffusionEigenfn n α β x =
      ₂F₁ (-(n : ℝ)) ((n : ℝ) + α + β + 1) (α + 1) ((1 - x) / 2) := rfl

/-- Classical Jacobi polynomial normalization
$P_n^{(\alpha,\beta)}(x) = \frac{(\alpha+1)_n}{n!}\,
{}_2F_1(-n, n+\alpha+\beta+1; \alpha+1; \frac{1-x}{2})$. -/
def jacobiPoly (n : ℕ) (α β x : ℝ) : ℝ :=
  ((ascPochhammer ℝ n).eval (α + 1) / (n ! : ℝ)) * jacobiDiffusionEigenfn n α β x

/-- Definitional function equality for `jacobiPoly`. -/
lemma jacobiPoly_def (n : ℕ) (α β : ℝ) :
    jacobiPoly n α β = fun x ↦
      ((ascPochhammer ℝ n).eval (α + 1) / (n ! : ℝ)) * jacobiDiffusionEigenfn n α β x := rfl

/-- Pointwise evaluation of `jacobiPoly`. -/
@[simp, grind =] lemma jacobiPoly_apply (n : ℕ) (α β x : ℝ) :
    jacobiPoly n α β x =
      ((ascPochhammer ℝ n).eval (α + 1) / (n ! : ℝ)) * jacobiDiffusionEigenfn n α β x := rfl

/-- Evaluation at `1`: `jacobiDiffusionEigenfn n α β 1 = 1`. -/
theorem jacobiDiffusionEigenfn_eval_one (n : ℕ) (α β : ℝ) :
    jacobiDiffusionEigenfn n α β 1 = 1 := by
  rw [jacobiDiffusionEigenfn_apply, sub_self, zero_div, ordinaryHypergeometric_neg_nat_eq_sum,
    sum_eq_single 0]
  · simp
  · intro r _ hr; simp [zero_pow hr]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h

/-- Evaluation of `jacobiPoly` at `1`: `P_n^{(\alpha,\beta)}(1) = (\alpha+1)_n / n!`. -/
theorem jacobiPoly_eval_one (n : ℕ) (α β : ℝ) :
    jacobiPoly n α β 1 = (ascPochhammer ℝ n).eval (α + 1) / (n ! : ℝ) := by
  rw [jacobiPoly_apply, jacobiDiffusionEigenfn_eval_one, mul_one]

/-- Global `C^∞` smoothness of `jacobiDiffusionEigenfn n α β` on `ℝ`. -/
theorem contDiff_jacobiDiffusionEigenfn (n : ℕ) (α β : ℝ) :
    ContDiff ℝ ⊤ (jacobiDiffusionEigenfn n α β) := by
  have hfn : jacobiDiffusionEigenfn n α β =
      (fun u : ℝ ↦ ₂F₁ (-(n : ℝ)) ((n : ℝ) + α + β + 1) (α + 1) u) ∘
        fun x : ℝ ↦ (1 - x) / 2 := rfl
  rw [hfn]
  exact (contDiff_ordinaryHypergeometric_neg_nat n ((n : ℝ) + α + β + 1) (α + 1)).comp
    ((contDiff_const.sub contDiff_id).div_const 2)

/-- Global `C^∞` smoothness of `jacobiPoly n α β` on `ℝ`. -/
theorem contDiff_jacobiPoly (n : ℕ) (α β : ℝ) :
    ContDiff ℝ ⊤ (jacobiPoly n α β) :=
  contDiff_const.mul (contDiff_jacobiDiffusionEigenfn n α β)

/-- Second-order Jacobi differential equation on `ℝ` (`-1 < α`):
$(1-x^2)\phi_n''(x) + [(\beta-\alpha) - (\alpha+\beta+2)x]\phi_n'(x) +
n(n+\alpha+\beta+1)\phi_n(x) = 0$. -/
theorem jacobiDiffusionEigenfn_ode (n : ℕ) {α : ℝ} (hα : -1 < α) (β x : ℝ) :
    (1 - x ^ 2) * deriv (deriv (jacobiDiffusionEigenfn n α β)) x +
      ((β - α) - (α + β + 2) * x) * deriv (jacobiDiffusionEigenfn n α β) x +
      (n : ℝ) * ((n : ℝ) + α + β + 1) * jacobiDiffusionEigenfn n α β x = 0 := by
  have hc : ∀ k < n, (α + 1) + (k : ℝ) ≠ 0 :=
    fun k _ ↦ by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have hq : (-1 / 2 : ℝ) ≠ 0 := by norm_num
  have hode := ordinaryHypergeometric_neg_nat_comp_ode n ((n : ℝ) + α + β + 1) hc (1 / 2) hq x
  have hfn : (fun z : ℝ ↦ ₂F₁ (-(n : ℝ)) ((n : ℝ) + α + β + 1) (α + 1)
      (1 / 2 + (-1 / 2) * z)) = jacobiDiffusionEigenfn n α β := by
    ext z; rw [jacobiDiffusionEigenfn_apply]; congr 1; ring
  rw [hfn] at hode
  have h1 : (1 / 2 + (-1 / 2 : ℝ) * x) * (1 - (1 / 2 + (-1 / 2 : ℝ) * x)) / (-1 / 2 : ℝ) ^ 2 =
      1 - x ^ 2 := by ring
  have h2 : (α + 1 - (-(n : ℝ) + ((n : ℝ) + α + β + 1) + 1) * (1 / 2 + (-1 / 2 : ℝ) * x)) /
      (-1 / 2 : ℝ) = (β - α) - (α + β + 2) * x := by ring
  have h3 : (1 / 2 : ℝ) + (-1 / 2) * x = (1 - x) / 2 := by ring
  rw [h1, h2, h3] at hode
  simpa [jacobiDiffusionEigenfn_apply] using hode

/-- Second-order Jacobi differential equation on `ℝ` (`-1 < α`) for `jacobiPoly n α β`. -/
theorem jacobiPoly_ode (n : ℕ) {α : ℝ} (hα : -1 < α) (β x : ℝ) :
    (1 - x ^ 2) * deriv (deriv (jacobiPoly n α β)) x +
      ((β - α) - (α + β + 2) * x) * deriv (jacobiPoly n α β) x +
      (n : ℝ) * ((n : ℝ) + α + β + 1) * jacobiPoly n α β x = 0 := by
  set c : ℝ := (ascPochhammer ℝ n).eval (α + 1) / (n ! : ℝ)
  have hfn : jacobiPoly n α β = fun z ↦ c * jacobiDiffusionEigenfn n α β z := rfl
  have hd1 : deriv (jacobiPoly n α β) = fun z ↦ c * deriv (jacobiDiffusionEigenfn n α β) z := by
    ext z; rw [hfn]; exact deriv_const_mul c
      (((contDiff_jacobiDiffusionEigenfn n α β).differentiable (by simp)) z)
  have hd2 : deriv (deriv (jacobiPoly n α β)) x =
      c * deriv (deriv (jacobiDiffusionEigenfn n α β)) x := by
    rw [hd1]
    have hd1_diff : DifferentiableAt ℝ (deriv (jacobiDiffusionEigenfn n α β)) x := by
      rw [← iteratedDeriv_one]
      exact ((contDiff_jacobiDiffusionEigenfn n α β).differentiable_iteratedDeriv 1
        (by norm_cast)) x
    exact deriv_const_mul c hd1_diff
  rw [hd2, hd1, jacobiPoly_apply]
  have hode := jacobiDiffusionEigenfn_ode n hα β x
  linear_combination c * hode

/-- For `-1 < α` and `-1 < β`, `jacobiDiffusionEigenfn n α β` is a Sturm–Liouville eigenpair on
`(-1, 1)` with eigenvalue `n * (n + α + β + 1)`. -/
theorem isSturmLiouvilleEigenpair_jacobiDiffusionEigenfn (n : ℕ) {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) :
    IsSturmLiouvilleEigenpair (-1) 1 jacobiDiffusionVolatility (jacobiDiffusionDensity α β)
      ((n : ℝ) * ((n : ℝ) + α + β + 1)) (jacobiDiffusionEigenfn n α β) := by
  have hπ := isStationaryDensityOn_jacobiDiffusionDensity hα hβ
  have hrev := isReversibleDiffusionOn_jacobiDiffusion hα hβ
  have hcd := contDiff_jacobiDiffusionEigenfn n α β
  have hφ_cont : Continuous (jacobiDiffusionEigenfn n α β) := hcd.continuous
  have hdφ_cont : Continuous (deriv (jacobiDiffusionEigenfn n α β)) :=
    hcd.continuous_deriv (by simp)
  have hd1_diff : Differentiable ℝ (deriv (jacobiDiffusionEigenfn n α β)) := by
    rw [← iteratedDeriv_one]
    exact hcd.differentiable_iteratedDeriv 1 (by norm_cast)
  have hode : ∀ x ∈ openInterval (-1) 1, HasDerivAt
      (fun y ↦ (1 / 2 : ℝ) * jacobiDiffusionVolatility y ^ 2 *
        jacobiDiffusionDensity α β y * deriv (jacobiDiffusionEigenfn n α β) y)
      (-((n : ℝ) * ((n : ℝ) + α + β + 1)) * jacobiDiffusionDensity α β x *
        jacobiDiffusionEigenfn n α β x) x := by
    intro x hx; rw [openInterval_neg_one_one] at hx
    have hprod :=
      (hasDerivAt_jacobiVarianceMulDensity (α := α) (β := β) hx.1 hx.2).mul (hd1_diff x).hasDerivAt
    have heq : jacobiDiffusionDrift α β x * jacobiDiffusionDensity α β x *
          deriv (jacobiDiffusionEigenfn n α β) x +
        (1 / 2 : ℝ) * jacobiDiffusionVolatility x ^ 2 * jacobiDiffusionDensity α β x *
          deriv (deriv (jacobiDiffusionEigenfn n α β)) x =
        -((n : ℝ) * ((n : ℝ) + α + β + 1)) * jacobiDiffusionDensity α β x *
          jacobiDiffusionEigenfn n α β x := by
      rw [half_sq_jacobiVolatility hx.1.le hx.2.le, jacobiDiffusionDrift_apply]
      have hode0 := jacobiDiffusionEigenfn_ode n hα β x
      linear_combination jacobiDiffusionDensity α β x * hode0
    rwa [heq] at hprod
  have hint_sq : IntegrableOn (fun x ↦ jacobiDiffusionDensity α β x *
      jacobiDiffusionEigenfn n α β x ^ 2) (openInterval (-1) 1) := by
    have hint := hπ.integrableOn_pi
    rw [openInterval_neg_one_one] at hint ⊢
    exact integrableOn_mul_of_continuous_Ioo hint (hφ_cont.pow 2)
  have hint_en : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * jacobiDiffusionVolatility x ^ 2 *
      jacobiDiffusionDensity α β x * deriv (jacobiDiffusionEigenfn n α β) x ^ 2)
      (openInterval (-1) 1) := by
    have hvar := hrev.integrableOn_variance
    rw [openInterval_neg_one_one] at hvar ⊢
    exact integrableOn_mul_of_continuous_Ioo hvar (hdφ_cont.pow 2)
  have hd_right : Tendsto (deriv (jacobiDiffusionEigenfn n α β)) (rightFilter (-1))
      (nhds (deriv (jacobiDiffusionEigenfn n α β) (-1))) := by
    rw [rightFilter_neg_one]
    exact (hdφ_cont.continuousAt (x := -1)).tendsto.mono_left nhdsWithin_le_nhds
  have hd_left : Tendsto (deriv (jacobiDiffusionEigenfn n α β)) (leftFilter 1)
      (nhds (deriv (jacobiDiffusionEigenfn n α β) 1)) := by
    rw [leftFilter_one]
    exact (hdφ_cont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  have hφ_right : Tendsto (jacobiDiffusionEigenfn n α β) (rightFilter (-1))
      (nhds (jacobiDiffusionEigenfn n α β (-1))) := by
    rw [rightFilter_neg_one]
    exact (hφ_cont.continuousAt (x := -1)).tendsto.mono_left nhdsWithin_le_nhds
  have hφ_left : Tendsto (jacobiDiffusionEigenfn n α β) (leftFilter 1)
      (nhds (jacobiDiffusionEigenfn n α β 1)) := by
    rw [leftFilter_one]
    exact (hφ_cont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  have hJ_right : Tendsto (fun x ↦ (1 / 2 : ℝ) * jacobiDiffusionVolatility x ^ 2 *
      jacobiDiffusionDensity α β x * deriv (jacobiDiffusionEigenfn n α β) x)
      (rightFilter (-1)) (nhds 0) := by
    simpa using hrev.tendsto_right_zero.mul hd_right
  have hJ_left : Tendsto (fun x ↦ (1 / 2 : ℝ) * jacobiDiffusionVolatility x ^ 2 *
      jacobiDiffusionDensity α β x * deriv (jacobiDiffusionEigenfn n α β) x)
      (leftFilter 1) (nhds 0) := by
    simpa using hrev.tendsto_left_zero.mul hd_left
  refine ⟨fun x _ ↦ (hcd.differentiable (by simp)) x, hode, hJ_right, hJ_left,
    by simpa using hφ_right.mul hJ_right, by simpa using hφ_left.mul hJ_left,
    hint_sq, hint_en, ?_⟩
  by_contra hall; push Not at hall
  have hlim1 : Tendsto (jacobiDiffusionEigenfn n α β) (𝓝[<] 1) (𝓝 1) := by
    have hc := (hφ_cont.continuousAt (x := 1)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
    rwa [jacobiDiffusionEigenfn_eval_one] at hc
  have hlim0 : Tendsto (jacobiDiffusionEigenfn n α β) (𝓝[<] 1) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1))
      fun x hx ↦ by rw [← openInterval_neg_one_one] at hx; exact (hall x hx).symm)
  exact zero_ne_one (tendsto_nhds_unique hlim0 hlim1)

/-- For `-1 < α` and `-1 < β`, `jacobiDiffusionEigenfn n α β` is a generator eigenpair on
`(-1, 1)` with eigenvalue `n * (n + α + β + 1)`. -/
theorem isGeneratorEigenpair_jacobiDiffusionEigenfn (n : ℕ) {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) :
    IsGeneratorEigenpair (-1) 1 (jacobiDiffusionDrift α β) jacobiDiffusionVolatility
      (jacobiDiffusionDensity α β) ((n : ℝ) * ((n : ℝ) + α + β + 1))
      (jacobiDiffusionEigenfn n α β) := by
  refine isGeneratorEigenpair_of_isSturmLiouvilleEigenpair
    (isReversibleDiffusionOn_jacobiDiffusion hα hβ)
    (isSturmLiouvilleEigenpair_jacobiDiffusionEigenfn n hα hβ) fun x _ ↦ ?_
  rw [← iteratedDeriv_one]
  exact ((contDiff_jacobiDiffusionEigenfn n α β).differentiable_iteratedDeriv 1 (by norm_cast)) x

/-- For `-1 < α` and `-1 < β`, `jacobiPoly n α β` is a Sturm–Liouville eigenpair on `(-1, 1)`
with eigenvalue `n * (n + α + β + 1)`. -/
theorem isSturmLiouvilleEigenpair_jacobiPoly (n : ℕ) {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) :
    IsSturmLiouvilleEigenpair (-1) 1 jacobiDiffusionVolatility (jacobiDiffusionDensity α β)
      ((n : ℝ) * ((n : ℝ) + α + β + 1)) (jacobiPoly n α β) := by
  have heig := isSturmLiouvilleEigenpair_jacobiDiffusionEigenfn n hα hβ
  set c : ℝ := (ascPochhammer ℝ n).eval (α + 1) / (n ! : ℝ)
  have hc_pos : 0 < c :=
    div_pos (ascPochhammer_eval_pos n (by linarith)) (by positivity)
  have hφ_eq : jacobiPoly n α β = fun x ↦ c * jacobiDiffusionEigenfn n α β x := rfl
  have hd_eq : ∀ x : ℝ, deriv (jacobiPoly n α β) x = c * deriv (jacobiDiffusionEigenfn n α β) x :=
    fun x ↦ by
      rw [hφ_eq]; exact deriv_const_mul c
        (((contDiff_jacobiDiffusionEigenfn n α β).differentiable (by simp)) x)
  have hflux_eq : ∀ x : ℝ,
      (1 / 2 : ℝ) * jacobiDiffusionVolatility x ^ 2 * jacobiDiffusionDensity α β x *
        deriv (jacobiPoly n α β) x =
      c * ((1 / 2 : ℝ) * jacobiDiffusionVolatility x ^ 2 * jacobiDiffusionDensity α β x *
        deriv (jacobiDiffusionEigenfn n α β) x) := fun x ↦ by rw [hd_eq x]; ring
  refine ⟨fun x hx ↦ ((heig.differentiableOn_phi x hx).const_mul c), fun x hx ↦ ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · have h := (heig.ode x hx).const_mul c
    simp_rw [← hflux_eq] at h
    refine h.congr_deriv ?_
    rw [jacobiPoly_apply]; ring
  · simp_rw [hflux_eq]; simpa using heig.tendsto_right_zero.const_mul c
  · simp_rw [hflux_eq]; simpa using heig.tendsto_left_zero.const_mul c
  · have hprod_eq : ∀ x : ℝ, jacobiPoly n α β x * ((1 / 2 : ℝ) * jacobiDiffusionVolatility x ^ 2 *
        jacobiDiffusionDensity α β x * deriv (jacobiPoly n α β) x) =
        (c * c) * (jacobiDiffusionEigenfn n α β x * ((1 / 2 : ℝ) *
          jacobiDiffusionVolatility x ^ 2 * jacobiDiffusionDensity α β x *
          deriv (jacobiDiffusionEigenfn n α β) x)) := fun x ↦ by
      rw [jacobiPoly_apply, hd_eq x]; ring
    simp_rw [hprod_eq]; simpa using heig.tendsto_mul_right_zero.const_mul (c * c)
  · have hprod_eq : ∀ x : ℝ, jacobiPoly n α β x * ((1 / 2 : ℝ) * jacobiDiffusionVolatility x ^ 2 *
        jacobiDiffusionDensity α β x * deriv (jacobiPoly n α β) x) =
        (c * c) * (jacobiDiffusionEigenfn n α β x * ((1 / 2 : ℝ) *
          jacobiDiffusionVolatility x ^ 2 * jacobiDiffusionDensity α β x *
          deriv (jacobiDiffusionEigenfn n α β) x)) := fun x ↦ by
      rw [jacobiPoly_apply, hd_eq x]; ring
    simp_rw [hprod_eq]; simpa using heig.tendsto_mul_left_zero.const_mul (c * c)
  · have hsq_eq : (fun x ↦ jacobiDiffusionDensity α β x * jacobiPoly n α β x ^ 2) =
        fun x ↦ c ^ 2 * (jacobiDiffusionDensity α β x * jacobiDiffusionEigenfn n α β x ^ 2) := by
      ext x; rw [jacobiPoly_apply]; ring
    rw [hsq_eq]; exact heig.integrableOn_sq.const_mul (c ^ 2)
  · have hen_eq : (fun x ↦ (1 / 2 : ℝ) * jacobiDiffusionVolatility x ^ 2 *
        jacobiDiffusionDensity α β x * deriv (jacobiPoly n α β) x ^ 2) =
        fun x ↦ c ^ 2 * ((1 / 2 : ℝ) * jacobiDiffusionVolatility x ^ 2 *
          jacobiDiffusionDensity α β x * deriv (jacobiDiffusionEigenfn n α β) x ^ 2) := by
      ext x; rw [hd_eq x]; ring
    rw [hen_eq]; exact heig.integrableOn_energy.const_mul (c ^ 2)
  · obtain ⟨x, hx, hne⟩ := heig.nontrivial
    exact ⟨x, hx, by rw [jacobiPoly_apply]; exact mul_ne_zero hc_pos.ne' hne⟩

/-- For `-1 < α` and `-1 < β`, `jacobiPoly n α β` is a generator eigenpair on `(-1, 1)` with
eigenvalue `n * (n + α + β + 1)`. -/
theorem isGeneratorEigenpair_jacobiPoly (n : ℕ) {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) :
    IsGeneratorEigenpair (-1) 1 (jacobiDiffusionDrift α β) jacobiDiffusionVolatility
      (jacobiDiffusionDensity α β) ((n : ℝ) * ((n : ℝ) + α + β + 1))
      (jacobiPoly n α β) := by
  refine isGeneratorEigenpair_of_isSturmLiouvilleEigenpair
    (isReversibleDiffusionOn_jacobiDiffusion hα hβ)
    (isSturmLiouvilleEigenpair_jacobiPoly n hα hβ) fun x _ ↦ ?_
  rw [← iteratedDeriv_one]
  exact ((contDiff_jacobiPoly n α β).differentiable_iteratedDeriv 1 (by norm_cast)) x

end Row2Jacobi

end Papers.arxiv_2412_20934
