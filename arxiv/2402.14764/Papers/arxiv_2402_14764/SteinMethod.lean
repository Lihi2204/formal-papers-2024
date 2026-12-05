module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Purevdorj Tuvaandorj, "A Combinatorial
   Central Limit Theorem for Stratified Randomization", arXiv:2402.14764,
   https://arxiv.org/abs/2402.14764. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# 1D Stein's Equation and Normal Approximation

This module formalizes one-dimensional Stein's method for the canonical standard normal
distribution `ProbabilityTheory.gaussianReal 0 1`, developed under standard Lean axioms:

1. **Standard normal cumulative distribution function**: `standardNormalCdf` together with
   global Lipschitz regularity and continuity.
2. **Stein's ordinary differential equation solution**: `steinMean`, `steinCentered`, and
   `steinSolution`, right-tail representation, and positive/negative Laplace-shift integral
   representations.
3. **Differential identity and uniform regularity bounds**: `hasDerivAt_steinSolution`,
   `deriv_steinSolution_sub_mul`, uniform and tail bounds `abs_steinSolution_le`,
   `abs_steinSolution_le_div`, first-derivative bound `abs_deriv_steinSolution_le`, and global
   Lipschitz continuity `lipschitzWith_deriv_steinSolution` with explicit constant
   `steinDerivLipConst`.
4. **Stein convergence characterization**: smoothstep indicator approximations `upperStepApprox`
   and `lowerStepApprox` yielding pointwise CDF convergence
   `tendsto_measureReal_Iic_standardNormal_of_stein` and convergence in distribution
   `tendstoInDistribution_id_gaussianReal_of_stein` / `tendstoInDistribution_of_stein`.
-/

@[expose] public section

namespace Papers.arxiv_2402_14764

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Standard Normal Cumulative Distribution Function -/

/-- Cumulative distribution function `Φ(t)` of the canonical standard normal law
`ProbabilityTheory.gaussianReal 0 1`. -/
noncomputable def standardNormalCdf (t : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t

/-- Definitional unfolding of `standardNormalCdf`. -/
theorem standardNormalCdf_def (t : ℝ) :
    standardNormalCdf t = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t := rfl

/-- The standard normal cumulative distribution function is globally `(√(2 * π))⁻¹`-Lipschitz. -/
theorem lipschitzWith_standardNormalCdf :
    LipschitzWith (NNReal.mk (√(2 * π))⁻¹ (inv_nonneg.mpr (Real.sqrt_nonneg _)))
      standardNormalCdf := by
  have h := ProbabilityTheory.lipschitzWith_cdf_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hc :
      NNReal.mk (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ (inv_nonneg.mpr (Real.sqrt_nonneg _)) =
        NNReal.mk (√(2 * π))⁻¹ (inv_nonneg.mpr (Real.sqrt_nonneg _)) := by
    ext; simp
  rwa [hc] at h

/-- The standard normal cumulative distribution function is continuous on `ℝ`. -/
theorem continuous_standardNormalCdf : Continuous standardNormalCdf :=
  lipschitzWith_standardNormalCdf.continuous

/-- Nonnegativity of `standardNormalCdf`. -/
theorem standardNormalCdf_nonneg (t : ℝ) : 0 ≤ standardNormalCdf t :=
  ProbabilityTheory.cdf_nonneg _ t

/-- Upper bound `standardNormalCdf t ≤ 1`. -/
theorem standardNormalCdf_le_one (t : ℝ) : standardNormalCdf t ≤ 1 :=
  ProbabilityTheory.cdf_le_one _ t

/-- Monotonicity of `standardNormalCdf`. -/
theorem monotone_standardNormalCdf : Monotone standardNormalCdf :=
  ProbabilityTheory.monotone_cdf _

/-! ### 2. Stein's ODE Solution and Integral Representations -/

/-- Expectation `𝔼[h(Z)]` of `h : ℝ → ℝ` under `Z ~ gaussianReal 0 1`. -/
noncomputable def steinMean (h : ℝ → ℝ) : ℝ :=
  ∫ y, h y ∂(ProbabilityTheory.gaussianReal 0 1)

/-- Definitional unfolding of `steinMean`. -/
theorem steinMean_def (h : ℝ → ℝ) :
    steinMean h = ∫ y, h y ∂(ProbabilityTheory.gaussianReal 0 1) := rfl

/-- Centered test function `y ↦ h y - steinMean h`. -/
noncomputable def steinCentered (h : ℝ → ℝ) (y : ℝ) : ℝ :=
  h y - steinMean h

/-- Definitional unfolding of `steinCentered`. -/
theorem steinCentered_def (h : ℝ → ℝ) (y : ℝ) :
    steinCentered h y = h y - steinMean h := rfl

/-- Canonical solution `f(x) = exp(x^2 / 2) ∫_{-∞}^x (h(y) - 𝔼[h(Z)]) exp(-y^2 / 2) dy` to
Stein's equation `f'(x) - x f(x) = h(x) - 𝔼[h(Z)]`. -/
noncomputable def steinSolution (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (x ^ 2 / 2) * ∫ y in Set.Iic x, steinCentered h y * Real.exp (-y ^ 2 / 2)

/-- Definitional unfolding of `steinSolution`. -/
theorem steinSolution_def (h : ℝ → ℝ) (x : ℝ) :
    steinSolution h x =
      Real.exp (x ^ 2 / 2) * ∫ y in Set.Iic x, steinCentered h y * Real.exp (-y ^ 2 / 2) := rfl

private lemma gaussianPDFReal_std_eq (y : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 1 y = (√(2 * π))⁻¹ * Real.exp (-y ^ 2 / 2) := by
  simp [ProbabilityTheory.gaussianPDFReal_def]

private lemma exp_neg_half_sq_eq (y : ℝ) :
    Real.exp (-y ^ 2 / 2) = √(2 * π) * ProbabilityTheory.gaussianPDFReal 0 1 y := by
  rw [gaussianPDFReal_std_eq, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

private lemma integrable_exp_neg_half_sq :
    Integrable (fun y : ℝ ↦ Real.exp (-y ^ 2 / 2)) := by
  simpa only [← exp_neg_half_sq_eq] using
    (ProbabilityTheory.integrable_gaussianPDFReal 0 1).const_mul (√(2 * π))

private lemma integral_exp_neg_half_sq :
    ∫ y : ℝ, Real.exp (-y ^ 2 / 2) = √(2 * π) := by
  simp_rw [exp_neg_half_sq_eq]
  rw [integral_const_mul, ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]

private lemma integral_Ioi_exp_neg_half_sq :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2 / 2) = √(π / 2) := by
  have hsum :
      (∫ u in Set.Iic (0 : ℝ), Real.exp (-u ^ 2 / 2)) +
        (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2 / 2)) =
      ∫ u : ℝ, Real.exp (-u ^ 2 / 2) := by
    simpa only [Set.compl_Iic] using
      MeasureTheory.integral_add_compl measurableSet_Iic integrable_exp_neg_half_sq
  have hsymm :
      ∫ u in Set.Iic (0 : ℝ), Real.exp (-u ^ 2 / 2) =
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2 / 2) := by
    rw [MeasureTheory.integral_Iic_eq_integral_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_neg_eq_self]
    congr 1; ext u
    by_cases hu : 0 < u
    · have h1 : u ∈ Set.Ioi (0 : ℝ) := hu
      have h2 : -u ∈ Set.Iio (0 : ℝ) := neg_lt_zero.mpr hu
      simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h1 : u ∉ Set.Ioi (0 : ℝ) := hu
      have h2 : -u ∉ Set.Iio (0 : ℝ) := by simpa using hu
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have htwo : 2 * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2 / 2) = √(2 * π) := by
    linarith [integral_exp_neg_half_sq]
  have hsqrt : √(2 * π) / 2 = √(π / 2) := by
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * π),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ π / 2),
      Real.sqrt_nonneg (2 * π), Real.sqrt_nonneg (π / 2)]
  linarith

private lemma integrable_of_bdd {ν : Measure ℝ} [IsProbabilityMeasure ν] {h : ℝ → ℝ} {M : ℝ}
    (hh_meas : AEStronglyMeasurable h ν) (hh_bdd : ∀ y, |h y| ≤ M) :
    Integrable h ν :=
  Integrable.of_bound hh_meas M (ae_of_all _ fun y ↦ by
    simpa only [Real.norm_eq_abs] using hh_bdd y)

private lemma abs_steinMean_le {h : ℝ → ℝ} {M : ℝ} (hh_meas : Measurable h)
    (hh_bdd : ∀ y, |h y| ≤ M) : |steinMean h| ≤ M := by
  calc
    |steinMean h| = ‖∫ y, h y ∂(ProbabilityTheory.gaussianReal 0 1)‖ := by
      rw [steinMean_def, Real.norm_eq_abs]
    _ ≤ ∫ y, ‖h y‖ ∂(ProbabilityTheory.gaussianReal 0 1) :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _, M ∂(ProbabilityTheory.gaussianReal 0 1) :=
      integral_mono (integrable_of_bdd hh_meas.aestronglyMeasurable hh_bdd).norm
        (integrable_const M) fun y ↦ by simpa only [Real.norm_eq_abs] using hh_bdd y
    _ = M := by simp

private lemma integrable_steinCentered_mul_gauss {h : ℝ → ℝ} {C : ℝ} (hh_meas : Measurable h)
    (hC : ∀ y, |steinCentered h y| ≤ C) :
    Integrable (fun y : ℝ ↦ steinCentered h y * Real.exp (-y ^ 2 / 2)) := by
  have hmeas :
      AEStronglyMeasurable (fun y : ℝ ↦ steinCentered h y * Real.exp (-y ^ 2 / 2)) volume :=
    ((hh_meas.sub measurable_const).mul
      (by continuity : Continuous (fun y : ℝ ↦ Real.exp (-y ^ 2 / 2))).measurable
      ).aestronglyMeasurable
  refine (integrable_exp_neg_half_sq.const_mul C).mono' hmeas (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (hC y) (Real.exp_pos _).le

private lemma integral_steinCentered_mul_gauss {h : ℝ → ℝ} {C : ℝ} (hh_meas : Measurable h)
    (hC : ∀ y, |steinCentered h y| ≤ C) :
    ∫ y : ℝ, steinCentered h y * Real.exp (-y ^ 2 / 2) = 0 := by
  have hbdd_h : ∀ y, |h y| ≤ C + |steinMean h| := fun y ↦ by
    have := hC y
    rw [steinCentered_def] at this
    linarith [abs_sub_abs_le_abs_sub (h y) (steinMean h)]
  have hint_h := integrable_of_bdd (ν := ProbabilityTheory.gaussianReal 0 1)
    hh_meas.aestronglyMeasurable hbdd_h
  have hrew : (fun y : ℝ ↦ steinCentered h y * Real.exp (-y ^ 2 / 2)) =
      fun y : ℝ ↦ √(2 * π) * (ProbabilityTheory.gaussianPDFReal 0 1 y * steinCentered h y) := by
    ext y; rw [exp_neg_half_sq_eq]; ring
  rw [hrew, integral_const_mul]
  simp_rw [← smul_eq_mul]
  rw [← integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
  simp_rw [steinCentered_def]
  rw [integral_sub hint_h (integrable_const _)]
  simp [steinMean_def]

/-- Right-tail representation of `steinSolution` using
`∫ y, (h y - 𝔼[h(Z)]) exp(-y^2 / 2) dy = 0`. -/
theorem steinSolution_eq_neg_Ioi {h : ℝ → ℝ} {C : ℝ} (hh_meas : Measurable h)
    (hC : ∀ y, |steinCentered h y| ≤ C) (x : ℝ) :
    steinSolution h x =
      -Real.exp (x ^ 2 / 2) * ∫ y in Set.Ioi x, steinCentered h y * Real.exp (-y ^ 2 / 2) := by
  have hint := integrable_steinCentered_mul_gauss hh_meas hC
  have hsplit :
      (∫ y in Set.Iic x, steinCentered h y * Real.exp (-y ^ 2 / 2)) +
        (∫ y in Set.Ioi x, steinCentered h y * Real.exp (-y ^ 2 / 2)) = 0 := by
    simpa only [Set.compl_Iic, integral_steinCentered_mul_gauss hh_meas hC] using
      MeasureTheory.integral_add_compl measurableSet_Iic hint
  rw [steinSolution_def,
    show ∫ y in Set.Iic x, steinCentered h y * Real.exp (-y ^ 2 / 2) =
      -(∫ y in Set.Ioi x, steinCentered h y * Real.exp (-y ^ 2 / 2)) by linarith]
  ring

private lemma steinSolution_eq_neg_Ioi_shift {h : ℝ → ℝ} {C : ℝ} (hh_meas : Measurable h)
    (hC : ∀ y, |steinCentered h y| ≤ C) (x : ℝ) :
    steinSolution h x =
      -∫ u in Set.Ioi (0 : ℝ), steinCentered h (x + u) * Real.exp (-x * u - u ^ 2 / 2) := by
  rw [steinSolution_eq_neg_Ioi hh_meas hC x, neg_mul, neg_inj]
  let φ : ℝ → ℝ := fun y ↦ steinCentered h y * Real.exp (-y ^ 2 / 2)
  have hshift : ∫ y in Set.Ioi x, φ y = ∫ u in Set.Ioi (0 : ℝ), φ (x + u) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_add_right_eq_self (fun y ↦ (Set.Ioi x).indicator φ y) x]
    congr 1; ext u
    by_cases hu : 0 < u
    · have h1 : u ∈ Set.Ioi (0 : ℝ) := hu
      have h2 : u + x ∈ Set.Ioi x := by simp only [Set.mem_Ioi]; linarith
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, add_comm u x]
    · have h1 : u ∉ Set.Ioi (0 : ℝ) := hu
      have h2 : u + x ∉ Set.Ioi x := by simp only [Set.mem_Ioi]; linarith
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  calc
    Real.exp (x ^ 2 / 2) * ∫ y in Set.Ioi x, steinCentered h y * Real.exp (-y ^ 2 / 2)
        = Real.exp (x ^ 2 / 2) * ∫ u in Set.Ioi (0 : ℝ),
            steinCentered h (x + u) * Real.exp (-(x + u) ^ 2 / 2) :=
          congrArg (Real.exp (x ^ 2 / 2) * ·) hshift
    _ = ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (x ^ 2 / 2) * (steinCentered h (x + u) * Real.exp (-(x + u) ^ 2 / 2)) :=
        (integral_const_mul _ _).symm
    _ = ∫ u in Set.Ioi (0 : ℝ), steinCentered h (x + u) * Real.exp (-x * u - u ^ 2 / 2) := by
        congr 1; ext u; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- Laplace-shift representation of `steinSolution` on `[0, ∞)`. -/
theorem steinSolution_of_nonneg {h : ℝ → ℝ} {C : ℝ} (hh_meas : Measurable h)
    (hC : ∀ y, |steinCentered h y| ≤ C) {x : ℝ} (_hx : 0 ≤ x) :
    steinSolution h x =
      -∫ u in Set.Ioi (0 : ℝ), steinCentered h (x + u) * Real.exp (-x * u - u ^ 2 / 2) :=
  steinSolution_eq_neg_Ioi_shift hh_meas hC x

private lemma steinSolution_eq_Ioi_sub_shift (h : ℝ → ℝ) (x : ℝ) :
    steinSolution h x =
      ∫ u in Set.Ioi (0 : ℝ), steinCentered h (x - u) * Real.exp (x * u - u ^ 2 / 2) := by
  rw [steinSolution_def]
  let φ : ℝ → ℝ := fun y ↦ steinCentered h y * Real.exp (-y ^ 2 / 2)
  have hshift : ∫ y in Set.Iic x, φ y = ∫ u in Set.Ioi (0 : ℝ), φ (x - u) := by
    rw [MeasureTheory.integral_Iic_eq_integral_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_neg_eq_self (fun y ↦ (Set.Iio x).indicator φ y),
      ← MeasureTheory.integral_add_right_eq_self (fun y ↦ (Set.Iio x).indicator φ (-y)) (-x)]
    congr 1; ext u
    by_cases hu : 0 < u
    · have h1 : u ∈ Set.Ioi (0 : ℝ) := hu
      have h2 : -(u + -x) ∈ Set.Iio x := by simp only [Set.mem_Iio]; linarith
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      congr 1; ring
    · have h1 : u ∉ Set.Ioi (0 : ℝ) := hu
      have h2 : -(u + -x) ∉ Set.Iio x := by simp only [Set.mem_Iio]; linarith
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  calc
    Real.exp (x ^ 2 / 2) * ∫ y in Set.Iic x, steinCentered h y * Real.exp (-y ^ 2 / 2)
        = Real.exp (x ^ 2 / 2) * ∫ u in Set.Ioi (0 : ℝ),
            steinCentered h (x - u) * Real.exp (-(x - u) ^ 2 / 2) :=
          congrArg (Real.exp (x ^ 2 / 2) * ·) hshift
    _ = ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (x ^ 2 / 2) * (steinCentered h (x - u) * Real.exp (-(x - u) ^ 2 / 2)) :=
        (integral_const_mul _ _).symm
    _ = ∫ u in Set.Ioi (0 : ℝ), steinCentered h (x - u) * Real.exp (x * u - u ^ 2 / 2) := by
        congr 1; ext u; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- Laplace-shift representation of `steinSolution` on `(-∞, 0]`. -/
theorem steinSolution_of_nonpos (h : ℝ → ℝ) {x : ℝ} (_hx : x ≤ 0) :
    steinSolution h x =
      ∫ u in Set.Ioi (0 : ℝ), steinCentered h (x - u) * Real.exp (x * u - u ^ 2 / 2) :=
  steinSolution_eq_Ioi_sub_shift h x

/-! ### 3. Stein's Differential Equation and Derivative Bounds -/

/-- `steinSolution h` is everywhere differentiable and solves Stein's ODE
`f'(x) = (h(x) - 𝔼[h(Z)]) + x f(x)` whenever `h` is continuous and bounded. -/
theorem hasDerivAt_steinSolution {h : ℝ → ℝ} {M : ℝ} (hh_cont : Continuous h)
    (hh_bdd : ∀ y, |h y| ≤ M) (x : ℝ) :
    HasDerivAt (steinSolution h) (steinCentered h x + x * steinSolution h x) x := by
  have hC : ∀ y, |steinCentered h y| ≤ M + |steinMean h| := fun y ↦ by
    rw [steinCentered_def]; linarith [hh_bdd y, abs_sub (h y) (steinMean h)]
  let g : ℝ → ℝ := fun y ↦ steinCentered h y * Real.exp (-y ^ 2 / 2)
  have hg_cont : Continuous g := (hh_cont.sub continuous_const).mul (by continuity)
  have hg_int : Integrable g := integrable_steinCentered_mul_gauss hh_cont.measurable hC
  let F : ℝ → ℝ := fun z ↦ ∫ y in Set.Iic z, g y
  have hF_eq (z : ℝ) : F z = (∫ y in Set.Iic (0 : ℝ), g y) + ∫ y in (0 : ℝ)..z, g y := by
    rcases le_total 0 z with hz | hz
    · rw [intervalIntegral.integral_of_le hz,
        ← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hg_int.integrableOn hg_int.integrableOn, Set.Iic_union_Ioc_eq_Iic hz]
    · have h0 : ∫ y in Set.Iic (0 : ℝ), g y =
          (∫ y in Set.Iic z, g y) + ∫ y in Set.Ioc z 0, g y := by
        rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hg_int.integrableOn hg_int.integrableOn, Set.Iic_union_Ioc_eq_Iic hz]
      rw [intervalIntegral.integral_of_ge hz]
      dsimp only [F]
      linarith
  have hF_deriv : HasDerivAt F (g x) x := by
    have h1 := ((intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := x)
      hg_int.intervalIntegrable (hg_cont.stronglyMeasurableAtFilter volume (𝓝 x))
      hg_cont.continuousAt).const_add (∫ y in Set.Iic (0 : ℝ), g y))
    have hF_fun : F = fun z ↦ (∫ y in Set.Iic (0 : ℝ), g y) + ∫ y in (0 : ℝ)..z, g y :=
      funext hF_eq
    rwa [hF_fun]
  have hexp_deriv : HasDerivAt (fun z : ℝ ↦ Real.exp (z ^ 2 / 2)) (x * Real.exp (x ^ 2 / 2)) x := by
    simpa using (((hasDerivAt_pow 2 x).div_const 2).exp).congr_deriv (by ring)
  have hprod : HasDerivAt (steinSolution h)
      ((x * Real.exp (x ^ 2 / 2)) * F x + Real.exp (x ^ 2 / 2) * g x) x :=
    hexp_deriv.mul hF_deriv
  refine hprod.congr_deriv ?_
  dsimp only [g, F]
  rw [steinSolution_def]
  have hexp_cancel : Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, show x ^ 2 / 2 + -x ^ 2 / 2 = 0 by ring, Real.exp_zero]
  calc
    (x * Real.exp (x ^ 2 / 2) * ∫ y in Set.Iic x, steinCentered h y * Real.exp (-y ^ 2 / 2)) +
        Real.exp (x ^ 2 / 2) * (steinCentered h x * Real.exp (-x ^ 2 / 2))
      = steinCentered h x * (Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2)) +
          x * (Real.exp (x ^ 2 / 2) *
            ∫ y in Set.Iic x, steinCentered h y * Real.exp (-y ^ 2 / 2)) := by
        ring
    _ = steinCentered h x +
          x * (Real.exp (x ^ 2 / 2) *
            ∫ y in Set.Iic x, steinCentered h y * Real.exp (-y ^ 2 / 2)) := by
        rw [hexp_cancel, mul_one]

/-- Stein's identity `f'(x) - x f(x) = h(x) - 𝔼[h(Z)]` for continuous bounded `h`. -/
theorem deriv_steinSolution_sub_mul {h : ℝ → ℝ} {M : ℝ} (hh_cont : Continuous h)
    (hh_bdd : ∀ y, |h y| ≤ M) (x : ℝ) :
    deriv (steinSolution h) x - x * steinSolution h x = h x - steinMean h := by
  rw [(hasDerivAt_steinSolution hh_cont hh_bdd x).deriv, steinCentered_def]
  ring

private lemma integrableOn_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-a * u)) (Set.Ioi 0) := by
  have hcont : ContinuousWithinAt (fun u : ℝ ↦ -a⁻¹ * Real.exp (-a * u)) (Set.Ici 0) 0 := by
    have hc : Continuous (fun u : ℝ ↦ -a⁻¹ * Real.exp (-a * u)) := by continuity
    exact hc.continuousWithinAt
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -a⁻¹ * Real.exp (-a * t)) (Real.exp (-a * u)) u := fun u _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ -a * t) (-a) u := by
      simpa using (hasDerivAt_id u).const_mul (-a)
    refine (hd.exp.const_mul (-a⁻¹)).congr_deriv ?_
    field_simp [ha.ne']
  have htend : Tendsto (fun u : ℝ ↦ -a⁻¹ * Real.exp (-a * u)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun u : ℝ ↦ -a * u) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (-a⁻¹)
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hcont hderiv
    (fun u _ ↦ (Real.exp_pos _).le) htend

private lemma integral_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-a * u) = a⁻¹ := by
  have hcont : ContinuousWithinAt (fun u : ℝ ↦ -a⁻¹ * Real.exp (-a * u)) (Set.Ici 0) 0 := by
    have hc : Continuous (fun u : ℝ ↦ -a⁻¹ * Real.exp (-a * u)) := by continuity
    exact hc.continuousWithinAt
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -a⁻¹ * Real.exp (-a * t)) (Real.exp (-a * u)) u := fun u _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ -a * t) (-a) u := by
      simpa using (hasDerivAt_id u).const_mul (-a)
    refine (hd.exp.const_mul (-a⁻¹)).congr_deriv ?_
    field_simp [ha.ne']
  have htend : Tendsto (fun u : ℝ ↦ -a⁻¹ * Real.exp (-a * u)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun u : ℝ ↦ -a * u) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (-a⁻¹)
  simpa using MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    (integrableOn_Ioi_exp_neg_mul ha) htend

/-- Global uniform bound `|f(x)| ≤ √(π / 2) * M` on Stein's solution when `|h - 𝔼[h(Z)]| ≤ M`. -/
theorem abs_steinSolution_le {h : ℝ → ℝ} {M : ℝ} (hh_meas : Measurable h)
    (hM : ∀ y, |steinCentered h y| ≤ M) (x : ℝ) :
    |steinSolution h x| ≤ Real.sqrt (Real.pi / 2) * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rcases le_total 0 x with hx | hx
  · rw [steinSolution_of_nonneg hh_meas hM hx, abs_neg]
    calc
      |∫ u in Set.Ioi (0 : ℝ), steinCentered h (x + u) * Real.exp (-x * u - u ^ 2 / 2)|
          ≤ ∫ u in Set.Ioi (0 : ℝ), ‖steinCentered h (x + u) * Real.exp (-x * u - u ^ 2 / 2)‖ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi (0 : ℝ), M * Real.exp (-u ^ 2 / 2) := by
            refine setIntegral_mono_on ?_ (integrable_exp_neg_half_sq.integrableOn.const_mul M)
              measurableSet_Ioi fun u hu ↦ ?_
            · refine ((integrable_exp_neg_half_sq.integrableOn.const_mul M).mono'
                (((hh_meas.sub measurable_const).comp (measurable_const.add measurable_id)).mul
                  (by continuity : Continuous (fun u : ℝ ↦ Real.exp (-x * u - u ^ 2 / 2))
                    ).measurable).aestronglyMeasurable
                (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)).norm
              dsimp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply,
                id_eq]
              rw [← steinCentered_def, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              have hux : -x * u - u ^ 2 / 2 ≤ -u ^ 2 / 2 := by nlinarith [hu.out]
              exact mul_le_mul (hM _) (Real.exp_le_exp.mpr hux) (Real.exp_pos _).le hM0
            · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              have hux : -x * u - u ^ 2 / 2 ≤ -u ^ 2 / 2 := by nlinarith [hu.out]
              exact mul_le_mul (hM _) (Real.exp_le_exp.mpr hux) (Real.exp_pos _).le hM0
      _ = Real.sqrt (Real.pi / 2) * M := by
            rw [integral_const_mul, integral_Ioi_exp_neg_half_sq, mul_comm]
  · rw [steinSolution_of_nonpos h hx]
    calc
      |∫ u in Set.Ioi (0 : ℝ), steinCentered h (x - u) * Real.exp (x * u - u ^ 2 / 2)|
          ≤ ∫ u in Set.Ioi (0 : ℝ), ‖steinCentered h (x - u) * Real.exp (x * u - u ^ 2 / 2)‖ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi (0 : ℝ), M * Real.exp (-u ^ 2 / 2) := by
            refine setIntegral_mono_on ?_ (integrable_exp_neg_half_sq.integrableOn.const_mul M)
              measurableSet_Ioi fun u hu ↦ ?_
            · refine ((integrable_exp_neg_half_sq.integrableOn.const_mul M).mono'
                (((hh_meas.sub measurable_const).comp (measurable_const.sub measurable_id)).mul
                  (by continuity : Continuous (fun u : ℝ ↦ Real.exp (x * u - u ^ 2 / 2))
                    ).measurable).aestronglyMeasurable
                (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)).norm
              dsimp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
              rw [← steinCentered_def, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              have hux : x * u - u ^ 2 / 2 ≤ -u ^ 2 / 2 := by nlinarith [hu.out]
              exact mul_le_mul (hM _) (Real.exp_le_exp.mpr hux) (Real.exp_pos _).le hM0
            · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              have hux : x * u - u ^ 2 / 2 ≤ -u ^ 2 / 2 := by nlinarith [hu.out]
              exact mul_le_mul (hM _) (Real.exp_le_exp.mpr hux) (Real.exp_pos _).le hM0
      _ = Real.sqrt (Real.pi / 2) * M := by
            rw [integral_const_mul, integral_Ioi_exp_neg_half_sq, mul_comm]

/-- Tail decay bound `|f(x)| ≤ M / |x|` (`x ≠ 0`) on Stein's solution when `|h - 𝔼[h(Z)]| ≤ M`. -/
theorem abs_steinSolution_le_div {h : ℝ → ℝ} {M : ℝ} (hh_meas : Measurable h)
    (hM : ∀ y, |steinCentered h y| ≤ M) {x : ℝ} (hx : x ≠ 0) :
    |steinSolution h x| ≤ M / |x| := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hpos' : 0 < -x := neg_pos.mpr hneg
    rw [steinSolution_of_nonpos h hneg.le, abs_of_neg hneg]
    calc
      |∫ u in Set.Ioi (0 : ℝ), steinCentered h (x - u) * Real.exp (x * u - u ^ 2 / 2)|
          ≤ ∫ u in Set.Ioi (0 : ℝ), ‖steinCentered h (x - u) * Real.exp (x * u - u ^ 2 / 2)‖ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi (0 : ℝ), M * Real.exp (-(-x) * u) := by
            refine setIntegral_mono_on ?_ ((integrableOn_Ioi_exp_neg_mul hpos').const_mul M)
              measurableSet_Ioi fun u _ ↦ ?_
            · refine (((integrableOn_Ioi_exp_neg_mul hpos').const_mul M).mono'
                (((hh_meas.sub measurable_const).comp (measurable_const.sub measurable_id)).mul
                  (by continuity : Continuous (fun u : ℝ ↦ Real.exp (x * u - u ^ 2 / 2))
                    ).measurable).aestronglyMeasurable
                (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ ?_)).norm
              dsimp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
              rw [← steinCentered_def, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              have hux : x * u - u ^ 2 / 2 ≤ -(-x) * u := by nlinarith [sq_nonneg u]
              exact mul_le_mul (hM _) (Real.exp_le_exp.mpr hux) (Real.exp_pos _).le hM0
            · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              have hux : x * u - u ^ 2 / 2 ≤ -(-x) * u := by nlinarith [sq_nonneg u]
              exact mul_le_mul (hM _) (Real.exp_le_exp.mpr hux) (Real.exp_pos _).le hM0
      _ = M / -x := by
            rw [integral_const_mul, integral_Ioi_exp_neg_mul hpos', div_eq_mul_inv]
  · rw [steinSolution_of_nonneg hh_meas hM hpos.le, abs_neg, abs_of_pos hpos]
    calc
      |∫ u in Set.Ioi (0 : ℝ), steinCentered h (x + u) * Real.exp (-x * u - u ^ 2 / 2)|
          ≤ ∫ u in Set.Ioi (0 : ℝ), ‖steinCentered h (x + u) * Real.exp (-x * u - u ^ 2 / 2)‖ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi (0 : ℝ), M * Real.exp (-x * u) := by
            refine setIntegral_mono_on ?_ ((integrableOn_Ioi_exp_neg_mul hpos).const_mul M)
              measurableSet_Ioi fun u _ ↦ ?_
            · refine (((integrableOn_Ioi_exp_neg_mul hpos).const_mul M).mono'
                (((hh_meas.sub measurable_const).comp (measurable_const.add measurable_id)).mul
                  (by continuity : Continuous (fun u : ℝ ↦ Real.exp (-x * u - u ^ 2 / 2))
                    ).measurable).aestronglyMeasurable
                (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ ?_)).norm
              dsimp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply,
                id_eq]
              rw [← steinCentered_def, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              have hux : -x * u - u ^ 2 / 2 ≤ -x * u := by nlinarith [sq_nonneg u]
              exact mul_le_mul (hM _) (Real.exp_le_exp.mpr hux) (Real.exp_pos _).le hM0
            · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              have hux : -x * u - u ^ 2 / 2 ≤ -x * u := by nlinarith [sq_nonneg u]
              exact mul_le_mul (hM _) (Real.exp_le_exp.mpr hux) (Real.exp_pos _).le hM0
      _ = M / x := by
            rw [integral_const_mul, integral_Ioi_exp_neg_mul hpos, div_eq_mul_inv]

/-- Global first-derivative bound `|f'(x)| ≤ 2 * M` when `h` is continuous and
`|h - 𝔼[h(Z)]| ≤ M`. -/
theorem abs_deriv_steinSolution_le {h : ℝ → ℝ} {M : ℝ} (hh_cont : Continuous h)
    (hM : ∀ y, |steinCentered h y| ≤ M) (x : ℝ) :
    |deriv (steinSolution h) x| ≤ 2 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hbdd : ∀ y, |h y| ≤ M + |steinMean h| := fun y ↦ by
    have hy := hM y
    rw [steinCentered_def] at hy
    linarith [abs_sub_abs_le_abs_sub (h y) (steinMean h)]
  rw [(hasDerivAt_steinSolution hh_cont hbdd x).deriv]
  by_cases hx : x = 0
  · subst hx; simp only [zero_mul, add_zero]; linarith [hM 0]
  · calc
      |steinCentered h x + x * steinSolution h x|
          ≤ |steinCentered h x| + |x * steinSolution h x| := abs_add_le _ _
      _ = |steinCentered h x| + |x| * |steinSolution h x| := by rw [abs_mul]
      _ ≤ M + |x| * (M / |x|) :=
            add_le_add (hM x) (mul_le_mul_of_nonneg_left
              (abs_steinSolution_le_div hh_cont.measurable hM hx) (abs_nonneg x))
      _ = 2 * M := by
            rw [mul_div_cancel₀ _ (abs_ne_zero.mpr hx)]; ring

/-- Explicit global Lipschitz constant `2 L + 2 max M 0 √(π / 2)` for `deriv (steinSolution h)`
when `|h| ≤ M` and `h` is `L`-Lipschitz. -/
noncomputable def steinDerivLipConst (M : ℝ) (L : ℝ≥0) : ℝ≥0 :=
  NNReal.mk (2 * (L : ℝ) + 2 * max M 0 * Real.sqrt (Real.pi / 2)) (by positivity)

private lemma abs_one_sub_mul_exp_neg_le_one {s : ℝ} (hs : 0 ≤ s) :
    |(1 - s) * Real.exp (-s)| ≤ 1 := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  rcases le_or_gt s 1 with hs1 | hs1
  · rw [abs_of_nonneg (sub_nonneg.mpr hs1)]
    nlinarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs), Real.exp_pos (-s)]
  · rw [abs_of_neg (sub_neg.mpr hs1), neg_sub]
    have hexp : s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
    have hprod : s * Real.exp (-s) ≤ 1 := by
      calc
        s * Real.exp (-s) ≤ Real.exp s * Real.exp (-s) :=
          mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-s)]

private lemma abs_mul_exp_neg_sub_le {x₁ x₂ u : ℝ} (hx₁ : 0 ≤ x₁) (hle : x₁ ≤ x₂) (hu : 0 ≤ u) :
    |x₂ * Real.exp (-x₂ * u) - x₁ * Real.exp (-x₁ * u)| ≤ |x₂ - x₁| := by
  let ψ : ℝ → ℝ := fun t ↦ t * Real.exp (-t * u)
  have hderiv : ∀ t ∈ Set.Icc x₁ x₂, HasDerivAt ψ ((1 - t * u) * Real.exp (-t * u)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ -s * u) (-u) t := by
      simpa using (hasDerivAt_id t).neg.mul_const u
    refine ((hasDerivAt_id t).mul h1.exp).congr_deriv ?_
    simp only [id_eq]; ring
  have hbound : ∀ t ∈ Set.Icc x₁ x₂, ‖(1 - t * u) * Real.exp (-t * u)‖ ≤ (1 : ℝ) := by
    intro t ht
    rw [Real.norm_eq_abs]
    simpa only [neg_mul] using
      abs_one_sub_mul_exp_neg_le_one (mul_nonneg (hx₁.trans ht.1) hu)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hbound (convex_Icc x₁ x₂)
    (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle)
  simpa only [ψ, Real.norm_eq_abs, one_mul] using hmvt

private lemma stein_shift_mul_lip_nonneg {c : ℝ → ℝ} {C : ℝ} {L : ℝ≥0}
    (hc_meas : Measurable c) (hc_bdd : ∀ y, |c y| ≤ C) (hc_lip : LipschitzWith L c)
    {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hle : x₁ ≤ x₂) :
    |(x₂ * -∫ u in Set.Ioi (0 : ℝ), c (x₂ + u) * Real.exp (-x₂ * u - u ^ 2 / 2)) -
        (x₁ * -∫ u in Set.Ioi (0 : ℝ), c (x₁ + u) * Real.exp (-x₁ * u - u ^ 2 / 2))| ≤
      ((L : ℝ) + C * Real.sqrt (Real.pi / 2)) * |x₂ - x₁| := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hc_bdd 0)
  have hx₂ : 0 ≤ x₂ := hx₁.trans hle
  let F (x : ℝ) (u : ℝ) : ℝ := c (x + u) * (x * Real.exp (-x * u - u ^ 2 / 2))
  have hF_int (x : ℝ) (hx : 0 ≤ x) : IntegrableOn (F x) (Set.Ioi 0) := by
    refine (integrable_exp_neg_half_sq.integrableOn.const_mul (C * x)).mono'
      (((hc_meas.comp (measurable_const.add measurable_id)).mul
        (measurable_const.mul
          (by continuity : Continuous (fun u : ℝ ↦ Real.exp (-x * u - u ^ 2 / 2))).measurable)
        ).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hx, abs_of_pos (Real.exp_pos _)]
    have hux : -x * u - u ^ 2 / 2 ≤ -u ^ 2 / 2 := by nlinarith [hu.out]
    calc
      |c (x + u)| * (x * Real.exp (-x * u - u ^ 2 / 2))
          ≤ C * (x * Real.exp (-u ^ 2 / 2)) :=
            mul_le_mul (hc_bdd _)
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hux) hx)
              (mul_nonneg hx (Real.exp_pos _).le) hC0
      _ = C * x * Real.exp (-u ^ 2 / 2) := by ring
  have hrew (x : ℝ) :
      x * -∫ u in Set.Ioi (0 : ℝ), c (x + u) * Real.exp (-x * u - u ^ 2 / 2) =
        -∫ u in Set.Ioi (0 : ℝ), F x u := by
    rw [mul_neg, neg_inj, ← integral_const_mul]
    congr 1; ext u; dsimp only [F]; ring
  rw [hrew x₂, hrew x₁, neg_sub_neg, ← integral_sub (hF_int x₁ hx₁) (hF_int x₂ hx₂)]
  let B (u : ℝ) : ℝ :=
    (L : ℝ) * |x₂ - x₁| * x₂ * Real.exp (-x₂ * u) +
      C * |x₂ - x₁| * Real.exp (-u ^ 2 / 2)
  have hB_int : IntegrableOn B (Set.Ioi 0) := by
    rcases eq_or_lt_of_le hx₂ with hx₂_zero | hx₂_pos
    · have hx₂0 : x₂ = 0 := hx₂_zero.symm
      have hB0 : B = fun u ↦ C * |x₂ - x₁| * Real.exp (-u ^ 2 / 2) := by
        ext u; simp [B, hx₂0]
      rw [hB0]
      exact integrable_exp_neg_half_sq.integrableOn.const_mul _
    · exact ((integrableOn_Ioi_exp_neg_mul hx₂_pos).const_mul _).add
        (integrable_exp_neg_half_sq.integrableOn.const_mul _)
  have hpt : ∀ u ∈ Set.Ioi (0 : ℝ), ‖F x₁ u - F x₂ u‖ ≤ B u := by
    intro u hu
    rw [Real.norm_eq_abs, abs_sub_comm]
    dsimp only [F, B]
    have hdiff :
        c (x₂ + u) * (x₂ * Real.exp (-x₂ * u - u ^ 2 / 2)) -
          c (x₁ + u) * (x₁ * Real.exp (-x₁ * u - u ^ 2 / 2)) =
        (c (x₂ + u) - c (x₁ + u)) * (x₂ * Real.exp (-x₂ * u - u ^ 2 / 2)) +
          c (x₁ + u) * (x₂ * Real.exp (-x₂ * u - u ^ 2 / 2) -
            x₁ * Real.exp (-x₁ * u - u ^ 2 / 2)) := by ring
    rw [hdiff]
    have h1 : |(c (x₂ + u) - c (x₁ + u)) * (x₂ * Real.exp (-x₂ * u - u ^ 2 / 2))| ≤
        (L : ℝ) * |x₂ - x₁| * x₂ * Real.exp (-x₂ * u) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hx₂, abs_of_pos (Real.exp_pos _)]
      have hlip_u : |c (x₂ + u) - c (x₁ + u)| ≤ (L : ℝ) * |x₂ - x₁| := by
        simpa only [Real.dist_eq, add_sub_add_right_eq_sub] using
          hc_lip.dist_le_mul (x₂ + u) (x₁ + u)
      have hexp_u : Real.exp (-x₂ * u - u ^ 2 / 2) ≤ Real.exp (-x₂ * u) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
      calc
        |c (x₂ + u) - c (x₁ + u)| * (x₂ * Real.exp (-x₂ * u - u ^ 2 / 2))
            ≤ ((L : ℝ) * |x₂ - x₁|) * (x₂ * Real.exp (-x₂ * u)) :=
              mul_le_mul hlip_u (mul_le_mul_of_nonneg_left hexp_u hx₂)
                (mul_nonneg hx₂ (Real.exp_pos _).le) (by positivity)
        _ = (L : ℝ) * |x₂ - x₁| * x₂ * Real.exp (-x₂ * u) := by ring
    have h2 : |c (x₁ + u) * (x₂ * Real.exp (-x₂ * u - u ^ 2 / 2) -
          x₁ * Real.exp (-x₁ * u - u ^ 2 / 2))| ≤
        C * |x₂ - x₁| * Real.exp (-u ^ 2 / 2) := by
      rw [abs_mul]
      have hfac : x₂ * Real.exp (-x₂ * u - u ^ 2 / 2) - x₁ * Real.exp (-x₁ * u - u ^ 2 / 2) =
          (x₂ * Real.exp (-x₂ * u) - x₁ * Real.exp (-x₁ * u)) * Real.exp (-u ^ 2 / 2) := by
        have e2 : Real.exp (-x₂ * u - u ^ 2 / 2) = Real.exp (-x₂ * u) * Real.exp (-u ^ 2 / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have e1 : Real.exp (-x₁ * u - u ^ 2 / 2) = Real.exp (-x₁ * u) * Real.exp (-u ^ 2 / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e2, e1]; ring
      rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hc_bdd _) (abs_mul_exp_neg_sub_le hx₁ hle hu.out.le) (abs_nonneg _) hC0)
        (Real.exp_pos _).le
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hint_le : |∫ u in Set.Ioi (0 : ℝ), (F x₁ u - F x₂ u)| ≤ ∫ u in Set.Ioi (0 : ℝ), B u := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on ((hF_int x₁ hx₁).sub (hF_int x₂ hx₂)).norm hB_int measurableSet_Ioi hpt)
  refine hint_le.trans ?_
  rcases eq_or_lt_of_le hx₂ with hx₂_zero | hx₂_pos
  · have hx₂0 : x₂ = 0 := hx₂_zero.symm
    have hle0 : x₁ = 0 := le_antisymm (hx₂0 ▸ hle) hx₁
    subst hle0
    have hB0 : B = fun _ ↦ 0 := by ext u; simp [B, hx₂0]
    simp [hB0, hx₂0]
  · have hB_val : ∫ u in Set.Ioi (0 : ℝ), B u =
        (L : ℝ) * |x₂ - x₁| * x₂ * x₂⁻¹ + C * |x₂ - x₁| * Real.sqrt (Real.pi / 2) := by
      dsimp only [B]
      rw [integral_add ((integrableOn_Ioi_exp_neg_mul hx₂_pos).const_mul _)
        (integrable_exp_neg_half_sq.integrableOn.const_mul _),
        integral_const_mul, integral_const_mul, integral_Ioi_exp_neg_mul hx₂_pos,
        integral_Ioi_exp_neg_half_sq]
    rw [hB_val, mul_assoc ((L : ℝ) * |x₂ - x₁|), mul_inv_cancel₀ hx₂_pos.ne', mul_one]
    linarith [show (L : ℝ) * |x₂ - x₁| + C * |x₂ - x₁| * Real.sqrt (Real.pi / 2) =
      ((L : ℝ) + C * Real.sqrt (Real.pi / 2)) * |x₂ - x₁| by ring]

/-- Global Lipschitz continuity of `deriv (steinSolution h)` with explicit constant
`steinDerivLipConst M L` when `|h| ≤ M` and `h` is `L`-Lipschitz. -/
theorem lipschitzWith_deriv_steinSolution {h : ℝ → ℝ} {M : ℝ} {L : ℝ≥0}
    (hh_bdd : ∀ y, |h y| ≤ M) (hh_lip : LipschitzWith L h) :
    LipschitzWith (steinDerivLipConst M L) (deriv (steinSolution h)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hh_bdd 0)
  have hh_cont : Continuous h := hh_lip.continuous
  have hC : ∀ y, |steinCentered h y| ≤ 2 * M := fun y ↦ by
    rw [steinCentered_def]
    linarith [hh_bdd y, abs_steinMean_le hh_cont.measurable hh_bdd, abs_sub (h y) (steinMean h)]
  have hC_lip : LipschitzWith L (steinCentered h) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa only [steinCentered_def, Real.dist_eq, sub_sub_sub_cancel_right] using
      hh_lip.dist_le_mul x y
  let K : ℝ := (L : ℝ) + 2 * M * Real.sqrt (Real.pi / 2)
  let g : ℝ → ℝ := fun x ↦ x * steinSolution h x
  have hg_nonneg {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) : |g x₂ - g x₁| ≤ K * |x₂ - x₁| := by
    wlog hle : x₁ ≤ x₂ generalizing x₁ x₂
    · simpa only [abs_sub_comm] using this hx₂ hx₁ (le_of_not_ge hle)
    dsimp only [g]
    rw [steinSolution_of_nonneg hh_cont.measurable hC hx₂,
      steinSolution_of_nonneg hh_cont.measurable hC hx₁]
    exact stein_shift_mul_lip_nonneg (hh_cont.measurable.sub measurable_const) hC hC_lip hx₁ hle
  have hg_nonpos {x₁ x₂ : ℝ} (hx₁ : x₁ ≤ 0) (hx₂ : x₂ ≤ 0) : |g x₂ - g x₁| ≤ K * |x₂ - x₁| := by
    let c' : ℝ → ℝ := fun y ↦ steinCentered h (-y)
    have hc'_meas : Measurable c' := (hh_cont.measurable.sub measurable_const).comp measurable_neg
    have hc'_bdd : ∀ y, |c' y| ≤ 2 * M := fun y ↦ hC (-y)
    have hc'_lip : LipschitzWith L c' := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      have hd := hC_lip.dist_le_mul (-x) (-y)
      rw [Real.dist_eq, Real.dist_eq, neg_sub_neg, abs_sub_comm y x] at hd
      exact hd
    have hy₁ : 0 ≤ -x₁ := neg_nonneg.mpr hx₁
    have hy₂ : 0 ≤ -x₂ := neg_nonneg.mpr hx₂
    wlog hle : -x₁ ≤ -x₂ generalizing x₁ x₂
    · simpa only [abs_sub_comm] using this hx₂ hx₁ hy₂ hy₁ (le_of_not_ge hle)
    have hrew (x : ℝ) (hx : x ≤ 0) :
        g x = (-x) * -∫ u in Set.Ioi (0 : ℝ), c' ((-x) + u) * Real.exp (-(-x) * u - u ^ 2 / 2) := by
      dsimp only [g]
      rw [steinSolution_of_nonpos h hx]
      have hint_eq :
          (∫ u in Set.Ioi (0 : ℝ), steinCentered h (x - u) * Real.exp (x * u - u ^ 2 / 2)) =
            ∫ u in Set.Ioi (0 : ℝ), c' ((-x) + u) * Real.exp (-(-x) * u - u ^ 2 / 2) := by
        congr 1; ext u
        dsimp only [c']
        refine congrArg₂ (· * ·) ?_ ?_
        · congr 1; ring
        · congr 1; ring
      rw [hint_eq]; ring
    rw [hrew x₂ hx₂, hrew x₁ hx₁]
    have hstep := stein_shift_mul_lip_nonneg hc'_meas hc'_bdd hc'_lip hy₁ hle
    rw [neg_sub_neg, abs_sub_comm x₁ x₂] at hstep
    exact hstep
  have hg_all (x₁ x₂ : ℝ) : |g x₂ - g x₁| ≤ K * |x₂ - x₁| := by
    rcases le_total 0 x₁ with hx₁ | hx₁ <;> rcases le_total 0 x₂ with hx₂ | hx₂
    · exact hg_nonneg hx₁ hx₂
    · calc
        |g x₂ - g x₁| ≤ |g x₂ - g 0| + |g 0 - g x₁| := abs_sub_le _ _ _
        _ ≤ K * |x₂ - 0| + K * |0 - x₁| :=
              add_le_add (hg_nonpos (le_rfl : (0 : ℝ) ≤ 0) hx₂)
                (hg_nonneg hx₁ (le_rfl : (0 : ℝ) ≤ 0))
        _ = K * |x₂ - x₁| := by
              rw [sub_zero, zero_sub, abs_neg, abs_of_nonpos hx₂, abs_of_nonneg hx₁,
                abs_of_nonpos (by linarith)]
              ring
    · calc
        |g x₂ - g x₁| ≤ |g x₂ - g 0| + |g 0 - g x₁| := abs_sub_le _ _ _
        _ ≤ K * |x₂ - 0| + K * |0 - x₁| :=
              add_le_add (hg_nonneg (le_rfl : (0 : ℝ) ≤ 0) hx₂)
                (hg_nonpos hx₁ (le_rfl : (0 : ℝ) ≤ 0))
        _ = K * |x₂ - x₁| := by
              rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hx₂, abs_of_nonpos hx₁,
                abs_of_nonneg (by linarith)]
              ring
    · exact hg_nonpos hx₁ hx₂
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq,
    (hasDerivAt_steinSolution hh_cont hh_bdd x₁).deriv,
    (hasDerivAt_steinSolution hh_cont hh_bdd x₂).deriv]
  have hsplit :
      (steinCentered h x₁ + x₁ * steinSolution h x₁) -
        (steinCentered h x₂ + x₂ * steinSolution h x₂) =
      (steinCentered h x₁ - steinCentered h x₂) - (g x₂ - g x₁) := by
    dsimp only [g]; ring
  rw [hsplit]
  have hlip1 : |steinCentered h x₁ - steinCentered h x₂| ≤ (L : ℝ) * |x₁ - x₂| := by
    simpa only [Real.dist_eq] using hC_lip.dist_le_mul x₁ x₂
  have hlip2 : |g x₂ - g x₁| ≤ K * |x₁ - x₂| := by
    simpa only [abs_sub_comm] using hg_all x₁ x₂
  have hconst : (L : ℝ) + K = (steinDerivLipConst M L : ℝ) := by
    dsimp only [K, steinDerivLipConst, NNReal.coe_mk]
    rw [max_eq_left hM0]; ring
  calc
    |(steinCentered h x₁ - steinCentered h x₂) - (g x₂ - g x₁)|
        ≤ |steinCentered h x₁ - steinCentered h x₂| + |g x₂ - g x₁| := abs_sub _ _
    _ ≤ ((L : ℝ) + K) * |x₁ - x₂| := by linarith
    _ = (steinDerivLipConst M L : ℝ) * |x₁ - x₂| := by rw [hconst]

/-! ### 4. Smoothstep Approximations and Stein Convergence Criterion -/

/-- Upper piecewise-linear Lipschitz smoothstep approximation to `Set.indicator (Set.Iic t) 1`
supported on `(-∞, t + δ]`. -/
noncomputable def upperStepApprox (t δ x : ℝ) : ℝ :=
  max 0 (min 1 (1 - (x - t) / δ))

/-- Lower piecewise-linear Lipschitz smoothstep approximation to `Set.indicator (Set.Iic t) 1`
supported on `(-∞, t]`. -/
noncomputable def lowerStepApprox (t δ x : ℝ) : ℝ :=
  upperStepApprox (t - δ) δ x

private lemma upperStepApprox_nonneg (t δ x : ℝ) : 0 ≤ upperStepApprox t δ x :=
  le_max_left 0 _

private lemma upperStepApprox_le_one (t δ x : ℝ) : upperStepApprox t δ x ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

private lemma abs_upperStepApprox_le_one (t δ x : ℝ) : |upperStepApprox t δ x| ≤ 1 := by
  rw [abs_of_nonneg (upperStepApprox_nonneg t δ x)]
  exact upperStepApprox_le_one t δ x

private lemma indicator_Iic_le_upperStepApprox {t δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    Set.indicator (Set.Iic t) (1 : ℝ → ℝ) x ≤ upperStepApprox t δ x := by
  by_cases hx : x ≤ t
  · have hmem : x ∈ Set.Iic t := hx
    rw [Set.indicator_of_mem hmem, Pi.one_apply]
    have hge : 1 ≤ 1 - (x - t) / δ := by
      have : (x - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hδ.le
      linarith
    simp [upperStepApprox, min_eq_left hge]
  · have hmem : x ∉ Set.Iic t := hx
    rw [Set.indicator_of_notMem hmem]
    exact upperStepApprox_nonneg t δ x

private lemma upperStepApprox_le_indicator_Iic_add {t δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    upperStepApprox t δ x ≤ Set.indicator (Set.Iic (t + δ)) (1 : ℝ → ℝ) x := by
  by_cases hx : x ≤ t + δ
  · have hmem : x ∈ Set.Iic (t + δ) := hx
    rw [Set.indicator_of_mem hmem, Pi.one_apply]
    exact upperStepApprox_le_one t δ x
  · have hmem : x ∉ Set.Iic (t + δ) := hx
    rw [Set.indicator_of_notMem hmem]
    push Not at hx
    have hle : 1 - (x - t) / δ ≤ 0 := by
      have : 1 ≤ (x - t) / δ := (one_le_div hδ).mpr (by linarith)
      linarith
    simp [upperStepApprox, hle]

private lemma lipschitzWith_upperStepApprox (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (NNReal.mk δ⁻¹ (inv_nonneg.mpr hδ.le)) (upperStepApprox t δ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hlin : dist (1 - (x - t) / δ) (1 - (y - t) / δ) ≤ δ⁻¹ * dist x y := by
    rw [Real.dist_eq, Real.dist_eq,
      show (1 - (x - t) / δ) - (1 - (y - t) / δ) = -δ⁻¹ * (x - y) by field_simp [hδ.ne']; ring,
      abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hδ)]
  have h1 := ((LipschitzWith.id (α := ℝ)).const_min 1).dist_le_mul
    (1 - (x - t) / δ) (1 - (y - t) / δ)
  have h2 := ((LipschitzWith.id (α := ℝ)).const_max 0).dist_le_mul
    (min 1 (1 - (x - t) / δ)) (min 1 (1 - (y - t) / δ))
  simp only [id_eq, NNReal.coe_one, one_mul] at h1 h2
  exact h2.trans (h1.trans hlin)

private lemma abs_lowerStepApprox_le_one (t δ x : ℝ) : |lowerStepApprox t δ x| ≤ 1 :=
  abs_upperStepApprox_le_one (t - δ) δ x

private lemma indicator_Iic_sub_le_lowerStepApprox {t δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    Set.indicator (Set.Iic (t - δ)) (1 : ℝ → ℝ) x ≤ lowerStepApprox t δ x :=
  indicator_Iic_le_upperStepApprox hδ x

private lemma lowerStepApprox_le_indicator_Iic {t δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    lowerStepApprox t δ x ≤ Set.indicator (Set.Iic t) (1 : ℝ → ℝ) x := by
  simpa only [lowerStepApprox, sub_add_cancel] using
    upperStepApprox_le_indicator_Iic_add (t := t - δ) hδ x

private lemma lipschitzWith_lowerStepApprox (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (NNReal.mk δ⁻¹ (inv_nonneg.mpr hδ.le)) (lowerStepApprox t δ) :=
  lipschitzWith_upperStepApprox (t - δ) hδ

private lemma steinMean_indicator_Iic (s : ℝ) :
    steinMean (Set.indicator (Set.Iic s) (1 : ℝ → ℝ)) = standardNormalCdf s := by
  rw [steinMean_def, MeasureTheory.integral_indicator_one measurableSet_Iic,
    standardNormalCdf_def, ProbabilityTheory.cdf_eq_real]

private lemma integral_stein_op_eq_sub_steinMean {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {h : ℝ → ℝ} {M : ℝ} (hh_cont : Continuous h) (hh_bdd : ∀ y, |h y| ≤ M) :
    (∫ x, (deriv (steinSolution h) x - x * steinSolution h x) ∂ν) =
      (∫ x, h x ∂ν) - steinMean h := by
  simp only [deriv_steinSolution_sub_mul hh_cont hh_bdd]
  rw [integral_sub (integrable_of_bdd hh_cont.aestronglyMeasurable hh_bdd) (integrable_const _)]
  simp

/-- **Stein convergence criterion for sublevel probabilities**: if `μ : ℕ → Measure ℝ` is a
sequence of probability measures such that `𝔼_{μ_n}[f'(X) - X f(X)] → 0` for every bounded
Lipschitz `h : ℝ → ℝ` with Stein solution `f = steinSolution h`, then `(μ n).real (-∞, t]`
converges to `standardNormalCdf t` for every `t : ℝ`. -/
theorem tendsto_measureReal_Iic_standardNormal_of_stein (μ : ℕ → Measure ℝ)
    [∀ n, IsProbabilityMeasure (μ n)]
    (hstein : ∀ h : ℝ → ℝ, (∃ M : ℝ, ∀ y, |h y| ≤ M) → (∃ L : ℝ≥0, LipschitzWith L h) →
      Tendsto (fun n ↦ ∫ x, (deriv (steinSolution h) x - x * steinSolution h x) ∂(μ n))
        atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n ↦ (μ n).real (Set.Iic t)) atTop (𝓝 (standardNormalCdf t)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hsqrt_ge_one : 1 ≤ √(2 * π) :=
    Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  have hcdf_step (a b : ℝ) :
      |standardNormalCdf a - standardNormalCdf b| ≤ |a - b| := by
    have hlip := lipschitzWith_standardNormalCdf.dist_le_mul a b
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_mk] at hlip
    exact hlip.trans (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hsqrt_ge_one))
  have hcdf_up : standardNormalCdf (t + δ) - standardNormalCdf t ≤ ε / 2 := by
    have h := hcdf_step (t + δ) t
    rw [add_sub_cancel_left, abs_of_pos hδ] at h
    exact (le_abs_self _).trans h
  have hcdf_lo : standardNormalCdf t - standardNormalCdf (t - δ) ≤ ε / 2 := by
    have h := hcdf_step t (t - δ)
    rw [sub_sub_cancel, abs_of_pos hδ] at h
    exact (le_abs_self _).trans h
  let h_up : ℝ → ℝ := upperStepApprox t δ
  let h_lo : ℝ → ℝ := lowerStepApprox t δ
  have h_up_cont : Continuous h_up := (lipschitzWith_upperStepApprox t hδ).continuous
  have h_lo_cont : Continuous h_lo := (lipschitzWith_lowerStepApprox t hδ).continuous
  have h_up_lim : Tendsto (fun n ↦ (∫ x, h_up x ∂(μ n)) - steinMean h_up) atTop (𝓝 0) := by
    have h := hstein h_up ⟨1, abs_upperStepApprox_le_one t δ⟩
      ⟨⟨δ⁻¹, inv_nonneg.mpr hδ.le⟩, lipschitzWith_upperStepApprox t hδ⟩
    simpa only [integral_stein_op_eq_sub_steinMean h_up_cont (abs_upperStepApprox_le_one t δ)]
      using h
  have h_lo_lim : Tendsto (fun n ↦ (∫ x, h_lo x ∂(μ n)) - steinMean h_lo) atTop (𝓝 0) := by
    have h := hstein h_lo ⟨1, abs_lowerStepApprox_le_one t δ⟩
      ⟨⟨δ⁻¹, inv_nonneg.mpr hδ.le⟩, lipschitzWith_lowerStepApprox t hδ⟩
    simpa only [integral_stein_op_eq_sub_steinMean h_lo_cont (abs_lowerStepApprox_le_one t δ)]
      using h
  have h_up_mean : steinMean h_up ≤ standardNormalCdf (t + δ) := by
    rw [← steinMean_indicator_Iic (t + δ)]
    exact integral_mono
      (integrable_of_bdd h_up_cont.aestronglyMeasurable (abs_upperStepApprox_le_one t δ))
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
      (upperStepApprox_le_indicator_Iic_add hδ)
  have h_lo_mean : standardNormalCdf (t - δ) ≤ steinMean h_lo := by
    rw [← steinMean_indicator_Iic (t - δ)]
    exact integral_mono
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
      (integrable_of_bdd h_lo_cont.aestronglyMeasurable (abs_lowerStepApprox_le_one t δ))
      (indicator_Iic_sub_le_lowerStepApprox hδ)
  filter_upwards [h_up_lim.eventually (gt_mem_nhds (half_pos hε)),
    h_lo_lim.eventually (lt_mem_nhds (neg_lt_zero.mpr (half_pos hε)))] with n hn_up hn_lo
  have hmeas_up : (μ n).real (Set.Iic t) ≤ ∫ x, h_up x ∂(μ n) := by
    rw [← MeasureTheory.integral_indicator_one measurableSet_Iic]
    exact integral_mono
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
      (integrable_of_bdd h_up_cont.aestronglyMeasurable (abs_upperStepApprox_le_one t δ))
      (indicator_Iic_le_upperStepApprox hδ)
  have hmeas_lo : ∫ x, h_lo x ∂(μ n) ≤ (μ n).real (Set.Iic t) := by
    rw [← MeasureTheory.integral_indicator_one measurableSet_Iic]
    exact integral_mono
      (integrable_of_bdd h_lo_cont.aestronglyMeasurable (abs_lowerStepApprox_le_one t δ))
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
      (lowerStepApprox_le_indicator_Iic hδ)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Stein convergence in distribution to `gaussianReal 0 1`**: if `μ : ℕ → Measure ℝ` is a
sequence of probability measures satisfying Stein's asymptotic identity for all bounded Lipschitz
test functions, then `μ` converges in distribution to `ProbabilityTheory.gaussianReal 0 1`. -/
theorem tendstoInDistribution_id_gaussianReal_of_stein (μ : ℕ → Measure ℝ)
    [∀ n, IsProbabilityMeasure (μ n)]
    (hstein : ∀ h : ℝ → ℝ, (∃ M : ℝ, ∀ y, |h y| ≤ M) → (∃ L : ℝ≥0, LipschitzWith L h) →
      Tendsto (fun n ↦ ∫ x, (deriv (steinSolution h) x - x * steinSolution h x) ∂(μ n))
        atTop (𝓝 0)) :
    MeasureTheory.TendstoInDistribution (fun _ : ℕ ↦ (id : ℝ → ℝ)) Filter.atTop (id : ℝ → ℝ)
      μ (ProbabilityTheory.gaussianReal 0 1) := by
  have : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hnull : NullSingletonClass ((ProbabilityTheory.gaussianReal 0 1).map (id : ℝ → ℝ)) := by
    rwa [Measure.map_id]
  refine (MeasureTheory.tendstoInDistribution_iff_tendsto_sSup_abs_measureReal_le_sub
    (fun _ ↦ aemeasurable_id) aemeasurable_id).mpr ?_
  have hkol := ProbabilityTheory.tendsto_kolmogorovCdfDist_of_pointwise
    (Eventually.of_forall fun n ↦ ProbabilityTheory.monotone_cdf (μ n))
    (Eventually.of_forall fun n x ↦ (ProbabilityTheory.isCdf_cdf (μ n)).mem_Icc x)
    (ProbabilityTheory.monotone_cdf (ProbabilityTheory.gaussianReal 0 1))
    (Measure.continuous_cdf_of_noAtoms (ProbabilityTheory.gaussianReal 0 1))
    (ProbabilityTheory.tendsto_cdf_atBot (ProbabilityTheory.gaussianReal 0 1))
    (ProbabilityTheory.tendsto_cdf_atTop (ProbabilityTheory.gaussianReal 0 1))
    (fun x ↦ by
      simpa only [ProbabilityTheory.cdf_eq_real, standardNormalCdf_def] using
        tendsto_measureReal_Iic_standardNormal_of_stein μ hstein x)
  refine hkol.congr fun n ↦ ?_
  rw [ProbabilityTheory.kolmogorovCdfDist_def]
  congr 1; ext _
  simp only [Set.mem_range, id_eq, ProbabilityTheory.cdf_eq_real]
  rfl

/-- Pushforward form of `tendstoInDistribution_id_gaussianReal_of_stein` for sequences of real
random variables `X : (n : ℕ) → Ω n → ℝ` on varying probability spaces `(Ω n, P n)`. -/
theorem tendstoInDistribution_of_stein {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Ω n → ℝ} (hX : ∀ n, AEMeasurable (X n) (P n))
    (hstein : ∀ h : ℝ → ℝ, (∃ M : ℝ, ∀ y, |h y| ≤ M) → (∃ L : ℝ≥0, LipschitzWith L h) →
      Tendsto (fun n ↦
        ∫ ω, (deriv (steinSolution h) (X n ω) - X n ω * steinSolution h (X n ω)) ∂(P n))
        atTop (𝓝 0)) :
    MeasureTheory.TendstoInDistribution X Filter.atTop (id : ℝ → ℝ)
      P (ProbabilityTheory.gaussianReal 0 1) := by
  have hpush : TendstoInDistribution (fun _ : ℕ ↦ (id : ℝ → ℝ)) atTop (id : ℝ → ℝ)
      (fun n ↦ (P n).map (X n)) (ProbabilityTheory.gaussianReal 0 1) := by
    refine tendstoInDistribution_id_gaussianReal_of_stein (fun n ↦ (P n).map (X n)) ?_
    rintro h ⟨M, hM⟩ ⟨L, hL⟩
    have hh_cont : Continuous h := hL.continuous
    have hop_cont : Continuous (fun x : ℝ ↦ deriv (steinSolution h) x - x * steinSolution h x) := by
      simp_rw [deriv_steinSolution_sub_mul hh_cont hM]
      exact hh_cont.sub continuous_const
    refine (hstein h ⟨M, hM⟩ ⟨L, hL⟩).congr fun n ↦ ?_
    rw [integral_map (hX n) hop_cont.aestronglyMeasurable]
  refine ⟨hX, aemeasurable_id, ?_⟩
  simpa only [Measure.map_id] using hpush.tendsto

end Papers.arxiv_2402_14764
