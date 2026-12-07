module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kolade Adjibi, Allan Martinez, Miguel
   Mascorro, Carlos Montes, Tamer Oraby, Rita Sandoval, Erwin Suazo, "Exact Solutions of
   Stochastic Burgers-KdV Equation with variable coefficients", arXiv:2403.19959 (v1),
   https://arxiv.org/abs/2403.19959. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.HermiteMartingale
public import Papers.arxiv_2403_19959.Defs
public import Papers.arxiv_2403_19959.TravelingWaves

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Uniqueness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_19959.GaussianSDE
import Papers.arxiv_2403_19959.ItoChainRule
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Multiplicative-Noise Linear KdV Reduction and Gauge Exponent

This module formalizes Section 3 Proposition 1 (Eqs. (3.13)–(3.15), lines 505–541) and its
application to the variable-coefficient multiplicative-noise linear KdV SPDE Eq. (1.3)
(lines 137–143) of Adjibi et al., *Exact Solutions of Stochastic Burgers-KdV Equation with Variable
Coefficients* (`arXiv:2403.19959v1`), together with formal counterexamples documenting source
discrepancies for `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2403_19959.multiplicativeGaugeExponent`,
  `Papers.arxiv_2403_19959.isItoProcess_multiplicativeGaugeExponent`,
  `Papers.arxiv_2403_19959.isItoProcess_exp_multiplicativeGaugeExponent`,
  `Papers.arxiv_2403_19959.isItoProcess_exp_neg_multiplicativeGaugeExponent`
* `Papers.arxiv_2403_19959.multiplicativeNoise_reduction_pointwiseLinear`
* `Papers.arxiv_2403_19959.multiplicativeLinearKdV_iff_detLinearKdV`,
  `Papers.arxiv_2403_19959.solvesMultiplicativeLinearKdVSPDE_of_solvesDetLinearKdV`,
  `Papers.arxiv_2403_19959.solvesMultiplicativeLinearKdVSPDEOn_of_solvesDetLinearKdVOn`
* `Papers.arxiv_2403_19959.deriv_mul_exp_multiplicativeGaugeExponent`,
  `Papers.arxiv_2403_19959.not_solvesDetLinearKdVOn_xDependent_gauge_dispWave`,
  `Papers.arxiv_2403_19959.not_isItoProcess_lebesgue_stochastic_dE`

## Source correspondence

* `main.tex` (`arXiv:2403.19959v1`):
  Eq. (1.3) (Section 1, lines 137–143) and Proposition 1 (Eqs. (3.13)–(3.15), Section 3,
  lines 505–541).

## Formalization Notes

* In Eq. (3.13) (line 509), the printed integral `-\int_0^t \sigma(s) W_s` omits the
  Itô differential `d` (`-\int_0^t \sigma(s)\, dW_s`); `not_isItoProcess_lebesgue_stochastic_dE`
  shows that reading Eq. (3.13) as a Lebesgue integral `\int_0^t W_s\, ds` fails
  Eq. (3.15) on standard Wiener space.
* In Proposition 1 (lines 509–522), the gauge exponent `X_t(x)` must use a spatially uniform
  reference parameter `x₀` rather than the spatial PDE variable `z` when applied to
  Eq. (1.3); `deriv_mul_exp_multiplicativeGaugeExponent` and
  `not_solvesDetLinearKdVOn_xDependent_gauge_dispWave` demonstrate the spurious spatial-derivative
  terms and PDE failure under an `x`-dependent gauge `w(t, z) = v(t, z) \exp(z)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2403_19959

/-! ### 1. Multiplicative Gauge Exponent and Exponential Itô Differentials -/

section GaugeExponent

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Stochastic gauge exponent
`X_t(x) = x + (1 / 2) ∫_0^t σ(s)^2 ds - ∫_0^t σ(s) dW_s`
for the multiplicative-noise reduction. -/
@[nolint defsWithUnderscore]
def multiplicativeGaugeExponent (hW : IsFilteredPreBrownianReal ℱ W P) (σ : ℝ≥0 → ℝ)
    (x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x + (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..(t : ℝ), (σ s.toNNReal) ^ 2) -
    deterministicItoIntegral hW σ 0 t ω

/-- Unapplied definitional characterization of `multiplicativeGaugeExponent`. -/
theorem multiplicativeGaugeExponent_def (hW : IsFilteredPreBrownianReal ℱ W P) (σ : ℝ≥0 → ℝ)
    (x : ℝ) :
    multiplicativeGaugeExponent hW σ x = fun (t : ℝ≥0) ω ↦
      x + (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..(t : ℝ), (σ s.toNNReal) ^ 2) -
        deterministicItoIntegral hW σ 0 t ω := by
  rfl

/-- Pointwise evaluation formula for `multiplicativeGaugeExponent`. -/
@[simp]
theorem multiplicativeGaugeExponent_apply (hW : IsFilteredPreBrownianReal ℱ W P) (σ : ℝ≥0 → ℝ)
    (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    multiplicativeGaugeExponent hW σ x t ω =
      x + (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..(t : ℝ), (σ s.toNNReal) ^ 2) -
        deterministicItoIntegral hW σ 0 t ω := by
  rfl

/-- Initial value of `multiplicativeGaugeExponent` at `t = 0`. -/
theorem multiplicativeGaugeExponent_zero (hW : IsFilteredPreBrownianReal ℱ W P) (σ : ℝ≥0 → ℝ)
    (x : ℝ) (ω : Ω) :
    multiplicativeGaugeExponent hW σ x 0 ω = x := by
  simp [multiplicativeGaugeExponent_apply]

/-- Spatial-shift additivity of `multiplicativeGaugeExponent`. -/
theorem multiplicativeGaugeExponent_eq_add (hW : IsFilteredPreBrownianReal ℱ W P) (σ : ℝ≥0 → ℝ)
    (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    multiplicativeGaugeExponent hW σ x t ω =
      x + multiplicativeGaugeExponent hW σ 0 t ω := by
  simp only [multiplicativeGaugeExponent_apply, zero_add]
  ring

private lemma isItoProcess_det_integral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (x : ℝ) {C : ℝ≥0 → ℝ} (hC : Continuous C) :
    IsItoProcess ℱ W P
      (fun t _ ↦ x + ∫ s in (0 : ℝ)..(t : ℝ), C s.toNNReal) (fun t _ ↦ C t) 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hC_bi := brownianIntegrable_deterministic (ℱ := ℱ) (P := P) hC
  have hc_real : Continuous (fun s : ℝ ↦ C s.toNNReal) := hC.comp continuous_real_toNNReal
  have hA_cont : Continuous (fun t : ℝ≥0 ↦ x + ∫ s in (0 : ℝ)..(t : ℝ), C s.toNNReal) :=
    continuous_const.add
      ((intervalIntegral.continuous_primitive (fun a b ↦ hc_real.intervalIntegrable a b) 0).comp
        NNReal.continuous_coe)
  refine ⟨hW, hc, (hA_cont.measurable.comp ℱ.measurable_fst_predictable).stronglyMeasurable,
    .of_forall fun _ ↦ hA_cont,
    (hC.measurable.comp ℱ.measurable_fst_predictable).stronglyMeasurable,
    hC_bi.locallyBrownianIntegrable.ae_integrableOn,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t
  simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero, h0 t, Pi.zero_apply]
  rw [← NNReal.coe_zero,
    ← setIntegral_Ioc_nnvolume_eq_intervalIntegral zero_le (fun s ↦ C s.toNNReal)]
  simp only [Real.toNNReal_coe]

/-- For continuous `σ : ℝ≥0 → ℝ`, the gauge exponent `multiplicativeGaugeExponent hW σ x` is a
continuous Brownian Itô process with drift `(1 / 2) * σ(t)^2` and diffusion `-σ(t)`. -/
theorem isItoProcess_multiplicativeGaugeExponent (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {σ : ℝ≥0 → ℝ} (hσ : Continuous σ) (x : ℝ) :
    IsItoProcess ℱ W P (multiplicativeGaugeExponent hW σ x)
      (fun t _ ↦ (1 / 2 : ℝ) * (σ t) ^ 2) (fun t _ ↦ -σ t) := by
  have hC : Continuous (fun t ↦ (1 / 2 : ℝ) * (σ t) ^ 2) := continuous_const.mul (hσ.pow 2)
  have hdrift := isItoProcess_det_integral hW hc x hC
  have hstoch := isItoProcess_smul (-1)
    (isItoProcess_deterministicItoIntegral_zero hW hc hσ.measurable
      (locallyBounded_of_continuous hσ))
  refine isItoProcess_congr (hdrift.add hstoch) ?_ ?_ ?_
  · ext t ω
    simp only [Pi.add_apply, multiplicativeGaugeExponent_apply]
    rw [intervalIntegral.integral_const_mul]
    ring
  · ext t ω; simp
  · ext t ω; simp

private lemma isItoProcess_exp_neg_of_half_sq {X E : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X
      (fun t ω ↦ (1 / 2 : ℝ) * (E t ω) ^ 2) (fun t ω ↦ -E t ω)) :
    IsItoProcess ℱ W P (fun t ω ↦ Real.exp (-X t ω)) 0
      (fun t ω ↦ Real.exp (-X t ω) * E t ω) := by
  have hcomp := (isItoProcess_smul (-1) hX).comp_contDiff Real.contDiff_exp
  refine isItoProcess_congr hcomp (by ext t ω; simp) ?_ ?_
  · ext t ω
    simp only [Real.deriv_exp, Pi.zero_apply]
    ring
  · ext t ω
    simp only [Real.deriv_exp]
    ring_nf

/-- Exponential Itô differential for `exp (multiplicativeGaugeExponent hW σ x)`:
`d(e^{X_t}) = e^{X_t} (σ(t)^2 dt - σ(t) dW_t)`. -/
theorem isItoProcess_exp_multiplicativeGaugeExponent (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {σ : ℝ≥0 → ℝ} (hσ : Continuous σ) (x : ℝ) :
    IsItoProcess ℱ W P
      (fun t ω ↦ Real.exp (multiplicativeGaugeExponent hW σ x t ω))
      (fun t ω ↦ Real.exp (multiplicativeGaugeExponent hW σ x t ω) * (σ t) ^ 2)
      (fun t ω ↦ -Real.exp (multiplicativeGaugeExponent hW σ x t ω) * σ t) := by
  have hcomp := (isItoProcess_multiplicativeGaugeExponent hW hc hσ x).comp_contDiff
    Real.contDiff_exp
  refine isItoProcess_congr hcomp rfl ?_ ?_
  · ext t ω
    simp only [Real.deriv_exp]
    ring
  · ext t ω
    simp only [Real.deriv_exp]
    ring

/-- Negative exponential Itô differential for `exp (-multiplicativeGaugeExponent hW σ x)`:
`d(e^{-X_t}) = e^{-X_t} σ(t) dW_t` with zero drift. -/
theorem isItoProcess_exp_neg_multiplicativeGaugeExponent (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {σ : ℝ≥0 → ℝ} (hσ : Continuous σ) (x : ℝ) :
    IsItoProcess ℱ W P
      (fun t ω ↦ Real.exp (-multiplicativeGaugeExponent hW σ x t ω))
      0
      (fun t ω ↦ Real.exp (-multiplicativeGaugeExponent hW σ x t ω) * σ t) :=
  isItoProcess_exp_neg_of_half_sq (isItoProcess_multiplicativeGaugeExponent hW hc hσ x)

end GaugeExponent

/-! ### 2. Pointwise-Linear Multiplicative-Noise Reduction -/

section PointwiseLinearReduction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma isItoProcess_mul_exp_gauge_iff (hW : IsFilteredPreBrownianReal ℱ W P)
    {σ : ℝ≥0 → ℝ} (hσ : Continuous σ) (x : ℝ) (u μ_u : ℝ≥0 → Ω → ℝ) :
    IsItoProcess ℱ W P u μ_u (fun t ω ↦ σ t * u t ω) ↔
      IsItoProcess ℱ W P
        (fun t ω ↦ u t ω * Real.exp (multiplicativeGaugeExponent hW σ x t ω))
        (fun t ω ↦ Real.exp (multiplicativeGaugeExponent hW σ x t ω) * μ_u t ω) 0 := by
  constructor
  · intro hu
    have hE := isItoProcess_exp_multiplicativeGaugeExponent hW hu.ae_continuous_W hσ x
    refine isItoProcess_congr (isItoProcess_mul hu hE) rfl ?_ ?_
    · ext t ω; ring
    · ext t ω; simp only [Pi.zero_apply]; ring
  · intro hv
    have hEn := isItoProcess_exp_neg_multiplicativeGaugeExponent hW hv.ae_continuous_W hσ x
    refine isItoProcess_congr (isItoProcess_mul hv hEn) ?_ ?_ ?_
    · ext t ω
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    · ext t ω
      simp only [Pi.zero_apply, mul_zero, add_zero, zero_mul, zero_add]
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    · ext t ω
      simp only [Pi.zero_apply, mul_zero, add_zero]
      rw [mul_assoc (u t ω), ← mul_assoc (Real.exp _), ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, one_mul]
      ring

/-- Bidirectional pointwise-linear multiplicative-noise gauge reduction: for continuous `σ`,
fixed parameter `x : ℝ`, and any map `f : ℝ≥0 → ℝ → ℝ → ℝ` homogeneous in its third argument
(`f t x (c * y) = c * f t x y`), a process `u` solves
`du = f(t, x, u) dt + σ(t) u dW_t` if and only if
`v_t = u_t exp(X_t(x))` solves `dv = f(t, x, v) dt` with zero diffusion. -/
theorem multiplicativeNoise_reduction_pointwiseLinear
    (hW : IsFilteredPreBrownianReal ℱ W P) {σ : ℝ≥0 → ℝ} (hσ : Continuous σ) (x : ℝ)
    {f : ℝ≥0 → ℝ → ℝ → ℝ} (hf_hom : ∀ t c y, f t x (c * y) = c * f t x y)
    (u : ℝ≥0 → Ω → ℝ) :
    IsItoProcess ℱ W P u (fun t ω ↦ f t x (u t ω)) (fun t ω ↦ σ t * u t ω) ↔
      IsItoProcess ℱ W P
        (fun t ω ↦ u t ω * Real.exp (multiplicativeGaugeExponent hW σ x t ω))
        (fun t ω ↦ f t x (u t ω * Real.exp (multiplicativeGaugeExponent hW σ x t ω))) 0 := by
  have heq : (fun t ω ↦ Real.exp (multiplicativeGaugeExponent hW σ x t ω) * f t x (u t ω)) =
      fun t ω ↦ f t x (u t ω * Real.exp (multiplicativeGaugeExponent hW σ x t ω)) := by
    ext t ω
    rw [← hf_hom t (Real.exp (multiplicativeGaugeExponent hW σ x t ω)) (u t ω), mul_comm (u t ω)]
  rw [← heq]
  exact isItoProcess_mul_exp_gauge_iff hW hσ x u (fun t ω ↦ f t x (u t ω))

end PointwiseLinearReduction

/-! ### 3. Application to the Multiplicative-Noise Linear KdV SPDE (Eq. (1.3)) -/

section MultiplicativeLinearKdV

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma linearKdVSpatialOp_mul_const (δ μ α γ : ℝ → ℝ) (w : ℝ → ℝ) (c t z : ℝ) :
    linearKdVSpatialOp δ μ α γ (fun y ↦ w y * c) t z =
      c * linearKdVSpatialOp δ μ α γ w t z := by
  simp only [linearKdVSpatialOp_apply, deriv_mul_const_field, deriv2_mul_const_field,
    deriv3_mul_const_field]
  ring

/-- Global gauge equivalence for the multiplicative-noise linear KdV SPDE:
for any spatially uniform reference point `x₀ : ℝ`, `u` satisfies
`SolvesMultiplicativeLinearKdVSPDE ℱ W P δ μ α γ σ u` if and only if
`v t z ω = u t z ω * Real.exp (multiplicativeGaugeExponent hW (fun s ↦ σ (s : ℝ)) x₀ t ω)`
has `C³` spatial paths `P`-almost surely and solves the zero-diffusion evolution equation
`dv = linearKdVSpatialOp δ μ α γ (v t · ω) (t : ℝ) z dt`. -/
theorem multiplicativeLinearKdV_iff_detLinearKdV
    (hW : IsFilteredPreBrownianReal ℱ W P) {σ : ℝ → ℝ}
    (hσ : Continuous (fun s : ℝ≥0 ↦ σ (s : ℝ))) (x₀ : ℝ)
    (δ μ α γ : ℝ → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ) :
    SolvesMultiplicativeLinearKdVSPDE ℱ W P δ μ α γ σ u ↔
      let v : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦
        u t z ω * Real.exp (multiplicativeGaugeExponent hW (fun s ↦ σ (s : ℝ)) x₀ t ω)
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContDiff ℝ 3 (fun z ↦ v t z ω)) ∧
      ∀ z : ℝ, IsItoProcess ℱ W P (fun t ω ↦ v t z ω)
        (fun t ω ↦ linearKdVSpatialOp δ μ α γ (fun y ↦ v t y ω) (t : ℝ) z) 0 := by
  dsimp only
  let σ_nn : ℝ≥0 → ℝ := fun s ↦ σ (s : ℝ)
  have hcd_iff : (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContDiff ℝ 3 (fun z ↦ u t z ω)) ↔
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContDiff ℝ 3 (fun z ↦
        u t z ω * Real.exp (multiplicativeGaugeExponent hW σ_nn x₀ t ω)) := by
    refine ⟨fun hu ↦ hu.mono fun ω hω t ↦ (hω t).mul contDiff_const,
      fun hv ↦ hv.mono fun ω hω t ↦ ?_⟩
    have hrew : (fun z ↦ u t z ω) = fun z ↦
        (u t z ω * Real.exp (multiplicativeGaugeExponent hW σ_nn x₀ t ω)) *
          Real.exp (-multiplicativeGaugeExponent hW σ_nn x₀ t ω) := by
      ext z
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [hrew]
    exact (hω t).mul contDiff_const
  have hito_iff (z : ℝ) :
      IsItoProcess ℱ W P (fun t ω ↦ u t z ω)
        (fun t ω ↦ linearKdVSpatialOp δ μ α γ (fun y ↦ u t y ω) (t : ℝ) z)
        (fun t ω ↦ σ (t : ℝ) * u t z ω) ↔
      IsItoProcess ℱ W P
        (fun t ω ↦ u t z ω * Real.exp (multiplicativeGaugeExponent hW σ_nn x₀ t ω))
        (fun t ω ↦ linearKdVSpatialOp δ μ α γ
          (fun y ↦ u t y ω * Real.exp (multiplicativeGaugeExponent hW σ_nn x₀ t ω))
          (t : ℝ) z) 0 := by
    have hdrift :
        (fun t ω ↦ Real.exp (multiplicativeGaugeExponent hW σ_nn x₀ t ω) *
          linearKdVSpatialOp δ μ α γ (fun y ↦ u t y ω) (t : ℝ) z) =
        fun t ω ↦ linearKdVSpatialOp δ μ α γ
          (fun y ↦ u t y ω * Real.exp (multiplicativeGaugeExponent hW σ_nn x₀ t ω))
          (t : ℝ) z := by
      ext t ω
      exact (linearKdVSpatialOp_mul_const δ μ α γ (fun y ↦ u t y ω)
        (Real.exp (multiplicativeGaugeExponent hW σ_nn x₀ t ω)) (t : ℝ) z).symm
    rw [← hdrift]
    exact isItoProcess_mul_exp_gauge_iff hW hσ x₀ (fun t ω ↦ u t z ω)
      (fun t ω ↦ linearKdVSpatialOp δ μ α γ (fun y ↦ u t y ω) (t : ℝ) z)
  rw [solvesMultiplicativeLinearKdVSPDE_iff, hcd_iff]
  exact and_congr Iff.rfl (forall_congr' hito_iff)

/-- Constructing a global classical solution of the multiplicative-noise linear KdV SPDE
`du = linearKdVSpatialOp δ μ α γ u dt + σ u dW_t` from a deterministic classical solution `v` of
`SolvesDetLinearKdV δ μ α γ v` with initial profile `v 0 = φ`. -/
theorem solvesMultiplicativeLinearKdVSPDE_of_solvesDetLinearKdV
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {δ μ α γ σ : ℝ → ℝ} (hσ : Continuous (fun s : ℝ≥0 ↦ σ (s : ℝ)))
    {v : ℝ → ℝ → ℝ} (hv : SolvesDetLinearKdV δ μ α γ v)
    {φ : ℝ → ℝ} (hv0 : ∀ z, v 0 z = φ z) :
    let u : ℝ≥0 → ℝ → Ω → ℝ := fun (t : ℝ≥0) z ω ↦
      v (t : ℝ) z * Real.exp (-multiplicativeGaugeExponent hW (fun s ↦ σ (s : ℝ)) 0 t ω)
    SolvesMultiplicativeLinearKdVSPDE ℱ W P δ μ α γ σ u ∧
      (∀ z ω, u 0 z ω = φ z) ∧
      ∀ (t : ℝ≥0) z ω, v (t : ℝ) z =
        u t z ω * Real.exp (multiplicativeGaugeExponent hW (fun s ↦ σ (s : ℝ)) 0 t ω) := by
  have hvu (t : ℝ≥0) (z : ℝ) (ω : Ω) :
      (v (t : ℝ) z * Real.exp (-multiplicativeGaugeExponent hW (fun s ↦ σ (s : ℝ)) 0 t ω)) *
        Real.exp (multiplicativeGaugeExponent hW (fun s ↦ σ (s : ℝ)) 0 t ω) = v (t : ℝ) z := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  dsimp only
  refine ⟨?_, fun z ω ↦ ?_, fun t z ω ↦ (hvu t z ω).symm⟩
  · rw [multiplicativeLinearKdV_iff_detLinearKdV hW hσ 0 δ μ α γ]
    dsimp only
    simp_rw [hvu]
    refine ⟨.of_forall fun _ t ↦ hv.contDiff_space (t : ℝ), fun z ↦ ?_⟩
    have hv_t : ContDiff ℝ 1 (fun s ↦ v s z) :=
      (hv.contDiff_uncurry.comp (contDiff_id.prodMk contDiff_const)).of_le one_le_two
    refine isItoProcess_congr (isItoProcess_det hW hc hv_t) rfl ?_ rfl
    ext t ω
    rw [linearKdVSpatialOp_apply, ← hv.pde (t : ℝ) z]
  · simp [hv0]

private lemma X_on_eq_sub_global (hW : IsFilteredPreBrownianReal ℱ W P)
    {t₀ T : ℝ≥0} {σ : ℝ → ℝ} (hσ_ext : Continuous (restrictIcc (t₀ : ℝ) (T : ℝ) σ))
    (t : ℝ≥0) (ω : Ω) :
    (1 / 2 : ℝ) * (∫ s in (t₀ : ℝ)..(t : ℝ), restrictIcc (t₀ : ℝ) (T : ℝ) σ s ^ 2) -
        deterministicItoIntegral hW (fun s ↦ restrictIcc (t₀ : ℝ) (T : ℝ) σ (s : ℝ)) t₀ t ω =
      multiplicativeGaugeExponent hW (fun s ↦ restrictIcc (t₀ : ℝ) (T : ℝ) σ (s : ℝ)) 0 t ω -
        multiplicativeGaugeExponent hW (fun s ↦ restrictIcc (t₀ : ℝ) (T : ℝ) σ (s : ℝ))
          0 t₀ ω := by
  let σ_ext := restrictIcc (t₀ : ℝ) (T : ℝ) σ
  let σ_nn : ℝ≥0 → ℝ := fun s ↦ σ_ext (s : ℝ)
  have hint_sq : ∀ a b : ℝ, IntervalIntegrable (fun s : ℝ ↦ σ_ext s ^ 2) volume a b :=
    fun a b ↦ (hσ_ext.pow 2).intervalIntegrable a b
  have hI_sub : (∫ s in (0 : ℝ)..(t : ℝ), (σ_nn s.toNNReal) ^ 2) -
      (∫ s in (0 : ℝ)..(t₀ : ℝ), (σ_nn s.toNNReal) ^ 2) =
      ∫ s in (t₀ : ℝ)..(t : ℝ), σ_ext s ^ 2 := by
    have heq1 : ∫ s in (0 : ℝ)..(t : ℝ), (σ_nn s.toNNReal) ^ 2 =
        ∫ s in (0 : ℝ)..(t : ℝ), σ_ext s ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le t.coe_nonneg] at hs
      simp [σ_nn, Real.coe_toNNReal s hs.1]
    have heq2 : ∫ s in (0 : ℝ)..(t₀ : ℝ), (σ_nn s.toNNReal) ^ 2 =
        ∫ s in (0 : ℝ)..(t₀ : ℝ), σ_ext s ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le t₀.coe_nonneg] at hs
      simp [σ_nn, Real.coe_toNNReal s hs.1]
    rw [heq1, heq2]
    exact intervalIntegral.integral_interval_sub_left (hint_sq 0 t) (hint_sq 0 t₀)
  have hito_sub := deterministicItoIntegral_add_adjacent hW σ_nn 0 t₀ t ω
  simp only [multiplicativeGaugeExponent_apply, zero_add]
  linarith [hI_sub, hito_sub]

private lemma isItoProcess_clamped_gauge (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (t₀ : ℝ≥0) {σ_nn : ℝ≥0 → ℝ}
    (hσ_nn : Continuous σ_nn) :
    let σ_cut : ℝ≥0 → ℝ := fun s ↦ if t₀ < s then σ_nn s else 0
    let X_clamped : ℝ≥0 → Ω → ℝ := fun t ω ↦
      (1 / 2 : ℝ) * (∫ s in Ioc 0 t, (σ_cut s) ^ 2 ∂nnvolume) -
        hW.itoIntegral (fun s _ ↦ σ_cut s) t ω
    BrownianIntegrable ℱ P (fun s _ ↦ σ_cut s) ∧
      IsItoProcess ℱ W P X_clamped (fun t _ ↦ (1 / 2 : ℝ) * (σ_cut t) ^ 2)
        (fun t _ ↦ -σ_cut t) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let σ_cut : ℝ≥0 → ℝ := fun s ↦ if t₀ < s then σ_nn s else 0
  have hσ_cut_meas : Measurable σ_cut := hσ_nn.measurable.ite measurableSet_Ioi measurable_const
  have hσ_cut_bi : BrownianIntegrable ℱ P (fun s _ ↦ σ_cut s) :=
    brownianIntegrable_deterministic_of_measurable_bdd hσ_cut_meas fun T₀ ↦ by
      obtain ⟨C, hC⟩ :=
        (isCompact_Icc (a := (0 : ℝ≥0)) (b := T₀)).exists_bound_of_continuousOn hσ_nn.continuousOn
      refine ⟨max C 0, fun t ht ↦ ?_⟩
      dsimp only [σ_cut]
      split_ifs
      · exact (hC t (Ioc_subset_Icc_self ht)).trans (le_max_left C 0)
      · rw [abs_zero]; exact le_max_right C 0
  have hint_sq : ∀ S : ℝ≥0,
      IntegrableOn (fun s ↦ (1 / 2 : ℝ) * (σ_cut s) ^ 2) (Ioc 0 S) nnvolume := by
    intro S
    have hrew : (fun s ↦ (1 / 2 : ℝ) * (σ_cut s) ^ 2) =
        (Ioi t₀).indicator (fun s ↦ (1 / 2 : ℝ) * (σ_nn s) ^ 2) := by
      ext s; simp [σ_cut, Set.indicator_apply]
    rw [hrew, integrableOn_indicator_iff (measurableSet_Ioi (α := ℝ≥0)).nullMeasurableSet]
    exact ((continuous_const.mul (hσ_nn.pow 2)).integrableOn_Ioc).mono_set inter_subset_right
  have hA_cont : Continuous (fun t : ℝ≥0 ↦ ∫ s in Ioc 0 t, (1 / 2 : ℝ) * (σ_cut s) ^ 2 ∂nnvolume) :=
    continuous_integral_Ioc_of_forall_integrable hint_sq
  have hA_ito : IsItoProcess ℱ W P
      (fun t _ ↦ ∫ s in Ioc 0 t, (1 / 2 : ℝ) * (σ_cut s) ^ 2 ∂nnvolume)
      (fun t _ ↦ (1 / 2 : ℝ) * (σ_cut t) ^ 2) 0 := by
    refine ⟨hW, hc, (hA_cont.measurable.comp ℱ.measurable_fst_predictable).stronglyMeasurable,
      .of_forall fun _ ↦ hA_cont,
      ((measurable_const.mul (hσ_cut_meas.pow_const 2)).comp
        ℱ.measurable_fst_predictable).stronglyMeasurable,
      .of_forall fun _ S ↦ hint_sq S,
      (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
    filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t
    simp [h0 t]
  have hI_ito := isItoProcess_smul (-1) (isItoProcess_itoIntegral_det hW hc hσ_cut_bi)
  refine ⟨hσ_cut_bi, isItoProcess_congr (hA_ito.add hI_ito) ?_ ?_ ?_⟩
  · ext t ω
    simp only [Pi.add_apply, integral_const_mul]
    ring
  · ext t ω
    dsimp only [σ_cut]
    simp only [Pi.add_apply, Pi.zero_apply, mul_zero, add_zero]
  · ext t ω
    simp only [Pi.add_apply, Pi.zero_apply, zero_add]
    ring

/-- Localized `[t₀, T]` (`t₀ ≤ T`) construction of a classical solution of the
multiplicative-noise linear KdV SPDE from a deterministic classical solution `v` of
`SolvesDetLinearKdVOn (t₀ : ℝ) (T : ℝ) δ μ α γ v` with initial profile `v (t₀ : ℝ) = φ`. -/
theorem solvesMultiplicativeLinearKdVSPDEOn_of_solvesDetLinearKdVOn
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {t₀ T : ℝ≥0} (ht : t₀ ≤ T) {δ μ α γ σ : ℝ → ℝ}
    (hσ : ContinuousOn σ (Icc (t₀ : ℝ) (T : ℝ)))
    {v : ℝ → ℝ → ℝ} (hv : SolvesDetLinearKdVOn (t₀ : ℝ) (T : ℝ) δ μ α γ v)
    {φ : ℝ → ℝ} (hv0 : ∀ z, v (t₀ : ℝ) z = φ z) :
    let σ_ext : ℝ → ℝ := restrictIcc (t₀ : ℝ) (T : ℝ) σ
    let X_on : ℝ≥0 → Ω → ℝ := fun t ω ↦
      (1 / 2 : ℝ) * (∫ s in (t₀ : ℝ)..(t : ℝ), σ_ext s ^ 2) -
        deterministicItoIntegral hW (fun s ↦ σ_ext (s : ℝ)) t₀ t ω
    let u : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦ v (t : ℝ) z * Real.exp (-X_on t ω)
    SolvesMultiplicativeLinearKdVSPDEOn ℱ W P t₀ T δ μ α γ σ u ∧ ∀ z ω, u t₀ z ω = φ z := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let σ_ext : ℝ → ℝ := restrictIcc (t₀ : ℝ) (T : ℝ) σ
  let σ_nn : ℝ≥0 → ℝ := fun s ↦ σ_ext (s : ℝ)
  have hσ_ext : Continuous σ_ext := continuous_restrictIcc (NNReal.coe_le_coe.mpr ht) hσ
  have hσ_nn : Continuous σ_nn := hσ_ext.comp NNReal.continuous_coe
  let X_on : ℝ≥0 → Ω → ℝ := fun t ω ↦
    (1 / 2 : ℝ) * (∫ s in (t₀ : ℝ)..(t : ℝ), σ_ext s ^ 2) -
      deterministicItoIntegral hW σ_nn t₀ t ω
  let u : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦ v (t : ℝ) z * Real.exp (-X_on t ω)
  have hu_init (z : ℝ) (ω : Ω) : u t₀ z ω = φ z := by
    simp [u, X_on, hv0]
  refine ⟨?_, hu_init⟩
  let σ_cut : ℝ≥0 → ℝ := fun s ↦ if t₀ < s then σ_nn s else 0
  let X_clamped : ℝ≥0 → Ω → ℝ := fun t ω ↦
    (1 / 2 : ℝ) * (∫ s in Ioc 0 t, (σ_cut s) ^ 2 ∂nnvolume) -
      hW.itoIntegral (fun s _ ↦ σ_cut s) t ω
  obtain ⟨hσ_cut_bi, hX_clamped⟩ := isItoProcess_clamped_gauge hW hc t₀ hσ_nn
  have hExp_clamped := isItoProcess_exp_neg_of_half_sq hX_clamped
  have hX_global := isItoProcess_multiplicativeGaugeExponent hW hc hσ_nn 0
  let ξ : Ω → ℝ := fun ω ↦ Real.exp (multiplicativeGaugeExponent hW σ_nn 0 t₀ ω)
  have hξ_sm : StronglyMeasurable[ℱ t₀] ξ :=
    (Real.continuous_exp.measurable.comp
      (hX_global.stronglyAdapted_X t₀).measurable).stronglyMeasurable
  have hσ_nn_bi := brownianIntegrable_deterministic (ℱ := ℱ) (P := P) hσ_nn
  have hcut_eq_fn : (fun s (_ : Ω) ↦ σ_cut s) =
      (fun s _ ↦ σ_nn s) - (fun s _ ↦ if s ≤ t₀ then σ_nn s else 0) := by
    ext s ω; simp only [Pi.sub_apply, σ_cut]
    by_cases h1 : t₀ < s
    · simp [h1, h1.not_ge]
    · simp [h1, not_lt.mp h1]
  have hX_eq_on : ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, X_clamped t ω = X_on t ω := by
    filter_upwards [hW.itoIntegral_sub_indist hc hσ_nn_bi (hσ_nn_bi.ite_le_const t₀),
      hW.itoIntegral_indicator_Iic_indist hc hσ_nn_bi t₀] with ω hsub hIic t ht_mem
    have hI_det : hW.itoIntegral (fun s _ ↦ σ_cut s) t ω =
        deterministicItoIntegral hW σ_nn t₀ t ω := by
      have hs := hsub t; have hi := hIic t
      rw [hcut_eq_fn]
      simp only [Pi.sub_apply, min_eq_right ht_mem.1] at hs hi
      rw [hs, hi, deterministicItoIntegral_apply]
    have hI_leb : ∫ s in Ioc 0 t, (σ_cut s) ^ 2 ∂nnvolume =
        ∫ s in (t₀ : ℝ)..(t : ℝ), σ_ext s ^ 2 := by
      have hrew : (fun s ↦ (σ_cut s) ^ 2) = (Ioi t₀).indicator (fun s ↦ (σ_nn s) ^ 2) := by
        ext s; simp [σ_cut, Set.indicator_apply]
      rw [hrew, setIntegral_indicator measurableSet_Ioi,
        show Ioc 0 t ∩ Ioi t₀ = Ioc t₀ t from by
          ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
          exact ⟨fun ⟨⟨_, hs2⟩, hs1⟩ ↦ ⟨hs1, hs2⟩,
            fun ⟨hs1, hs2⟩ ↦ ⟨⟨zero_le.trans_lt hs1, hs2⟩, hs1⟩⟩,
        setIntegral_Ioc_nnvolume_eq_intervalIntegral ht_mem.1 (fun s ↦ σ_ext s ^ 2)]
    dsimp only [X_clamped, X_on]
    rw [hI_det, hI_leb]
  obtain ⟨v_ext, hv_ext_cd, hv_ext_eq, hv_ext_dt⟩ := hv.exists_contDiff_extension
  rw [solvesMultiplicativeLinearKdVSPDEOn_iff]
  refine ⟨hW, hc, .of_forall fun _ t ht' ↦
      (hv.contDiff_space ⟨NNReal.coe_le_coe.mpr ht'.1, NNReal.coe_le_coe.mpr ht'.2⟩).mul
        contDiff_const,
    fun z ↦ ?_⟩
  let u_clamped : ℝ≥0 → Ω → ℝ := fun t ω ↦ v_ext (t : ℝ) z * Real.exp (-X_clamped t ω)
  have hv_t : ContDiff ℝ 1 (fun s ↦ v_ext s z) :=
    (hv_ext_cd.comp (contDiff_id.prodMk contDiff_const)).of_le one_le_two
  have hu_clamped : IsItoProcess ℱ W P u_clamped
      (fun t ω ↦ deriv (fun s ↦ v_ext s z) (t : ℝ) * Real.exp (-X_clamped t ω))
      (fun t ω ↦ σ_cut t * u_clamped t ω) := by
    refine isItoProcess_congr (isItoProcess_det_mul hv_t hExp_clamped) rfl ?_ ?_
    · ext t ω; dsimp only [X_clamped, σ_cut]; simp only [Pi.zero_apply]; ring
    · ext t ω; dsimp only [u_clamped, X_clamped, σ_cut]
      by_cases h : t₀ < t <;> simp [h]; ring
  obtain ⟨-, hloc_clamped, heq_clamped⟩ := isItoProcess_to_interval_eq hu_clamped ht
  let u₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦
    v (t : ℝ) z * Real.exp (-multiplicativeGaugeExponent hW σ_nn 0 t ω)
  have hu_decomp (s : ℝ≥0) (ω : Ω) : u s z ω = ξ ω * u₀ s ω := by
    dsimp only [u, ξ, u₀, X_on]
    rw [X_on_eq_sub_global hW hσ_ext s ω, neg_sub, sub_eq_add_neg, Real.exp_add]
    ring
  have hu₀_on_pred : IsStronglyPredictable ℱ
      (fun s ω ↦ if s ∈ Ioc t₀ T then u₀ s ω else 0) := by
    have hu₀_ext_pred : IsStronglyPredictable ℱ
        (fun s ω ↦ v_ext (s : ℝ) z * Real.exp (-multiplicativeGaugeExponent hW σ_nn 0 s ω)) :=
      ((hv_t.continuous.comp NNReal.continuous_coe).measurable.comp
        ℱ.measurable_fst_predictable).stronglyMeasurable.mul
        (Real.continuous_exp.measurable.comp
          hX_global.isStronglyPredictable_X.measurable.neg).stronglyMeasurable
    have heq : (fun s ω ↦ if s ∈ Ioc t₀ T then u₀ s ω else 0) =
        fun s ω ↦ if s ∈ Ioc t₀ T then
          v_ext (s : ℝ) z * Real.exp (-multiplicativeGaugeExponent hW σ_nn 0 s ω) else 0 := by
      ext s ω; by_cases hs : s ∈ Ioc t₀ T
      · have hs_r : (s : ℝ) ∈ Icc (t₀ : ℝ) (T : ℝ) :=
          ⟨NNReal.coe_le_coe.mpr hs.1.le, NNReal.coe_le_coe.mpr hs.2⟩
        simp only [hs, ↓reduceIte, u₀, hv_ext_eq (s : ℝ) hs_r z]
      · simp [hs]
    rw [heq]; exact isStronglyPredictable_ite_mem_Ioc (t₀ := t₀) (T := T) hu₀_ext_pred
  have hu_pred : IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Ioc t₀ T then u s z ω else 0) := by
    have heq : (fun s ω ↦ if s ∈ Ioc t₀ T then u s z ω else 0) =
        (fun s ω ↦ if s ∈ Ioc t₀ T then ξ ω else 0) *
          (fun s ω ↦ if s ∈ Ioc t₀ T then u₀ s ω else 0) := by
      ext s ω; simp only [Pi.mul_apply]; split_ifs with h
      · exact hu_decomp s ω
      · simp
    rw [heq]
    exact (isStronglyPredictable_ite_mem_Ioc_const hξ_sm).mul hu₀_on_pred
  have hX_on_cont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ X_on t ω) := by
    filter_upwards [ae_continuous_deterministicItoIntegral hW hc hσ_nn.measurable
        (locallyBounded_of_continuous hσ_nn) t₀] with ω hcI
    have hint_c : Continuous (fun t : ℝ≥0 ↦ ∫ s in (t₀ : ℝ)..(t : ℝ), σ_ext s ^ 2) :=
      (intervalIntegral.continuous_primitive
        (fun a b ↦ (hσ_ext.pow 2).intervalIntegrable a b) (t₀ : ℝ)).comp NNReal.continuous_coe
    exact (continuous_const.mul hint_c).sub hcI
  have hu_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ u t z ω) (Icc t₀ T) :=
    hX_on_cont.mono fun ω hcX ↦
      (((hv_t.continuous.comp NNReal.continuous_coe).mul
        (Real.continuous_exp.comp hcX.neg)).continuousOn).congr fun t ht' ↦ by
        dsimp only [Function.comp_apply, Pi.mul_apply, Pi.neg_apply, u]
        rw [hv_ext_eq (t : ℝ) ⟨NNReal.coe_le_coe.mpr ht'.1, NNReal.coe_le_coe.mpr ht'.2⟩]
  have hu_int : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ≥0 ↦ linearKdVSpatialOp δ μ α γ (fun y ↦ u s y ω) (s : ℝ) z)
        (Ioc t₀ T) nnvolume := by
    filter_upwards [hX_on_cont] with ω hcX
    have hcont_f : Continuous (fun s : ℝ≥0 ↦
        Real.exp (-X_on s ω) * deriv (fun r ↦ v_ext r z) (s : ℝ)) :=
      (Real.continuous_exp.comp hcX.neg).mul
        ((hv_t.continuous_deriv le_rfl).comp NNReal.continuous_coe)
    refine (hcont_f.integrableOn_Ioc.mono_set (Ioc_subset_Ioc_left zero_le)).congr_fun
      (fun s hs ↦ ?_) measurableSet_Ioc
    have hs_mem : (s : ℝ) ∈ Icc (t₀ : ℝ) (T : ℝ) :=
      ⟨NNReal.coe_le_coe.mpr hs.1.le, NNReal.coe_le_coe.mpr hs.2⟩
    dsimp only [u]
    rw [linearKdVSpatialOp_mul_const, linearKdVSpatialOp_apply, ← hv.pde hs_mem z,
      ← hv_ext_dt (s : ℝ) hs_mem z, mul_comm]
  have hdiff_pred : IsStronglyPredictable ℱ
      (fun s ω ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) * u s z ω else 0) := by
    have heq : (fun s ω ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) * u s z ω else 0) =
        fun s ω ↦ σ_nn s * (if s ∈ Ioc t₀ T then u s z ω else 0) := by
      ext s ω; split_ifs with hs
      · rw [show σ_nn s = σ (s : ℝ) from restrictIcc_eq_self
          ⟨NNReal.coe_le_coe.mpr hs.1.le, NNReal.coe_le_coe.mpr hs.2⟩]
      · simp
    rw [heq]
    exact (hσ_nn.measurable.comp ℱ.measurable_fst_predictable).stronglyMeasurable.mul hu_pred
  have hdiff_loc : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) * u s z ω else 0) := by
    rw [locallyBrownianIntegrable_iff_nat]
    refine ⟨hdiff_pred, fun n ↦ hX_on_cont.mono fun ω hcX ↦ ?_⟩
    have hcont_g : Continuous (fun s : ℝ≥0 ↦ σ_nn s *
        (v_ext (s : ℝ) z * Real.exp (-X_on s ω))) :=
      hσ_nn.mul ((hv_t.continuous.comp NNReal.continuous_coe).mul
        (Real.continuous_exp.comp hcX.neg))
    obtain ⟨M, hM⟩ :=
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn hcont_g.continuousOn
    rw [← NNReal.coe_natCast n, NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 (n : ℝ≥0))) := ⟨by simp [nnvolume_Ioc]⟩
    refine (memLp_const (max M 0)).mono
      (((hdiff_pred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right M 0)]
    split_ifs with hs
    · have hs_mem : s ∈ Icc 0 T := ⟨zero_le, hs.2⟩
      have hs_r : (s : ℝ) ∈ Icc (t₀ : ℝ) (T : ℝ) :=
        ⟨NNReal.coe_le_coe.mpr hs.1.le, NNReal.coe_le_coe.mpr hs.2⟩
      have h1 : σ (s : ℝ) = σ_nn s := (restrictIcc_eq_self hs_r).symm
      rw [h1]
      dsimp only [u]
      rw [← hv_ext_eq (s : ℝ) hs_r z]
      exact (by simpa [Real.norm_eq_abs] using hM s hs_mem :
        |σ_nn s * (v_ext (s : ℝ) z * Real.exp (-X_on s ω))| ≤ M).trans (le_max_left M 0)
    · rw [abs_zero]; exact le_max_right M 0
  have hloc_eq : ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T,
      hW.localItoIntegral (fun s ω' ↦ if s ∈ Ioc t₀ T then σ_cut s * u_clamped s ω' else 0) t ω =
        hW.localItoIntegral (fun s ω' ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) * u s z ω' else 0) t ω := by
    refine localItoIntegral_eq_on_Icc hW hc ht hloc_clamped hdiff_loc ?_
      (fun s hs _ ↦ by simp [hs]) (fun s hs _ ↦ by simp [hs])
    filter_upwards [hX_eq_on] with ω hω s hs
    have hσ_eq : σ_cut s = σ (s : ℝ) := by
      dsimp only [σ_cut, σ_nn]
      simp only [hs.1, ↓reduceIte]
      exact restrictIcc_eq_self ⟨NNReal.coe_le_coe.mpr hs.1.le, NNReal.coe_le_coe.mpr hs.2⟩
    have hu_eq : u_clamped s ω = u s z ω := by
      dsimp only [u_clamped, u]
      rw [hω s (Ioc_subset_Icc_self hs),
        hv_ext_eq (s : ℝ) ⟨NNReal.coe_le_coe.mpr hs.1.le, NNReal.coe_le_coe.mpr hs.2⟩ z]
    rw [hσ_eq, hu_eq]
  have hu_init_sm : StronglyMeasurable[ℱ t₀] (fun ω ↦ u t₀ z ω) := by
    rw [show (fun ω ↦ u t₀ z ω) = fun _ ↦ φ z from funext fun ω ↦ hu_init z ω]
    exact stronglyMeasurable_const
  refine ⟨hu_init_sm, hu_pred, hu_cont, hu_int, hdiff_loc, ?_⟩
  filter_upwards [hX_eq_on, heq_clamped, hloc_eq] with ω hXω heq_c hloc t ht_mem
  dsimp only [X_on, σ_ext, σ_nn] at hXω
  dsimp only [u, X_on, σ_ext, σ_nn] at hloc
  have ht_eq : v (t : ℝ) z * Real.exp (-((1 / 2 : ℝ) *
      (∫ s in (t₀ : ℝ)..(t : ℝ), restrictIcc (t₀ : ℝ) (T : ℝ) σ s ^ 2) -
      deterministicItoIntegral hW (fun s ↦ restrictIcc (t₀ : ℝ) (T : ℝ) σ (s : ℝ)) t₀ t ω)) =
      u_clamped t ω := by
    dsimp only [u_clamped]
    rw [hXω t ht_mem, hv_ext_eq (t : ℝ)
      ⟨NNReal.coe_le_coe.mpr ht_mem.1, NNReal.coe_le_coe.mpr ht_mem.2⟩ z]
  have ht0_eq : v (t₀ : ℝ) z * Real.exp (-((1 / 2 : ℝ) *
      (∫ s in (t₀ : ℝ)..(t₀ : ℝ), restrictIcc (t₀ : ℝ) (T : ℝ) σ s ^ 2) -
      deterministicItoIntegral hW (fun s ↦ restrictIcc (t₀ : ℝ) (T : ℝ) σ (s : ℝ)) t₀ t₀ ω)) =
      u_clamped t₀ ω := by
    dsimp only [u_clamped]
    rw [hXω t₀ ⟨le_rfl, ht⟩, hv_ext_eq (t₀ : ℝ) ⟨le_rfl, NNReal.coe_le_coe.mpr ht⟩ z]
  rw [ht_eq, ht0_eq, heq_c t ht_mem, hloc t ht_mem]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le (NNReal.coe_le_coe.mpr ht_mem.1)] at hs
  have hs_nn : 0 ≤ s := (NNReal.coe_nonneg t₀).trans hs.1
  have hs_real : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs_nn
  have hs_mem : s.toNNReal ∈ Icc t₀ T :=
    ⟨NNReal.coe_le_coe.mp (hs_real.symm ▸ hs.1),
      NNReal.coe_le_coe.mp (hs_real.symm ▸ hs.2.trans (NNReal.coe_le_coe.mpr ht_mem.2))⟩
  have hs_memR : s ∈ Icc (t₀ : ℝ) (T : ℝ) := ⟨hs.1, hs.2.trans (NNReal.coe_le_coe.mpr ht_mem.2)⟩
  rw [← hXω s.toNNReal hs_mem, hs_real, linearKdVSpatialOp_mul_const, linearKdVSpatialOp_apply,
    ← hv.pde hs_memR z, ← hv_ext_dt s hs_memR z, mul_comm]

end MultiplicativeLinearKdV

/-! ### 4. Source Discrepancy Theorems (`README.md#formalization-notes` Support) -/

section DiscrepancyExamples

private lemma deriv_cos_mul_exp_values :
    let f : ℝ → ℝ := fun z ↦ Real.cos z * Real.exp z
    deriv f 0 = 1 ∧ deriv (deriv f) 0 = 0 ∧ deriv (deriv (deriv f)) 0 = -2 := by
  have hd1 : deriv (fun z ↦ Real.cos z * Real.exp z) =
      fun z ↦ (Real.cos z - Real.sin z) * Real.exp z := by
    ext z
    have h := (Real.hasDerivAt_cos z).mul (Real.hasDerivAt_exp z)
    exact (h.congr_deriv (by ring)).deriv
  have hd2 : deriv (deriv (fun z ↦ Real.cos z * Real.exp z)) =
      fun z ↦ (-2 * Real.sin z) * Real.exp z := by
    rw [hd1]; ext z
    have h := ((Real.hasDerivAt_cos z).sub (Real.hasDerivAt_sin z)).mul (Real.hasDerivAt_exp z)
    exact (h.congr_deriv (by simp only [Pi.sub_apply]; ring)).deriv
  have hd3 : deriv (deriv (deriv (fun z ↦ Real.cos z * Real.exp z))) =
      fun z ↦ (-2 * Real.cos z - 2 * Real.sin z) * Real.exp z := by
    rw [hd2]; ext z
    have h := ((Real.hasDerivAt_sin z).const_mul (-2 : ℝ)).mul (Real.hasDerivAt_exp z)
    exact (h.congr_deriv (by ring)).deriv
  dsimp only
  rw [hd3, hd2, hd1]
  simp [Real.cos_zero, Real.sin_zero, Real.exp_zero]

/-- Spatial derivative of `z ↦ w z * exp (z + ξ)` acquires an extra `+ w z` factor, showing why
substituting a spatially varying gauge exponent `X_t(z) = z + X_t(0)` does not commute with the
linear KdV spatial differential operator. -/
theorem deriv_mul_exp_multiplicativeGaugeExponent {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (ξ z : ℝ) :
    deriv (fun y ↦ w y * Real.exp (y + ξ)) z = (deriv w z + w z) * Real.exp (z + ξ) := by
  have hw_at : HasDerivAt w (deriv w z) z := (hw.differentiable one_ne_zero z).hasDerivAt
  have hexp_at : HasDerivAt (fun y ↦ Real.exp (y + ξ)) (Real.exp (z + ξ)) z := by
    simpa using ((hasDerivAt_id z).add_const ξ).exp
  exact ((hw_at.mul hexp_at).congr_deriv (by ring)).deriv

/-- Concrete counterexample showing that while `v := linearKdVDispWave 1 0 1 0 1` solves
`SolvesDetLinearKdV (fun _ ↦ 1) 0 (fun _ ↦ 1) 0 v` and `u(t, z) = v(t, z) * exp(-X_t(0))` solves
`SolvesMultiplicativeLinearKdVSPDE`, the `x`-dependent gauge transform
`w(t, z) = u(t, z) * exp(X_t(z)) = v(t, z) * exp(z)` fails `SolvesDetLinearKdVOn 0 1`. -/
theorem not_solvesDetLinearKdVOn_xDependent_gauge_dispWave :
    let v : ℝ → ℝ → ℝ := linearKdVDispWave 1 0 1 0 1
    let u : ℝ≥0 → ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t z ω ↦
      v (t : ℝ) z * Real.exp (-multiplicativeGaugeExponent
        isFilteredPreBrownianReal_gluedWienerProcess (fun _ ↦ 1) 0 t ω)
    let w : ℝ → ℝ → ℝ := fun t z ↦ v t z * Real.exp z
    SolvesDetLinearKdV (fun _ ↦ 1) 0 (fun _ ↦ 1) 0 v ∧
    SolvesMultiplicativeLinearKdVSPDE gluedWienerNaturalFiltration gluedWienerProcess
      stdWienerInfinitePi (fun _ ↦ 1) 0 (fun _ ↦ 1) 0 (fun _ ↦ 1) u ∧
    (∀ t z ω, u t z ω * Real.exp (multiplicativeGaugeExponent
        isFilteredPreBrownianReal_gluedWienerProcess (fun _ ↦ 1) z t ω) = w (t : ℝ) z) ∧
    ¬ SolvesDetLinearKdVOn 0 1 (fun _ ↦ 1) 0 (fun _ ↦ 1) 0 w := by
  let v : ℝ → ℝ → ℝ := linearKdVDispWave 1 0 1 0 1
  have hv : SolvesDetLinearKdV (fun _ ↦ 1) 0 (fun _ ↦ 1) 0 v :=
    linearKdVDispWave_solvesDetLinearKdV 1 0 1 0 1
  have hcW : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  obtain ⟨hu, -, -⟩ := solvesMultiplicativeLinearKdVSPDE_of_solvesDetLinearKdV
    isFilteredPreBrownianReal_gluedWienerProcess hcW (σ := fun _ ↦ (1 : ℝ)) continuous_const
    hv (fun _ ↦ rfl)
  refine ⟨hv, hu, fun t z ω ↦ ?_, fun hw ↦ ?_⟩
  · dsimp only
    rw [multiplicativeGaugeExponent_eq_add _ _ z, mul_assoc, ← Real.exp_add]
    have hsum : -multiplicativeGaugeExponent isFilteredPreBrownianReal_gluedWienerProcess
        (fun _ ↦ 1) 0 t ω + (z + multiplicativeGaugeExponent
        isFilteredPreBrownianReal_gluedWienerProcess (fun _ ↦ 1) 0 t ω) = z := by ring
    rw [hsum]
  · have hpde := hw.pde ⟨le_rfl, zero_le_one⟩ 0
    have h_cos (s y : ℝ) : linearKdVDispWave 1 0 1 0 1 s y = Real.cos y := by
      simp [linearKdVDispWave_apply]
    simp_rw [h_cos] at hpde
    obtain ⟨hd1, hd2, hd3⟩ := deriv_cos_mul_exp_values
    change deriv (fun _ : ℝ ↦ Real.cos 0 * Real.exp 0) 0 =
      1 * deriv (deriv (deriv (fun z ↦ Real.cos z * Real.exp z))) 0 +
        (0 : ℝ → ℝ) 0 * deriv (deriv (fun z ↦ Real.cos z * Real.exp z)) 0 +
        1 * deriv (fun z ↦ Real.cos z * Real.exp z) 0 +
        (0 : ℝ → ℝ) 0 * (Real.cos 0 * Real.exp 0) at hpde
    rw [deriv_const, hd1, hd2, hd3] at hpde
    norm_num at hpde

private lemma continuous_lebesgue_exponent (x : ℝ) (ω : ℕ → C(unitInterval, ℝ)) :
    Continuous (fun t : ℝ≥0 ↦
      x + (1 / 2 : ℝ) * (t : ℝ) -
        ∫ s in (0 : ℝ)..(t : ℝ), gluedWienerProcess s.toNNReal ω) := by
  have hW_c : Continuous (fun s : ℝ ↦ gluedWienerProcess s.toNNReal ω) :=
    (continuous_gluedWienerProcess ω).comp continuous_real_toNNReal
  exact (continuous_const.add (continuous_const.mul NNReal.continuous_coe)).sub
    ((intervalIntegral.continuous_primitive
      (fun a b ↦ hW_c.intervalIntegrable a b) 0).comp NNReal.continuous_coe)

private lemma isItoProcess_lebesgue_exponent (x : ℝ) :
    IsItoProcess gluedWienerNaturalFiltration gluedWienerProcess stdWienerInfinitePi
      (fun t ω ↦ x + (1 / 2 : ℝ) * (t : ℝ) -
        ∫ s in (0 : ℝ)..(t : ℝ), gluedWienerProcess s.toNNReal ω)
      (fun t ω ↦ (1 / 2 : ℝ) - gluedWienerProcess t ω) 0 := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hW := isFilteredPreBrownianReal_gluedWienerProcess
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  have hWp : IsStronglyPredictable gluedWienerNaturalFiltration gluedWienerProcess := by
    rw [gluedWienerNaturalFiltration_def]
    exact (Filtration.stronglyAdapted_natural hm).isStronglyPredictable_of_continuous
      continuous_gluedWienerProcess
  have hint_eq (t : ℝ≥0) (ω : ℕ → C(unitInterval, ℝ)) :
      ∫ s in (0 : ℝ)..(t : ℝ), gluedWienerProcess s.toNNReal ω =
        ∫ s in Ioc 0 t, gluedWienerProcess s ω ∂nnvolume := by
    simpa only [NNReal.coe_zero, Real.toNNReal_coe] using
      (setIntegral_Ioc_nnvolume_eq_intervalIntegral zero_le
        (fun s ↦ gluedWienerProcess s.toNNReal ω)).symm
  have hX_pred : IsStronglyPredictable gluedWienerNaturalFiltration
      (fun t ω ↦ x + (1 / 2 : ℝ) * (t : ℝ) -
        ∫ s in (0 : ℝ)..(t : ℝ), gluedWienerProcess s.toNNReal ω) := by
    simp_rw [hint_eq]
    exact (stronglyMeasurable_const.add
      ((NNReal.continuous_coe.measurable.comp
        gluedWienerNaturalFiltration.measurable_fst_predictable).stronglyMeasurable.const_mul
        (1 / 2 : ℝ))).sub (isStronglyPredictable_integral_Ioc hWp)
  refine ⟨hW, hc, hX_pred, .of_forall (continuous_lebesgue_exponent x),
    stronglyMeasurable_const.sub hWp,
    .of_forall fun ω _ ↦ (continuous_const.sub (continuous_gluedWienerProcess ω)).integrableOn_Ioc,
    (locallyBrownianIntegrable_const_iff (P := stdWienerInfinitePi)).mpr stronglyMeasurable_const,
    ?_⟩
  filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t
  simp only [NNReal.coe_zero, mul_zero, add_zero, intervalIntegral.integral_same, sub_zero,
    h0 t, Pi.zero_apply]
  have hint1 : IntegrableOn (fun _ : ℝ≥0 ↦ (1 / 2 : ℝ)) (Ioc 0 t) nnvolume :=
    integrableOn_const (by simp [nnvolume_Ioc])
  have hint2 : IntegrableOn (fun s : ℝ≥0 ↦ gluedWienerProcess s ω) (Ioc 0 t) nnvolume :=
    (continuous_gluedWienerProcess ω).integrableOn_Ioc
  rw [integral_sub hint1 hint2, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
    tsub_zero, ENNReal.coe_toReal, mul_comm, hint_eq t ω]
  ring

/-- Counterexample showing that replacing the stochastic Itô integral in the gauge exponent with
the Lebesgue integral `X_lebesgue t ω = x + (1 / 2) t - ∫_0^t W_s ds` (at `σ = 1`) causes
`exp (X_lebesgue)` to fail the exponential Itô differential relation
`d(e^{X_t}) = e^{X_t}(dt - dW_t)` on the nontrivial standard Wiener space
`stdWienerInfinitePi`. -/
theorem not_isItoProcess_lebesgue_stochastic_dE (x : ℝ) :
    let X_lebesgue : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦
      x + (1 / 2 : ℝ) * (t : ℝ) -
        ∫ s in (0 : ℝ)..(t : ℝ), gluedWienerProcess s.toNNReal ω
    ¬ IsItoProcess gluedWienerNaturalFiltration gluedWienerProcess stdWienerInfinitePi
        (fun t ω ↦ Real.exp (X_lebesgue t ω))
        (fun t ω ↦ Real.exp (X_lebesgue t ω))
        (fun t ω ↦ -Real.exp (X_lebesgue t ω)) := by
  intro X_lebesgue hbad
  have hW := isFilteredPreBrownianReal_gluedWienerProcess
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  have hgood := (isItoProcess_lebesgue_exponent x).comp_contDiff Real.contDiff_exp
  let drift_diff : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦
    Real.exp (X_lebesgue t ω) * ((1 / 2 : ℝ) - gluedWienerProcess t ω) -
      Real.exp (X_lebesgue t ω)
  let H : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦ Real.exp (X_lebesgue t ω)
  have hzero : IsItoProcess gluedWienerNaturalFiltration gluedWienerProcess stdWienerInfinitePi
      0 drift_diff H := by
    refine isItoProcess_congr (isItoProcess_sub hgood hbad)
      (by ext t ω; dsimp only [X_lebesgue]; simp only [Pi.zero_apply]; ring) ?_ ?_
    · ext t ω
      dsimp only [drift_diff, X_lebesgue]
      simp only [Real.deriv_exp, Pi.zero_apply, zero_pow two_ne_zero, mul_zero, add_zero]
    · ext t ω
      dsimp only [H, X_lebesgue]
      simp [Real.deriv_exp]
  have hM_eq : hW.localItoIntegral H ≡ᵐ[stdWienerInfinitePi]
      fun t ω ↦ -(∫ s in Ioc 0 t, drift_diff s ω ∂nnvolume) := by
    filter_upwards [hzero.eq_indist] with ω hω t
    have ht := hω t
    simp only [Pi.zero_apply, zero_add] at ht
    linarith
  have hdrift_c (ω : ℕ → C(unitInterval, ℝ)) : Continuous (fun s : ℝ≥0 ↦ drift_diff s ω) :=
    ((Real.continuous_exp.comp (continuous_lebesgue_exponent x ω)).mul
      (continuous_const.sub (continuous_gluedWienerProcess ω))).sub
      (Real.continuous_exp.comp (continuous_lebesgue_exponent x ω))
  have hA_cont (ω : ℕ → C(unitInterval, ℝ)) :
      Continuous (fun t : ℝ≥0 ↦ -(∫ s in Ioc 0 t, drift_diff s ω ∂nnvolume)) :=
    (continuous_integral_Ioc_of_forall_integrable fun _ ↦
      (hdrift_c ω).integrableOn_Ioc).neg
  have hA_lbv (ω : ℕ → C(unitInterval, ℝ)) :
      LocallyBoundedVariationOn
        (fun t : ℝ≥0 ↦ -(∫ s in Ioc 0 t, drift_diff s ω ∂nnvolume)) univ := by
    intro a b _ _
    by_cases hab : a ≤ b
    · rw [BoundedVariationOn, univ_inter,
        show (fun t : ℝ≥0 ↦ -(∫ s in Ioc 0 t, drift_diff s ω ∂nnvolume)) =
          -(fun t : ℝ≥0 ↦ ∫ s in Ioc 0 t, drift_diff s ω ∂nnvolume) from rfl,
        eVariationOn.neg, eVariationOn_integral_Ioc_nnvolume hab (hdrift_c ω).integrableOn_Ioc]
      exact ENNReal.ofReal_ne_top
    · rw [univ_inter, Icc_eq_empty hab]
      exact BoundedVariationOn.of_subsingleton Set.subsingleton_empty
  have hM_zero : hW.localItoIntegral H ≡ᵐ[stdWienerInfinitePi] 0 := by
    refine indist_zero_of_locally_martingale_of_locallyBoundedVariationOn
      (hW.locally_martingale_localItoIntegral hc hzero.locallyBrownianIntegrable_diff)
      (hW.localItoIntegral_zero_time_ae_eq hc hzero.locallyBrownianIntegrable_diff) ?_
    filter_upwards [hM_eq] with ω hω
    exact ⟨(hA_cont ω).congr fun t ↦ (hω t).symm,
      (hA_lbv ω).congr fun s _ ↦ (hω s).symm⟩
  obtain ⟨τ, hτ_loc, -, hτ_pos, hτ_bi⟩ :=
    hzero.locallyBrownianIntegrable_diff.exists_isLocalizingSequence_brownianIntegrable
  let H₀ : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ :=
    fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ 0 ω then H t ω else 0
  have hI0_zero : hW.itoIntegral H₀ 1 =ᵐ[stdWienerInfinitePi] 0 := by
    filter_upwards [(hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc
      hzero.locallyBrownianIntegrable_diff (hτ_loc.isStoppingTime 0) (hτ_bi 0)).ae_eq_eval 1,
      hM_zero] with ω hstop h0
    have hstop' : hW.itoIntegral H₀ 1 ω =
        MeasureTheory.stoppedProcess (hW.localItoIntegral H) (τ 0) 1 ω := hstop.symm
    rw [hstop']
    cases hτw : τ 0 ω with
    | top =>
      rw [stoppedProcess_eq_of_le (hτw ▸ le_top)]
      exact h0 1
    | coe u =>
      by_cases hle : (1 : ℝ≥0) ≤ u
      · rw [stoppedProcess_eq_of_le (hτw ▸ WithTop.coe_le_coe.mpr hle)]
        exact h0 1
      · push Not at hle
        rw [stoppedProcess_eq_of_ge (hτw ▸ WithTop.coe_le_coe.mpr hle.le)]
        exact h0 (τ 0 ω).untopA
  have hint_sq : ∫ p, (H₀ p.1 p.2) ^ 2 ∂((timeMeasure 1).prod stdWienerInfinitePi) = 0 := by
    rw [← hW.integral_sq_itoIntegral hc (hτ_bi 0) 1]
    refine integral_eq_zero_of_ae (hI0_zero.mono fun ω hω ↦ ?_)
    dsimp only
    dsimp only [Pi.zero_apply, H₀] at hω ⊢
    rw [hω, zero_pow two_ne_zero]
  have h_prod_int :
      Integrable (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦ (H₀ p.1 p.2) ^ 2)
        ((timeMeasure 1).prod stdWienerInfinitePi) :=
    (memLp_two_iff_integrable_sq ((hτ_bi 0).memLp_timeMeasure 1).aestronglyMeasurable).mp
      ((hτ_bi 0).memLp_timeMeasure 1)
  have hint_prod :
      ∫ ω, (∫ t, (H₀ t ω) ^ 2 ∂(timeMeasure 1)) ∂stdWienerInfinitePi = 0 := by
    rwa [← integral_prod_symm _ h_prod_int]
  have hae_int : (fun ω ↦ ∫ t, (H₀ t ω) ^ 2 ∂(timeMeasure 1)) =ᵐ[stdWienerInfinitePi] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      h_prod_int.integral_prod_right).mp hint_prod
  obtain ⟨ω, hω⟩ := hae_int.exists
  have hω_int : ∫ t in Ioc 0 (1 : ℝ≥0), (H₀ t ω) ^ 2 ∂nnvolume = 0 := by
    simpa only [Pi.zero_apply, timeMeasure_def, ← nnvolume_def] using hω
  have hω_int_on : IntegrableOn (fun t ↦ (H₀ t ω) ^ 2) (Ioc 0 (1 : ℝ≥0)) nnvolume := by
    have hH_sq_int : IntegrableOn (fun t : ℝ≥0 ↦ (H t ω) ^ 2) (Ioc 0 (1 : ℝ≥0)) nnvolume :=
      ((Real.continuous_exp.comp (continuous_lebesgue_exponent x ω)).pow 2).integrableOn_Ioc
    have hH₀_meas : AEStronglyMeasurable (fun t ↦ (H₀ t ω) ^ 2)
        (nnvolume.restrict (Ioc 0 (1 : ℝ≥0))) :=
      (((((hτ_bi 0).isStronglyPredictable.mono
        gluedWienerNaturalFiltration.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).pow_const
        2).stronglyMeasurable).aestronglyMeasurable.restrict
    refine hH_sq_int.mono' hH₀_meas (.of_forall fun t ↦ ?_)
    dsimp only [H₀]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    split_ifs
    · exact le_rfl
    · rw [zero_pow two_ne_zero]; exact sq_nonneg _
  have hω_ae : (fun t ↦ (H₀ t ω) ^ 2) =ᵐ[nnvolume.restrict (Ioc 0 (1 : ℝ≥0))] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hω_int_on).mp hω_int
  have hpos_set : ∃ t ∈ Ioc 0 (1 : ℝ≥0), (t : WithTop ℝ≥0) ≤ τ 0 ω ∧ (H₀ t ω) ^ 2 = 0 := by
    have hτ0 := hτ_pos 0 ω
    have h_ae_imp : ∀ᵐ t ∂nnvolume, t ∈ Ioc 0 (1 : ℝ≥0) → (H₀ t ω) ^ 2 = 0 :=
      (ae_restrict_iff' measurableSet_Ioc).mp hω_ae
    have exists_in_Ioc (w : WithTop ℝ≥0) (v : ℝ≥0) (hv0 : 0 < v) (hv1 : v ≤ 1)
        (hv_le : ∀ t ∈ Ioc 0 v, (t : WithTop ℝ≥0) ≤ w) :
        ∃ t ∈ Ioc 0 (1 : ℝ≥0), (t : WithTop ℝ≥0) ≤ w ∧ (H₀ t ω) ^ 2 = 0 := by
      by_contra hno
      push Not at hno
      have hsub : Ioc 0 v ⊆ {t | ¬ (t ∈ Ioc 0 (1 : ℝ≥0) → (H₀ t ω) ^ 2 = 0)} := fun t ht h ↦
        hno t (Ioc_subset_Ioc_right hv1 ht) (hv_le t ht) (h (Ioc_subset_Ioc_right hv1 ht))
      have h0 : nnvolume (Ioc 0 v) = 0 := measure_mono_null hsub (ae_iff.mp h_ae_imp)
      rw [nnvolume_Ioc, tsub_zero, ENNReal.coe_eq_zero] at h0
      exact hv0.ne' h0
    cases hτw : τ 0 ω with
    | top => exact exists_in_Ioc ⊤ 1 one_pos le_rfl fun _ _ ↦ le_top
    | coe u =>
      have hu0 : 0 < u := WithTop.coe_lt_coe.mp (hτw ▸ hτ0)
      exact exists_in_Ioc (u : WithTop ℝ≥0) (min 1 u) (lt_min one_pos hu0) (min_le_left 1 u)
        fun t ht ↦ WithTop.coe_le_coe.mpr (ht.2.trans (min_le_right 1 u))
  obtain ⟨t, -, htle, ht0⟩ := hpos_set
  have hpos_val : 0 < H₀ t ω := by
    dsimp only [H₀, H]
    simp only [htle, ↓reduceIte]
    exact Real.exp_pos _
  exact (pow_pos hpos_val 2).ne' ht0

end DiscrepancyExamples

end Papers.arxiv_2403_19959

end
end
