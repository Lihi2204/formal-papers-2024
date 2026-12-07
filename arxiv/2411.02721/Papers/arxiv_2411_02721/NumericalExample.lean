module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contador, Pedro Pérez-Aros, Emilio
   Vilches, "Differentiability and Approximation of Probability Functions under Gaussian Mixture
   Models", arXiv:2411.02721, https://arxiv.org/abs/2411.02721. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02721.Errata
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic
public import TauCeti.Probability.Distributions.NoncentralChiSquared.PDF

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian

/-!
# Section 5 Numerical Example: Symmetric Beta–Gaussian Mixture

Formalizes the two-dimensional multimodal Gaussian mixture example of Section 5
of `arXiv:2411.02721` (2026-07-08):

* Symmetric `Beta(δ, δ)` mixing density `betaMixPDFReal` and probability measure `betaMixMeasure`
  on `(-1, 1)` obtained from `D = (C + 1) / 2 ~ Beta(δ, δ)`.
* Conditional Gaussian parameters `numMean c = (0, c)ᵀ` and `numChol c = √(1 - c²) I₂`, covariance
  `numCov c = (1 - c²) I₂`, and unconditional density `f_ξ(z₁, z₂)`.
* Closed-form probability function `Φ(x)` in terms of the non-central `χ²` distribution
  `noncentralChiSquaredMeasure 2 (c² / (1 - c²))` and the repaired gradient formula `∇Φ(x)`
  with prefactor `Γ(2δ) / (2^{2δ - 2} Γ(δ)²)` (from `Errata.lean`).
* Verification of the `z`-uniform Slater condition (`γ₀ = 1/2`), local exponential growth
  (`HasExpGrowthAt`), and explicit closed forms for `ρ_c(x, v)`, `e_c(x, v)`, and `∇_x e_c(x, v)`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Real Set Filter
open scoped Topology InnerProductSpace Matrix ENNReal NNReal

namespace Papers.arxiv_2411_02721

/-! ### 1. Symmetric Beta Mixing Density and Probability Measure on `(-1, 1)` -/

section BetaMixing

/-- Symmetric Beta mixing density on `(-1, 1)` induced by `(C + 1) / 2 ~ Beta(δ, δ)`:
`m(c) = (Γ(2δ) / (2^(2δ - 1) Γ(δ)²)) (1 - c²)^(δ - 1)` for `c ∈ (-1, 1)`, and `0` otherwise. -/
def betaMixPDFReal (δ c : ℝ) : ℝ :=
  if c ∈ Ioo (-1 : ℝ) 1 then
    (Real.Gamma (2 * δ) / ((2 : ℝ) ^ (2 * δ - 1) * Real.Gamma δ ^ 2)) * (1 - c ^ 2) ^ (δ - 1)
  else 0

/-- Definitional unfolding of `betaMixPDFReal`. -/
theorem betaMixPDFReal_def (δ c : ℝ) :
    betaMixPDFReal δ c =
      if c ∈ Ioo (-1 : ℝ) 1 then
        (Real.Gamma (2 * δ) / ((2 : ℝ) ^ (2 * δ - 1) * Real.Gamma δ ^ 2)) * (1 - c ^ 2) ^ (δ - 1)
      else 0 := by
  rw [betaMixPDFReal]

/-- Evaluation formula for `betaMixPDFReal`. -/
@[simp, grind =]
theorem betaMixPDFReal_apply (δ c : ℝ) :
    betaMixPDFReal δ c =
      if c ∈ Ioo (-1 : ℝ) 1 then
        (Real.Gamma (2 * δ) / ((2 : ℝ) ^ (2 * δ - 1) * Real.Gamma δ ^ 2)) * (1 - c ^ 2) ^ (δ - 1)
      else 0 := by
  rw [betaMixPDFReal]

/-- Outside `(-1, 1)`, `betaMixPDFReal` vanishes. -/
theorem betaMixPDFReal_eq_zero_of_notMem {δ c : ℝ} (hc : c ∉ Ioo (-1 : ℝ) 1) :
    betaMixPDFReal δ c = 0 := by
  rw [betaMixPDFReal_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hc]

/-- For `δ > 0`, `betaMixPDFReal δ c ≥ 0` everywhere on `ℝ`. -/
theorem betaMixPDFReal_nonneg {δ : ℝ} (hδ : 0 < δ) (c : ℝ) : 0 ≤ betaMixPDFReal δ c := by
  rw [betaMixPDFReal_apply]
  split_ifs with hc
  · have h1c : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
    have hG2 : 0 < Real.Gamma (2 * δ) := Real.Gamma_pos_of_pos (by positivity)
    have hG : 0 < Real.Gamma δ := Real.Gamma_pos_of_pos hδ
    have h2 : 0 < (2 : ℝ) ^ (2 * δ - 1) := Real.rpow_pos_of_pos two_pos _
    have hp : 0 < (1 - c ^ 2) ^ (δ - 1) := Real.rpow_pos_of_pos h1c _
    positivity
  · exact le_rfl

/-- For `δ > 0` and `c ∈ (-1, 1)`, `betaMixPDFReal δ c > 0`. -/
theorem betaMixPDFReal_pos {δ : ℝ} (hδ : 0 < δ) {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) :
    0 < betaMixPDFReal δ c := by
  rw [betaMixPDFReal_apply, ite_eq_left_iff.mpr fun h ↦ absurd hc h]
  have h1c : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have hG2 : 0 < Real.Gamma (2 * δ) := Real.Gamma_pos_of_pos (by positivity)
  have hG : 0 < Real.Gamma δ := Real.Gamma_pos_of_pos hδ
  have h2 : 0 < (2 : ℝ) ^ (2 * δ - 1) := Real.rpow_pos_of_pos two_pos _
  have hp : 0 < (1 - c ^ 2) ^ (δ - 1) := Real.rpow_pos_of_pos h1c _
  positivity

/-- Measurability of `c ↦ betaMixPDFReal δ c`. -/
theorem measurable_betaMixPDFReal (δ : ℝ) : Measurable (betaMixPDFReal δ) := by
  rw [show betaMixPDFReal δ = fun c ↦ if c ∈ Ioo (-1 : ℝ) 1 then
      (Real.Gamma (2 * δ) / ((2 : ℝ) ^ (2 * δ - 1) * Real.Gamma δ ^ 2)) * (1 - c ^ 2) ^ (δ - 1)
    else 0 by ext c; exact betaMixPDFReal_apply δ c]
  refine Measurable.ite measurableSet_Ioo (Measurable.const_mul ?_ _) measurable_const
  exact ((measurable_const.sub (measurable_id.pow_const 2)).pow_const (δ - 1))

/-- Relation to Mathlib's `ProbabilityTheory.betaPDFReal δ δ` under `u = (c + 1) / 2`:
`betaMixPDFReal δ c = (1 / 2) * betaPDFReal δ δ ((c + 1) / 2)`. -/
theorem betaMixPDFReal_eq_half_betaPDFReal {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    betaMixPDFReal δ c = (1 / 2 : ℝ) * ProbabilityTheory.betaPDFReal δ δ ((c + 1) / 2) := by
  by_cases hc : c ∈ Ioo (-1 : ℝ) 1
  · have hu : (c + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have h1u : 1 - (c + 1) / 2 = (1 - c) / 2 := by ring
    have hbeta : ProbabilityTheory.beta δ δ = Real.Gamma δ ^ 2 / Real.Gamma (2 * δ) := by
      rw [ProbabilityTheory.beta, ← two_mul, sq]
    have hbetaPDF : ProbabilityTheory.betaPDFReal δ δ ((c + 1) / 2) =
        (1 / ProbabilityTheory.beta δ δ) * ((c + 1) / 2) ^ (δ - 1) *
          (1 - (c + 1) / 2) ^ (δ - 1) := by
      have h1 := ProbabilityTheory.betaPDF_of_pos_lt_one (α := δ) (β := δ) hu.1 hu.2
      rw [ProbabilityTheory.betaPDF] at h1
      have hnn1 : 0 ≤ ProbabilityTheory.betaPDFReal δ δ ((c + 1) / 2) :=
        (ProbabilityTheory.betaPDFReal_pos hu.1 hu.2 hδ hδ).le
      have hnn2 : 0 ≤ (1 / ProbabilityTheory.beta δ δ) * ((c + 1) / 2) ^ (δ - 1) *
          (1 - (c + 1) / 2) ^ (δ - 1) := by
        have hbpos := ProbabilityTheory.beta_pos hδ hδ
        positivity [hu.1, sub_pos.mpr hu.2]
      exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp h1
    have h1c : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
    have hprod : ((c + 1) / 2) ^ (δ - 1) * ((1 - c) / 2) ^ (δ - 1) =
        ((1 - c ^ 2) / 4) ^ (δ - 1) := by
      rw [← Real.mul_rpow (by linarith [hc.1]) (by linarith [hc.2])]
      congr 1; ring
    have hdiv4 : ((1 - c ^ 2) / 4) ^ (δ - 1) =
        (1 - c ^ 2) ^ (δ - 1) / (4 : ℝ) ^ (δ - 1) :=
      Real.div_rpow h1c.le (by norm_num) (δ - 1)
    have h4pow : (4 : ℝ) ^ (δ - 1) = (2 : ℝ) ^ (2 * δ - 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
      congr 1; ring
    have h2pow : (2 : ℝ) ^ (2 * δ - 1) = (2 : ℝ) ^ (2 * δ - 2) * 2 := by
      rw [← Real.rpow_add_one two_ne_zero]; congr 1; ring
    have hGne : Real.Gamma δ ≠ 0 := (Real.Gamma_pos_of_pos hδ).ne'
    have h2ne : (2 : ℝ) ^ (2 * δ - 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    rw [betaMixPDFReal_apply, ite_eq_left_iff.mpr fun h ↦ absurd hc h,
      hbetaPDF, h1u, mul_assoc (1 / ProbabilityTheory.beta δ δ), hprod, hdiv4, h4pow, hbeta, h2pow]
    field_simp [hGne, h2ne]
  · have hu_not : ¬ (0 < (c + 1) / 2 ∧ (c + 1) / 2 < 1) := by
      intro ⟨h1, h2⟩; exact hc ⟨by linarith, by linarith⟩
    have hzero : ProbabilityTheory.betaPDFReal δ δ ((c + 1) / 2) = 0 := by
      rw [ProbabilityTheory.betaPDFReal, ite_eq_right_iff.mpr fun h ↦ absurd h hu_not]
    rw [betaMixPDFReal_eq_zero_of_notMem hc, hzero, mul_zero]

private lemma integrable_betaPDFReal_self {δ : ℝ} (hδ : 0 < δ) :
    Integrable (ProbabilityTheory.betaPDFReal δ δ) := by
  refine ⟨(ProbabilityTheory.measurable_betaPDFReal δ δ).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun x : ℝ ↦ ‖ProbabilityTheory.betaPDFReal δ δ x‖ₑ) =
      ProbabilityTheory.betaPDF δ δ := by
    ext x
    have hnn : 0 ≤ ProbabilityTheory.betaPDFReal δ δ x := by
      by_cases hx : 0 < x ∧ x < 1
      · exact (ProbabilityTheory.betaPDFReal_pos hx.1 hx.2 hδ hδ).le
      · rw [ProbabilityTheory.betaPDFReal, ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
    rfl
  rw [heq, ProbabilityTheory.lintegral_betaPDF_eq_one hδ hδ]
  exact ENNReal.one_lt_top

private lemma integral_betaPDFReal_self_eq_one {δ : ℝ} (hδ : 0 < δ) :
    ∫ u : ℝ, ProbabilityTheory.betaPDFReal δ δ u = 1 := by
  have hnn : ∀ u : ℝ, 0 ≤ ProbabilityTheory.betaPDFReal δ δ u := fun u ↦ by
    by_cases hu : 0 < u ∧ u < 1
    · exact (ProbabilityTheory.betaPDFReal_pos hu.1 hu.2 hδ hδ).le
    · rw [ProbabilityTheory.betaPDFReal, ite_eq_right_iff.mpr fun h ↦ absurd h hu]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn)
    (ProbabilityTheory.measurable_betaPDFReal δ δ).aestronglyMeasurable]
  have heq : (fun u : ℝ ↦ ENNReal.ofReal (ProbabilityTheory.betaPDFReal δ δ u)) =
      ProbabilityTheory.betaPDF δ δ := rfl
  rw [heq, ProbabilityTheory.lintegral_betaPDF_eq_one hδ hδ, ENNReal.toReal_one]

/-- For `δ > 0`, `betaMixPDFReal δ` is Lebesgue integrable on `ℝ`. -/
theorem integrable_betaMixPDFReal {δ : ℝ} (hδ : 0 < δ) :
    Integrable (betaMixPDFReal δ) := by
  have heq : betaMixPDFReal δ = fun c : ℝ ↦ (1 / 2 : ℝ) *
      ProbabilityTheory.betaPDFReal δ δ ((c + 1) / 2) :=
    funext (betaMixPDFReal_eq_half_betaPDFReal hδ)
  rw [heq]
  have hdiv : Integrable (fun c : ℝ ↦ ProbabilityTheory.betaPDFReal δ δ (c / 2)) :=
    (integrable_betaPDFReal_self hδ).comp_div two_ne_zero
  have hshift : Integrable (fun c : ℝ ↦ ProbabilityTheory.betaPDFReal δ δ ((c + 1) / 2)) :=
    hdiv.comp_add_right (1 : ℝ)
  exact hshift.const_mul (1 / 2 : ℝ)

/-- For `δ > 0`, `∫ c : ℝ, betaMixPDFReal δ c = 1`. -/
theorem integral_betaMixPDFReal_eq_one {δ : ℝ} (hδ : 0 < δ) :
    ∫ c : ℝ, betaMixPDFReal δ c = 1 := by
  have heq : betaMixPDFReal δ = fun c : ℝ ↦ (1 / 2 : ℝ) *
      ProbabilityTheory.betaPDFReal δ δ ((c + 1) / 2) :=
    funext (betaMixPDFReal_eq_half_betaPDFReal hδ)
  rw [heq, MeasureTheory.integral_const_mul]
  have hshift : ∫ c : ℝ, ProbabilityTheory.betaPDFReal δ δ ((c + 1) / 2) =
      ∫ c : ℝ, ProbabilityTheory.betaPDFReal δ δ (c / 2) :=
    integral_add_right_eq_self (μ := volume)
      (fun c : ℝ ↦ ProbabilityTheory.betaPDFReal δ δ (c / 2)) (1 : ℝ)
  rw [hshift, Measure.integral_comp_div (ProbabilityTheory.betaPDFReal δ δ) (2 : ℝ),
    abs_of_pos two_pos, smul_eq_mul, integral_betaPDFReal_self_eq_one hδ]
  norm_num

/-- For `δ > 0`, `lintegral` of `ENNReal.ofReal (betaMixPDFReal δ c)` is `1`. -/
theorem lintegral_betaMixPDFReal_eq_one {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ c : ℝ, ENNReal.ofReal (betaMixPDFReal δ c) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_betaMixPDFReal hδ)
    (Filter.Eventually.of_forall (betaMixPDFReal_nonneg hδ)),
    integral_betaMixPDFReal_eq_one hδ, ENNReal.ofReal_one]

/-- Symmetric Beta mixing probability measure on `ℝ` supported on `(-1, 1)`. -/
def betaMixMeasure (δ : ℝ) : Measure ℝ :=
  volume.withDensity (fun c ↦ ENNReal.ofReal (betaMixPDFReal δ c))

/-- Definitional unfolding of `betaMixMeasure`. -/
theorem betaMixMeasure_def (δ : ℝ) :
    betaMixMeasure δ = volume.withDensity (fun c ↦ ENNReal.ofReal (betaMixPDFReal δ c)) := by
  rw [betaMixMeasure]

/-- For `δ > 0`, `betaMixMeasure δ` is a probability measure. -/
theorem isProbabilityMeasure_betaMixMeasure {δ : ℝ} (hδ : 0 < δ) :
    IsProbabilityMeasure (betaMixMeasure δ) := by
  refine ⟨?_⟩
  rw [betaMixMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_betaMixPDFReal_eq_one hδ]

/-- Almost every `c` under `betaMixMeasure δ` belongs to `(-1, 1)`. -/
theorem ae_mem_Ioo_betaMixMeasure (δ : ℝ) :
    ∀ᵐ c ∂betaMixMeasure δ, c ∈ Ioo (-1 : ℝ) 1 := by
  have hs : MeasurableSet {a : ℝ | a ∉ Ioo (-1 : ℝ) 1} := measurableSet_Ioo.compl
  rw [ae_iff, betaMixMeasure_def, withDensity_apply _ hs,
    setLIntegral_congr_fun hs fun c hc ↦ ?_, lintegral_zero]
  rw [betaMixPDFReal_eq_zero_of_notMem hc, ENNReal.ofReal_zero]

/-- Expectation under `betaMixMeasure δ` reduces to the Lebesgue integral over `(-1, 1)`. -/
theorem integral_betaMixMeasure_eq_setIntegral {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ} :
    ∫ c, f c ∂betaMixMeasure δ = ∫ c in Ioo (-1 : ℝ) 1, betaMixPDFReal δ c * f c := by
  let g : ℝ → ℝ≥0 := fun c ↦ ⟨betaMixPDFReal δ c, betaMixPDFReal_nonneg hδ c⟩
  have hg_meas : Measurable g := (measurable_betaMixPDFReal δ).subtype_mk
  have hmeas_eq : betaMixMeasure δ = volume.withDensity (fun c ↦ (g c : ℝ≥0∞)) := by
    rw [betaMixMeasure_def]
    congr 1; ext c
    exact ENNReal.ofReal_eq_coe_nnreal (betaMixPDFReal_nonneg hδ c)
  rw [hmeas_eq, integral_withDensity_eq_integral_smul hg_meas f]
  have h1 : ∫ c : ℝ, g c • f c = ∫ c in Ioo (-1 : ℝ) 1, g c • f c := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun c hc ↦ ?_).symm
    have hg0 : g c = 0 := Subtype.ext (betaMixPDFReal_eq_zero_of_notMem hc)
    rw [hg0, zero_smul]
  rw [h1]
  refine setIntegral_congr_fun measurableSet_Ioo fun c _ ↦ ?_
  rfl

/-- For `δ > 1`, `(1 - c²)^(δ - 2)` is Lebesgue integrable on `(-1, 1)`. -/
theorem integrableOn_one_sub_sq_rpow_sub_two {δ : ℝ} (hδ : 1 < δ) :
    IntegrableOn (fun c : ℝ ↦ (1 - c ^ 2) ^ (δ - 2)) (Ioo (-1 : ℝ) 1) := by
  have hδ1 : 0 < δ - 1 := sub_pos.mpr hδ
  let C₀ : ℝ := Real.Gamma (2 * (δ - 1)) /
    ((2 : ℝ) ^ (2 * (δ - 1) - 1) * Real.Gamma (δ - 1) ^ 2)
  have hC₀_pos : 0 < C₀ := by
    have hG2 := Real.Gamma_pos_of_pos (by positivity : 0 < 2 * (δ - 1))
    have hG := Real.Gamma_pos_of_pos hδ1
    have h2 := Real.rpow_pos_of_pos two_pos (2 * (δ - 1) - 1)
    dsimp only [C₀]; positivity
  have hint : IntegrableOn (betaMixPDFReal (δ - 1)) (Ioo (-1 : ℝ) 1) :=
    (integrable_betaMixPDFReal hδ1).integrableOn
  have heq : EqOn (fun c : ℝ ↦ (1 - c ^ 2) ^ (δ - 2))
      (fun c : ℝ ↦ C₀⁻¹ * betaMixPDFReal (δ - 1) c) (Ioo (-1 : ℝ) 1) := by
    intro c hc
    dsimp only
    rw [betaMixPDFReal_apply, ite_eq_left_iff.mpr fun h ↦ absurd hc h]
    dsimp only [C₀]
    have hne : C₀ ≠ 0 := hC₀_pos.ne'
    have heq_exp : (δ - 1) - 1 = δ - 2 := by ring
    rw [heq_exp, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  exact IntegrableOn.congr_fun (hint.const_mul C₀⁻¹) heq.symm measurableSet_Ioo

end BetaMixing

/-! ### 2. Conditional Gaussian Parameters `numMean`, `numChol`, `numCov` -/

section ConditionalGaussian

/-- Conditional Gaussian mean `z(c) = (0, c)ᵀ ∈ ℝ²`. -/
def numMean (c : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, c]

/-- Definitional unfolding of `numMean`. -/
theorem numMean_def (c : ℝ) : numMean c = WithLp.toLp 2 ![0, c] := by
  rw [numMean]

/-- Zeroth coordinate of `numMean c`. -/
@[simp, grind =]
theorem numMean_apply_zero (c : ℝ) : numMean c 0 = 0 := by
  rw [numMean]; rfl

/-- First coordinate of `numMean c`. -/
@[simp, grind =]
theorem numMean_apply_one (c : ℝ) : numMean c 1 = c := by
  rw [numMean]; rfl

/-- Conditional Gaussian Cholesky factor `L(c) = √(1 - c²) I₂`. -/
def numChol (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.sqrt (1 - c ^ 2), 0], ![0, Real.sqrt (1 - c ^ 2)]]

/-- Definitional unfolding of `numChol`. -/
theorem numChol_def (c : ℝ) :
    numChol c = Matrix.of ![![Real.sqrt (1 - c ^ 2), 0], ![0, Real.sqrt (1 - c ^ 2)]] := by
  rw [numChol]

/-- `numChol c` is the scalar multiple `√(1 - c²) • I₂`. -/
theorem numChol_eq_smul_one (c : ℝ) :
    numChol c = Real.sqrt (1 - c ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [numChol_def]

/-- Conditional Gaussian covariance matrix `Σ(c) = covMat numChol c`. -/
def numCov (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  covMat numChol c

/-- Definitional unfolding of `numCov`. -/
theorem numCov_def (c : ℝ) : numCov c = covMat numChol c := by
  rw [numCov]

/-- Evaluation formula for `numCov`. -/
@[simp, grind =]
theorem numCov_apply (c : ℝ) : numCov c = covMat numChol c := by
  rw [numCov]

/-- For `c ∈ (-1, 1)`, `covMat numChol c = (1 - c²) I₂`. -/
theorem covMat_numChol_eq {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) :
    covMat numChol c = (1 - c ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  rw [covMat_apply, numChol_eq_smul_one, Matrix.transpose_smul, Matrix.transpose_one,
    smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, Real.mul_self_sqrt h1c]

/-- For `c ∈ (-1, 1)`, `covMat numChol c` is positive definite. -/
theorem posDef_covMat_numChol {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) :
    (covMat numChol c).PosDef := by
  rw [covMat_numChol_eq hc]
  have h1c : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  exact Matrix.PosDef.one.smul h1c

/-- `numMean` is continuous. -/
theorem continuous_numMean : Continuous numMean := by
  rw [show numMean = fun c : ℝ ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ ![0, c] i) by
    ext c i; rfl]
  have hpi : Continuous (fun c : ℝ ↦ fun i : Fin 2 ↦ ![0, c] i) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_id
  fun_prop

/-- `numMean` is measurable. -/
theorem measurable_numMean : Measurable numMean :=
  continuous_numMean.measurable

/-- `numChol` is continuous. -/
theorem continuous_numChol : Continuous numChol := by
  have heq : numChol = fun c : ℝ ↦ Real.sqrt (1 - c ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    funext numChol_eq_smul_one
  rw [heq]
  exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).smul
    continuous_const

/-- `numChol` is measurable. -/
theorem measurable_numChol : Measurable numChol :=
  continuous_numChol.measurable

/-- Norm bound `‖numMean c‖ + ‖L(c)‖_{op} ≤ 3` for all `c ∈ [-1, 1]`. -/
theorem norm_numMean_add_norm_numChol_le {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) :
    ‖numMean c‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (numChol c)‖ ≤ 3 := by
  have hc_sq : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
  have h1c_nn : 0 ≤ 1 - c ^ 2 := by linarith
  have hnorm_z : ‖numMean c‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, numMean_apply_zero, numMean_apply_one]
    simp only [Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, Real.sqrt_sq_eq_abs]
    exact abs_le.mpr hc
  have hL_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) (numChol c) =
      Real.sqrt (1 - c ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    ext v i
    simp [numChol_eq_smul_one, Matrix.toEuclideanCLM]
  have hnorm_L : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (numChol c)‖ ≤ 1 := by
    rw [hL_eq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hid : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    have hsqrt : Real.sqrt (1 - c ^ 2) ≤ 1 :=
      Real.sqrt_le_one.mpr (by linarith [sq_nonneg c])
    nlinarith [Real.sqrt_nonneg (1 - c ^ 2), norm_nonneg
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))]
  linarith

/-- On `[-1, 1]`, `(numMean, numChol)` satisfies `BoundedMixtureParams` (with witness `η₀ = 3`). -/
theorem boundedMixtureParams_numMean_numChol_Icc :
    BoundedMixtureParams (fun c : Icc (-1 : ℝ) 1 ↦ numMean c.1)
      (fun c : Icc (-1 : ℝ) 1 ↦ numChol c.1) :=
  (boundedMixtureParams_iff).mpr ⟨3, by norm_num, fun c ↦ norm_numMean_add_norm_numChol_le c.2⟩

end ConditionalGaussian

/-! ### 3. Unconditional Density `f_ξ(z₁, z₂)` (Section 5 Display Formula) -/

section UnconditionalDensity

/-- Explicit evaluation of the conditional bivariate Gaussian density
`multivariateGaussianPDFReal (numMean c) (covMat numChol c) z` for `c ∈ (-1, 1)`. -/
theorem section5_condGaussianPDFReal_eq {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1)
    (z : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.Probability.multivariateGaussianPDFReal (numMean c) (covMat numChol c) z =
      (2 * Real.pi)⁻¹ * (1 - c ^ 2)⁻¹ *
        Real.exp (-((z 0) ^ 2 + (z 1 - c) ^ 2) / (2 * (1 - c ^ 2))) := by
  have h1c : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have hcov : covMat numChol c = (1 - c ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    covMat_numChol_eq hc
  have hdet : (covMat numChol c).det = (1 - c ^ 2) ^ 2 := by
    rw [hcov, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hdet_pow : ((covMat numChol c).det) ^ (-(1 : ℝ) / 2) = (1 - c ^ 2)⁻¹ := by
    rw [hdet, ← Real.rpow_natCast (1 - c ^ 2) 2, ← Real.rpow_mul h1c.le]
    norm_num [Real.rpow_neg_one]
  have hinv : (covMat numChol c)⁻¹ = (1 - c ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hcov]
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, mul_inv_cancel₀ h1c.ne', one_smul]
  have hquad : inner ℝ (z - numMean c) ((covMat numChol c)⁻¹.toEuclideanLin (z - numMean c)) =
      ((z 0) ^ 2 + (z 1 - c) ^ 2) / (1 - c ^ 2) := by
    have hlin : (covMat numChol c)⁻¹.toEuclideanLin (z - numMean c) =
        (1 - c ^ 2)⁻¹ • (z - numMean c) := by
      rw [hinv]
      ext i
      fin_cases i <;> simp [Matrix.toEuclideanLin]
    rw [hlin, real_inner_smul_right, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp only [PiLp.sub_apply, numMean_apply_zero, sub_zero, numMean_apply_one, Real.norm_eq_abs,
      sq_abs]
    ring
  have hpi : (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    norm_num [Real.rpow_neg_one]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [hpi, hdet_pow, hquad]
  congr 2
  field_simp [h1c.ne']

/-- **Section 5 display formula for `f_ξ(z₁, z₂)`**:
`∫_{(-1, 1)} m(c) φ_{z(c), Σ(c)}(z) dc =`
`(Γ(2δ) / (2^{2δ} π Γ(δ)²)) ∫_{(-1, 1)} (1 - c²)^{δ - 2} exp(-(z₁² + (z₂ - c)²) / (2(1 - c²))) dc`.
-/
theorem section5_uncondPDFReal_eq (δ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ∫ c in Ioo (-1 : ℝ) 1,
        betaMixPDFReal δ c *
          TauCeti.Probability.multivariateGaussianPDFReal (numMean c) (covMat numChol c) z =
      (Real.Gamma (2 * δ) / ((2 : ℝ) ^ (2 * δ) * Real.pi * Real.Gamma δ ^ 2)) *
        ∫ c in Ioo (-1 : ℝ) 1,
          (1 - c ^ 2) ^ (δ - 2) * Real.exp (-((z 0) ^ 2 + (z 1 - c) ^ 2) / (2 * (1 - c ^ 2))) := by
  rw [← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun c hc ↦ ?_
  have h1c : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  rw [betaMixPDFReal_apply, ite_eq_left_iff.mpr fun h ↦ absurd hc h,
    section5_condGaussianPDFReal_eq hc z]
  have hcpow : (1 - c ^ 2) ^ (δ - 1) * (1 - c ^ 2)⁻¹ = (1 - c ^ 2) ^ (δ - 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add h1c]
    congr 1; ring
  have h2pow : (2 : ℝ) ^ (2 * δ) = (2 : ℝ) ^ (2 * δ - 1) * 2 := by
    rw [← Real.rpow_add_one two_ne_zero]; congr 1; ring
  calc (Real.Gamma (2 * δ) / ((2 : ℝ) ^ (2 * δ - 1) * Real.Gamma δ ^ 2)) *
        (1 - c ^ 2) ^ (δ - 1) *
        ((2 * Real.pi)⁻¹ * (1 - c ^ 2)⁻¹ *
          Real.exp (-((z 0) ^ 2 + (z 1 - c) ^ 2) / (2 * (1 - c ^ 2))))
      = (Real.Gamma (2 * δ) / ((2 : ℝ) ^ (2 * δ - 1) * 2 * Real.pi * Real.Gamma δ ^ 2)) *
          ((1 - c ^ 2) ^ (δ - 1) * (1 - c ^ 2)⁻¹) *
          Real.exp (-((z 0) ^ 2 + (z 1 - c) ^ 2) / (2 * (1 - c ^ 2))) := by ring
    _ = (Real.Gamma (2 * δ) / ((2 : ℝ) ^ (2 * δ) * Real.pi * Real.Gamma δ ^ 2)) *
          ((1 - c ^ 2) ^ (δ - 2) *
            Real.exp (-((z 0) ^ 2 + (z 1 - c) ^ 2) / (2 * (1 - c ^ 2)))) := by
          rw [h2pow, hcpow]; ring

end UnconditionalDensity

/-! ### 4. Closed-Form `Φ(x)` and Repaired Gradient `∇Φ(x)` via Non-Central `χ²` -/

section NoncentralChiSquaredRepresentation

/-- Noncentrality parameter `λ(c) = c² / (1 - c²)` (extended by `0` outside `(-1, 1)`). -/
def numNoncentrality (c : ℝ) : ℝ≥0 :=
  ⟨max 0 (c ^ 2 / (1 - c ^ 2)), le_max_left 0 _⟩

/-- Definitional unfolding of `numNoncentrality`. -/
theorem numNoncentrality_def (c : ℝ) :
    numNoncentrality c = ⟨max 0 (c ^ 2 / (1 - c ^ 2)), le_max_left 0 _⟩ := by
  rw [numNoncentrality]

/-- For `c ∈ (-1, 1)`, `(numNoncentrality c : ℝ) = c ^ 2 / (1 - c ^ 2)`. -/
@[simp, grind =]
theorem coe_numNoncentrality {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) :
    (numNoncentrality c : ℝ) = c ^ 2 / (1 - c ^ 2) := by
  have h1c : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  exact max_eq_right (div_nonneg (sq_nonneg c) h1c.le)

/-- Under `N(numMean c, covMat numChol c)` (`c ∈ (-1, 1)`), the scaled squared norm
`ξ ↦ ‖ξ‖² / (1 - c²)` follows `noncentralChiSquaredMeasure 2 (c² / (1 - c²))`. -/
theorem section5_map_norm_sq_div_eq_noncentralChiSquared {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) :
    (multivariateGaussian (numMean c) (covMat numChol c)).map
        (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖ξ‖ ^ 2 / (1 - c ^ 2)) =
      TauCeti.Probability.noncentralChiSquaredMeasure 2 (numNoncentrality c) := by
  have h1c : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  let s : ℝ := Real.sqrt (1 - c ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1c
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt h1c.le
  let m₀ : EuclideanSpace ℝ (Fin 2) := s⁻¹ • numMean c
  rw [covMat_apply,
    ProbabilityTheory.multivariateGaussian_mul_transpose_eq_map_stdGaussian (numMean c) (numChol c),
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖ξ‖ ^ 2 / (1 - c ^ 2)) ∘
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ numMean c + (numChol c).toEuclideanLin z)) =
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) ∘
        (fun z : EuclideanSpace ℝ (Fin 2) ↦
          m₀ + (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin z) := by
    ext z
    simp only [Function.comp_apply]
    have hLz : (numChol c).toEuclideanLin z = s • z := by
      ext i; fin_cases i <;> simp [numChol_eq_smul_one, s, Matrix.toEuclideanLin]
    have h1z : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin z = z := by
      ext i; fin_cases i <;> simp [Matrix.toEuclideanLin]
    have hvec : numMean c + (numChol c).toEuclideanLin z = s • (m₀ + z) := by
      rw [hLz, smul_add, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
    rw [hvec, h1z, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow, hs_sq,
      mul_div_cancel_left₀ _ h1c.ne']
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
  have hgauss : (stdGaussian (EuclideanSpace ℝ (Fin 2))).map
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        m₀ + (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin z) =
      multivariateGaussian m₀ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simpa only [Matrix.transpose_one, mul_one] using
      (ProbabilityTheory.multivariateGaussian_mul_transpose_eq_map_stdGaussian
        m₀ (1 : Matrix (Fin 2) (Fin 2) ℝ)).symm
  rw [hgauss, TauCeti.Probability.map_norm_sq_multivariateGaussian_noncentral m₀]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  congr 1
  apply NNReal.eq
  have hm₀_sq : ‖m₀‖ ^ 2 = c ^ 2 / (1 - c ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), mul_pow, inv_pow, hs_sq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [numMean_apply_zero, numMean_apply_one, Real.norm_eq_abs, sq_abs, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    ring
  rw [NNReal.coe_pow, coe_nnNorm, coe_numNoncentrality hc]
  exact hm₀_sq

/-- Closed form for the conditional probability `φ_c(x)` (`c ∈ (-1, 1)`):
`φ_c(x) = F_χ^{2, c²/(1 - c²)}((‖x‖² + 2) / (1 - c²))`. -/
theorem section5_condProb_eq_noncentralChiSquared {n : ℕ} {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    condProb numMean numChol (gNum (n := n)) c x =
      (TauCeti.Probability.noncentralChiSquaredMeasure 2 (numNoncentrality c)).real
        (Iic ((‖x‖ ^ 2 + 2) / (1 - c ^ 2))) := by
  have h1c : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have hset : {ξ : EuclideanSpace ℝ (Fin 2) | gNum x ξ ≤ 0} =
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖ξ‖ ^ 2 / (1 - c ^ 2)) ⁻¹'
        Iic ((‖x‖ ^ 2 + 2) / (1 - c ^ 2)) := by
    ext ξ
    simp only [mem_ofPred_eq, mem_preimage, mem_Iic, g_num_apply, sub_le_iff_le_add, zero_add]
    exact ⟨fun h ↦ (div_le_div_iff_of_pos_right h1c).mpr (by linarith),
      fun h ↦ by have h' := (div_le_div_iff_of_pos_right h1c).mp h; linarith⟩
  rw [condProb_apply, hset, measureReal_def,
    ← Measure.map_apply (by fun_prop) measurableSet_Iic,
    section5_map_norm_sq_div_eq_noncentralChiSquared hc, measureReal_def]

/-- Closed form for the probability function `Φ(x)` (Section 5 display):
`Φ(x) = ∫_{(-1, 1)} m(c) F_χ^{2, c²/(1 - c²)}((‖x‖² + 2) / (1 - c²)) dc`. -/
theorem section5_probFun_eq_integral_noncentralChiSquared {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin n)) :
    probFun (betaMixMeasure δ) numMean numChol (gNum (n := n)) x =
      ∫ c in Ioo (-1 : ℝ) 1,
        betaMixPDFReal δ c *
          (TauCeti.Probability.noncentralChiSquaredMeasure 2 (numNoncentrality c)).real
            (Iic ((‖x‖ ^ 2 + 2) / (1 - c ^ 2))) := by
  rw [probFun_apply, integral_betaMixMeasure_eq_setIntegral hδ]
  refine setIntegral_congr_fun measurableSet_Ioo fun c hc ↦ ?_
  rw [section5_condProb_eq_noncentralChiSquared hc x]

private lemma besselI_zero_le_exp {κ : ℝ} (hκ : 0 ≤ κ) :
    Real.besselI 0 κ ≤ Real.exp κ := by
  have hint := Real.integral_exp_mul_cos_mul_cos κ 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hint
  have hle : ∫ θ in -Real.pi..Real.pi, Real.exp (κ * Real.cos θ) ≤
      ∫ _ in -Real.pi..Real.pi, Real.exp κ := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (intervalIntegrable_const) fun θ _ ↦ ?_
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_right hκ (Real.cos_le_one θ))
  rw [hint, intervalIntegral.integral_const, smul_eq_mul,
    show Real.pi - -Real.pi = 2 * Real.pi by ring] at hle
  exact le_of_mul_le_mul_left hle (by positivity)

private lemma noncentralChiSquaredPDFReal_two_eq_besselI (l : ℝ≥0) {u : ℝ} (hu : 0 < u) :
    TauCeti.Probability.noncentralChiSquaredPDFReal 2 l u =
      (1 / 2 : ℝ) * Real.exp (-(u + (l : ℝ)) / 2) *
        Real.besselI 0 (Real.sqrt ((l : ℝ) * u)) := by
  rcases eq_or_lt_of_le l.2 with hl0 | hlpos
  · have hl_eq : l = 0 := Subtype.ext hl0.symm
    subst hl_eq
    rw [TauCeti.Probability.noncentralChiSquaredPDFReal_zero_noncentrality,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨by norm_num, hu⟩ h,
      TauCeti.Probability.chiSquaredPDFReal_of_nonneg hu.le]
    norm_num [Real.Gamma_one, Real.besselI_zero]
    ring
  · have hlpos' : (0 : ℝ≥0) < l := hlpos
    rw [TauCeti.Probability.noncentralChiSquaredPDFReal_eq_besselI (by norm_num) hlpos' hu]
    norm_num

private lemma rpow_sub_two_mul_noncentralChiSquaredPDFReal_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n)) :
    (1 - c ^ 2) ^ (δ - 2) *
      TauCeti.Probability.noncentralChiSquaredPDFReal 2 (numNoncentrality c)
        ((‖y‖ ^ 2 + 2) / (1 - c ^ 2)) ≤ 324 := by
  have h1c : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have h1c_le : 1 - c ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  have hu : 0 < (‖y‖ ^ 2 + 2) / (1 - c ^ 2) := by positivity
  have hexp_bound :
      TauCeti.Probability.noncentralChiSquaredPDFReal 2 (numNoncentrality c)
        ((‖y‖ ^ 2 + 2) / (1 - c ^ 2)) ≤
        (1 / 2 : ℝ) * Real.exp (-(1 / (18 * (1 - c ^ 2)))) := by
    rw [noncentralChiSquaredPDFReal_two_eq_besselI (numNoncentrality c) hu]
    have hbes := besselI_zero_le_exp
      (Real.sqrt_nonneg ((numNoncentrality c : ℝ) * ((‖y‖ ^ 2 + 2) / (1 - c ^ 2))))
    have h1 : (1 / 2 : ℝ) *
        Real.exp (-(((‖y‖ ^ 2 + 2) / (1 - c ^ 2)) + (numNoncentrality c : ℝ)) / 2) *
        Real.besselI 0 (Real.sqrt ((numNoncentrality c : ℝ) * ((‖y‖ ^ 2 + 2) / (1 - c ^ 2)))) ≤
        (1 / 2 : ℝ) *
          (Real.exp (-(((‖y‖ ^ 2 + 2) / (1 - c ^ 2)) + (numNoncentrality c : ℝ)) / 2) *
            Real.exp (Real.sqrt ((numNoncentrality c : ℝ) * ((‖y‖ ^ 2 + 2) / (1 - c ^ 2))))) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hbes (by positivity)
    have hexp_comb :
        Real.exp (-(((‖y‖ ^ 2 + 2) / (1 - c ^ 2)) + (numNoncentrality c : ℝ)) / 2) *
          Real.exp (Real.sqrt ((numNoncentrality c : ℝ) * ((‖y‖ ^ 2 + 2) / (1 - c ^ 2)))) =
          Real.exp (-(Real.sqrt ((‖y‖ ^ 2 + 2) / (1 - c ^ 2)) -
            Real.sqrt (numNoncentrality c : ℝ)) ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      have hsq1 : Real.sqrt ((‖y‖ ^ 2 + 2) / (1 - c ^ 2)) ^ 2 =
          (‖y‖ ^ 2 + 2) / (1 - c ^ 2) := Real.sq_sqrt hu.le
      have hsq2 : Real.sqrt (numNoncentrality c : ℝ) ^ 2 = (numNoncentrality c : ℝ) :=
        Real.sq_sqrt (numNoncentrality c).2
      have hsqrt_mul :
          Real.sqrt ((numNoncentrality c : ℝ) * ((‖y‖ ^ 2 + 2) / (1 - c ^ 2))) =
            Real.sqrt (numNoncentrality c : ℝ) * Real.sqrt ((‖y‖ ^ 2 + 2) / (1 - c ^ 2)) :=
        Real.sqrt_mul (numNoncentrality c).2 _
      rw [hsqrt_mul]
      nlinarith [hsq1, hsq2]
    rw [hexp_comb] at h1
    have hsqrt_u : Real.sqrt ((‖y‖ ^ 2 + 2) / (1 - c ^ 2)) =
        Real.sqrt (‖y‖ ^ 2 + 2) / Real.sqrt (1 - c ^ 2) :=
      Real.sqrt_div (by positivity) _
    have hsqrt_l : Real.sqrt (numNoncentrality c : ℝ) = |c| / Real.sqrt (1 - c ^ 2) := by
      rw [coe_numNoncentrality hc, Real.sqrt_div (sq_nonneg c), Real.sqrt_sq_eq_abs]
    have h43 : (4 / 3 : ℝ) ≤ Real.sqrt (‖y‖ ^ 2 + 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖y‖])
    have hc_abs : |c| ≤ 1 := abs_le.mpr ⟨hc.1.le, hc.2.le⟩
    have hdiff : (1 / 3 : ℝ) / Real.sqrt (1 - c ^ 2) ≤
        Real.sqrt ((‖y‖ ^ 2 + 2) / (1 - c ^ 2)) - Real.sqrt (numNoncentrality c : ℝ) := by
      rw [hsqrt_u, hsqrt_l, ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have hsq_ge : 1 / (9 * (1 - c ^ 2)) ≤
        (Real.sqrt ((‖y‖ ^ 2 + 2) / (1 - c ^ 2)) - Real.sqrt (numNoncentrality c : ℝ)) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hdiff 2
      have heq : ((1 / 3 : ℝ) / Real.sqrt (1 - c ^ 2)) ^ 2 = 1 / (9 * (1 - c ^ 2)) := by
        rw [div_pow, Real.sq_sqrt h1c.le]
        field_simp [h1c.ne']
        norm_num
      linarith
    have hhalf : 1 / (18 * (1 - c ^ 2)) = (1 / (9 * (1 - c ^ 2))) / 2 := by
      field_simp [h1c.ne']
      norm_num
    have hexp_le : Real.exp (-(Real.sqrt ((‖y‖ ^ 2 + 2) / (1 - c ^ 2)) -
        Real.sqrt (numNoncentrality c : ℝ)) ^ 2 / 2) ≤ Real.exp (-(1 / (18 * (1 - c ^ 2)))) :=
      Real.exp_le_exp.mpr (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
  have hrpow_le : (1 - c ^ 2) ^ (δ - 2) ≤ (1 - c ^ 2) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge h1c h1c_le (by linarith)
  have hneg2 : (1 - c ^ 2) ^ (-2 : ℝ) = ((1 - c ^ 2) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1c.le, Real.rpow_natCast]
  have hw_pos : 0 < 1 / (18 * (1 - c ^ 2)) := by positivity
  have hexp_w : (1 / (18 * (1 - c ^ 2))) ^ 2 / (Nat.factorial 2 : ℝ) ≤
      Real.exp (1 / (18 * (1 - c ^ 2))) :=
    Real.pow_div_factorial_le_exp _ hw_pos.le 2
  have hexp_inv : Real.exp (-(1 / (18 * (1 - c ^ 2)))) ≤ 648 * (1 - c ^ 2) ^ 2 := by
    rw [Real.exp_neg]
    have hden : 0 < (1 / (18 * (1 - c ^ 2))) ^ 2 / (Nat.factorial 2 : ℝ) := by positivity
    have hinv := inv_anti₀ hden hexp_w
    have heq : ((1 / (18 * (1 - c ^ 2))) ^ 2 / (Nat.factorial 2 : ℝ))⁻¹ =
        648 * (1 - c ^ 2) ^ 2 := by
      rw [Nat.factorial_two]
      field_simp [h1c.ne']
      norm_num
    linarith
  calc (1 - c ^ 2) ^ (δ - 2) *
        TauCeti.Probability.noncentralChiSquaredPDFReal 2 (numNoncentrality c)
          ((‖y‖ ^ 2 + 2) / (1 - c ^ 2))
      ≤ (1 - c ^ 2) ^ (-2 : ℝ) * ((1 / 2 : ℝ) * Real.exp (-(1 / (18 * (1 - c ^ 2))))) := by
        exact mul_le_mul hrpow_le hexp_bound
          (TauCeti.Probability.noncentralChiSquaredPDFReal_nonneg 2 _ _)
          (Real.rpow_nonneg h1c.le _)
    _ ≤ ((1 - c ^ 2) ^ 2)⁻¹ * ((1 / 2 : ℝ) * (648 * (1 - c ^ 2) ^ 2)) := by
        rw [hneg2]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_inv (by norm_num))
          (by positivity)
    _ = 324 := by
        field_simp [h1c.ne']
        norm_num

private lemma hasDerivAt_noncentralChiSquared_cdf_two (l : ℝ≥0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (TauCeti.Probability.noncentralChiSquaredMeasure 2 l).real (Iic s))
      (TauCeti.Probability.noncentralChiSquaredPDFReal 2 l t) t := by
  let g_cont : ℝ → ℝ := fun u ↦
    (1 / 2 : ℝ) * Real.exp (-(u + (l : ℝ)) / 2) * Real.besselI 0 (Real.sqrt ((l : ℝ) * u))
  have hg_cont : Continuous g_cont := by
    dsimp only [g_cont]
    have hb0 : Continuous (fun u : ℝ ↦ Real.besselI ((0 : ℕ) : ℝ) (Real.sqrt ((l : ℝ) * u))) :=
      (Real.continuous_besselI_natCast 0).comp
        (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))
    have hb : Continuous (fun u : ℝ ↦ Real.besselI 0 (Real.sqrt ((l : ℝ) * u))) := by
      simpa only [Nat.cast_zero] using hb0
    exact (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_id.add continuous_const).neg.div_const 2))).mul hb
  have hint_eq : ∀ᶠ s in 𝓝 t,
      (TauCeti.Probability.noncentralChiSquaredMeasure 2 l).real (Iic s) =
        ∫ u in (0 : ℝ)..s, g_cont u := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs' : 0 < s := hs
    rw [TauCeti.Probability.noncentralChiSquaredMeasure_eq_withDensity (by norm_num) l,
      measureReal_def, withDensity_apply _ measurableSet_Iic]
    simp_rw [TauCeti.Probability.noncentralChiSquaredPDF_eq_ofReal]
    rw [← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun u ↦
        TauCeti.Probability.noncentralChiSquaredPDFReal_nonneg 2 l u)
      (TauCeti.Probability.measurable_noncentralChiSquaredPDFReal 2 l).aestronglyMeasurable]
    have hsplit : ∫ u in Iic s, TauCeti.Probability.noncentralChiSquaredPDFReal 2 l u =
        ∫ u in Ioc (0 : ℝ) s, TauCeti.Probability.noncentralChiSquaredPDFReal 2 l u := by
      refine (setIntegral_mono_set
        (TauCeti.Probability.integrable_noncentralChiSquaredPDFReal 2 l).integrableOn
        (Filter.Eventually.of_forall fun u ↦
          TauCeti.Probability.noncentralChiSquaredPDFReal_nonneg 2 l u)
        Ioc_subset_Iic_self.eventuallySubset).antisymm' ?_
      have hunion : Iic s = Ioc (0 : ℝ) s ∪ Iic (0 : ℝ) := by
        ext u; simp only [mem_Iic, mem_union, mem_Ioc]
        exact ⟨fun h ↦ (le_or_gt u 0).elim Or.inr (fun h0 ↦ Or.inl ⟨h0, h⟩),
          fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ h2.trans hs'.le)⟩
      have hdisj : Disjoint (Ioc (0 : ℝ) s) (Iic (0 : ℝ)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.1
      rw [hunion, setIntegral_union hdisj measurableSet_Iic
        (TauCeti.Probability.integrable_noncentralChiSquaredPDFReal 2 l).integrableOn
        (TauCeti.Probability.integrable_noncentralChiSquaredPDFReal 2 l).integrableOn]
      have hzero_int :
          ∫ u in Iic (0 : ℝ), TauCeti.Probability.noncentralChiSquaredPDFReal 2 l u = 0 :=
        integral_eq_zero_of_ae (ae_restrict_of_forall_mem measurableSet_Iic fun u hu ↦
          TauCeti.Probability.noncentralChiSquaredPDFReal_of_nonpos hu)
      rw [hzero_int, add_zero]
    rw [hsplit, intervalIntegral.integral_of_le hs'.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    exact noncentralChiSquaredPDFReal_two_eq_besselI l hu.1
  have hftc := intervalIntegral.integral_hasDerivAt_right
    (hg_cont.intervalIntegrable 0 t) (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  dsimp only [g_cont] at hftc
  rw [← noncentralChiSquaredPDFReal_two_eq_besselI l ht] at hftc
  exact hftc.congr_of_eventuallyEq hint_eq

private lemma hasFDerivAt_norm_sq_sec5 {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) ((2 : ℝ) • x)) x := by
  have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ inner ℝ y y) _ x :=
    (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
    (real_inner_self_eq_norm_sq y).symm)).congr_fderiv ?_
  ext w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
    id_eq, real_inner_smul_left, real_inner_comm x w]
  ring

/-- **Repaired gradient formula for `Φ(x)` (Section 5, `δ > 0`)**:
`∇Φ(x) = ((Γ(2δ) / (2^{2δ - 2} Γ(δ)²))`
`∫_{(-1, 1)} (1 - c²)^{δ - 2} f_χ^{2, c²/(1 - c²)}((‖x‖² + 2) / (1 - c²)) dc) x`. -/
theorem section5_gradient_probFun_eq {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (probFun (betaMixMeasure δ) numMean numChol (gNum (n := n))) x =
      ((Real.Gamma (2 * δ) / ((2 : ℝ) ^ (2 * δ - 2) * Real.Gamma δ ^ 2)) *
        ∫ c in Ioo (-1 : ℝ) 1,
          (1 - c ^ 2) ^ (δ - 2) *
            TauCeti.Probability.noncentralChiSquaredPDFReal 2 (numNoncentrality c)
              ((‖x‖ ^ 2 + 2) / (1 - c ^ 2))) • x := by
  have hδ0 : 0 < δ := hδ
  let μ : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
  let F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y c ↦
    betaMixPDFReal δ c *
      (TauCeti.Probability.noncentralChiSquaredMeasure 2 (numNoncentrality c)).real
        (Iic ((‖y‖ ^ 2 + 2) / (1 - c ^ 2)))
  let scalarDeriv : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y c ↦
    (Real.Gamma (2 * δ) / ((2 : ℝ) ^ (2 * δ - 2) * Real.Gamma δ ^ 2)) *
      (1 - c ^ 2) ^ (δ - 2) *
        TauCeti.Probability.noncentralChiSquaredPDFReal 2 (numNoncentrality c)
          ((‖y‖ ^ 2 + 2) / (1 - c ^ 2))
  let F' : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun y c ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (scalarDeriv y c • y)
  have hF_eq : ∀ y : EuclideanSpace ℝ (Fin n),
      probFun (betaMixMeasure δ) numMean numChol (gNum (n := n)) y = ∫ c, F y c ∂μ := fun y ↦
    section5_probFun_eq_integral_noncentralChiSquared hδ0 y
  have hpoint_deriv : ∀ y : EuclideanSpace ℝ (Fin n), ∀ c ∈ Ioo (-1 : ℝ) 1,
      HasFDerivAt (fun z ↦ F z c) (F' y c) y := by
    intro y c hc
    have h1c : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
    have ht_pos : 0 < (‖y‖ ^ 2 + 2) / (1 - c ^ 2) := by positivity
    have hF_cdf := hasDerivAt_noncentralChiSquared_cdf_two (numNoncentrality c) ht_pos
    have hrep := erratum5_grad_prefactor_repair (δ := δ) (c := c) (abs_lt.mpr hc) hF_cdf
    have hgrad_at : HasGradientAt (fun z ↦ F z c) (scalarDeriv y c • y) y := by
      have hdiff : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦
          (Real.Gamma (2 * δ) / ((2 : ℝ) ^ (2 * δ - 1) * Real.Gamma δ ^ 2)) *
            (1 - c ^ 2) ^ (δ - 1) *
            (TauCeti.Probability.noncentralChiSquaredMeasure 2 (numNoncentrality c)).real
              (Iic ((‖z‖ ^ 2 + 2) / (1 - c ^ 2)))) y := by
        have h1 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦
            (‖z‖ ^ 2 + 2) / (1 - c ^ 2)) y := by
          have hd := ((hasFDerivAt_norm_sq_sec5 y).add_const (2 : ℝ)).const_smul (1 - c ^ 2)⁻¹
          exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
            simp [div_eq_inv_mul])).differentiableAt
        exact (hF_cdf.differentiableAt.comp y h1).const_mul _
      have hcongr : (fun z ↦ F z c) = fun z : EuclideanSpace ℝ (Fin n) ↦
          (Real.Gamma (2 * δ) / ((2 : ℝ) ^ (2 * δ - 1) * Real.Gamma δ ^ 2)) *
            (1 - c ^ 2) ^ (δ - 1) *
            (TauCeti.Probability.noncentralChiSquaredMeasure 2 (numNoncentrality c)).real
              (Iic ((‖z‖ ^ 2 + 2) / (1 - c ^ 2))) := by
        ext z
        dsimp only [F]
        rw [betaMixPDFReal_apply, ite_eq_left_iff.mpr fun h ↦ absurd hc h]
      rw [hcongr]
      have hg := hdiff.hasGradientAt
      rw [hrep] at hg
      exact hg
    exact hgrad_at.hasFDerivAt
  have hF_meas : ∀ y : EuclideanSpace ℝ (Fin n), AEStronglyMeasurable (F y) μ := by
    intro y
    refine Measurable.aestronglyMeasurable ?_
    have hm1 : Measurable (betaMixPDFReal δ) := measurable_betaMixPDFReal δ
    have hm2 : Measurable (fun c : ℝ ↦
        (TauCeti.Probability.noncentralChiSquaredMeasure 2 (numNoncentrality c)).real
          (Iic ((‖y‖ ^ 2 + 2) / (1 - c ^ 2)))) := by
      have hnc : Measurable numNoncentrality := by
        unfold numNoncentrality
        exact Measurable.subtype_mk (measurable_const.max
          ((measurable_id.pow_const 2).div (measurable_const.sub (measurable_id.pow_const 2))))
      have hmeas_int : Measurable (fun c : ℝ ↦
          ∫ u : ℝ, (Iic ((‖y‖ ^ 2 + 2) / (1 - c ^ 2))).indicator
            (TauCeti.Probability.noncentralChiSquaredPDFReal 2 (numNoncentrality c)) u) := by
        have h2d : Measurable (fun p : ℝ × ℝ ↦
            if p.2 ≤ (‖y‖ ^ 2 + 2) / (1 - p.1 ^ 2) then
              TauCeti.Probability.noncentralChiSquaredPDFReal 2 (numNoncentrality p.1) p.2
            else 0) := by
          refine Measurable.ite ?_ ?_ measurable_const
          · exact measurableSet_le measurable_snd
              (measurable_const.div (measurable_const.sub (measurable_fst.pow_const 2)))
          · exact TauCeti.Probability.measurable_uncurry_noncentralChiSquaredPDFReal.comp
              ((measurable_const.prodMk (hnc.comp measurable_fst)).prodMk measurable_snd)
        have heq_f : (fun c : ℝ ↦ ∫ u : ℝ, (Iic ((‖y‖ ^ 2 + 2) / (1 - c ^ 2))).indicator
              (TauCeti.Probability.noncentralChiSquaredPDFReal 2 (numNoncentrality c)) u) =
            fun c : ℝ ↦ ∫ u : ℝ, (fun p : ℝ × ℝ ↦
              if p.2 ≤ (‖y‖ ^ 2 + 2) / (1 - p.1 ^ 2) then
                TauCeti.Probability.noncentralChiSquaredPDFReal 2 (numNoncentrality p.1) p.2
              else 0) (c, u) := by
          ext c; congr 1
        rw [heq_f]
        exact h2d.stronglyMeasurable.integral_prod_right.measurable
      have heq_cdf : (fun c : ℝ ↦
          (TauCeti.Probability.noncentralChiSquaredMeasure 2 (numNoncentrality c)).real
            (Iic ((‖y‖ ^ 2 + 2) / (1 - c ^ 2)))) =
          fun c : ℝ ↦ ∫ u : ℝ, (Iic ((‖y‖ ^ 2 + 2) / (1 - c ^ 2))).indicator
            (TauCeti.Probability.noncentralChiSquaredPDFReal 2 (numNoncentrality c)) u := by
        ext c
        rw [TauCeti.Probability.noncentralChiSquaredMeasure_eq_withDensity (by norm_num),
          measureReal_def, withDensity_apply _ measurableSet_Iic]
        simp_rw [TauCeti.Probability.noncentralChiSquaredPDF_eq_ofReal]
        rw [← integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun u ↦
            TauCeti.Probability.noncentralChiSquaredPDFReal_nonneg 2 _ u)
          (TauCeti.Probability.measurable_noncentralChiSquaredPDFReal 2 _).aestronglyMeasurable,
          integral_indicator measurableSet_Iic]
      rw [heq_cdf]; exact hmeas_int
    exact hm1.mul hm2
  have hF_int : Integrable (F x) μ := by
    refine Integrable.mono' (integrable_betaMixPDFReal hδ0).integrableOn (hF_meas x) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun c _ ↦ ?_
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (betaMixPDFReal_nonneg hδ0 c),
      abs_of_nonneg measureReal_nonneg]
    have hprob : IsProbabilityMeasure
        (TauCeti.Probability.noncentralChiSquaredMeasure 2 (numNoncentrality c)) :=
      TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure (by norm_num) _
    have hle1 : (TauCeti.Probability.noncentralChiSquaredMeasure 2 (numNoncentrality c)).real
        (Iic ((‖x‖ ^ 2 + 2) / (1 - c ^ 2))) ≤ 1 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one)).trans_eq ENNReal.toReal_one
    exact mul_le_of_le_one_right (betaMixPDFReal_nonneg hδ0 c) hle1
  have hF'_meas : AEStronglyMeasurable (F' x) μ := by
    have hnc : Measurable numNoncentrality := by
      unfold numNoncentrality
      exact Measurable.subtype_mk (measurable_const.max
        ((measurable_id.pow_const 2).div (measurable_const.sub (measurable_id.pow_const 2))))
    have hsc_meas : Measurable (scalarDeriv x) := by
      dsimp only [scalarDeriv]
      refine ((measurable_const.mul
        ((measurable_const.sub (measurable_id.pow_const 2)).pow_const (δ - 2))).mul ?_)
      exact TauCeti.Probability.measurable_uncurry_noncentralChiSquaredPDFReal.comp
        ((measurable_const.prodMk hnc).prodMk
          (measurable_const.div (measurable_const.sub (measurable_id.pow_const 2))))
    have hvec_meas : Measurable (fun c : ℝ ↦ scalarDeriv x c • x) := hsc_meas.smul measurable_const
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.measurable.comp
      hvec_meas).aestronglyMeasurable
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  let C_pref : ℝ := |Real.Gamma (2 * δ) / ((2 : ℝ) ^ (2 * δ - 2) * Real.Gamma δ ^ 2)| *
    324 * (‖x‖ + 1)
  let bound : ℝ → ℝ := fun _ ↦ C_pref
  have hbound_int : Integrable bound μ := integrable_const C_pref
  have hbound_le : ∀ᵐ c ∂μ, ∀ y ∈ ball x 1, ‖F' y c‖ ≤ bound c := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun c hc y hy ↦ ?_
    have h1c : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
    have hpdf_nn := TauCeti.Probability.noncentralChiSquaredPDFReal_nonneg 2
      (numNoncentrality c) ((‖y‖ ^ 2 + 2) / (1 - c ^ 2))
    have hprod_le := rpow_sub_two_mul_noncentralChiSquaredPDFReal_le hδ hc y
    have hy_le : ‖y‖ ≤ ‖x‖ + 1 := by
      have hdist : ‖y - x‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hy
      have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
        simpa only [sub_add_cancel] using norm_add_le (y - x) x
      linarith
    have hnorm_F' : ‖F' y c‖ = |scalarDeriv y c| * ‖y‖ := by
      dsimp only [F']
      rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs]
    rw [hnorm_F']
    dsimp only [scalarDeriv, bound, C_pref]
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1c _), abs_of_nonneg hpdf_nn]
    have h1 : |Real.Gamma (2 * δ) / ((2 : ℝ) ^ (2 * δ - 2) * Real.Gamma δ ^ 2)| *
        ((1 - c ^ 2) ^ (δ - 2) *
          TauCeti.Probability.noncentralChiSquaredPDFReal 2 (numNoncentrality c)
            ((‖y‖ ^ 2 + 2) / (1 - c ^ 2))) ≤
        |Real.Gamma (2 * δ) / ((2 : ℝ) ^ (2 * δ - 2) * Real.Gamma δ ^ 2)| * 324 :=
      mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
    calc |Real.Gamma (2 * δ) / ((2 : ℝ) ^ (2 * δ - 2) * Real.Gamma δ ^ 2)| *
          (1 - c ^ 2) ^ (δ - 2) *
          TauCeti.Probability.noncentralChiSquaredPDFReal 2 (numNoncentrality c)
            ((‖y‖ ^ 2 + 2) / (1 - c ^ 2)) * ‖y‖
        = |Real.Gamma (2 * δ) / ((2 : ℝ) ^ (2 * δ - 2) * Real.Gamma δ ^ 2)| *
            ((1 - c ^ 2) ^ (δ - 2) *
              TauCeti.Probability.noncentralChiSquaredPDFReal 2 (numNoncentrality c)
                ((‖y‖ ^ 2 + 2) / (1 - c ^ 2))) * ‖y‖ := by ring
      _ ≤ (|Real.Gamma (2 * δ) / ((2 : ℝ) ^ (2 * δ - 2) * Real.Gamma δ ^ 2)| * 324) *
            (‖x‖ + 1) :=
          mul_le_mul h1 hy_le (norm_nonneg y) (by positivity)
  have hdiff_ae : ∀ᵐ c ∂μ, ∀ y ∈ ball x 1, HasFDerivAt (fun z ↦ F z c) (F' y c) y :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun c hc y _ ↦ hpoint_deriv y c hc
  have hfd_int := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x zero_lt_one)
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hbound_le hbound_int hdiff_ae
  have hfd_prob : HasFDerivAt (probFun (betaMixMeasure δ) numMean numChol (gNum (n := n)))
      (∫ c, F' x c ∂μ) x :=
    hfd_int.congr_of_eventuallyEq (Filter.Eventually.of_forall hF_eq)
  have hint_F' : Integrable (F' x) μ := by
    refine Integrable.mono' hbound_int hF'_meas ?_
    filter_upwards [hbound_le] with c hc
    exact hc x (mem_ball_self zero_lt_one)
  have hint_sc : Integrable (scalarDeriv x) μ := by
    have heq : scalarDeriv x = fun c ↦
        (Real.Gamma (2 * δ) / ((2 : ℝ) ^ (2 * δ - 2) * Real.Gamma δ ^ 2)) *
          ((1 - c ^ 2) ^ (δ - 2) *
            TauCeti.Probability.noncentralChiSquaredPDFReal 2 (numNoncentrality c)
              ((‖x‖ ^ 2 + 2) / (1 - c ^ 2))) := by
      ext c; dsimp only [scalarDeriv]; ring
    rw [heq]
    refine Integrable.const_mul ?_ _
    refine Integrable.mono' (integrable_const (324 : ℝ)) ?_ ?_
    · refine ((measurable_const.sub (measurable_id.pow_const 2)).pow_const (δ - 2)).mul ?_
        |>.aestronglyMeasurable
      have hnc : Measurable numNoncentrality := by
        unfold numNoncentrality
        exact Measurable.subtype_mk (measurable_const.max
          ((measurable_id.pow_const 2).div (measurable_const.sub (measurable_id.pow_const 2))))
      exact TauCeti.Probability.measurable_uncurry_noncentralChiSquaredPDFReal.comp
        ((measurable_const.prodMk hnc).prodMk
          (measurable_const.div (measurable_const.sub (measurable_id.pow_const 2))))
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun c hc ↦ ?_
      have h1c : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
      have hpdf_nn := TauCeti.Probability.noncentralChiSquaredPDFReal_nonneg 2
        (numNoncentrality c) ((‖x‖ ^ 2 + 2) / (1 - c ^ 2))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1c _), abs_of_nonneg hpdf_nn]
      exact rpow_sub_two_mul_noncentralChiSquaredPDFReal_le hδ hc x
  have hgrad_int : gradient (probFun (betaMixMeasure δ) numMean numChol (gNum (n := n))) x =
      (∫ c, scalarDeriv x c ∂μ) • x := by
    rw [gradient, hfd_prob.fderiv]
    let L_map : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hcomm : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (∫ c, F' x c ∂μ) =
        ∫ c, L_map (F' x c) ∂μ :=
      (L_map.integral_comp_comm hint_F').symm
    rw [hcomm]
    have hL_F' : (fun c ↦ L_map (F' x c)) = fun c ↦ scalarDeriv x c • x := by
      ext c
      dsimp only [L_map, F']
      simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        LinearIsometryEquiv.symm_apply_apply]
    rw [hL_F', integral_smul_const]
  rw [hgrad_int]
  congr 1
  dsimp only [μ, scalarDeriv]
  simp_rw [mul_assoc]
  rw [MeasureTheory.integral_const_mul]

end NoncentralChiSquaredRepresentation

/-! ### 5. Qualification Conditions and Explicit Spherical-Radial Formulas -/

section SphericalRadialExplicit

/-- **Section 5 Slater condition (`γ₀ = 1/2`)**:
Since `gNum(x, (0, c)ᵀ) = c² - ‖x‖² - 2 < -1 < -1/2` for all `x ∈ ℝⁿ` and `c ∈ (-1, 1)`,
`IsUniformSlaterAt (betaMixMeasure δ) numMean (gNum (n := n)) xBar` holds everywhere. -/
theorem section5_isUniformSlaterAt {n : ℕ} (δ : ℝ) (xBar : EuclideanSpace ℝ (Fin n)) :
    IsUniformSlaterAt (betaMixMeasure δ) numMean (gNum (n := n)) xBar := by
  rw [isUniformSlaterAt_iff]
  refine ⟨Set.univ, isOpen_univ, mem_univ xBar, 1 / 2, by norm_num, ?_⟩
  filter_upwards [ae_mem_Ioo_betaMixMeasure δ] with c hc x _
  rw [g_num_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, numMean_apply_zero,
    numMean_apply_one]
  simp only [Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add]
  have hc_sq : c ^ 2 < 1 := by nlinarith [hc.1, hc.2]
  have hx_sq : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
  linarith

/-- **Section 5 local exponential growth (`HasExpGrowthAt`)**:
`gNum(x, ξ) = ‖ξ‖² - ‖x‖² - 2` satisfies `HasExpGrowthAt` at every `x̄ ∈ ℝⁿ`. -/
theorem section5_hasExpGrowthAt {n : ℕ} (xBar : EuclideanSpace ℝ (Fin n)) :
    HasExpGrowthAt (gNum (n := n)) xBar :=
  erratum5_local_exp_growth_repair xBar

private lemma sphere_fin2_sq_sum (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ((v : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 + ((v : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 1 := by
  have hv : ‖(v : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm.mp v.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hv
  simpa only [Real.norm_eq_abs, sq_abs] using hv

private lemma section5_disc_gt_one {n : ℕ} {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin n)) (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    1 < ‖x‖ ^ 2 + 2 - c ^ 2 * ((v : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 := by
  have hc_sq : c ^ 2 < 1 := by nlinarith [hc.1, hc.2]
  have hv_sq := sphere_fin2_sq_sum v
  have hv0_le : ((v : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ((v : EuclideanSpace ℝ (Fin 2)) 1)]
  nlinarith [sq_nonneg c, sq_nonneg ((v : EuclideanSpace ℝ (Fin 2)) 0), sq_nonneg ‖x‖]

private lemma section5_ray_eval_eq {n : ℕ} {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin n)) (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (r : ℝ) :
    gNum x (numMean c + r • (numChol c).toEuclideanLin (v : EuclideanSpace ℝ (Fin 2))) =
      (1 - c ^ 2) * r ^ 2 +
        2 * c * Real.sqrt (1 - c ^ 2) * ((v : EuclideanSpace ℝ (Fin 2)) 1) * r -
        (‖x‖ ^ 2 + 2 - c ^ 2) := by
  have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have hv_sq := sphere_fin2_sq_sum v
  have hlin0 : ((numChol c).toEuclideanLin (v : EuclideanSpace ℝ (Fin 2))) 0 =
      Real.sqrt (1 - c ^ 2) * ((v : EuclideanSpace ℝ (Fin 2)) 0) := by
    simp [numChol_eq_smul_one, Matrix.toEuclideanLin]
  have hlin1 : ((numChol c).toEuclideanLin (v : EuclideanSpace ℝ (Fin 2))) 1 =
      Real.sqrt (1 - c ^ 2) * ((v : EuclideanSpace ℝ (Fin 2)) 1) := by
    simp [numChol_eq_smul_one, Matrix.toEuclideanLin]
  rw [g_num_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, numMean_apply_zero, zero_add,
    numMean_apply_one, hlin0, hlin1, Real.norm_eq_abs, sq_abs]
  have hsq : (Real.sqrt (1 - c ^ 2)) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt h1c
  calc (r * (Real.sqrt (1 - c ^ 2) * (v : EuclideanSpace ℝ (Fin 2)) 0)) ^ 2 +
        (c + r * (Real.sqrt (1 - c ^ 2) * (v : EuclideanSpace ℝ (Fin 2)) 1)) ^ 2 -
        ‖x‖ ^ 2 - 2
      = r ^ 2 * (Real.sqrt (1 - c ^ 2)) ^ 2 *
          (((v : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 + ((v : EuclideanSpace ℝ (Fin 2)) 1) ^ 2) +
          2 * c * Real.sqrt (1 - c ^ 2) * ((v : EuclideanSpace ℝ (Fin 2)) 1) * r -
          (‖x‖ ^ 2 + 2 - c ^ 2) := by ring
    _ = (1 - c ^ 2) * r ^ 2 +
          2 * c * Real.sqrt (1 - c ^ 2) * ((v : EuclideanSpace ℝ (Fin 2)) 1) * r -
          (‖x‖ ^ 2 + 2 - c ^ 2) := by rw [hsq, hv_sq]; ring

private lemma section5_ray_factor_eq {n : ℕ} {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin n)) (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (r : ℝ) :
    let D := ‖x‖ ^ 2 + 2 - c ^ 2 * ((v : EuclideanSpace ℝ (Fin 2)) 0) ^ 2
    let r₀ := (-c * ((v : EuclideanSpace ℝ (Fin 2)) 1) + Real.sqrt D) / Real.sqrt (1 - c ^ 2)
    let r₁ := (c * ((v : EuclideanSpace ℝ (Fin 2)) 1) + Real.sqrt D) / Real.sqrt (1 - c ^ 2)
    gNum x (numMean c + r • (numChol c).toEuclideanLin (v : EuclideanSpace ℝ (Fin 2))) =
      (1 - c ^ 2) * (r - r₀) * (r + r₁) := by
  intro D r₀ r₁
  have h1c : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have hD : 0 < D := zero_lt_one.trans (section5_disc_gt_one hc x v)
  have hs_sq : (Real.sqrt (1 - c ^ 2)) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt h1c.le
  have hD_sq : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD.le
  have hv_sq := sphere_fin2_sq_sum v
  rw [section5_ray_eval_eq hc x v r]
  dsimp only [r₀, r₁]
  have hprod : (r - (-c * (v : EuclideanSpace ℝ (Fin 2)) 1 + Real.sqrt D) /
        Real.sqrt (1 - c ^ 2)) *
      (r + (c * (v : EuclideanSpace ℝ (Fin 2)) 1 + Real.sqrt D) / Real.sqrt (1 - c ^ 2)) =
      r ^ 2 + (2 * c * ((v : EuclideanSpace ℝ (Fin 2)) 1) / Real.sqrt (1 - c ^ 2)) * r -
        ((Real.sqrt D) ^ 2 - c ^ 2 * ((v : EuclideanSpace ℝ (Fin 2)) 1) ^ 2) /
          (Real.sqrt (1 - c ^ 2)) ^ 2 := by ring
  rw [mul_assoc (1 - c ^ 2), hprod, hD_sq, hs_sq]
  dsimp only [D]
  have hnum : ‖x‖ ^ 2 + 2 - c ^ 2 * ((v : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 -
      c ^ 2 * ((v : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = ‖x‖ ^ 2 + 2 - c ^ 2 := by
    linear_combination -c ^ 2 * hv_sq
  rw [hnum]
  field_simp [h1c.ne', (Real.sqrt_pos.mpr h1c).ne']
  ring_nf
  simp only [Real.sq_sqrt h1c.le]
  ring

private lemma section5_r₀_pos {n : ℕ} {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin n)) (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    0 < (-c * ((v : EuclideanSpace ℝ (Fin 2)) 1) +
      Real.sqrt (‖x‖ ^ 2 + 2 - c ^ 2 * ((v : EuclideanSpace ℝ (Fin 2)) 0) ^ 2)) /
      Real.sqrt (1 - c ^ 2) := by
  have h1c : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have hD : 1 < ‖x‖ ^ 2 + 2 - c ^ 2 * ((v : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 :=
    section5_disc_gt_one hc x v
  have hsqrtD : 1 < Real.sqrt (‖x‖ ^ 2 + 2 - c ^ 2 * ((v : EuclideanSpace ℝ (Fin 2)) 0) ^ 2) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hD
  have hv_sq := sphere_fin2_sq_sum v
  have hv1_le : |((v : EuclideanSpace ℝ (Fin 2)) 1)| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ((v : EuclideanSpace ℝ (Fin 2)) 0)]
  have hcv1 : |c * ((v : EuclideanSpace ℝ (Fin 2)) 1)| ≤ 1 := by
    rw [abs_mul]
    have hc_abs : |c| ≤ 1 := abs_le.mpr ⟨hc.1.le, hc.2.le⟩
    nlinarith [abs_nonneg c, abs_nonneg ((v : EuclideanSpace ℝ (Fin 2)) 1)]
  have hnum : 0 < -c * ((v : EuclideanSpace ℝ (Fin 2)) 1) +
      Real.sqrt (‖x‖ ^ 2 + 2 - c ^ 2 * ((v : EuclideanSpace ℝ (Fin 2)) 0) ^ 2) := by
    linarith [(abs_le.mp hcv1).2]
  exact div_pos hnum (Real.sqrt_pos.mpr h1c)

private lemma section5_r₁_pos {n : ℕ} {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin n)) (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    0 < (c * ((v : EuclideanSpace ℝ (Fin 2)) 1) +
      Real.sqrt (‖x‖ ^ 2 + 2 - c ^ 2 * ((v : EuclideanSpace ℝ (Fin 2)) 0) ^ 2)) /
      Real.sqrt (1 - c ^ 2) := by
  have h1c : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have hD : 1 < ‖x‖ ^ 2 + 2 - c ^ 2 * ((v : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 :=
    section5_disc_gt_one hc x v
  have hsqrtD : 1 < Real.sqrt (‖x‖ ^ 2 + 2 - c ^ 2 * ((v : EuclideanSpace ℝ (Fin 2)) 0) ^ 2) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hD
  have hv_sq := sphere_fin2_sq_sum v
  have hv1_le : |((v : EuclideanSpace ℝ (Fin 2)) 1)| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ((v : EuclideanSpace ℝ (Fin 2)) 0)]
  have hcv1 : |c * ((v : EuclideanSpace ℝ (Fin 2)) 1)| ≤ 1 := by
    rw [abs_mul]
    have hc_abs : |c| ≤ 1 := abs_le.mpr ⟨hc.1.le, hc.2.le⟩
    nlinarith [abs_nonneg c, abs_nonneg ((v : EuclideanSpace ℝ (Fin 2)) 1)]
  have hnum : 0 < c * ((v : EuclideanSpace ℝ (Fin 2)) 1) +
      Real.sqrt (‖x‖ ^ 2 + 2 - c ^ 2 * ((v : EuclideanSpace ℝ (Fin 2)) 0) ^ 2) := by
    linarith [(abs_le.mp hcv1).1]
  exact div_pos hnum (Real.sqrt_pos.mpr h1c)

/-- Every direction `(v, c)` with `c ∈ (-1, 1)` lies in the finite radial direction set `F(x)`. -/
theorem section5_mem_finDirSet {n : ℕ} {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin n)) (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (v, c) ∈ finDirSet numMean numChol (gNum (n := n)) x := by
  rw [mem_finDirSet_iff]
  let D := ‖x‖ ^ 2 + 2 - c ^ 2 * ((v : EuclideanSpace ℝ (Fin 2)) 0) ^ 2
  let r₀ := (-c * ((v : EuclideanSpace ℝ (Fin 2)) 1) + Real.sqrt D) / Real.sqrt (1 - c ^ 2)
  have hr₀ : 0 < r₀ := section5_r₀_pos hc x v
  have hr₁ : 0 < (c * ((v : EuclideanSpace ℝ (Fin 2)) 1) + Real.sqrt D) / Real.sqrt (1 - c ^ 2) :=
    section5_r₁_pos hc x v
  have h1c : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  refine ⟨r₀ + 1, by linarith, ?_⟩
  rw [section5_ray_factor_eq hc x v (r₀ + 1)]
  dsimp only
  have hsub : r₀ + 1 - r₀ = 1 := by ring
  rw [hsub, mul_one]
  exact mul_pos h1c (by linarith)

/-- **Section 5 explicit radial boundary `ρ_c(x, v)`**:
`ρ_c(x, v) = (-c v₂ + √(‖x‖² + 2 - c² v₁²)) / √(1 - c²)`. -/
theorem section5_radialRadius_eq {n : ℕ} {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin n)) (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (radialRadius numMean numChol (gNum (n := n)) c x v).toReal =
      (-c * (v : EuclideanSpace ℝ (Fin 2)) 1 +
        Real.sqrt (‖x‖ ^ 2 + 2 - c ^ 2 * ((v : EuclideanSpace ℝ (Fin 2)) 0) ^ 2)) /
        Real.sqrt (1 - c ^ 2) := by
  let D := ‖x‖ ^ 2 + 2 - c ^ 2 * ((v : EuclideanSpace ℝ (Fin 2)) 0) ^ 2
  let r₀ := (-c * ((v : EuclideanSpace ℝ (Fin 2)) 1) + Real.sqrt D) / Real.sqrt (1 - c ^ 2)
  have hr₀ : 0 < r₀ := section5_r₀_pos hc x v
  have hr₁ : 0 < (c * ((v : EuclideanSpace ℝ (Fin 2)) 1) + Real.sqrt D) / Real.sqrt (1 - c ^ 2) :=
    section5_r₁_pos hc x v
  have h1c : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have hset : {r : ℝ | 0 ≤ r ∧ gNum x (numMean c + r • (numChol c).toEuclideanLin (v : _)) ≤ 0} =
      Icc (0 : ℝ) r₀ := by
    ext r
    simp only [mem_ofPred_eq, mem_Icc, section5_ray_factor_eq hc x v r]
    refine and_congr_right fun hr ↦ ?_
    have hfac_pos : 0 < (1 - c ^ 2) *
        (r + (c * ((v : EuclideanSpace ℝ (Fin 2)) 1) + Real.sqrt D) / Real.sqrt (1 - c ^ 2)) :=
      mul_pos h1c (by linarith)
    constructor
    · intro hle
      have hmul : ((1 - c ^ 2) *
          (r + (c * ((v : EuclideanSpace ℝ (Fin 2)) 1) + Real.sqrt D) / Real.sqrt (1 - c ^ 2))) *
          (r - r₀) ≤ 0 := by linarith
      have hsub : r - r₀ ≤ 0 := nonpos_of_mul_nonpos_right hmul hfac_pos
      linarith
    · intro hle
      have hmul : ((1 - c ^ 2) *
          (r + (c * ((v : EuclideanSpace ℝ (Fin 2)) 1) + Real.sqrt D) / Real.sqrt (1 - c ^ 2))) *
          (r - r₀) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hfac_pos.le (sub_nonpos.mpr hle)
      linarith
  have henn : radialRadius numMean numChol (gNum (n := n)) c x v = ENNReal.ofReal r₀ := by
    rw [radialRadius_apply, hset]
    refine le_antisymm ?_ (le_sSup ⟨r₀, ⟨hr₀.le, le_rfl⟩, rfl⟩)
    refine sSup_le ?_
    rintro a ⟨r, ⟨_, hr_le⟩, rfl⟩
    exact ENNReal.ofReal_le_ofReal hr_le
  rw [henn, ENNReal.toReal_ofReal hr₀.le]

/-- **Section 5 explicit spherical-radial integrand `e_c(x, v)`**:
`e_c(x, v) = 1 - exp(-ρ_c(x, v)² / 2)`. -/
theorem section5_radialProb_eq {n : ℕ} {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin n)) (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    radialProb numMean numChol (gNum (n := n)) c x v =
      1 - Real.exp (-((radialRadius numMean numChol (gNum (n := n)) c x v).toReal) ^ 2 / 2) := by
  have hg_cont : Continuous (gNum x) := by
    rw [show gNum x = fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖ξ‖ ^ 2 - ‖x‖ ^ 2 - 2 by
      ext ξ; exact g_num_apply x ξ]
    fun_prop
  have hg_cvx : ConvexOn ℝ Set.univ (gNum x) := by
    refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ a b ha hb hab ↦ ?_⟩
    simp only [g_num_apply, smul_eq_mul]
    have hnorm_cvx := convexOn_univ_norm.2 (mem_univ ξ₁) (mem_univ ξ₂) ha hb hab
    simp only [smul_eq_mul] at hnorm_cvx
    have hsq : ‖a • ξ₁ + b • ξ₂‖ ^ 2 ≤ a * ‖ξ₁‖ ^ 2 + b * ‖ξ₂‖ ^ 2 := by
      have h1 : ‖a • ξ₁ + b • ξ₂‖ ^ 2 ≤ (a * ‖ξ₁‖ + b * ‖ξ₂‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_cvx 2
      have h2 : a * ‖ξ₁‖ ^ 2 + b * ‖ξ₂‖ ^ 2 - (a * ‖ξ₁‖ + b * ‖ξ₂‖) ^ 2 =
          a * b * (‖ξ₁‖ - ‖ξ₂‖) ^ 2 := by
        calc a * ‖ξ₁‖ ^ 2 + b * ‖ξ₂‖ ^ 2 - (a * ‖ξ₁‖ + b * ‖ξ₂‖) ^ 2
            = (a + b) * (a * ‖ξ₁‖ ^ 2 + b * ‖ξ₂‖ ^ 2) - (a * ‖ξ₁‖ + b * ‖ξ₂‖) ^ 2 := by
                rw [hab, one_mul]
          _ = a * b * (‖ξ₁‖ - ‖ξ₂‖) ^ 2 := by ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖ξ₁‖ - ‖ξ₂‖))]
    calc ‖a • ξ₁ + b • ξ₂‖ ^ 2 - ‖x‖ ^ 2 - 2
        ≤ a * ‖ξ₁‖ ^ 2 + b * ‖ξ₂‖ ^ 2 - (a + b) * (‖x‖ ^ 2 + 2) := by rw [hab]; linarith
      _ = a * (‖ξ₁‖ ^ 2 - ‖x‖ ^ 2 - 2) + b * (‖ξ₂‖ ^ 2 - ‖x‖ ^ 2 - 2) := by ring
  have hneg : gNum x (numMean c) < 0 := by
    rw [g_num_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, numMean_apply_zero,
      numMean_apply_one]
    simp only [Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add]
    nlinarith [hc.1, hc.2, sq_nonneg ‖x‖]
  let r₀ := (radialRadius numMean numChol (gNum (n := n)) c x v).toReal
  have hr₀ : 0 < r₀ := by
    dsimp only [r₀]
    rw [section5_radialRadius_eq hc x v]
    exact section5_r₀_pos hc x v
  rw [radialProb_eq_intervalIntegral_of_finDirSet hg_cont hg_cvx hneg
    (section5_mem_finDirSet hc x v)]
  have hcongr : EqOn (TauCeti.Probability.chiPDFReal (2 : ℕ) 1)
      (fun r : ℝ ↦ r * Real.exp (-r ^ 2 / 2)) (uIcc 0 r₀) := by
    intro r hr
    rw [uIcc_of_le hr₀.le] at hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · simp
    · rw [chiPDFReal_one_eq_div (by norm_num) hr_pos]
      norm_num [Real.Gamma_one]
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) r₀,
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) (r * Real.exp (-r ^ 2 / 2)) r := by
    intro r _
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-r) r := by
      have hsq := (hasDerivAt_pow 2 r).neg.div_const (2 : ℝ)
      refine hsq.congr_deriv ?_
      simp only [Nat.cast_ofNat]; ring
    exact (h1.exp.neg).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 r₀)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, sub_neg_eq_add]
  ring

/-- **Section 5 explicit gradient `∇_x e_c(x, v)`**:
`∇_x e_c(x, v) = ((ρ_c(x, v) exp(-ρ_c(x, v)² / 2)) / √((1 - c²)(‖x‖² + 2 - c² v₁²))) x`. -/
theorem section5_gradient_radialProb_eq {n : ℕ} {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin n)) (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    gradient (fun y ↦ radialProb numMean numChol (gNum (n := n)) c y v) x =
      (((radialRadius numMean numChol (gNum (n := n)) c x v).toReal *
          Real.exp (-((radialRadius numMean numChol (gNum (n := n)) c x v).toReal) ^ 2 / 2)) /
        Real.sqrt ((1 - c ^ 2) *
          (‖x‖ ^ 2 + 2 - c ^ 2 * ((v : EuclideanSpace ℝ (Fin 2)) 0) ^ 2))) • x := by
  have h1c : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  let D : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    ‖y‖ ^ 2 + 2 - c ^ 2 * ((v : EuclideanSpace ℝ (Fin 2)) 0) ^ 2
  have hD_pos : 0 < D x := zero_lt_one.trans (section5_disc_gt_one hc x v)
  let ρ_fun : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    (-c * ((v : EuclideanSpace ℝ (Fin 2)) 1) + Real.sqrt (D y)) / Real.sqrt (1 - c ^ 2)
  have hcongr : (fun y ↦ radialProb numMean numChol (gNum (n := n)) c y v) =
      fun y ↦ 1 - Real.exp (-(ρ_fun y) ^ 2 / 2) := by
    ext y
    rw [section5_radialProb_eq hc y v, section5_radialRadius_eq hc y v]
  have hD_fd : HasFDerivAt D
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) ((2 : ℝ) • x)) x :=
    ((hasFDerivAt_norm_sq_sec5 x).add_const (2 : ℝ)).sub_const _
  have hsqrt_deriv : HasDerivAt Real.sqrt (2 * Real.sqrt (D x))⁻¹ (D x) := by
    simpa only [one_div] using Real.hasDerivAt_sqrt hD_pos.ne'
  have hρ_fd : HasFDerivAt ρ_fun
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
        ((Real.sqrt (1 - c ^ 2) * Real.sqrt (D x))⁻¹ • x)) x := by
    have hcomp : HasFDerivAt
        ((fun t : ℝ ↦ (Real.sqrt (1 - c ^ 2))⁻¹ * (-c * ((v : EuclideanSpace ℝ (Fin 2)) 1) + t)) ∘
          Real.sqrt ∘ D)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
          ((Real.sqrt (1 - c ^ 2) * Real.sqrt (D x))⁻¹ • x)) x := by
      refine (((hsqrt_deriv.hasFDerivAt.comp x hD_fd).const_add
        (-c * ((v : EuclideanSpace ℝ (Fin 2)) 1))).const_smul
        (Real.sqrt (1 - c ^ 2))⁻¹).congr_fderiv ?_
      ext w
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      change (Real.sqrt (1 - c ^ 2))⁻¹ *
          (inner ℝ ((2 : ℝ) • x) w * (2 * Real.sqrt (D x))⁻¹) =
        inner ℝ (((Real.sqrt (1 - c ^ 2) * Real.sqrt (D x))⁻¹ • x)) w
      rw [real_inner_smul_left, real_inner_smul_left]
      have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
      field_simp [h2, (Real.sqrt_pos.mpr h1c).ne', (Real.sqrt_pos.mpr hD_pos).ne']
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      dsimp only [ρ_fun, Function.comp_apply]
      rw [div_eq_inv_mul])
  have houter_deriv : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t ^ 2 / 2))
      (ρ_fun x * Real.exp (-(ρ_fun x) ^ 2 / 2)) (ρ_fun x) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-ρ_fun x) (ρ_fun x) := by
      have hsq := (hasDerivAt_pow 2 (ρ_fun x)).neg.div_const (2 : ℝ)
      refine hsq.congr_deriv ?_
      simp only [Nat.cast_ofNat]; ring
    exact ((h1.exp.const_sub (1 : ℝ))).congr_deriv (by ring)
  have htotal : HasFDerivAt (fun y ↦ 1 - Real.exp (-(ρ_fun y) ^ 2 / 2))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
        (((ρ_fun x * Real.exp (-(ρ_fun x) ^ 2 / 2)) *
          (Real.sqrt (1 - c ^ 2) * Real.sqrt (D x))⁻¹) • x)) x := by
    refine (houter_deriv.hasFDerivAt.comp x hρ_fd).congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring
  rw [hcongr, (hasGradientAt_iff_hasFDerivAt.mpr htotal).gradient]
  have hρ_eq : ρ_fun x = (radialRadius numMean numChol (gNum (n := n)) c x v).toReal :=
    (section5_radialRadius_eq hc x v).symm
  have hsqrt_mul : Real.sqrt (1 - c ^ 2) * Real.sqrt (D x) =
      Real.sqrt ((1 - c ^ 2) * D x) :=
    (Real.sqrt_mul h1c.le (D x)).symm
  rw [hρ_eq, hsqrt_mul, ← div_eq_mul_inv]

end SphericalRadialExplicit

end Papers.arxiv_2411_02721
