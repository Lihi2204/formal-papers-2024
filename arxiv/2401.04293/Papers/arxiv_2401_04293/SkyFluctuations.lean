/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Carfora, Francesca Familiari, "How
   Dark is Dark Energy?", arXiv:2401.04293 (v1), https://arxiv.org/abs/2401.04293v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2401_04293.CelestialFunctional

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Sky-Averaged Area Distance Fluctuations and Variance Identities

Formalizes the sky-averaged relative area distance fluctuations `δ^{(1)}` and `δ^{(2)}`, the
adimensional reformulation of the celestial sphere comparison functional (`Eq. 3`), the angular
sample variance identity (`Eq. 5`), and the Cauchy-Schwarz inequality with its exact equality
characterization from Sections 4 and 5 of Carfora and Familiari (`arXiv:2401.04293v1`).

## Main declarations

* `Papers.arxiv_2401_04293.relAreaDistFluctuation`: the pointwise relative area distance
  fluctuation `(D(y) - D̂) / D̂` on the unit celestial sphere.
* `Papers.arxiv_2401_04293.skyFluctuationMean`: the first sky-averaged relative fluctuation
  `δ^{(1)} = (4π)⁻¹ ∫_{𝕊²} ((D(y) - D̂) / D̂) dμ_{𝕊²}`.
* `Papers.arxiv_2401_04293.skyFluctuationMeanSq`: the second sky-averaged relative fluctuation
  `δ^{(2)} = (4π)⁻¹ ∫_{𝕊²} ((D(y) - D̂) / D̂)² dμ_{𝕊²}`.
* `Papers.arxiv_2401_04293.skyFluctuationVariance`: the angular sample variance
  `(4π)⁻¹ ∫_{𝕊²} ((D(y) - D̂) / D̂ - δ^{(1)})² dμ_{𝕊²}`.
* `Papers.arxiv_2401_04293.comparisonFunctional_div_flrwArea_eq_meanSq`,
  `Papers.arxiv_2401_04293.meanSq_eq_areaDiff_sub_two_mean`,
  `Papers.arxiv_2401_04293.meanSq_add_two_mean_eq_areaDiff`: the two identities of `Eq. 3`.
* `Papers.arxiv_2401_04293.skyFluctuationVariance_eq_meanSq_sub_sq`: the variance identity
  (`Eq. 5`).
* `Papers.arxiv_2401_04293.skyFluctuationMean_sq_le_meanSq`,
  `Papers.arxiv_2401_04293.skyFluctuationMean_sq_eq_meanSq_iff`,
  `Papers.arxiv_2401_04293.skyFluctuationMeanSq_eq_zero_iff`: the Cauchy-Schwarz bound
  `δ^{(2)} ≥ (δ^{(1)})²` and exact equality criteria (Section 5, lines 255–260).
* `Papers.arxiv_2401_04293.counterexample_cauchySchwarz_equality_nonzero_meanSq`: explicit
  isotropic counterexample on `ℝ³` (`D̂ = 1`, `D ≡ 2`) showing `δ^{(2)} = (δ^{(1)})² = 1 ≠ 0`.

## Source correspondence

* `Carfora_Familiari_Dark.tex`: Section 4 (`Eqs. 3 and 5`,
  lines 201–232) and Section 5 (lines 255–260).

## Formalization Notes

* In Section 5 (line 258 of `Carfora_Familiari_Dark.tex`), the parenthetical remark states that
  equality `δ^{(2)} = (δ^{(1)})²` holds if and only if `δ^{(2)} = 0`. In fact,
  `δ^{(2)} - (δ^{(1)})²` is the angular variance of `(D - D̂) / D̂`, so equality holds if and
  only if `(D(y) - D̂) / D̂ = δ^{(1)}` almost everywhere on `𝕊²` (any non-zero constant relative
  fluctuation gives `δ^{(2)} = (δ^{(1)})² > 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_04293

open MeasureTheory Metric Set

section RelativeFluctuation

variable {E : Type*} [NormedAddCommGroup E]

/-- The **pointwise relative area distance fluctuation**
`δ(y) := (D(y) - D̂) / D̂` comparing the physical area distance `D(y)` in direction `y ∈ 𝕊²`
with the reference FLRW area distance `D̂` (`Section 4`, line 205). -/
@[expose]
def relAreaDistFluctuation (D : CelestialSphere E → ℝ) (D_hat : ℝ)
    (y : CelestialSphere E) : ℝ :=
  (D y - D_hat) / D_hat

theorem relAreaDistFluctuation_def (D : CelestialSphere E → ℝ) (D_hat : ℝ)
    (y : CelestialSphere E) :
    relAreaDistFluctuation D D_hat y = (D y - D_hat) / D_hat :=
  rfl

@[simp]
theorem relAreaDistFluctuation_apply (D : CelestialSphere E → ℝ) (D_hat : ℝ)
    (y : CelestialSphere E) :
    relAreaDistFluctuation D D_hat y = (D y - D_hat) / D_hat :=
  rfl

/-- For a constant physical area distance `D = fun _ ↦ c`, the relative area distance
fluctuation is constant equal to `(c - D̂) / D̂`. -/
@[simp]
theorem relAreaDistFluctuation_const (c D_hat : ℝ) (y : CelestialSphere E) :
    relAreaDistFluctuation (fun _ ↦ c) D_hat y = (c - D_hat) / D_hat :=
  rfl

/-- Relation between the relative area distance fluctuation and the conformal factor along the
identity map: `relAreaDistFluctuation D D_hat y = conformalFactor D D_hat id y - 1` for `D̂ ≠ 0`. -/
theorem relAreaDistFluctuation_eq_conformalFactor_sub_one (D : CelestialSphere E → ℝ)
    {D_hat : ℝ} (hD : D_hat ≠ 0) (y : CelestialSphere E) :
    relAreaDistFluctuation D D_hat y = conformalFactor D D_hat id y - 1 := by
  simp only [relAreaDistFluctuation_apply, conformalFactor_apply, id_eq]
  field_simp [hD]

end RelativeFluctuation

section SkyAverages

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **first sky-averaged relative area distance fluctuation**
`δ^{(1)}_{ℂ𝕊̂_{ẑ}, ℂ𝕊_z} := (4π)⁻¹ ∫_{𝕊²} ((D(y) - D̂) / D̂) dμ_{𝕊²}`
(`Section 4`, line 203, `n = 1`). -/
@[expose]
def skyFluctuationMean (D : CelestialSphere E → ℝ) (D_hat : ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * ∫ y : CelestialSphere E,
    relAreaDistFluctuation D D_hat y ∂celestialMeasure E

theorem skyFluctuationMean_def (D : CelestialSphere E → ℝ) (D_hat : ℝ) :
    skyFluctuationMean E D D_hat =
      (1 / (4 * Real.pi)) * ∫ y : CelestialSphere E,
        relAreaDistFluctuation D D_hat y ∂celestialMeasure E :=
  rfl

/-- The **second sky-averaged relative area distance fluctuation** (mean square fluctuation)
`δ^{(2)}_{ℂ𝕊̂_{ẑ}, ℂ𝕊_z} := (4π)⁻¹ ∫_{𝕊²} ((D(y) - D̂) / D̂)² dμ_{𝕊²}`
(`Section 4`, line 203, `n = 2`). -/
@[expose]
def skyFluctuationMeanSq (D : CelestialSphere E → ℝ) (D_hat : ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * ∫ y : CelestialSphere E,
    (relAreaDistFluctuation D D_hat y) ^ 2 ∂celestialMeasure E

theorem skyFluctuationMeanSq_def (D : CelestialSphere E → ℝ) (D_hat : ℝ) :
    skyFluctuationMeanSq E D D_hat =
      (1 / (4 * Real.pi)) * ∫ y : CelestialSphere E,
        (relAreaDistFluctuation D D_hat y) ^ 2 ∂celestialMeasure E :=
  rfl

/-- The **angular sample variance** of the relative area distance fluctuation over the unit
celestial sphere,
`Var_{𝕊²}(δ) := (4π)⁻¹ ∫_{𝕊²} ((D(y) - D̂) / D̂ - δ^{(1)})² dμ_{𝕊²}` (`Section 4`, `Eq. 5`). -/
@[expose]
def skyFluctuationVariance (D : CelestialSphere E → ℝ) (D_hat : ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * ∫ y : CelestialSphere E,
    (relAreaDistFluctuation D D_hat y - skyFluctuationMean E D D_hat) ^ 2 ∂celestialMeasure E

theorem skyFluctuationVariance_def (D : CelestialSphere E → ℝ) (D_hat : ℝ) :
    skyFluctuationVariance E D D_hat =
      (1 / (4 * Real.pi)) * ∫ y : CelestialSphere E,
        (relAreaDistFluctuation D D_hat y - skyFluctuationMean E D D_hat) ^ 2
          ∂celestialMeasure E :=
  rfl

/-- In a three-dimensional rest space, the celestial solid angle measure is finite. -/
theorem isFiniteMeasure_celestialMeasure (hdim : Module.finrank ℝ E = 3) :
    IsFiniteMeasure (celestialMeasure E) :=
  ⟨by rw [celestialMeasure_univ E hdim]; exact ENNReal.ofReal_lt_top⟩

/-- The second sky-averaged relative fluctuation `δ^{(2)}` is always non-negative. -/
theorem skyFluctuationMeanSq_nonneg (D : CelestialSphere E → ℝ) (D_hat : ℝ) :
    0 ≤ skyFluctuationMeanSq E D D_hat := by
  rw [skyFluctuationMeanSq_def]
  exact mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)

/-- The angular sample variance of the relative fluctuation is always non-negative. -/
theorem skyFluctuationVariance_nonneg (D : CelestialSphere E → ℝ) (D_hat : ℝ) :
    0 ≤ skyFluctuationVariance E D D_hat := by
  rw [skyFluctuationVariance_def]
  exact mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)

/-- For a constant physical area distance `D ≡ c` in three dimensions, the first sky-averaged
fluctuation equals `(c - D̂) / D̂`. -/
@[simp]
theorem skyFluctuationMean_const (c D_hat : ℝ) (hdim : Module.finrank ℝ E = 3) :
    skyFluctuationMean E (fun _ ↦ c) D_hat = (c - D_hat) / D_hat := by
  rw [skyFluctuationMean_def]
  simp only [relAreaDistFluctuation_const, MeasureTheory.integral_const,
    celestialMeasure_real_univ E hdim, smul_eq_mul]
  have hpi : 4 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  field_simp [hpi]

/-- For a constant physical area distance `D ≡ c` in three dimensions, the second sky-averaged
fluctuation equals `((c - D̂) / D̂)²`. -/
@[simp]
theorem skyFluctuationMeanSq_const (c D_hat : ℝ) (hdim : Module.finrank ℝ E = 3) :
    skyFluctuationMeanSq E (fun _ ↦ c) D_hat = ((c - D_hat) / D_hat) ^ 2 := by
  rw [skyFluctuationMeanSq_def]
  simp only [relAreaDistFluctuation_const, MeasureTheory.integral_const,
    celestialMeasure_real_univ E hdim, smul_eq_mul]
  have hpi : 4 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  field_simp [hpi]

/-- For a constant physical area distance `D ≡ c` in three dimensions, the angular sample
variance vanishes. -/
@[simp]
theorem skyFluctuationVariance_const (c D_hat : ℝ) (hdim : Module.finrank ℝ E = 3) :
    skyFluctuationVariance E (fun _ ↦ c) D_hat = 0 := by
  rw [skyFluctuationVariance_def]
  simp [skyFluctuationMean_const E c D_hat hdim]

section AdimensionalFunctional

/-- **First equality of `Eq. 3`** (`Section 4`, line 208): dividing the comparison functional
along the identity map by `4π D̂²` yields the mean square relative area distance fluctuation
`δ^{(2)}`. -/
theorem comparisonFunctional_div_flrwArea_eq_meanSq (D : CelestialSphere E → ℝ) {D_hat : ℝ}
    (hD : D_hat ≠ 0) :
    comparisonFunctional E (fun y ↦ D y) D_hat id / (4 * Real.pi * D_hat ^ 2) =
      skyFluctuationMeanSq E D D_hat := by
  rw [comparisonFunctional_eq_solidAngle_integral E (fun y ↦ D y) hD id,
    skyFluctuationMeanSq_def]
  have hD2 : D_hat ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hpi : 4 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  simp only [id_eq, relAreaDistFluctuation_apply]
  field_simp [hD2, hpi]

/-- **Area-difference identity (`Eq. 3`, rearranged)** (`Section 4`, line 211):
`δ^{(2)} + 2 δ^{(1)} = (A(ℂ𝕊_z) - A(ℂ𝕊̂_{ẑ})) / (4π D̂²)`. -/
theorem meanSq_add_two_mean_eq_areaDiff (D : CelestialSphere E → ℝ) {D_hat : ℝ}
    (hdim : Module.finrank ℝ E = 3) (hD : D_hat ≠ 0)
    (hint1 : Integrable (fun y ↦ D y) (celestialMeasure E))
    (hint2 : Integrable (fun y ↦ D y ^ 2) (celestialMeasure E)) :
    skyFluctuationMeanSq E D D_hat + 2 * skyFluctuationMean E D D_hat =
      (physCelestialArea E D - flrwCelestialArea E D_hat) / (4 * Real.pi * D_hat ^ 2) := by
  have := isFiniteMeasure_celestialMeasure E hdim
  have hint_δ : Integrable (relAreaDistFluctuation D D_hat) (celestialMeasure E) := by
    have hsub : Integrable (fun y : CelestialSphere E ↦ D y - D_hat) (celestialMeasure E) :=
      hint1.sub (integrable_const D_hat)
    have h_eq : relAreaDistFluctuation D D_hat = fun y ↦ (D y - D_hat) * D_hat⁻¹ :=
      funext fun y ↦ div_eq_mul_inv (D y - D_hat) D_hat
    rw [h_eq]
    exact hsub.mul_const D_hat⁻¹
  have hint_δ2 : Integrable (fun y ↦ (relAreaDistFluctuation D D_hat y) ^ 2)
      (celestialMeasure E) := by
    have h_eq : (fun y : CelestialSphere E ↦ (relAreaDistFluctuation D D_hat y) ^ 2) =
        fun y ↦ (1 / D_hat ^ 2) * D y ^ 2 - (2 / D_hat) * D y + 1 := by
      ext y
      simp only [relAreaDistFluctuation_apply]
      field_simp [hD]
      ring
    rw [h_eq]
    exact ((hint2.const_mul (1 / D_hat ^ 2)).sub (hint1.const_mul (2 / D_hat))).add
      (integrable_const 1)
  have hpoint : ∀ y : CelestialSphere E,
      (relAreaDistFluctuation D D_hat y) ^ 2 + 2 * relAreaDistFluctuation D D_hat y =
        (1 / D_hat ^ 2) * (D y ^ 2 - D_hat ^ 2) := by
    intro y
    simp only [relAreaDistFluctuation_apply]
    field_simp [hD]
    ring
  have hint_sum :
      (∫ y : CelestialSphere E, (relAreaDistFluctuation D D_hat y) ^ 2 ∂celestialMeasure E) +
        2 * ∫ y : CelestialSphere E, relAreaDistFluctuation D D_hat y ∂celestialMeasure E =
      (1 / D_hat ^ 2) * (physCelestialArea E D - flrwCelestialArea E D_hat) := by
    calc (∫ y : CelestialSphere E, (relAreaDistFluctuation D D_hat y) ^ 2 ∂celestialMeasure E) +
            2 * ∫ y : CelestialSphere E, relAreaDistFluctuation D D_hat y ∂celestialMeasure E
        = ∫ y : CelestialSphere E,
            ((relAreaDistFluctuation D D_hat y) ^ 2 + 2 * relAreaDistFluctuation D D_hat y)
              ∂celestialMeasure E := by
          rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add hint_δ2
            (hint_δ.const_mul 2)]
      _ = ∫ y : CelestialSphere E, (1 / D_hat ^ 2) * (D y ^ 2 - D_hat ^ 2)
            ∂celestialMeasure E := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpoint)
      _ = (1 / D_hat ^ 2) * ∫ y : CelestialSphere E, (D y ^ 2 - D_hat ^ 2)
            ∂celestialMeasure E :=
          MeasureTheory.integral_const_mul (1 / D_hat ^ 2) _
      _ = (1 / D_hat ^ 2) * (physCelestialArea E D - flrwCelestialArea E D_hat) := by
          rw [MeasureTheory.integral_sub hint2 (integrable_const (D_hat ^ 2)),
            physCelestialArea_def, flrwCelestialArea_def]
  rw [skyFluctuationMeanSq_def, skyFluctuationMean_def]
  have hD2 : D_hat ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hpi : 4 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  calc (1 / (4 * Real.pi)) *
          (∫ y : CelestialSphere E, (relAreaDistFluctuation D D_hat y) ^ 2 ∂celestialMeasure E) +
        2 * ((1 / (4 * Real.pi)) *
          ∫ y : CelestialSphere E, relAreaDistFluctuation D D_hat y ∂celestialMeasure E)
      = (1 / (4 * Real.pi)) *
          ((∫ y : CelestialSphere E, (relAreaDistFluctuation D D_hat y) ^ 2 ∂celestialMeasure E) +
            2 * ∫ y : CelestialSphere E, relAreaDistFluctuation D D_hat y ∂celestialMeasure E) := by
        ring
    _ = (1 / (4 * Real.pi)) *
          ((1 / D_hat ^ 2) * (physCelestialArea E D - flrwCelestialArea E D_hat)) := by
        rw [hint_sum]
    _ = (physCelestialArea E D - flrwCelestialArea E D_hat) / (4 * Real.pi * D_hat ^ 2) := by
        field_simp [hD2, hpi]

/-- **Second equality of `Eq. 3`** (`Section 4`, line 211):
`δ^{(2)} = (A(ℂ𝕊_z) - A(ℂ𝕊̂_{ẑ})) / (4π D̂²) - 2 δ^{(1)}`. -/
theorem meanSq_eq_areaDiff_sub_two_mean (D : CelestialSphere E → ℝ) {D_hat : ℝ}
    (hdim : Module.finrank ℝ E = 3) (hD : D_hat ≠ 0)
    (hint1 : Integrable (fun y ↦ D y) (celestialMeasure E))
    (hint2 : Integrable (fun y ↦ D y ^ 2) (celestialMeasure E)) :
    skyFluctuationMeanSq E D D_hat =
      (physCelestialArea E D - flrwCelestialArea E D_hat) / (4 * Real.pi * D_hat ^ 2) -
        2 * skyFluctuationMean E D D_hat := by
  linarith [meanSq_add_two_mean_eq_areaDiff E D hdim hD hint1 hint2]

end AdimensionalFunctional

section VarianceAndCauchySchwarz

/-- **Angular sample variance identity (`Eq. 5`)** (`Section 4`, lines 227–232):
`(4π)⁻¹ ∫_{𝕊²} ((D - D̂) / D̂ - δ^{(1)})² dμ_{𝕊²} = δ^{(2)} - (δ^{(1)})²`. -/
theorem skyFluctuationVariance_eq_meanSq_sub_sq (D : CelestialSphere E → ℝ) (D_hat : ℝ)
    (hdim : Module.finrank ℝ E = 3)
    (hint1 : Integrable (relAreaDistFluctuation D D_hat) (celestialMeasure E))
    (hint2 : Integrable (fun y ↦ (relAreaDistFluctuation D D_hat y) ^ 2) (celestialMeasure E)) :
    skyFluctuationVariance E D D_hat =
      skyFluctuationMeanSq E D D_hat - (skyFluctuationMean E D D_hat) ^ 2 := by
  have := isFiniteMeasure_celestialMeasure E hdim
  set m := skyFluctuationMean E D D_hat
  have hexpand : ∀ y : CelestialSphere E,
      (relAreaDistFluctuation D D_hat y - m) ^ 2 =
        (relAreaDistFluctuation D D_hat y) ^ 2 -
          2 * m * relAreaDistFluctuation D D_hat y + m ^ 2 := by
    intro y; ring
  have hint_sub : Integrable
      (fun y : CelestialSphere E ↦
        (relAreaDistFluctuation D D_hat y) ^ 2 - 2 * m * relAreaDistFluctuation D D_hat y)
      (celestialMeasure E) :=
    hint2.sub (hint1.const_mul (2 * m))
  have hint_int :
      ∫ y : CelestialSphere E, (relAreaDistFluctuation D D_hat y - m) ^ 2 ∂celestialMeasure E =
        (∫ y : CelestialSphere E, (relAreaDistFluctuation D D_hat y) ^ 2 ∂celestialMeasure E) -
          2 * m * (∫ y : CelestialSphere E, relAreaDistFluctuation D D_hat y ∂celestialMeasure E) +
          (4 * Real.pi) * m ^ 2 := by
    calc ∫ y : CelestialSphere E, (relAreaDistFluctuation D D_hat y - m) ^ 2 ∂celestialMeasure E
        = ∫ y : CelestialSphere E,
            ((relAreaDistFluctuation D D_hat y) ^ 2 -
              2 * m * relAreaDistFluctuation D D_hat y + m ^ 2) ∂celestialMeasure E :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hexpand)
      _ = (∫ y : CelestialSphere E,
            ((relAreaDistFluctuation D D_hat y) ^ 2 -
              2 * m * relAreaDistFluctuation D D_hat y) ∂celestialMeasure E) +
          ∫ _ : CelestialSphere E, m ^ 2 ∂celestialMeasure E :=
          MeasureTheory.integral_add hint_sub (integrable_const (m ^ 2))
      _ = (∫ y : CelestialSphere E, (relAreaDistFluctuation D D_hat y) ^ 2 ∂celestialMeasure E) -
          2 * m * (∫ y : CelestialSphere E, relAreaDistFluctuation D D_hat y ∂celestialMeasure E) +
          (4 * Real.pi) * m ^ 2 := by
          rw [MeasureTheory.integral_sub hint2 (hint1.const_mul (2 * m)),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const,
            celestialMeasure_real_univ E hdim, smul_eq_mul]
  have hpi : 4 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  rw [skyFluctuationVariance_def, hint_int, skyFluctuationMeanSq_def]
  have hm : (1 / (4 * Real.pi)) *
      ∫ y : CelestialSphere E, relAreaDistFluctuation D D_hat y ∂celestialMeasure E = m :=
    rfl
  calc (1 / (4 * Real.pi)) *
          ((∫ y : CelestialSphere E, (relAreaDistFluctuation D D_hat y) ^ 2 ∂celestialMeasure E) -
            2 * m *
              (∫ y : CelestialSphere E, relAreaDistFluctuation D D_hat y ∂celestialMeasure E) +
            (4 * Real.pi) * m ^ 2)
      = skyFluctuationMeanSq E D D_hat -
          2 * m * ((1 / (4 * Real.pi)) *
            ∫ y : CelestialSphere E, relAreaDistFluctuation D D_hat y ∂celestialMeasure E) +
          ((1 / (4 * Real.pi)) * (4 * Real.pi)) * m ^ 2 := by
        rw [skyFluctuationMeanSq_def]
        ring
    _ = skyFluctuationMeanSq E D D_hat - 2 * m * m + 1 * m ^ 2 := by
        rw [hm, one_div_mul_cancel hpi]
    _ = skyFluctuationMeanSq E D D_hat - m ^ 2 := by ring

/-- **Cauchy-Schwarz inequality for sky-averaged fluctuations** (`Section 5`, lines 255–258):
`(δ^{(1)})² ≤ δ^{(2)}`. -/
theorem skyFluctuationMean_sq_le_meanSq (D : CelestialSphere E → ℝ) (D_hat : ℝ)
    (hdim : Module.finrank ℝ E = 3)
    (hint1 : Integrable (relAreaDistFluctuation D D_hat) (celestialMeasure E))
    (hint2 : Integrable (fun y ↦ (relAreaDistFluctuation D D_hat y) ^ 2) (celestialMeasure E)) :
    (skyFluctuationMean E D D_hat) ^ 2 ≤ skyFluctuationMeanSq E D D_hat := by
  have hvar := skyFluctuationVariance_nonneg E D D_hat
  rw [skyFluctuationVariance_eq_meanSq_sub_sq E D D_hat hdim hint1 hint2] at hvar
  linarith

/-- **Exact Cauchy-Schwarz equality characterization** (`Section 5`, line 258):
`δ^{(2)} = (δ^{(1)})²` if and only if the relative area distance fluctuation is almost
everywhere equal to its sky average `δ^{(1)}` on `𝕊²`. -/
theorem skyFluctuationMean_sq_eq_meanSq_iff (D : CelestialSphere E → ℝ) (D_hat : ℝ)
    (hdim : Module.finrank ℝ E = 3)
    (hint1 : Integrable (relAreaDistFluctuation D D_hat) (celestialMeasure E))
    (hint2 : Integrable (fun y ↦ (relAreaDistFluctuation D D_hat y) ^ 2) (celestialMeasure E)) :
    skyFluctuationMeanSq E D D_hat = (skyFluctuationMean E D D_hat) ^ 2 ↔
      ∀ᵐ y ∂celestialMeasure E,
        relAreaDistFluctuation D D_hat y = skyFluctuationMean E D D_hat := by
  have := isFiniteMeasure_celestialMeasure E hdim
  set m := skyFluctuationMean E D D_hat
  have hint_var : Integrable
      (fun y : CelestialSphere E ↦ (relAreaDistFluctuation D D_hat y - m) ^ 2)
      (celestialMeasure E) := by
    have h_eq : (fun y : CelestialSphere E ↦ (relAreaDistFluctuation D D_hat y - m) ^ 2) =
        fun y ↦ (relAreaDistFluctuation D D_hat y) ^ 2 -
          2 * m * relAreaDistFluctuation D D_hat y + m ^ 2 := by
      ext y; ring
    rw [h_eq]
    exact (hint2.sub (hint1.const_mul (2 * m))).add (integrable_const (m ^ 2))
  have hpi : (1 / (4 * Real.pi)) ≠ 0 :=
    one_div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  rw [← sub_eq_zero, ← skyFluctuationVariance_eq_meanSq_sub_sq E D D_hat hdim hint1 hint2,
    skyFluctuationVariance_def, mul_eq_zero, or_iff_right hpi,
    MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_var]
  refine Filter.eventuallyEq_iff_exists_mem.trans
    (Iff.trans ?_ Filter.eventuallyEq_iff_exists_mem.symm)
  constructor
  · rintro ⟨s, hs, hEq⟩
    refine ⟨s, hs, fun y hy ↦ ?_⟩
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hEq hy))
  · rintro ⟨s, hs, hEq⟩
    refine ⟨s, hs, fun y hy ↦ ?_⟩
    have hy' : relAreaDistFluctuation D D_hat y = m := hEq hy
    rw [relAreaDistFluctuation_apply] at hy'
    simp [hy']

/-- Characterization of vanishing mean square fluctuation `δ^{(2)} = 0` (`Section 5`, line 258):
`δ^{(2)} = 0` if and only if both equality `δ^{(2)} = (δ^{(1)})²` holds and `δ^{(1)} = 0`. -/
theorem skyFluctuationMeanSq_eq_zero_iff (D : CelestialSphere E → ℝ) (D_hat : ℝ)
    (hdim : Module.finrank ℝ E = 3)
    (hint1 : Integrable (relAreaDistFluctuation D D_hat) (celestialMeasure E))
    (hint2 : Integrable (fun y ↦ (relAreaDistFluctuation D D_hat y) ^ 2) (celestialMeasure E)) :
    skyFluctuationMeanSq E D D_hat = 0 ↔
      skyFluctuationMeanSq E D D_hat = (skyFluctuationMean E D D_hat) ^ 2 ∧
        skyFluctuationMean E D D_hat = 0 := by
  constructor
  · intro h0
    have hle := skyFluctuationMean_sq_le_meanSq E D D_hat hdim hint1 hint2
    have hsq0 : (skyFluctuationMean E D D_hat) ^ 2 = 0 :=
      le_antisymm (h0 ▸ hle) (sq_nonneg _)
    exact ⟨h0.trans hsq0.symm, sq_eq_zero_iff.mp hsq0⟩
  · rintro ⟨heq, hm0⟩
    rw [heq, hm0, zero_pow (by norm_num)]

end VarianceAndCauchySchwarz

end SkyAverages

/-- **Counterexample to the parenthetical Cauchy-Schwarz equality claim** (`Section 5`, line 258):
on `EuclideanSpace ℝ (Fin 3)` with reference FLRW area distance `D̂ = 1` and isotropic physical area
distance `D(y) = 2`, the relative fluctuation is identically `1`, so `δ^{(2)} = (δ^{(1)})² = 1`
while `δ^{(2)} ≠ 0`. -/
theorem counterexample_cauchySchwarz_equality_nonzero_meanSq :
    let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 3)) := borel _
    have _ : BorelSpace (EuclideanSpace ℝ (Fin 3)) := ⟨rfl⟩
    skyFluctuationMeanSq (EuclideanSpace ℝ (Fin 3)) (fun _ ↦ 2) 1 =
        (skyFluctuationMean (EuclideanSpace ℝ (Fin 3)) (fun _ ↦ 2) 1) ^ 2 ∧
      skyFluctuationMeanSq (EuclideanSpace ℝ (Fin 3)) (fun _ ↦ 2) 1 ≠ 0 := by
  intro _ _
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  rw [skyFluctuationMeanSq_const _ 2 1 hdim, skyFluctuationMean_const _ 2 1 hdim]
  norm_num

end Papers.arxiv_2401_04293
