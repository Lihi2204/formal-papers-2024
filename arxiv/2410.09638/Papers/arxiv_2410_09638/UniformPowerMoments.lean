module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mahdi El-Mhamdi, Lê-Nguyên Hoang, "On
   Goodhart's law, with an application to value alignment", arXiv:2410.09638 (v1),
   https://arxiv.org/abs/2410.09638. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09638.Model
public import Papers.arxiv_2410_09638.ParetoIntegrals
public import Papers.arxiv_2410_09638.UniformExp
public import TauCeti.Probability.Distributions.Pareto.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Bounded Goal and Power-Law Discrepancy: Calibration and Exact Moments

This module formalizes the variance calibration and exact piecewise upper-tail probability and
conditioned moment formulas (Lemmas 15–18) for the bounded-goal, power-law-discrepancy model
$M = G + \xi$ ($G \sim \mathrm{Uniform}(0, 1)$, $\xi \sim \mathrm{Pareto}(\eta, \beta - 1)$
with $\eta > 0$ and $\beta > 3$) in Section 3.3 (`results.tex`, lines 58–65) and Appendix D
(`appendix.tex`, lines 335–465, `\label{app:uniform_power}`) of El-Mahdi El-Mhamdi and Lê-Nguyên
Hoang, *"On Goodhart's law, with an application to value alignment"* (`arXiv:2410.09638v1`).

## Main declarations

* `Papers.«arxiv-2410.09638».memLp_two_of_hasLaw_paretoMeasure`: square-integrability of Pareto
  random variables.
* `Papers.«arxiv-2410.09638».uniformPower_variance_goal`,
  `Papers.«arxiv-2410.09638».uniformPower_variance_noise`,
  `Papers.«arxiv-2410.09638».uniformPower_noiseToSignalSq`,
  `Papers.«arxiv-2410.09638».uniformPower_noiseToSignalSq_eq_iff`,
  `Papers.«arxiv-2410.09638».uniformPower_noiseToSignalSq_eq`,
  `Papers.«arxiv-2410.09638».uniformPower_variance_noise_eq`,
  `Papers.«arxiv-2410.09638».uniformPower_line64_noiseToSignalSq_eq`: exact variance and
  noise-to-signal calibration formulas.
* `Papers.«arxiv-2410.09638».uniformPower_tail_ge`,
  `Papers.«arxiv-2410.09638».uniformPower_tail_ge_eq`,
  `Papers.«arxiv-2410.09638».condExpAbove_noise_uniformPower_ge`,
  `Papers.«arxiv-2410.09638».condExpAbove_noise_sq_uniformPower_ge`,
  `Papers.«arxiv-2410.09638».condExpAbove_goal_uniformPower_ge`,
  `Papers.«arxiv-2410.09638».condExpAbove_goal_sq_uniformPower_ge`,
  `Papers.«arxiv-2410.09638».condExpAbove_goal_mul_noise_uniformPower_ge`,
  `Papers.«arxiv-2410.09638».condExpAbove_uniformPower_ge`: exact upper-tail probability and
  conditioned first and second moments in the regime $1 + \eta \le m$ (Lemmas 15–16).
* `Papers.«arxiv-2410.09638».uniformPower_tail_mid`,
  `Papers.«arxiv-2410.09638».condExpAbove_noise_uniformPower_mid`,
  `Papers.«arxiv-2410.09638».condExpAbove_noise_sq_uniformPower_mid`,
  `Papers.«arxiv-2410.09638».condExpAbove_goal_mul_noise_uniformPower_mid`,
  `Papers.«arxiv-2410.09638».condExpAbove_goal_uniformPower_mid`,
  `Papers.«arxiv-2410.09638».condExpAbove_goal_sq_uniformPower_mid`,
  `Papers.«arxiv-2410.09638».condExpAbove_uniformPower_mid`: exact upper-tail probability and
  conditioned first and second moments in the intermediate regime $\eta \le m \le 1 + \eta$
  (Lemmas 17–18).

## Source correspondence

* Section 3.3 (`results.tex`, lines 60–64): variance and scale
  calibration (`uniformPower_noiseToSignalSq_eq_iff`, `uniformPower_noiseToSignalSq_eq`,
  `uniformPower_variance_noise_eq`).
* Appendix D (`appendix.tex`, `\label{app:uniform_power}`, lines
  335–465): Lemma 15 (`uniformPower_tail_ge`), Lemma 16 (`condExpAbove_uniformPower_ge`),
  Lemma 17 (`uniformPower_tail_mid`), and Lemma 18 (`condExpAbove_uniformPower_mid`).
  See `README.md#formalization-notes` for variance calibration details.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped Topology Interval ENNReal

namespace Papers.arxiv_2410_09638


/-! ### 1. Square-Integrability, Densities, and Variance Calibration -/

section CalibrationAndIntegrability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G ξ : Ω → ℝ} {η β : ℝ}

/-- A random variable distributed according to `paretoMeasure η (β - 1)` with `η > 0` and
`β > 3` belongs to $L^2(P)$. -/
theorem memLp_two_of_hasLaw_paretoMeasure (hη : 0 < η) (hβ : 3 < β)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) :
    MemLp ξ 2 P := by
  have hβ₁ : 0 < β - 1 := by linarith
  have _ : IsProbabilityMeasure (paretoMeasure η (β - 1)) :=
    isProbabilityMeasure_paretoMeasure hη hβ₁
  have hid : MemLp id 2 (paretoMeasure η (β - 1)) := by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
    have hsq := (TauCeti.Probability.integrable_sq_paretoMeasure_iff hη hβ₁).mpr (by linarith)
    simpa [id_eq] using hsq
  exact hξ.memLp hid

/-- The variance of a `uniformMeasure 0 1` random variable equals `1 / 12`. -/
theorem uniformPower_variance_goal
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P) :
    Var[G; P] = 1 / 12 := by
  rw [hG.variance_eq, TauCeti.Probability.variance_id_uniformMeasure zero_lt_one]
  norm_num

/-- The variance of a `paretoMeasure η (β - 1)` random variable (`η > 0`, `β > 3`) equals
`(β - 1) * η ^ 2 / ((β - 2) ^ 2 * (β - 3))`. -/
theorem uniformPower_variance_noise (hη : 0 < η) (hβ : 3 < β)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) :
    Var[ξ; P] = (β - 1) * η ^ 2 / ((β - 2) ^ 2 * (β - 3)) := by
  rw [hξ.variance_eq,
    TauCeti.Probability.variance_id_paretoMeasure (t := η) (r := β - 1) hη (by linarith)]
  congr 2 <;> ring

/-- Exact squared noise-to-signal ratio `noiseToSignalSq G ξ P` for a uniform `[0, 1]` goal and
a `paretoMeasure η (β - 1)` discrepancy (`η > 0`, `β > 3`). -/
theorem uniformPower_noiseToSignalSq (hη : 0 < η) (hβ : 3 < β)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) :
    noiseToSignalSq G ξ P = 12 * (β - 1) * η ^ 2 / ((β - 2) ^ 2 * (β - 3)) := by
  rw [noiseToSignalSq_def, uniformPower_variance_goal hG, uniformPower_variance_noise hη hβ hξ]
  have hβ₂ : β - 2 ≠ 0 := by linarith
  have hβ₃ : β - 3 ≠ 0 := by linarith
  field_simp [hβ₂, hβ₃]

/-- Characterization of the noise-to-signal calibration `noiseToSignalSq G ξ P = ε ^ 2` for
`0 < η`, `0 < ε`, and `3 < β`. -/
theorem uniformPower_noiseToSignalSq_eq_iff (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) (hβ : 3 < β)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) :
    noiseToSignalSq G ξ P = ε ^ 2 ↔
      η = (β - 2) * √((β - 3) / (β - 1)) * (ε / √12) := by
  rw [uniformPower_noiseToSignalSq hη hβ hG hξ]
  have hβ₁ : 0 < β - 1 := by linarith
  have hβ₂ : 0 < β - 2 := by linarith
  have hβ₃ : 0 < β - 3 := by linarith
  have hsqrt_pos : 0 < √((β - 3) / (β - 1)) := Real.sqrt_pos.mpr (div_pos hβ₃ hβ₁)
  have h12_pos : 0 < √12 := Real.sqrt_pos.mpr (by norm_num)
  have htarget_pos : 0 < (β - 2) * √((β - 3) / (β - 1)) * (ε / √12) := by positivity
  have hsq : ((β - 2) * √((β - 3) / (β - 1)) * (ε / √12)) ^ 2 =
      (β - 2) ^ 2 * ((β - 3) / (β - 1)) * (ε ^ 2 / 12) := by
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (div_nonneg hβ₃.le hβ₁.le),
      Real.sq_sqrt (by norm_num)]
  constructor
  · intro heq
    have hη_sq : η ^ 2 = ((β - 2) * √((β - 3) / (β - 1)) * (ε / √12)) ^ 2 := by
      rw [hsq]
      field_simp [hβ₁.ne', hβ₂.ne', hβ₃.ne'] at heq ⊢
      linarith
    exact (sq_eq_sq₀ hη.le htarget_pos.le).mp hη_sq
  · intro hη_eq
    rw [hη_eq, hsq]
    field_simp [hβ₁.ne', hβ₂.ne', hβ₃.ne']

/-- When `0 < ε`, `3 < β`, and `η = (β - 2) * √((β - 3) / (β - 1)) * (ε / √12)`, the squared
noise-to-signal ratio equals `ε ^ 2`. -/
theorem uniformPower_noiseToSignalSq_eq {ε : ℝ} (hε : 0 < ε) (hβ : 3 < β)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure ((β - 2) * √((β - 3) / (β - 1)) * (ε / √12)) (β - 1)) P) :
    noiseToSignalSq G ξ P = ε ^ 2 := by
  have hη : 0 < (β - 2) * √((β - 3) / (β - 1)) * (ε / √12) := by
    have : 0 < β - 1 := by linarith
    have : 0 < β - 2 := by linarith
    have : 0 < β - 3 := by linarith
    positivity
  exact (uniformPower_noiseToSignalSq_eq_iff hη hε hβ hG hξ).mpr rfl

/-- Under the unit-variance discrepancy calibration `η = (β - 2) * √((β - 3) / (β - 1)) * ε`
(`0 < ε`, `3 < β`), the discrepancy variance equals `ε ^ 2` and `noiseToSignalSq G ξ P =
12 * ε ^ 2`. -/
theorem uniformPower_variance_noise_eq {ε : ℝ} (hε : 0 < ε) (hβ : 3 < β)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure ((β - 2) * √((β - 3) / (β - 1)) * ε) (β - 1)) P) :
    Var[ξ; P] = ε ^ 2 ∧ noiseToSignalSq G ξ P = 12 * ε ^ 2 := by
  have hβ₁ : 0 < β - 1 := by linarith
  have hβ₂ : 0 < β - 2 := by linarith
  have hβ₃ : 0 < β - 3 := by linarith
  have hη : 0 < (β - 2) * √((β - 3) / (β - 1)) * ε := by positivity
  have hvar : Var[ξ; P] = ε ^ 2 := by
    rw [uniformPower_variance_noise hη hβ hξ, mul_pow, mul_pow,
      Real.sq_sqrt (div_nonneg hβ₃.le hβ₁.le)]
    field_simp [hβ₁.ne', hβ₂.ne', hβ₃.ne']
  refine ⟨hvar, ?_⟩
  rw [noiseToSignalSq_def, hvar, uniformPower_variance_goal hG]
  ring

/-- Under the scale formula `η = (β - 2) * √((β - 3) / (β - 1)) * (ε * √12)`, the squared
noise-to-signal ratio equals `144 * ε ^ 2`. -/
theorem uniformPower_line64_noiseToSignalSq_eq {ε : ℝ} (hε : 0 < ε) (hβ : 3 < β)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure ((β - 2) * √((β - 3) / (β - 1)) * (ε * √12)) (β - 1)) P) :
    noiseToSignalSq G ξ P = 144 * ε ^ 2 := by
  have hβ₁ : 0 < β - 1 := by linarith
  have hβ₂ : 0 < β - 2 := by linarith
  have hβ₃ : 0 < β - 3 := by linarith
  have hη : 0 < (β - 2) * √((β - 3) / (β - 1)) * (ε * √12) := by positivity
  rw [uniformPower_noiseToSignalSq hη hβ hG hξ, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (div_nonneg hβ₃.le hβ₁.le), Real.sq_sqrt (by norm_num)]
  field_simp [hβ₁.ne', hβ₂.ne', hβ₃.ne']
  ring

end CalibrationAndIntegrability

/-! ### 2. Fubini Reduction and Regime $1 + \eta \le m$ -/

section RegimeGe

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G ξ : Ω → ℝ} {η β m α : ℝ}

private lemma uniformMeasure_zero_one_eq_withDensity :
    TauCeti.Probability.uniformMeasure 0 1 =
      volume.withDensity (fun g ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal 0 1 g)) := by
  rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
  congr 1 with g
  exact TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal g

private lemma uniformPDFReal_zero_one_nonneg (g : ℝ) :
    0 ≤ TauCeti.Probability.uniformPDFReal 0 1 g := by
  by_cases hg : g ∈ Set.Ioc (0 : ℝ) 1
  · simp [TauCeti.Probability.uniformPDFReal_of_mem hg]
  · simp [TauCeti.Probability.uniformPDFReal_of_notMem hg]

private lemma integral_mul_uniformPDFReal_zero_one (F : ℝ → ℝ) :
    ∫ g, F g * TauCeti.Probability.uniformPDFReal 0 1 g = ∫ g in (0 : ℝ)..1, F g := by
  have hfun : (fun g ↦ F g * TauCeti.Probability.uniformPDFReal 0 1 g) =
      (Set.Ioc (0 : ℝ) 1).indicator F := by
    ext g
    by_cases hg : g ∈ Set.Ioc (0 : ℝ) 1
    · simp [TauCeti.Probability.uniformPDFReal_of_mem hg, Set.indicator_of_mem hg]
    · simp [TauCeti.Probability.uniformPDFReal_of_notMem hg, Set.indicator_of_notMem hg]
  rw [hfun, integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le zero_le_one]

private lemma pareto_tail_one_integral (η β a : ℝ) (hη : 0 < η) (hβ : 2 < β) (ha : η ≤ a) :
    ∫ x in Set.Ici a, x * paretoPDFReal η (β - 1) x =
      ((β - 1) / (β - 2)) * η ^ (β - 1) * a ^ (2 - β) := by
  have h := pareto_tail_pow_integral (η := η) (β := β) (a := a) (n := 1) hη (by linarith)
    (by norm_num; linarith) ha
  simp only [pow_one] at h
  rw [h]
  congr 2 <;> ring

private lemma pareto_tail_two_integral (η β a : ℝ) (hη : 0 < η) (hβ : 3 < β) (ha : η ≤ a) :
    ∫ x in Set.Ici a, x ^ 2 * paretoPDFReal η (β - 1) x =
      ((β - 1) / (β - 3)) * η ^ (β - 1) * a ^ (3 - β) := by
  have h := pareto_tail_pow_integral (η := η) (β := β) (a := a) (n := 2) hη (by linarith)
    (by norm_num; linarith) ha
  rw [h]
  congr 2 <;> ring

private lemma setIntegral_Ici_pareto_pow_of_le (η β a : ℝ) {n : ℕ}
    (hη : 0 < η) (hβ : 1 < β) (hn : (n : ℝ) < β - 1) (ha : a ≤ η) :
    ∫ x in Set.Ici a, x ^ n * paretoPDFReal η (β - 1) x =
      ((β - 1) / (β - 1 - n)) * η ^ n := by
  have hfun : (Set.Ici a).indicator (fun x ↦ x ^ n * paretoPDFReal η (β - 1) x) =
      (Set.Ici η).indicator (fun x ↦ x ^ n * paretoPDFReal η (β - 1) x) := by
    ext x
    by_cases hxη : η ≤ x
    · have hxa : a ≤ x := ha.trans hxη
      simp [Set.indicator_of_mem, hxη, hxa]
    · simp [Set.indicator, hxη, paretoPDFReal]
  rw [← integral_indicator measurableSet_Ici, hfun, integral_indicator measurableSet_Ici,
    pareto_tail_pow_integral hη hβ hn le_rfl, mul_assoc, ← Real.rpow_add hη]
  have hexp : β - 1 + ((n : ℝ) + 1 - β) = (n : ℝ) := by ring
  rw [hexp, Real.rpow_natCast]

private lemma setIntegral_Ici_pareto_of_le (η β a : ℝ) (hη : 0 < η) (hβ : 1 < β) (ha : a ≤ η) :
    ∫ x in Set.Ici a, paretoPDFReal η (β - 1) x = 1 := by
  have h := setIntegral_Ici_pareto_pow_of_le η β a (n := 0) hη hβ (by simpa using hβ) ha
  have hβ₁ : β - 1 ≠ 0 := by linarith
  simpa [div_self hβ₁] using h

private lemma hasLaw_uniform_zero_one_dens {P : Measure Ω}
    {G : Ω → ℝ} (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw G (volume.withDensity
      (fun g ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal 0 1 g))) P := by
  rwa [← uniformMeasure_zero_one_eq_withDensity]

private lemma uniformPower_tail_eq_intervalIntegral (hη : 0 < η) (hβ : 3 < β)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) (m : ℝ) :
    P.real {ω | m ≤ G ω + ξ ω} =
      ∫ g in (0 : ℝ)..1, ∫ x in Set.Ici (m - g), paretoPDFReal η (β - 1) x := by
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  rw [isTopQuantileThreshold_eq_integral_tail hIndep (hasLaw_uniform_zero_one_dens hG) hξ
    TauCeti.Probability.measurable_uniformPDFReal (measurable_paretoPDFReal η (β - 1))
    uniformPDFReal_zero_one_nonneg (paretoPDFReal_nonneg hη.le (by linarith)) m,
    integral_mul_uniformPDFReal_zero_one]

private lemma condExpAbove_noise_eq_intervalIntegral (hη : 0 < η) (hβ : 3 < β)
    (hα_pos : 0 < α) (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    condExpAbove ξ (fun ω ↦ G ω + ξ ω) P m =
      (1 / α) * ∫ g in (0 : ℝ)..1, ∫ x in Set.Ici (m - g), x * paretoPDFReal η (β - 1) x := by
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hξ_int : Integrable ξ P := (memLp_two_of_hasLaw_paretoMeasure hη hβ hξ).integrable one_le_two
  rw [condExpAbove_noise_integral hIndep (hasLaw_uniform_zero_one_dens hG) hξ
    TauCeti.Probability.measurable_uniformPDFReal (measurable_paretoPDFReal η (β - 1))
    uniformPDFReal_zero_one_nonneg (paretoPDFReal_nonneg hη.le (by linarith)) hα_pos hα hξ_int,
    integral_mul_uniformPDFReal_zero_one]

private lemma condExpAbove_noise_sq_eq_intervalIntegral (hη : 0 < η) (hβ : 3 < β)
    (hα_pos : 0 < α) (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    condExpAbove (fun ω ↦ ξ ω ^ 2) (fun ω ↦ G ω + ξ ω) P m =
      (1 / α) * ∫ g in (0 : ℝ)..1, ∫ x in Set.Ici (m - g), x ^ 2 * paretoPDFReal η (β - 1) x := by
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hξ_sq : Integrable (fun ω ↦ ξ ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hξ.aemeasurable.aestronglyMeasurable).mp
      (memLp_two_of_hasLaw_paretoMeasure hη hβ hξ)
  rw [condExpAbove_noise_sq_integral hIndep (hasLaw_uniform_zero_one_dens hG) hξ
    TauCeti.Probability.measurable_uniformPDFReal (measurable_paretoPDFReal η (β - 1))
    uniformPDFReal_zero_one_nonneg (paretoPDFReal_nonneg hη.le (by linarith)) hα_pos hα hξ_sq,
    integral_mul_uniformPDFReal_zero_one]

private lemma condExpAbove_goal_eq_intervalIntegral (hη : 0 < η) (hβ : 3 < β)
    (hα_pos : 0 < α) (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    condExpAbove G (fun ω ↦ G ω + ξ ω) P m =
      (1 / α) * ∫ g in (0 : ℝ)..1, (∫ x in Set.Ici (m - g), paretoPDFReal η (β - 1) x) * g := by
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hG_int : Integrable G P := (memLp_two_of_hasLaw_uniformMeasure hG).integrable one_le_two
  rw [condExpAbove_goal_integral hIndep (hasLaw_uniform_zero_one_dens hG) hξ
    TauCeti.Probability.measurable_uniformPDFReal (measurable_paretoPDFReal η (β - 1))
    uniformPDFReal_zero_one_nonneg (paretoPDFReal_nonneg hη.le (by linarith)) hα_pos hα hG_int,
    integral_mul_uniformPDFReal_zero_one]

private lemma condExpAbove_goal_sq_eq_intervalIntegral (hη : 0 < η) (hβ : 3 < β)
    (hα_pos : 0 < α) (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    condExpAbove (fun ω ↦ G ω ^ 2) (fun ω ↦ G ω + ξ ω) P m =
      (1 / α) *
        ∫ g in (0 : ℝ)..1, (∫ x in Set.Ici (m - g), paretoPDFReal η (β - 1) x) * g ^ 2 := by
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hG_sq : Integrable (fun ω ↦ G ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hG.aemeasurable.aestronglyMeasurable).mp
      (memLp_two_of_hasLaw_uniformMeasure hG)
  rw [condExpAbove_goal_sq_integral hIndep (hasLaw_uniform_zero_one_dens hG) hξ
    TauCeti.Probability.measurable_uniformPDFReal (measurable_paretoPDFReal η (β - 1))
    uniformPDFReal_zero_one_nonneg (paretoPDFReal_nonneg hη.le (by linarith)) hα_pos hα hG_sq,
    integral_mul_uniformPDFReal_zero_one]

private lemma condExpAbove_goal_mul_noise_eq_intervalIntegral (hη : 0 < η) (hβ : 3 < β)
    (hα_pos : 0 < α) (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    condExpAbove (fun ω ↦ G ω * ξ ω) (fun ω ↦ G ω + ξ ω) P m =
      (1 / α) *
        ∫ g in (0 : ℝ)..1, (∫ x in Set.Ici (m - g), x * paretoPDFReal η (β - 1) x) * g := by
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hG_int : Integrable G P := (memLp_two_of_hasLaw_uniformMeasure hG).integrable one_le_two
  have hξ_int : Integrable ξ P := (memLp_two_of_hasLaw_paretoMeasure hη hβ hξ).integrable one_le_two
  rw [condExpAbove_goal_mul_noise_integral hIndep (hasLaw_uniform_zero_one_dens hG) hξ
    TauCeti.Probability.measurable_uniformPDFReal (measurable_paretoPDFReal η (β - 1))
    uniformPDFReal_zero_one_nonneg (paretoPDFReal_nonneg hη.le (by linarith)) hα_pos hα
    hG_int hξ_int, integral_mul_uniformPDFReal_zero_one]

private lemma integral_ge_pareto_pow (hη : 0 < η) (hβ : 3 < β) (hm : 1 + η ≤ m) (k : ℕ) :
    (∫ g in (0 : ℝ)..1, (∫ x in Set.Ici (m - g), paretoPDFReal η (β - 1) x) * g ^ k) =
      η ^ (β - 1) * ∫ g in (0 : ℝ)..1, g ^ k * (m - g) ^ (-(β - 1)) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun g hg ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hg
  rw [pareto_tail_integral hη (by linarith) (by linarith [hg.2]), neg_sub]
  ring

private lemma integral_ge_pareto_one_pow (hη : 0 < η) (hβ : 3 < β) (hm : 1 + η ≤ m) (k : ℕ) :
    (∫ g in (0 : ℝ)..1, (∫ x in Set.Ici (m - g), x * paretoPDFReal η (β - 1) x) * g ^ k) =
      (((β - 1) / (β - 2)) * η ^ (β - 1)) * ∫ g in (0 : ℝ)..1, g ^ k * (m - g) ^ (-(β - 2)) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun g hg ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hg
  rw [pareto_tail_one_integral η β (m - g) hη (by linarith) (by linarith [hg.2]), neg_sub]
  ring

/-- **Upper-tail probability in the high-threshold regime $1 + \eta \le m$**:
`P.real {ω | m ≤ G ω + ξ ω} * (β - 2) = η ^ (β - 1) * ((m - 1) ^ (2 - β) - m ^ (2 - β))`. -/
theorem uniformPower_tail_ge (hη : 0 < η) (hβ : 3 < β) (hm : 1 + η ≤ m)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    P.real {ω | m ≤ G ω + ξ ω} * (β - 2) =
      η ^ (β - 1) * ((m - 1) ^ (2 - β) - m ^ (2 - β)) := by
  rw [uniformPower_tail_eq_intervalIntegral hη hβ hG hξ hIndep m]
  have h0 := integral_ge_pareto_pow (m := m) hη hβ hm 0
  simp only [pow_zero, mul_one, one_mul] at h0
  have hβ₂ : β - 2 ≠ 0 := by linarith
  rw [h0, integral_Icc_sub_rpow_neg (by linarith) (by linarith),
    show 1 - (β - 1) = 2 - β by ring, show β - 1 - 1 = β - 2 by ring]
  field_simp [hβ₂]

/-- Equivalent divided form of `uniformPower_tail_ge` for $1 + \eta \le m$. -/
theorem uniformPower_tail_ge_eq (hη : 0 < η) (hβ : 3 < β) (hm : 1 + η ≤ m)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    P.real {ω | m ≤ G ω + ξ ω} =
      η ^ (β - 1) * ((m - 1) ^ (2 - β) - m ^ (2 - β)) / (β - 2) :=
  eq_div_of_mul_eq (by linarith) (uniformPower_tail_ge hη hβ hm hG hξ hIndep)

/-- Conditioned expectation $\mathbb{E}_\alpha[\xi]$ in the regime $1 + \eta \le m$. -/
theorem condExpAbove_noise_uniformPower_ge (hη : 0 < η) (hβ : 3 < β) (hm : 1 + η ≤ m)
    (hα_pos : 0 < α) (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    condExpAbove ξ (fun ω ↦ G ω + ξ ω) P m =
      (η ^ (β - 1) / α) * ((β - 1) / ((β - 2) * (β - 3))) *
        ((m - 1) ^ (3 - β) - m ^ (3 - β)) := by
  rw [condExpAbove_noise_eq_intervalIntegral hη hβ hα_pos hα hG hξ hIndep]
  have h0 := integral_ge_pareto_one_pow (m := m) hη hβ hm 0
  simp only [pow_zero, mul_one, one_mul] at h0
  have hβ₂ : β - 2 ≠ 0 := by linarith
  have hβ₃ : β - 3 ≠ 0 := by linarith
  rw [h0, integral_Icc_sub_rpow_neg (by linarith) (by linarith),
    show 1 - (β - 2) = 3 - β by ring, show β - 2 - 1 = β - 3 by ring]
  field_simp [hα_pos.ne', hβ₂, hβ₃]

/-- Conditioned expectation $\mathbb{E}_\alpha[\xi^2]$ in the regime $1 + \eta \le m$. -/
theorem condExpAbove_noise_sq_uniformPower_ge (hη : 0 < η) (hβ : 3 < β) (hβ4 : β ≠ 4)
    (hm : 1 + η ≤ m) (hα_pos : 0 < α) (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    condExpAbove (fun ω ↦ ξ ω ^ 2) (fun ω ↦ G ω + ξ ω) P m =
      (η ^ (β - 1) / α) * ((β - 1) / ((β - 3) * (β - 4))) *
        ((m - 1) ^ (4 - β) - m ^ (4 - β)) := by
  rw [condExpAbove_noise_sq_eq_intervalIntegral hη hβ hα_pos hα hG hξ hIndep]
  have hcongr : (∫ g in (0 : ℝ)..1, ∫ x in Set.Ici (m - g), x ^ 2 * paretoPDFReal η (β - 1) x) =
      (((β - 1) / (β - 3)) * η ^ (β - 1)) * ∫ g in (0 : ℝ)..1, (m - g) ^ (-(β - 3)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun g hg ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hg
    rw [pareto_tail_two_integral η β (m - g) hη hβ (by linarith [hg.2]), neg_sub]
  have hβ₃ : β - 3 ≠ 0 := by linarith
  have hβ₄ : β - 4 ≠ 0 := sub_ne_zero.mpr hβ4
  rw [hcongr, integral_Icc_sub_rpow_neg (by linarith) (fun h ↦ hβ4 (by linarith)),
    show 1 - (β - 3) = 4 - β by ring, show β - 3 - 1 = β - 4 by ring]
  field_simp [hα_pos.ne', hβ₃, hβ₄]

/-- Conditioned expectation $\mathbb{E}_\alpha[G]$ in the regime $1 + \eta \le m$. -/
theorem condExpAbove_goal_uniformPower_ge (hη : 0 < η) (hβ : 3 < β) (hm : 1 + η ≤ m)
    (hα_pos : 0 < α) (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    condExpAbove G (fun ω ↦ G ω + ξ ω) P m =
      (η ^ (β - 1) / (α * (β - 2))) *
        ((m - 1) ^ (2 - β) - ((m - 1) ^ (3 - β) - m ^ (3 - β)) / (β - 3)) := by
  rw [condExpAbove_goal_eq_intervalIntegral hη hβ hα_pos hα hG hξ hIndep]
  have h1 := integral_ge_pareto_pow (m := m) hη hβ hm 1
  simp only [pow_one] at h1
  have hβ₂ : β - 2 ≠ 0 := by linarith
  have hβ₃ : β - 3 ≠ 0 := by linarith
  rw [h1, integral_Icc_mul_sub_rpow_neg (by linarith) (by linarith) (by linarith),
    show 1 - (β - 1) = 2 - β by ring, show 2 - (β - 1) = 3 - β by ring,
    show β - 1 - 1 = β - 2 by ring, show β - 1 - 2 = β - 3 by ring]
  field_simp [hα_pos.ne', hβ₂, hβ₃]

/-- Conditioned expectation $\mathbb{E}_\alpha[G^2]$ in the regime $1 + \eta \le m$. -/
theorem condExpAbove_goal_sq_uniformPower_ge (hη : 0 < η) (hβ : 3 < β) (hβ4 : β ≠ 4)
    (hm : 1 + η ≤ m) (hα_pos : 0 < α) (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    condExpAbove (fun ω ↦ G ω ^ 2) (fun ω ↦ G ω + ξ ω) P m =
      (η ^ (β - 1) / (α * (β - 2))) *
        ((m - 1) ^ (2 - β) - 2 * (m - 1) ^ (3 - β) / (β - 3) +
          2 * ((m - 1) ^ (4 - β) - m ^ (4 - β)) / ((β - 3) * (β - 4))) := by
  rw [condExpAbove_goal_sq_eq_intervalIntegral hη hβ hα_pos hα hG hξ hIndep]
  have hβ₂ : β - 2 ≠ 0 := by linarith
  have hβ₃ : β - 3 ≠ 0 := by linarith
  have hβ₄ : β - 4 ≠ 0 := sub_ne_zero.mpr hβ4
  rw [integral_ge_pareto_pow (m := m) hη hβ hm 2,
    integral_Icc_sq_mul_sub_rpow_neg (by linarith) (by linarith) (by linarith)
      (fun h ↦ hβ4 (by linarith)),
    show 1 - (β - 1) = 2 - β by ring, show 2 - (β - 1) = 3 - β by ring,
    show 3 - (β - 1) = 4 - β by ring, show β - 1 - 1 = β - 2 by ring,
    show β - 1 - 2 = β - 3 by ring, show β - 1 - 3 = β - 4 by ring]
  field_simp [hα_pos.ne', hβ₂, hβ₃, hβ₄]

/-- Conditioned expectation $\mathbb{E}_\alpha[G \xi]$ in the regime $1 + \eta \le m$. -/
theorem condExpAbove_goal_mul_noise_uniformPower_ge (hη : 0 < η) (hβ : 3 < β) (hβ4 : β ≠ 4)
    (hm : 1 + η ≤ m) (hα_pos : 0 < α) (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    condExpAbove (fun ω ↦ G ω * ξ ω) (fun ω ↦ G ω + ξ ω) P m =
      (η ^ (β - 1) / α) * ((β - 1) / ((β - 2) * (β - 3))) *
        ((m - 1) ^ (3 - β) - ((m - 1) ^ (4 - β) - m ^ (4 - β)) / (β - 4)) := by
  rw [condExpAbove_goal_mul_noise_eq_intervalIntegral hη hβ hα_pos hα hG hξ hIndep]
  have h1 := integral_ge_pareto_one_pow (m := m) hη hβ hm 1
  simp only [pow_one] at h1
  have hβ₂ : β - 2 ≠ 0 := by linarith
  have hβ₃ : β - 3 ≠ 0 := by linarith
  have hβ₄ : β - 4 ≠ 0 := sub_ne_zero.mpr hβ4
  rw [h1, integral_Icc_mul_sub_rpow_neg (by linarith) (by linarith) (fun h ↦ hβ4 (by linarith)),
    show 1 - (β - 2) = 3 - β by ring, show 2 - (β - 2) = 4 - β by ring,
    show β - 2 - 1 = β - 3 by ring, show β - 2 - 2 = β - 4 by ring]
  field_simp [hα_pos.ne', hβ₂, hβ₃, hβ₄]

/-- Combined conditioned first and second moments in the high-threshold regime $1 + \eta \le m$. -/
theorem condExpAbove_uniformPower_ge (hη : 0 < η) (hβ : 3 < β) (hβ4 : β ≠ 4)
    (hm : 1 + η ≤ m) (hα_pos : 0 < α) (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    let M : Ω → ℝ := fun ω ↦ G ω + ξ ω
    condExpAbove ξ M P m =
        (η ^ (β - 1) / α) * ((β - 1) / ((β - 2) * (β - 3))) *
          ((m - 1) ^ (3 - β) - m ^ (3 - β)) ∧
      condExpAbove (fun ω ↦ ξ ω ^ 2) M P m =
        (η ^ (β - 1) / α) * ((β - 1) / ((β - 3) * (β - 4))) *
          ((m - 1) ^ (4 - β) - m ^ (4 - β)) ∧
      condExpAbove G M P m =
        (η ^ (β - 1) / (α * (β - 2))) *
          ((m - 1) ^ (2 - β) - ((m - 1) ^ (3 - β) - m ^ (3 - β)) / (β - 3)) ∧
      condExpAbove (fun ω ↦ G ω ^ 2) M P m =
        (η ^ (β - 1) / (α * (β - 2))) *
          ((m - 1) ^ (2 - β) - 2 * (m - 1) ^ (3 - β) / (β - 3) +
            2 * ((m - 1) ^ (4 - β) - m ^ (4 - β)) / ((β - 3) * (β - 4))) ∧
      condExpAbove (fun ω ↦ G ω * ξ ω) M P m =
        (η ^ (β - 1) / α) * ((β - 1) / ((β - 2) * (β - 3))) *
          ((m - 1) ^ (3 - β) - ((m - 1) ^ (4 - β) - m ^ (4 - β)) / (β - 4)) :=
  ⟨condExpAbove_noise_uniformPower_ge hη hβ hm hα_pos hα hG hξ hIndep,
   condExpAbove_noise_sq_uniformPower_ge hη hβ hβ4 hm hα_pos hα hG hξ hIndep,
   condExpAbove_goal_uniformPower_ge hη hβ hm hα_pos hα hG hξ hIndep,
   condExpAbove_goal_sq_uniformPower_ge hη hβ hβ4 hm hα_pos hα hG hξ hIndep,
   condExpAbove_goal_mul_noise_uniformPower_ge hη hβ hβ4 hm hα_pos hα hG hξ hIndep⟩

end RegimeGe

/-! ### 3. Intermediate Regime $\eta \le m \le 1 + \eta$ -/

section RegimeMid

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G ξ : Ω → ℝ} {η β m α : ℝ}

private lemma integral_zero_one_split {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {H f₁ f₂ : ℝ → ℝ}
    (hf₁_int : IntervalIntegrable f₁ volume 0 a)
    (hf₂_int : IntervalIntegrable f₂ volume a 1)
    (h₁ : ∀ g ∈ Set.Icc (0 : ℝ) a, H g = f₁ g)
    (h₂ : ∀ g ∈ Set.Icc a 1, H g = f₂ g) :
    ∫ g in (0 : ℝ)..1, H g = (∫ g in (0 : ℝ)..a, f₁ g) + (∫ g in a..1, f₂ g) := by
  have hH₁ : IntervalIntegrable H volume 0 a := hf₁_int.congr fun g hg ↦ by
    rw [Set.uIoc_of_le ha0] at hg; exact (h₁ g (Set.Ioc_subset_Icc_self hg)).symm
  have hH₂ : IntervalIntegrable H volume a 1 := hf₂_int.congr fun g hg ↦ by
    rw [Set.uIoc_of_le ha1] at hg; exact (h₂ g (Set.Ioc_subset_Icc_self hg)).symm
  have hi₁ : (∫ g in (0 : ℝ)..a, H g) = ∫ g in (0 : ℝ)..a, f₁ g :=
    intervalIntegral.integral_congr fun g hg ↦ by
      rw [Set.uIcc_of_le ha0] at hg; exact h₁ g hg
  have hi₂ : (∫ g in a..1, H g) = ∫ g in a..1, f₂ g :=
    intervalIntegral.integral_congr fun g hg ↦ by
      rw [Set.uIcc_of_le ha1] at hg; exact h₂ g hg
  rw [← intervalIntegral.integral_add_adjacent_intervals hH₁ hH₂, hi₁, hi₂]

private lemma intervalIntegrable_const_mul_pow_sub_rpow {c a m κ : ℝ} {k : ℕ}
    (ha0 : 0 ≤ a) (ham : a < m) :
    IntervalIntegrable (fun g ↦ c * (g ^ k * (m - g) ^ (-κ))) volume 0 a := by
  refine ContinuousOn.intervalIntegrable ?_
  refine continuousOn_const.mul ((continuousOn_id.pow k).mul ?_)
  refine ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun g hg ↦ Or.inl ?_
  rw [Set.uIcc_of_le ha0] at hg
  linarith [hg.2]

private lemma rpow_sub_one_mul_rpow_two_sub (η β : ℝ) (hη : 0 < η) :
    η ^ (β - 1) * η ^ (2 - β) = η := by
  rw [← Real.rpow_add hη, show β - 1 + (2 - β) = (1 : ℝ) by ring, Real.rpow_one]

private lemma rpow_sub_one_mul_rpow_three_sub (η β : ℝ) (hη : 0 < η) :
    η ^ (β - 1) * η ^ (3 - β) = η ^ 2 := by
  rw [← Real.rpow_add hη, show β - 1 + (3 - β) = (2 : ℕ) by ring, Real.rpow_natCast]

private lemma integral_mid_pareto_pow (hη : 0 < η) (hβ : 3 < β) (hm₁ : η ≤ m) (hm₂ : m ≤ 1 + η)
    (k : ℕ) :
    (∫ g in (0 : ℝ)..1, (∫ x in Set.Ici (m - g), paretoPDFReal η (β - 1) x) * g ^ k) =
      η ^ (β - 1) * (∫ g in (0 : ℝ)..(m - η), g ^ k * (m - g) ^ (-(β - 1))) +
        ∫ g in (m - η)..1, g ^ k := by
  have ha0 : 0 ≤ m - η := by linarith
  have ha1 : m - η ≤ 1 := by linarith
  have ham : m - η < m := by linarith
  rw [integral_zero_one_split ha0 ha1
    (f₁ := fun g ↦ η ^ (β - 1) * (g ^ k * (m - g) ^ (-(β - 1)))) (f₂ := fun g : ℝ ↦ g ^ k)
    (intervalIntegrable_const_mul_pow_sub_rpow ha0 ham)
    ((continuous_id.pow k).intervalIntegrable _ _)
    (fun g hg ↦ by
      rw [pareto_tail_integral hη (by linarith) (by linarith [hg.2]), neg_sub]; ring)
    (fun g hg ↦ by
      rw [setIntegral_Ici_pareto_of_le η β (m - g) hη (by linarith) (by linarith [hg.1]), one_mul])]
  rw [← intervalIntegral.integral_const_mul]

private lemma integral_mid_pareto_one_pow (hη : 0 < η) (hβ : 3 < β) (hm₁ : η ≤ m) (hm₂ : m ≤ 1 + η)
    (k : ℕ) :
    (∫ g in (0 : ℝ)..1, (∫ x in Set.Ici (m - g), x * paretoPDFReal η (β - 1) x) * g ^ k) =
      (((β - 1) / (β - 2)) * η ^ (β - 1)) *
        (∫ g in (0 : ℝ)..(m - η), g ^ k * (m - g) ^ (-(β - 2))) +
        (((β - 1) / (β - 2)) * η) * ∫ g in (m - η)..1, g ^ k := by
  have ha0 : 0 ≤ m - η := by linarith
  have ha1 : m - η ≤ 1 := by linarith
  have ham : m - η < m := by linarith
  let c : ℝ := ((β - 1) / (β - 2)) * η ^ (β - 1)
  rw [integral_zero_one_split ha0 ha1
    (f₁ := fun g ↦ c * (g ^ k * (m - g) ^ (-(β - 2))))
    (f₂ := fun g : ℝ ↦ (((β - 1) / (β - 2)) * η) * g ^ k)
    (intervalIntegrable_const_mul_pow_sub_rpow ha0 ham)
    ((continuous_const.mul (continuous_id.pow k)).intervalIntegrable _ _)
    (fun g hg ↦ by
      rw [pareto_tail_one_integral η β (m - g) hη (by linarith) (by linarith [hg.2]), neg_sub]
      dsimp only [c]; ring)
    (fun g hg ↦ by
      have h := setIntegral_Ici_pareto_pow_of_le η β (m - g) (n := 1) hη (by linarith)
        (by norm_num; linarith) (by linarith [hg.1])
      have hd : β - 1 - (1 : ℕ) = β - 2 := by norm_num; ring
      simp only [pow_one, hd] at h
      rw [h])]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]

/-- **Upper-tail probability in the intermediate regime $\eta \le m \le 1 + \eta$**:
`P.real {ω | m ≤ G ω + ξ ω} = 1 - (m - η) + (η - η ^ (β - 1) * m ^ (2 - β)) / (β - 2)`. -/
theorem uniformPower_tail_mid (hη : 0 < η) (hβ : 3 < β) (hm₁ : η ≤ m) (hm₂ : m ≤ 1 + η)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    P.real {ω | m ≤ G ω + ξ ω} =
      1 - (m - η) + (η - η ^ (β - 1) * m ^ (2 - β)) / (β - 2) := by
  rw [uniformPower_tail_eq_intervalIntegral hη hβ hG hξ hIndep m]
  have h0 := integral_mid_pareto_pow (m := m) hη hβ hm₁ hm₂ 0
  simp only [pow_zero, mul_one, one_mul] at h0
  have hβ₂ : β - 2 ≠ 0 := by linarith
  rw [h0, intervalIntegral.integral_const, smul_eq_mul,
    integral_sub_rpow_neg_on (by linarith) (by linarith) (by linarith),
    show m - (m - η) = η by ring, show 1 - (β - 1) = 2 - β by ring, show β - 1 - 1 = β - 2 by ring]
  have hpow := rpow_sub_one_mul_rpow_two_sub η β hη
  field_simp [hβ₂]
  linear_combination (1 : ℝ) * hpow

/-- Conditioned expectation $\mathbb{E}_\alpha[\xi]$ in the regime $\eta \le m \le 1 + \eta$. -/
theorem condExpAbove_noise_uniformPower_mid (hη : 0 < η) (hβ : 3 < β)
    (hm₁ : η ≤ m) (hm₂ : m ≤ 1 + η)
    (hα_pos : 0 < α) (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    condExpAbove ξ (fun ω ↦ G ω + ξ ω) P m =
      (1 / α) * ((β - 1) / (β - 2)) *
        (η - η * (m - η) + η ^ (β - 1) * (η ^ (3 - β) - m ^ (3 - β)) / (β - 3)) := by
  rw [condExpAbove_noise_eq_intervalIntegral hη hβ hα_pos hα hG hξ hIndep]
  have h0 := integral_mid_pareto_one_pow (m := m) hη hβ hm₁ hm₂ 0
  simp only [pow_zero, mul_one, one_mul] at h0
  rw [h0, intervalIntegral.integral_const, smul_eq_mul,
    integral_sub_rpow_neg_on (by linarith) (by linarith) (by linarith),
    show m - (m - η) = η by ring, show 1 - (β - 2) = 3 - β by ring, show β - 2 - 1 = β - 3 by ring]
  ring

/-- Conditioned expectation $\mathbb{E}_\alpha[\xi^2]$ in the regime $\eta \le m \le 1 + \eta$. -/
theorem condExpAbove_noise_sq_uniformPower_mid (hη : 0 < η) (hβ : 3 < β) (hβ4 : β ≠ 4)
    (hm₁ : η ≤ m) (hm₂ : m ≤ 1 + η)
    (hα_pos : 0 < α) (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    condExpAbove (fun ω ↦ ξ ω ^ 2) (fun ω ↦ G ω + ξ ω) P m =
      (1 / α) * ((β - 1) / (β - 3)) *
        (η ^ 2 - η ^ 2 * (m - η) + η ^ (β - 1) * ((η ^ (4 - β) - m ^ (4 - β)) / (β - 4))) := by
  rw [condExpAbove_noise_sq_eq_intervalIntegral hη hβ hα_pos hα hG hξ hIndep]
  have ha0 : 0 ≤ m - η := by linarith
  have ha1 : m - η ≤ 1 := by linarith
  have ham : m - η < m := by linarith
  let c : ℝ := ((β - 1) / (β - 3)) * η ^ (β - 1)
  rw [integral_zero_one_split ha0 ha1
    (f₁ := fun g ↦ c * (g ^ 0 * (m - g) ^ (-(β - 3))))
    (f₂ := fun _ ↦ ((β - 1) / (β - 3)) * η ^ 2)
    (intervalIntegrable_const_mul_pow_sub_rpow ha0 ham) intervalIntegrable_const
    (fun g hg ↦ by
      rw [pareto_tail_two_integral η β (m - g) hη hβ (by linarith [hg.2]), pow_zero, one_mul,
        neg_sub])
    (fun g hg ↦ by
      have h := setIntegral_Ici_pareto_pow_of_le η β (m - g) (n := 2) hη (by linarith)
        (by norm_num; linarith) (by linarith [hg.1])
      have hd : β - 1 - (2 : ℕ) = β - 3 := by norm_num; ring
      simpa only [hd] using h)]
  have hi₁ : (∫ g in (0 : ℝ)..(m - η), c * (g ^ 0 * (m - g) ^ (-(β - 3)))) =
      c * ∫ g in (0 : ℝ)..(m - η), (m - g) ^ (-(β - 3)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun g _ ↦ by ring
  rw [hi₁, integral_sub_rpow_neg_on ha0 ham (fun h ↦ hβ4 (by linarith)),
    intervalIntegral.integral_const, smul_eq_mul,
    show m - (m - η) = η by ring, show 1 - (β - 3) = 4 - β by ring, show β - 3 - 1 = β - 4 by ring]
  dsimp only [c]
  ring

/-- Conditioned expectation $\mathbb{E}_\alpha[G \xi]$ in the regime $\eta \le m \le 1 + \eta$. -/
theorem condExpAbove_goal_mul_noise_uniformPower_mid (hη : 0 < η) (hβ : 3 < β) (hβ4 : β ≠ 4)
    (hm₁ : η ≤ m) (hm₂ : m ≤ 1 + η)
    (hα_pos : 0 < α) (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    condExpAbove (fun ω ↦ G ω * ξ ω) (fun ω ↦ G ω + ξ ω) P m =
      (1 / α) * ((β - 1) / (β - 2)) *
        (η / 2 - η * (m - η) ^ 2 / 2 + η ^ 2 * (m - η) / (β - 3) -
          η ^ (β - 1) * (η ^ (4 - β) - m ^ (4 - β)) / ((β - 3) * (β - 4))) := by
  rw [condExpAbove_goal_mul_noise_eq_intervalIntegral hη hβ hα_pos hα hG hξ hIndep]
  have h1 := integral_mid_pareto_one_pow (m := m) hη hβ hm₁ hm₂ 1
  simp only [pow_one, integral_id, one_pow] at h1
  rw [h1, integral_mul_sub_rpow_neg_on (by linarith) (by linarith) (by linarith)
    (fun h ↦ hβ4 (by linarith)),
    show m - (m - η) = η by ring, show 1 - (β - 2) = 3 - β by ring,
    show 2 - (β - 2) = 4 - β by ring, show β - 2 - 1 = β - 3 by ring,
    show β - 2 - 2 = β - 4 by ring]
  have hpow := rpow_sub_one_mul_rpow_three_sub η β hη
  have hβ₂ : β - 2 ≠ 0 := by linarith
  have hβ₃ : β - 3 ≠ 0 := by linarith
  have hβ₄ : β - 4 ≠ 0 := sub_ne_zero.mpr hβ4
  field_simp [hα_pos.ne', hβ₂, hβ₃, hβ₄]
  linear_combination 2 * (β - 1) * (β - 4) * (m - η) * hpow

/-- Conditioned expectation $\mathbb{E}_\alpha[G]$ in the regime $\eta \le m \le 1 + \eta$. -/
theorem condExpAbove_goal_uniformPower_mid (hη : 0 < η) (hβ : 3 < β)
    (hm₁ : η ≤ m) (hm₂ : m ≤ 1 + η)
    (hα_pos : 0 < α) (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    condExpAbove G (fun ω ↦ G ω + ξ ω) P m =
      (1 / α) * ((1 - (m - η) ^ 2) / 2 + η * (m - η) / (β - 2) -
        η ^ (β - 1) * (η ^ (3 - β) - m ^ (3 - β)) / ((β - 2) * (β - 3))) := by
  rw [condExpAbove_goal_eq_intervalIntegral hη hβ hα_pos hα hG hξ hIndep]
  congr 1
  have h1 := integral_mid_pareto_pow (m := m) hη hβ hm₁ hm₂ 1
  simp only [pow_one, integral_id, one_pow] at h1
  rw [h1, integral_mul_sub_rpow_neg_on (by linarith) (by linarith) (by linarith) (by linarith),
    show m - (m - η) = η by ring, show 1 - (β - 1) = 2 - β by ring,
    show 2 - (β - 1) = 3 - β by ring, show β - 1 - 1 = β - 2 by ring,
    show β - 1 - 2 = β - 3 by ring]
  have hpow := rpow_sub_one_mul_rpow_two_sub η β hη
  have hβ₂ : β - 2 ≠ 0 := by linarith
  have hβ₃ : β - 3 ≠ 0 := by linarith
  field_simp [hβ₂, hβ₃]
  linear_combination 2 * (β - 3) * (m - η) * hpow

/-- Conditioned expectation $\mathbb{E}_\alpha[G^2]$ in the regime $\eta \le m \le 1 + \eta$. -/
theorem condExpAbove_goal_sq_uniformPower_mid (hη : 0 < η) (hβ : 3 < β) (hβ4 : β ≠ 4)
    (hm₁ : η ≤ m) (hm₂ : m ≤ 1 + η)
    (hα_pos : 0 < α) (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    condExpAbove (fun ω ↦ G ω ^ 2) (fun ω ↦ G ω + ξ ω) P m =
      (1 / α) * ((1 - (m - η) ^ 3) / 3 + η * (m - η) ^ 2 / (β - 2) -
        2 * η ^ 2 * (m - η) / ((β - 2) * (β - 3)) +
        2 * η ^ (β - 1) * (η ^ (4 - β) - m ^ (4 - β)) / ((β - 2) * (β - 3) * (β - 4))) := by
  rw [condExpAbove_goal_sq_eq_intervalIntegral hη hβ hα_pos hα hG hξ hIndep]
  congr 1
  rw [integral_mid_pareto_pow (m := m) hη hβ hm₁ hm₂ 2,
    integral_sq_mul_sub_rpow_neg_on (by linarith) (by linarith) (by linarith) (by linarith)
      (fun h ↦ hβ4 (by linarith)), integral_pow,
    show m - (m - η) = η by ring, show 1 - (β - 1) = 2 - β by ring,
    show 2 - (β - 1) = 3 - β by ring, show 3 - (β - 1) = 4 - β by ring,
    show β - 1 - 1 = β - 2 by ring, show β - 1 - 2 = β - 3 by ring, show β - 1 - 3 = β - 4 by ring]
  have hpow1 := rpow_sub_one_mul_rpow_two_sub η β hη
  have hpow2 := rpow_sub_one_mul_rpow_three_sub η β hη
  have hβ₂ : β - 2 ≠ 0 := by linarith
  have hβ₃ : β - 3 ≠ 0 := by linarith
  have hβ₄ : β - 4 ≠ 0 := sub_ne_zero.mpr hβ4
  norm_num
  field_simp [hβ₂, hβ₃, hβ₄]
  linear_combination 3 * (β - 3) * (β - 4) * (m - η) ^ 2 * hpow1 -
    6 * (β - 4) * (m - η) * hpow2

/-- Combined conditioned first and second moments in the intermediate regime
$\eta \le m \le 1 + \eta$. -/
theorem condExpAbove_uniformPower_mid (hη : 0 < η) (hβ : 3 < β) (hβ4 : β ≠ 4)
    (hm₁ : η ≤ m) (hm₂ : m ≤ 1 + η)
    (hα_pos : 0 < α) (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P) :
    let M : Ω → ℝ := fun ω ↦ G ω + ξ ω
    condExpAbove ξ M P m =
        (1 / α) * ((β - 1) / (β - 2)) *
          (η - η * (m - η) + η ^ (β - 1) * (η ^ (3 - β) - m ^ (3 - β)) / (β - 3)) ∧
      condExpAbove (fun ω ↦ ξ ω ^ 2) M P m =
        (1 / α) * ((β - 1) / (β - 3)) *
          (η ^ 2 - η ^ 2 * (m - η) + η ^ (β - 1) * ((η ^ (4 - β) - m ^ (4 - β)) / (β - 4))) ∧
      condExpAbove (fun ω ↦ G ω * ξ ω) M P m =
        (1 / α) * ((β - 1) / (β - 2)) *
          (η / 2 - η * (m - η) ^ 2 / 2 + η ^ 2 * (m - η) / (β - 3) -
            η ^ (β - 1) * (η ^ (4 - β) - m ^ (4 - β)) / ((β - 3) * (β - 4))) ∧
      condExpAbove G M P m =
        (1 / α) * ((1 - (m - η) ^ 2) / 2 + η * (m - η) / (β - 2) -
          η ^ (β - 1) * (η ^ (3 - β) - m ^ (3 - β)) / ((β - 2) * (β - 3))) ∧
      condExpAbove (fun ω ↦ G ω ^ 2) M P m =
        (1 / α) * ((1 - (m - η) ^ 3) / 3 + η * (m - η) ^ 2 / (β - 2) -
          2 * η ^ 2 * (m - η) / ((β - 2) * (β - 3)) +
          2 * η ^ (β - 1) * (η ^ (4 - β) - m ^ (4 - β)) / ((β - 2) * (β - 3) * (β - 4))) :=
  ⟨condExpAbove_noise_uniformPower_mid hη hβ hm₁ hm₂ hα_pos hα hG hξ hIndep,
   condExpAbove_noise_sq_uniformPower_mid hη hβ hβ4 hm₁ hm₂ hα_pos hα hG hξ hIndep,
   condExpAbove_goal_mul_noise_uniformPower_mid hη hβ hβ4 hm₁ hm₂ hα_pos hα hG hξ hIndep,
   condExpAbove_goal_uniformPower_mid hη hβ hm₁ hm₂ hα_pos hα hG hξ hIndep,
   condExpAbove_goal_sq_uniformPower_mid hη hβ hβ4 hm₁ hm₂ hα_pos hα hG hξ hIndep⟩

end RegimeMid

/-! ### 4. Conditional Pareto Regression Identity (`results.tex`, lines 102–105) -/

section ConditionalRegression

/-- For $\xi \sim \mathrm{Pareto}(\eta, \beta - 1)$ ($\eta > 0$, $\beta > 2$) and $x \ge \eta$,
$\mathbb{E}[\xi \mid \xi \ge x] = \frac{\beta - 1}{\beta - 2} x = x + \frac{x}{\beta - 2}$. -/
theorem pareto_condExpAbove_id {η β x : ℝ} (hη : 0 < η) (hβ : 2 < β) (hx : η ≤ x) :
    condExpAbove id id (paretoMeasure η (β - 1)) x =
      x + x / (β - 2) := by
  have hβ₁ : 0 < β - 1 := by linarith
  have hβ₂ : 0 < β - 2 := by linarith
  have hx_pos : 0 < x := hη.trans_le hx
  have hP : IsProbabilityMeasure (paretoMeasure η (β - 1)) :=
    isProbabilityMeasure_paretoMeasure hη hβ₁
  have hdens : paretoMeasure η (β - 1) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (paretoPDFReal η (β - 1) y)) := rfl
  have hmeas : Measurable (paretoPDFReal η (β - 1)) := measurable_paretoPDFReal η (β - 1)
  have hnn : ∀ y, 0 ≤ paretoPDFReal η (β - 1) y := paretoPDFReal_nonneg hη.le hβ₁.le
  have hlt_top : ∀ᵐ y ∂(volume : Measure ℝ), ENNReal.ofReal (paretoPDFReal η (β - 1) y) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hset_eq : ({y : ℝ | x ≤ y} : Set ℝ) = Set.Ici x := rfl
  have hprob : (paretoMeasure η (β - 1)).real {y | x ≤ y} = (η / x) ^ (β - 1) := by
    rw [Measure.real, hset_eq, hdens, withDensity_apply _ measurableSet_Ici]
    have hEq := pareto_tail_integral hη (by linarith : 1 < β) hx
    have hint_on : IntegrableOn (paretoPDFReal η (β - 1)) (Set.Ici x) :=
      (pareto_tail_rpow_integrable hη (by linarith : 1 < β)
        (by linarith : (0 : ℝ) < β - 1) hx).congr_fun
        (fun y _ ↦ by simp) measurableSet_Ici
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on (Eventually.of_forall fun y ↦ hnn y),
      ENNReal.toReal_ofReal (integral_nonneg fun y ↦ hnn y), hEq,
      Real.div_rpow hη.le hx_pos.le, div_eq_mul_inv, ← Real.rpow_neg hx_pos.le, neg_sub]
  have hint_id : ∫ y in {y | x ≤ y}, y ∂(paretoMeasure η (β - 1)) =
      ((β - 1) / (β - 2)) * η ^ (β - 1) * x ^ (2 - β) := by
    rw [hset_eq, hdens, ← integral_indicator measurableSet_Ici,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop) hlt_top]
    have hcongr : (fun y : ℝ ↦ (ENNReal.ofReal (paretoPDFReal η (β - 1) y)).toReal •
        (Set.Ici x).indicator (fun t : ℝ ↦ t) y) =
        (Set.Ici x).indicator (fun y ↦ y * paretoPDFReal η (β - 1) y) := by
      ext y
      by_cases hy : y ∈ Set.Ici x
      · simp [hy, ENNReal.toReal_ofReal (hnn y), smul_eq_mul, mul_comm]
      · simp [hy]
    rw [hcongr, integral_indicator measurableSet_Ici, pareto_tail_one_integral η β x hη hβ hx]
  have hηx : (η / x) ^ (β - 1) = η ^ (β - 1) * x ^ (1 - β) := by
    rw [Real.div_rpow hη.le hx_pos.le, div_eq_mul_inv, ← Real.rpow_neg hx_pos.le, neg_sub]
  have hxpow : x ^ (2 - β) / x ^ (1 - β) = x := by
    rw [← Real.rpow_sub hx_pos, show (2 - β) - (1 - β) = (1 : ℝ) by ring, Real.rpow_one]
  rw [condExpAbove_eq_div]
  simp only [id_eq]
  rw [hint_id, hprob, hηx]
  have hη_ne : η ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hη _).ne'
  calc
    ((β - 1) / (β - 2) * η ^ (β - 1) * x ^ (2 - β)) / (η ^ (β - 1) * x ^ (1 - β))
        = ((β - 1) / (β - 2)) * (x ^ (2 - β) / x ^ (1 - β)) := by
          field_simp [hη_ne, hβ₂.ne', (Real.rpow_pos_of_pos hx_pos _).ne']
    _ = ((β - 1) / (β - 2)) * x := by rw [hxpow]
    _ = x + x / (β - 2) := by field_simp [hβ₂.ne']; ring

/-- **Equation (104) (`results.tex`, lines 102–105)**: given $G = g$ and $\xi \sim
\mathrm{Pareto}(\eta, \beta - 1)$ with $m - g \ge \eta$ ($\eta > 0$, $\beta > 2$, e.g.
$g \in [0, 1]$ and $m \ge 1 + \eta$), the conditioned measure satisfies
$\mathbb{E}[g + \xi \mid g + \xi \ge m] = m + \frac{m - g}{\beta - 2}$. -/
theorem uniformPower_condExpAbove_measure_given_goal {η β m g : ℝ} (hη : 0 < η) (hβ : 2 < β)
    (hmg : η ≤ m - g) :
    condExpAbove (fun x ↦ g + x) (fun x ↦ g + x) (paretoMeasure η (β - 1)) m =
      m + (m - g) / (β - 2) := by
  have hβ₁ : 0 < β - 1 := by linarith
  have hP : IsProbabilityMeasure (paretoMeasure η (β - 1)) :=
    isProbabilityMeasure_paretoMeasure hη hβ₁
  have hset : {x : ℝ | m ≤ g + x} = {x : ℝ | m - g ≤ x} := by
    ext x
    change m ≤ g + x ↔ m - g ≤ x
    constructor <;> intro h <;> linarith
  have hmeas_eq : condMeasureAbove (fun x ↦ g + x) (paretoMeasure η (β - 1)) m =
      condMeasureAbove id (paretoMeasure η (β - 1)) (m - g) := by
    simp only [condMeasureAbove_def, hset, id_eq]
  have hpos : (paretoMeasure η (β - 1)) {x | m - g ≤ x} ≠ 0 := by
    intro hzero
    have hdens : paretoMeasure η (β - 1) =
        volume.withDensity (fun y ↦ ENNReal.ofReal (paretoPDFReal η (β - 1) y)) := rfl
    have hint_on : IntegrableOn (paretoPDFReal η (β - 1)) (Set.Ici (m - g)) :=
      (pareto_tail_rpow_integrable hη (by linarith : 1 < β)
        (by linarith : (0 : ℝ) < β - 1) hmg).congr_fun
        (fun y _ ↦ by simp) measurableSet_Ici
    have hnn := paretoPDFReal_nonneg hη.le hβ₁.le
    have hset_eq : ({x : ℝ | m - g ≤ x} : Set ℝ) = Set.Ici (m - g) := rfl
    have htail : (paretoMeasure η (β - 1)).real {x | m - g ≤ x} =
        η ^ (β - 1) * (m - g) ^ (1 - β) := by
      rw [Measure.real, hset_eq, hdens, withDensity_apply _ measurableSet_Ici,
        ← ofReal_integral_eq_lintegral_ofReal hint_on (Eventually.of_forall fun y ↦ hnn y),
        ENNReal.toReal_ofReal (integral_nonneg fun y ↦ hnn y),
        pareto_tail_integral hη (by linarith : 1 < β) hmg]
    have hreal0 : (paretoMeasure η (β - 1)).real {x | m - g ≤ x} = 0 := by
      rw [Measure.real, hzero, ENNReal.toReal_zero]
    have hm_pos : 0 < η ^ (β - 1) * (m - g) ^ (1 - β) :=
      mul_pos (Real.rpow_pos_of_pos hη _) (Real.rpow_pos_of_pos (hη.trans_le hmg) _)
    linarith
  have _ : IsProbabilityMeasure (condMeasureAbove id (paretoMeasure η (β - 1)) (m - g)) :=
    isProbabilityMeasure_condMeasureAbove hpos
  have hint_id : Integrable id (condMeasureAbove id (paretoMeasure η (β - 1)) (m - g)) := by
    have hid_base : Integrable id (paretoMeasure η (β - 1)) :=
      (TauCeti.Probability.integrable_id_paretoMeasure_iff hη hβ₁).mpr (by linarith)
    rw [condMeasureAbove_eq_smul_restrict]
    exact hid_base.restrict.smul_measure (ENNReal.inv_ne_top.mpr hpos)
  have hint_x : Integrable (fun x : ℝ ↦ x)
      (condMeasureAbove id (paretoMeasure η (β - 1)) (m - g)) := hint_id
  rw [condExpAbove_def, hmeas_eq]
  change (∫ x, g + x ∂condMeasureAbove id (paretoMeasure η (β - 1)) (m - g)) = _
  rw [integral_add (integrable_const g) hint_x, integral_const, probReal_univ, one_smul,
    show ∫ x, x ∂condMeasureAbove id (paretoMeasure η (β - 1)) (m - g) =
      condExpAbove id id (paretoMeasure η (β - 1)) (m - g) from rfl,
    pareto_condExpAbove_id hη hβ hmg]
  ring

end ConditionalRegression

end Papers.arxiv_2410_09638
