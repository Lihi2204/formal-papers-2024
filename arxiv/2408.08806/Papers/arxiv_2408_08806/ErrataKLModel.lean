module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann McLatchie, Edwin Fong, David T.
   Frazier, Jeremias Knoblauch, "Predictive performance of power posteriors", arXiv:2408.08806,
   https://arxiv.org/abs/2408.08806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2408_08806.ConcentrationBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Counterexample Model for Discrepancy 2 (Infinite Predictive KL Under Assumption 2 Alone)

Constructs the statistical model `klCounterDensity`, prior `klCounterPrior`, and data-generating
distribution `klCounterDGP`, verifying `IsPredictiveModelFamily`, `IsLocalHellingerLipschitz`,
and `HasPosteriorConcentration` under standard Lean axioms. This module supports the predictive
KL divergence counterexample in `Papers.arxiv-2408.08806.Errata`.

## Main declarations

* `Papers.arxiv_2408_08806.klCounterDensity`,
  `Papers.arxiv_2408_08806.isPredictiveModelFamily_klCounterDensity`,
  `Papers.arxiv_2408_08806.klCounter_isLocalHellingerLipschitz`:
  normalized piecewise density supported on `[0, 1 - t^2]` with quadratic local Hellinger modulus
  `M r = 4`.
* `Papers.arxiv_2408_08806.klCounterWeight`, `Papers.arxiv_2408_08806.klCounterAtom`,
  `Papers.arxiv_2408_08806.klCounterPrior`, `Papers.arxiv_2408_08806.klCounterDGP`:
  discrete super-exponentially decaying dyadic prior on `(0, 1 / 2]` and uniform data-generating
  measure on `[0, 1 / 2]^n`.
* `Papers.arxiv_2408_08806.klCounter_hasPosteriorConcentration`:
  verification of `HasPosteriorConcentration` for `klCounterDensity` across every compact positive
  temperature interval `[τMin, τMax]`.

## Source correspondence

* `tex/body.tex` (`arXiv:2408.08806`):
  Assumption 1 (`\label{ass:lipz}`, lines 73–80), Assumption 2 (`\label{ass:concentration}`,
  lines 83–91), and Lemma 2 (`\label{lemma:kl}`, lines 153–159).
* `tex/supp.tex` (`arXiv:2408.08806`):
  proof of Lemma 2 (lines 103–156).

## Formalization Notes

See `Papers/arxiv_2408_08806/Errata.lean` and `README.md#formalization-notes`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2408_08806

/-! ### Discrepancy 2 Model, Prior, and Posterior Concentration -/

section Discrepancy2Model
/-- Explicit parametric density `f θ x` on `ℝ` (supported on `[0, 1 - t^2]` with
`t = min |θ| (1 / 2)`): equals `1 - t^2` on `[0, 1 / 2]`, `(1 + t^2) / (1 - 2 * t^2)` on
`(1 / 2, 1 - t^2]`, and `0` elsewhere. -/
noncomputable def klCounterDensity (θ x : ℝ) : ℝ :=
  let t := min |θ| (1 / 2 : ℝ)
  (Icc (0 : ℝ) (1 / 2 : ℝ)).indicator (fun _ ↦ 1 - t ^ 2) x +
    (Ioc (1 / 2 : ℝ) (1 - t ^ 2)).indicator (fun _ ↦ (1 + t ^ 2) / (1 - 2 * t ^ 2)) x

/-- Definitional unfolding of `klCounterDensity`. -/
theorem klCounterDensity_def (θ x : ℝ) :
    klCounterDensity θ x =
      let t := min |θ| (1 / 2 : ℝ)
      (Icc (0 : ℝ) (1 / 2 : ℝ)).indicator (fun _ ↦ 1 - t ^ 2) x +
        (Ioc (1 / 2 : ℝ) (1 - t ^ 2)).indicator
          (fun _ ↦ (1 + t ^ 2) / (1 - 2 * t ^ 2)) x := by
  simp only [klCounterDensity]

/-- Evaluation of `klCounterDensity` at `θ = 0`. -/
@[simp, grind =] theorem klCounterDensity_zero (x : ℝ) :
    klCounterDensity 0 x =
      (Icc (0 : ℝ) (1 / 2 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x +
        (Ioc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x := by
  simp [klCounterDensity_def]

/-- For `θ = 0`, `klCounterDensity 0 x = (Icc 0 1).indicator (fun _ ↦ 1) x` pointwise. -/
theorem klCounterDensity_zero_eq_indicator (x : ℝ) :
    klCounterDensity 0 x = (Icc (0 : ℝ) 1).indicator (fun _ ↦ 1) x := by
  rw [klCounterDensity_zero]
  by_cases h1 : x ∈ Icc (0 : ℝ) (1 / 2 : ℝ)
  · have h2 : x ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ by linarith [h1.2, h.1]
    have h01 : x ∈ Icc (0 : ℝ) 1 := ⟨h1.1, h1.2.trans (by norm_num)⟩
    rw [indicator_of_mem h1, indicator_of_notMem h2, indicator_of_mem h01, add_zero]
  · by_cases h2 : x ∈ Ioc (1 / 2 : ℝ) 1
    · have h01 : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h2.1], h2.2⟩
      rw [indicator_of_notMem h1, indicator_of_mem h2, indicator_of_mem h01, zero_add]
    · have h01 : x ∉ Icc (0 : ℝ) 1 := fun h ↦ by
        rcases le_or_gt x (1 / 2 : ℝ) with hx | hx
        · exact h1 ⟨h.1, hx⟩
        · exact h2 ⟨hx, h.2⟩
      rw [indicator_of_notMem h1, indicator_of_notMem h2, indicator_of_notMem h01, add_zero]

/-- On `[0, 1]`, `klCounterDensity 0 x = 1`. -/
theorem klCounterDensity_zero_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    klCounterDensity 0 x = 1 := by
  rw [klCounterDensity_zero_eq_indicator, indicator_of_mem hx]

/-- Evaluation of `klCounterDensity` on `[0, 1 / 2]`. -/
theorem klCounterDensity_of_mem_left (θ : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2 : ℝ)) :
    klCounterDensity θ x = 1 - (min |θ| (1 / 2 : ℝ)) ^ 2 := by
  have hx_not : x ∉ Ioc (1 / 2 : ℝ) (1 - (min |θ| (1 / 2 : ℝ)) ^ 2) :=
    fun h ↦ by linarith [hx.2, h.1]
  rw [klCounterDensity_def]
  dsimp only
  rw [indicator_of_mem hx, indicator_of_notMem hx_not, add_zero]

/-- Evaluation of `klCounterDensity` on `(1 / 2, 1 - t^2]`. -/
theorem klCounterDensity_of_mem_mid (θ : ℝ) {x : ℝ}
    (hx : x ∈ Ioc (1 / 2 : ℝ) (1 - (min |θ| (1 / 2 : ℝ)) ^ 2)) :
    klCounterDensity θ x =
      (1 + (min |θ| (1 / 2 : ℝ)) ^ 2) / (1 - 2 * (min |θ| (1 / 2 : ℝ)) ^ 2) := by
  have hx_not : x ∉ Icc (0 : ℝ) (1 / 2 : ℝ) := fun h ↦ by linarith [hx.1, h.2]
  rw [klCounterDensity_def]
  dsimp only
  rw [indicator_of_notMem hx_not, indicator_of_mem hx, zero_add]

/-- Evaluation of `klCounterDensity` outside `[0, 1 - t^2]`, in particular on `(1 - t^2, 1]`. -/
theorem klCounterDensity_of_gt (θ : ℝ) {x : ℝ}
    (hx : 1 - (min |θ| (1 / 2 : ℝ)) ^ 2 < x) :
    klCounterDensity θ x = 0 := by
  set t := min |θ| (1 / 2 : ℝ)
  have ht_le : t ≤ 1 / 2 := min_le_right _ _
  have ht_nn : 0 ≤ t := le_min (abs_nonneg θ) (by norm_num)
  have ht_sq : t ^ 2 ≤ 1 / 4 := by nlinarith
  have hx1 : x ∉ Icc (0 : ℝ) (1 / 2 : ℝ) := fun h ↦ by linarith [h.2]
  have hx2 : x ∉ Ioc (1 / 2 : ℝ) (1 - t ^ 2) := fun h ↦ by linarith [h.2]
  rw [klCounterDensity_def]
  dsimp only
  rw [indicator_of_notMem hx1, indicator_of_notMem hx2, add_zero]

/-- Pointwise nonnegativity of `klCounterDensity`. -/
theorem klCounterDensity_nonneg (θ x : ℝ) : 0 ≤ klCounterDensity θ x := by
  rw [klCounterDensity_def]
  set t := min |θ| (1 / 2 : ℝ)
  have ht_nn : 0 ≤ t := le_min (abs_nonneg θ) (by norm_num)
  have ht_le : t ≤ 1 / 2 := min_le_right _ _
  have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hden : 0 < 1 - 2 * t ^ 2 := by nlinarith
  have h2 : 0 ≤ (1 + t ^ 2) / (1 - 2 * t ^ 2) := by positivity
  exact add_nonneg (indicator_nonneg (fun _ _ ↦ h1) x) (indicator_nonneg (fun _ _ ↦ h2) x)

/-- Joint measurability of `klCounterDensity`. -/
@[fun_prop] theorem measurable_uncurry_klCounterDensity :
    Measurable (Function.uncurry klCounterDensity) := by
  have h0h : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) (1 / 2 : ℝ)} :=
    measurableSet_Icc.preimage measurable_snd
  have ht : Measurable fun p : ℝ × ℝ ↦ min |p.1| (1 / 2 : ℝ) := by fun_prop
  have hmid : MeasurableSet
      {p : ℝ × ℝ | 1 / 2 < p.2 ∧ p.2 ≤ 1 - (min |p.1| (1 / 2 : ℝ)) ^ 2} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.sub (ht.pow_const 2)))
  let g1 : ℝ × ℝ → ℝ := fun p ↦ if p ∈ {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) (1 / 2 : ℝ)} then
    1 - (min |p.1| (1 / 2 : ℝ)) ^ 2 else 0
  let g2 : ℝ × ℝ → ℝ := fun p ↦
    if p ∈ {q : ℝ × ℝ | 1 / 2 < q.2 ∧ q.2 ≤ 1 - (min |q.1| (1 / 2 : ℝ)) ^ 2} then
      (1 + (min |p.1| (1 / 2 : ℝ)) ^ 2) / (1 - 2 * (min |p.1| (1 / 2 : ℝ)) ^ 2) else 0
  have hm1 : Measurable g1 := Measurable.ite h0h (measurable_const.sub (ht.pow_const 2))
    measurable_const
  have hm2 : Measurable g2 := Measurable.ite hmid
    ((measurable_const.add (ht.pow_const 2)).div
      (measurable_const.sub (measurable_const.mul (ht.pow_const 2)))) measurable_const
  have heq : Function.uncurry klCounterDensity = fun p : ℝ × ℝ ↦ g1 p + g2 p := by
    ext ⟨θ, x⟩
    simp [klCounterDensity_def, indicator_apply, g1, g2, mem_Ioc]
  rw [heq]
  exact hm1.add hm2

/-- Normalization `∫ x, klCounterDensity θ x = 1` for every `θ : ℝ`. -/
theorem integral_klCounterDensity (θ : ℝ) : ∫ x : ℝ, klCounterDensity θ x = 1 := by
  set t := min |θ| (1 / 2 : ℝ)
  have ht_nn : 0 ≤ t := le_min (abs_nonneg θ) (by norm_num)
  have ht_le : t ≤ 1 / 2 := min_le_right _ _
  have hle : (1 / 2 : ℝ) ≤ 1 - t ^ 2 := by nlinarith
  have hden : 1 - 2 * t ^ 2 ≠ 0 := by nlinarith
  have h1 : Integrable ((Icc (0 : ℝ) (1 / 2 : ℝ)).indicator fun _ ↦ 1 - t ^ 2) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
  have h2 : Integrable ((Ioc (1 / 2 : ℝ) (1 - t ^ 2)).indicator fun _ ↦
      (1 + t ^ 2) / (1 - 2 * t ^ 2)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (by rw [volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
  have hpt : klCounterDensity θ = fun x : ℝ ↦
      (Icc (0 : ℝ) (1 / 2 : ℝ)).indicator (fun _ ↦ 1 - t ^ 2) x +
        (Ioc (1 / 2 : ℝ) (1 - t ^ 2)).indicator (fun _ ↦ (1 + t ^ 2) / (1 - 2 * t ^ 2)) x := rfl
  rw [hpt, integral_add h1 h2, integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Ioc, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, volume_real_Icc_of_le (by norm_num),
    volume_real_Ioc_of_le hle]
  field_simp [hden]; ring

/-- Squared Hellinger integral bound for `klCounterDensity`:
`∫ x, (√(klCounterDensity θ x) - √(klCounterDensity 0 x)) ^ 2 ≤ 4 * θ ^ 2`, giving
`IsLocalHellingerLipschitz` with constant modulus `M r = 2` (since `(1/2) * 4 = 2`). -/
theorem sq_hellinger_klCounterDensity_le (θ : ℝ) :
    ∫ x : ℝ, (√(klCounterDensity θ x) - √(klCounterDensity 0 x)) ^ 2 ≤ 4 * θ ^ 2 := by
  set t := min |θ| (1 / 2 : ℝ)
  have ht_nn : 0 ≤ t := le_min (abs_nonneg θ) (by norm_num)
  have ht_le_half : t ≤ 1 / 2 := min_le_right _ _
  have ht_le_abs : t ≤ |θ| := min_le_left _ _
  have ht_sq : t ^ 2 ≤ θ ^ 2 := by
    have := pow_le_pow_left₀ ht_nn ht_le_abs 2
    rwa [sq_abs] at this
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hden : 0 < 1 - 2 * t ^ 2 := by nlinarith
  have hle_mid : (1 / 2 : ℝ) ≤ 1 - t ^ 2 := by nlinarith
  have hle_one : 1 - t ^ 2 ≤ 1 := by linarith [sq_nonneg t]
  have hint_θ : Integrable (klCounterDensity θ) volume :=
    integrable_of_integral_eq_one (integral_klCounterDensity θ)
  have hint_0 : Integrable (klCounterDensity 0) volume :=
    integrable_of_integral_eq_one (integral_klCounterDensity 0)
  have hprod_eq : (fun x : ℝ ↦ √(klCounterDensity θ x) * √(klCounterDensity 0 x)) =
      (Icc (0 : ℝ) (1 / 2 : ℝ)).indicator (fun _ ↦ √(1 - t ^ 2)) +
        (Ioc (1 / 2 : ℝ) (1 - t ^ 2)).indicator
          (fun _ ↦ √((1 + t ^ 2) / (1 - 2 * t ^ 2))) := by
    ext x
    by_cases h1 : x ∈ Icc (0 : ℝ) (1 / 2 : ℝ)
    · have h1_01 : x ∈ Icc (0 : ℝ) 1 := ⟨h1.1, h1.2.trans (by norm_num)⟩
      have h2 : x ∉ Ioc (1 / 2 : ℝ) (1 - t ^ 2) := fun h ↦ by linarith [h1.2, h.1]
      simp only [Pi.add_apply, indicator_of_mem h1, indicator_of_notMem h2, add_zero]
      rw [klCounterDensity_of_mem_left θ h1, klCounterDensity_zero_eq_indicator,
        indicator_of_mem h1_01, Real.sqrt_one, mul_one]
    · by_cases h2 : x ∈ Ioc (1 / 2 : ℝ) (1 - t ^ 2)
      · have h2_01 : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h2.1], h2.2.trans hle_one⟩
        simp only [Pi.add_apply, indicator_of_notMem h1, indicator_of_mem h2, zero_add]
        rw [klCounterDensity_of_mem_mid θ h2, klCounterDensity_zero_eq_indicator,
          indicator_of_mem h2_01, Real.sqrt_one, mul_one]
      · simp only [Pi.add_apply, indicator_of_notMem h1, indicator_of_notMem h2, add_zero]
        have hgt : 1 - t ^ 2 < x ∨ x < 0 := by
          by_contra hnot; push Not at hnot
          rcases le_or_gt x (1 / 2 : ℝ) with hx | hx
          · exact h1 ⟨hnot.2, hx⟩
          · exact h2 ⟨hx, hnot.1⟩
        have h0θ : klCounterDensity θ x = 0 := by
          rcases hgt with hgt | hlt0
          · exact klCounterDensity_of_gt θ hgt
          · rw [klCounterDensity_def]; dsimp only
            have hx1 : x ∉ Icc (0 : ℝ) (1 / 2 : ℝ) := fun h ↦ by linarith [h.1]
            have hx2 : x ∉ Ioc (1 / 2 : ℝ) (1 - t ^ 2) := fun h ↦ by linarith [h.1]
            rw [indicator_of_notMem hx1, indicator_of_notMem hx2, add_zero]
        rw [h0θ, Real.sqrt_zero, zero_mul]
  have hint_p1 : Integrable ((Icc (0 : ℝ) (1 / 2 : ℝ)).indicator fun _ ↦ √(1 - t ^ 2)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
  have hint_p2 : Integrable ((Ioc (1 / 2 : ℝ) (1 - t ^ 2)).indicator
      fun _ ↦ √((1 + t ^ 2) / (1 - 2 * t ^ 2))) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (by rw [volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
  have hint_prod : Integrable (fun x : ℝ ↦ √(klCounterDensity θ x) * √(klCounterDensity 0 x))
      volume := by rw [hprod_eq]; exact hint_p1.add hint_p2
  have hexp : ∀ x : ℝ, (√(klCounterDensity θ x) - √(klCounterDensity 0 x)) ^ 2 =
      (klCounterDensity θ x + klCounterDensity 0 x) -
        2 * (√(klCounterDensity θ x) * √(klCounterDensity 0 x)) := fun x ↦ by
    rw [sub_sq, Real.sq_sqrt (klCounterDensity_nonneg _ _),
      Real.sq_sqrt (klCounterDensity_nonneg _ _)]
    ring
  simp_rw [hexp]
  have hsub : (fun x : ℝ ↦ (klCounterDensity θ x + klCounterDensity 0 x) -
        2 * (√(klCounterDensity θ x) * √(klCounterDensity 0 x))) =
      fun x : ℝ ↦ (klCounterDensity θ + klCounterDensity 0) x -
        (fun a : ℝ ↦ 2 * (√(klCounterDensity θ a) * √(klCounterDensity 0 a))) x := rfl
  rw [hsub, integral_sub (hint_θ.add hint_0) (hint_prod.const_mul 2)]
  rw [show ∫ a : ℝ, (klCounterDensity θ + klCounterDensity 0) a =
      ∫ a : ℝ, klCounterDensity θ a + klCounterDensity 0 a from rfl,
    integral_add hint_θ hint_0, integral_klCounterDensity θ, integral_klCounterDensity 0]
  have hmul : ∫ x : ℝ, (fun x : ℝ ↦ 2 * (√(klCounterDensity θ x) *
        √(klCounterDensity 0 x))) x =
      2 * ∫ x : ℝ, √(klCounterDensity θ x) * √(klCounterDensity 0 x) :=
    integral_const_mul 2 _
  rw [hmul, hprod_eq]
  rw [show ∫ a : ℝ, ((Icc (0 : ℝ) (1 / 2 : ℝ)).indicator (fun _ ↦ √(1 - t ^ 2)) +
        (Ioc (1 / 2 : ℝ) (1 - t ^ 2)).indicator
          (fun _ ↦ √((1 + t ^ 2) / (1 - 2 * t ^ 2)))) a =
      ∫ a : ℝ, (Icc (0 : ℝ) (1 / 2 : ℝ)).indicator (fun _ ↦ √(1 - t ^ 2)) a +
        (Ioc (1 / 2 : ℝ) (1 - t ^ 2)).indicator
          (fun _ ↦ √((1 + t ^ 2) / (1 - 2 * t ^ 2))) a from rfl,
    integral_add hint_p1 hint_p2,
    integral_indicator measurableSet_Icc, integral_indicator measurableSet_Ioc,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    volume_real_Icc_of_le (by norm_num), volume_real_Ioc_of_le hle_mid]
  have hsqrt1 : 1 - t ^ 2 ≤ √(1 - t ^ 2) := by
    have hle1 : √(1 - t ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg t])
    nlinarith [Real.sq_sqrt h1t, Real.sqrt_nonneg (1 - t ^ 2)]
  have hsqrt2 : 1 ≤ √((1 + t ^ 2) / (1 - 2 * t ^ 2)) := by
    have hdiv : (1 : ℝ) ≤ (1 + t ^ 2) / (1 - 2 * t ^ 2) :=
      (one_le_div hden).mpr (by nlinarith [sq_nonneg t])
    calc (1 : ℝ) = √(1 : ℝ) := Real.sqrt_one.symm
      _ ≤ √((1 + t ^ 2) / (1 - 2 * t ^ 2)) := Real.sqrt_le_sqrt hdiv
  have hlen : (1 - t ^ 2) - (1 / 2 : ℝ) = 1 / 2 - t ^ 2 := by ring
  rw [sub_zero, hlen]
  have hterm2 : 1 / 2 - t ^ 2 ≤ (1 / 2 - t ^ 2) * √((1 + t ^ 2) / (1 - 2 * t ^ 2)) :=
    le_mul_of_one_le_right (by linarith [hle_mid]) hsqrt2
  have hbound_t : 1 + 1 - 2 * ((1 / 2 : ℝ) * √(1 - t ^ 2) +
      (1 / 2 - t ^ 2) * √((1 + t ^ 2) / (1 - 2 * t ^ 2))) ≤ 3 * t ^ 2 := by
    linarith
  linarith [ht_sq, sq_nonneg t]

/-- Discrete super-exponentially decaying weights `klCounterWeight k = exp (-4 ^ k)` on dyadic
atoms `klCounterAtom k = (1 / 2) ^ (k + 1) ∈ (0, 1 / 2]`. -/
noncomputable def klCounterWeight (k : ℕ) : ℝ :=
  Real.exp (-((4 : ℝ) ^ k))

/-- Definitional unfolding of `klCounterWeight`. -/
theorem klCounterWeight_def (k : ℕ) : klCounterWeight k = Real.exp (-((4 : ℝ) ^ k)) := by
  simp only [klCounterWeight]

/-- Dyadic atom locations `klCounterAtom k = (1 / 2 : ℝ) ^ (k + 1)` in `(0, 1 / 2]`. -/
noncomputable def klCounterAtom (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (k + 1)

/-- Definitional unfolding of `klCounterAtom`. -/
theorem klCounterAtom_def (k : ℕ) : klCounterAtom k = (1 / 2 : ℝ) ^ (k + 1) := by
  simp only [klCounterAtom]

/-- `klCounterAtom k ∈ Ioc 0 (1 / 2)` for every `k : ℕ`. -/
lemma klCounterAtom_mem_Ioc (k : ℕ) : klCounterAtom k ∈ Ioc (0 : ℝ) (1 / 2 : ℝ) := by
  dsimp [klCounterAtom]
  refine ⟨pow_pos (by norm_num) _, ?_⟩
  simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    (Nat.le_add_left 1 k)

private lemma four_pow_ge_add_one (k : ℕ) : (k : ℝ) + 1 ≤ (4 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hk : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    linarith

lemma four_pow_add_ge (m j : ℕ) : (4 : ℝ) ^ m + j ≤ (4 : ℝ) ^ (m + j) := by
  have hm : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hj : (j : ℝ) + 1 ≤ (4 : ℝ) ^ j := four_pow_ge_add_one j
  rw [pow_add]
  nlinarith

private lemma summable_klCounterWeight : Summable klCounterWeight := by
  have hle : ∀ k : ℕ, klCounterWeight k ≤ (Real.exp (-1)) ^ k := fun k ↦ by
    dsimp [klCounterWeight]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hk : (k : ℝ) ≤ (4 : ℝ) ^ k := by linarith [four_pow_ge_add_one k]
    linarith
  exact Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) hle
    (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by norm_num)))

/-- Total unnormalized prior weight `klCounterWeightSum = ∑' k, exp (-4 ^ k)`. -/
noncomputable def klCounterWeightSum : ℝ :=
  ∑' k : ℕ, klCounterWeight k

lemma klCounterWeightSum_pos : 0 < klCounterWeightSum := by
  have h0 : klCounterWeight 0 ≤ klCounterWeightSum :=
    summable_klCounterWeight.le_tsum 0 (fun _ _ ↦ Real.exp_nonneg _)
  exact lt_of_lt_of_le (Real.exp_pos _) h0

/-- Normalized prior probability `w_k / Z_π` on atom `klCounterAtom k`. -/
noncomputable def klCounterPriorMass (k : ℕ) : ℝ :=
  klCounterWeight k / klCounterWeightSum

/-- Definitional unfolding of `klCounterPriorMass`. -/
theorem klCounterPriorMass_def (k : ℕ) :
    klCounterPriorMass k = klCounterWeight k / klCounterWeightSum := by
  simp only [klCounterPriorMass]

lemma klCounterPriorMass_nonneg (k : ℕ) : 0 ≤ klCounterPriorMass k :=
  div_nonneg (by rw [klCounterWeight_def]; exact Real.exp_nonneg _) klCounterWeightSum_pos.le

/-- Discrete prior supported on `{(1 / 2)^(k + 1) | k : ℕ} ⊆ (0, 1 / 2]` whose tail mass
`π((0, u])` decays like `exp (-c / u^2)`. -/
noncomputable def klCounterPrior : Measure ℝ :=
  Measure.sum fun k : ℕ ↦ (ENNReal.ofReal (klCounterPriorMass k)) • Measure.dirac (klCounterAtom k)

/-- `klCounterPrior` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureKlCounterPrior : IsProbabilityMeasure klCounterPrior where
  measure_univ := by
    rw [klCounterPrior, Measure.sum_apply _ MeasurableSet.univ]
    have hpt : ∀ k : ℕ,
        ((ENNReal.ofReal (klCounterPriorMass k)) • Measure.dirac (klCounterAtom k)) Set.univ =
          ENNReal.ofReal (klCounterPriorMass k) := fun k ↦ by
      simp
    simp_rw [hpt]
    have hsum : Summable klCounterPriorMass :=
      summable_klCounterWeight.div_const klCounterWeightSum
    have hnn : ∀ k : ℕ, 0 ≤ klCounterPriorMass k :=
      fun k ↦ div_nonneg (Real.exp_nonneg _) klCounterWeightSum_pos.le
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
    have h1 : (∑' k : ℕ, klCounterPriorMass k) = 1 := by
      have heq : (∑' k : ℕ, klCounterPriorMass k) =
          (∑' k : ℕ, klCounterWeight k) / klCounterWeightSum := tsum_div_const
      rw [heq, ← klCounterWeightSum, div_self klCounterWeightSum_pos.ne']
    rw [h1, ENNReal.ofReal_one]

/-- Uniform probability prior on `[0, 1 / 2]` used solely as the i.i.d. data-generating law for
each observation coordinate. -/
noncomputable def klCounterUniformHalf : Measure ℝ :=
  (ENNReal.ofReal 2) • volume.restrict (Icc (0 : ℝ) (1 / 2 : ℝ))

instance instIsProbabilityMeasureKlCounterUniformHalf :
    IsProbabilityMeasure klCounterUniformHalf where
  measure_univ := by
    rw [klCounterUniformHalf, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, volume_Icc]
    have h12 : (1 / 2 : ℝ) - 0 = 1 / 2 := sub_zero _
    rw [h12, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num

private lemma ae_mem_Icc_klCounterUniformHalf :
    ∀ᵐ y ∂klCounterUniformHalf, y ∈ Icc (0 : ℝ) (1 / 2 : ℝ) := by
  rw [ae_iff, klCounterUniformHalf, smul_apply, smul_eq_mul]
  have heq : {a : ℝ | ¬ a ∈ Icc (0 : ℝ) (1 / 2 : ℝ)} = (Icc (0 : ℝ) (1 / 2 : ℝ))ᶜ := rfl
  rw [heq, Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty,
    mul_zero]

/-- Sample space `[0, 1 / 2]^n` on which every observation `y i` belongs to the common support
`[0, 1 / 2]` of `{klCounterDensity θ | θ ∈ ℝ}`. -/
abbrev KlCounterSample (n : ℕ) : Type := Fin n → Icc (0 : ℝ) (1 / 2 : ℝ)

/-- Uniform probability measure on `[0, 1 / 2]` as a subtype of `ℝ`. -/
noncomputable def klCounterCoordMeasure : Measure (Icc (0 : ℝ) (1 / 2 : ℝ)) :=
  klCounterUniformHalf.comap Subtype.val

/-- `klCounterCoordMeasure` is a probability measure on `Icc (0 : ℝ) (1 / 2 : ℝ)`. -/
instance instIsProbabilityMeasureKlCounterCoordMeasure :
    IsProbabilityMeasure klCounterCoordMeasure := by
  dsimp [klCounterCoordMeasure]
  refine (MeasurableEmbedding.subtype_coe measurableSet_Icc).isProbabilityMeasure_comap ?_
  simpa [Subtype.range_coe_subtype] using ae_mem_Icc_klCounterUniformHalf

/-- Data-generating i.i.d. sample measure
`P n = Measure.pi (fun _ : Fin n ↦ klCounterCoordMeasure)`. -/
noncomputable def klCounterDGP (n : ℕ) : Measure (KlCounterSample n) :=
  Measure.pi fun _ : Fin n ↦ klCounterCoordMeasure

/-- Each `klCounterDGP n` is a probability measure. -/
instance instIsProbabilityMeasureKlCounterDGP (n : ℕ) : IsProbabilityMeasure (klCounterDGP n) := by
  dsimp [klCounterDGP]; infer_instance

/-- Observation-independent predictive model family `f n y θ x = klCounterDensity θ x` on
`KlCounterSample n`. -/
theorem isPredictiveModelFamily_klCounterDensity :
    IsPredictiveModelFamily (Yn := KlCounterSample) volume (fun _ _ ↦ klCounterDensity) :=
  IsPredictiveModelFamily.of_statModel measurable_uncurry_klCounterDensity
    klCounterDensity_nonneg integral_klCounterDensity

/-- `klCounterDensity` on `KlCounterSample n` satisfies `IsLocalHellingerLipschitz` around `0`
with constant modulus `M r = 4` on radius `ε₀ = 1`. -/
theorem klCounter_isLocalHellingerLipschitz :
    IsLocalHellingerLipschitz (Yn := KlCounterSample) volume (fun _ _ ↦ klCounterDensity) dist 0
      (1 : ℝ) (fun _ ↦ 4) :=
  IsLocalHellingerLipschitz.of_const (by norm_num) (by norm_num) fun _ _ θ _ ↦ by
    rw [Real.dist_eq, sub_zero, sq_abs]
    exact sq_hellinger_klCounterDensity_le θ

lemma likelihood_klCounterSample_eq {n : ℕ} (y : KlCounterSample n) (θ : ℝ) :
    (∏ i : Fin n, klCounterDensity θ (y i).1) =
      (1 - (min |θ| (1 / 2 : ℝ)) ^ 2) ^ n := by
  have hpt : ∀ i : Fin n, klCounterDensity θ (y i).1 = 1 - (min |θ| (1 / 2 : ℝ)) ^ 2 :=
    fun i ↦ klCounterDensity_of_mem_left θ (y i).2
  rw [Finset.prod_congr rfl fun i _ ↦ hpt i, Finset.prod_const, Finset.card_fin]

lemma integrable_klCounter_rpow_of_nonneg {n : ℕ} (y : KlCounterSample n)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    Integrable (fun θ : ℝ ↦ (∏ i : Fin n, klCounterDensity θ (y i).1) ^ τ) klCounterPrior := by
  have hmeas : Measurable fun θ : ℝ ↦ (∏ i : Fin n, klCounterDensity θ (y i).1) ^ τ := by
    refine Measurable.pow_const ?_ τ
    refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
    exact measurable_uncurry_klCounterDensity.comp (measurable_id.prodMk measurable_const)
  refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with θ
  rw [likelihood_klCounterSample_eq y θ]
  have ht_le : min |θ| (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
  have ht_nn : 0 ≤ min |θ| (1 / 2 : ℝ) := le_min (abs_nonneg θ) (by norm_num)
  have hbase_nn : 0 ≤ (1 - (min |θ| (1 / 2 : ℝ)) ^ 2) ^ n := pow_nonneg (by nlinarith) n
  have hbase_le1 : (1 - (min |θ| (1 / 2 : ℝ)) ^ 2) ^ n ≤ 1 :=
    pow_le_one₀ (by nlinarith) (by nlinarith [sq_nonneg (min |θ| (1 / 2 : ℝ))])
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hbase_nn τ)]
  exact Real.rpow_le_one hbase_nn hbase_le1 hτ

lemma powerPartition_klCounter_pos {n : ℕ} (y : KlCounterSample n)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    0 < powerPartition klCounterPrior τ (fun θ ↦ ∏ i : Fin n, klCounterDensity θ (y i).1) := by
  refine powerPartition_pos (ae_of_all _ fun θ ↦ ?_) (integrable_klCounter_rpow_of_nonneg y hτ)
  rw [likelihood_klCounterSample_eq y θ]
  have ht_le : min |θ| (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
  have ht_nn : 0 ≤ min |θ| (1 / 2 : ℝ) := le_min (abs_nonneg θ) (by norm_num)
  exact pow_pos (by nlinarith) n

lemma isProbabilityMeasure_powerPosterior_klCounter {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (y : KlCounterSample n) :
    IsProbabilityMeasure
      (powerPosterior klCounterPrior τ (fun θ ↦ ∏ i : Fin n, klCounterDensity θ (y i).1)) := by
  refine isProbabilityMeasure_powerPosterior (ae_of_all _ fun θ ↦ ?_)
    (integrable_klCounter_rpow_of_nonneg y hτ)
  rw [likelihood_klCounterSample_eq y θ]
  have ht_le : min |θ| (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
  have ht_nn : 0 ≤ min |θ| (1 / 2 : ℝ) := le_min (abs_nonneg θ) (by norm_num)
  exact pow_pos (by nlinarith) n

private lemma measurable_powerPosterior_klCounter (n : ℕ) (τ : ℝ) :
    Measurable fun y : KlCounterSample n ↦
      powerPosterior klCounterPrior τ (fun θ ↦ ∏ i : Fin n, klCounterDensity θ (y i).1) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hlik_meas : Measurable fun p : KlCounterSample n × ℝ ↦
      (∏ i : Fin n, klCounterDensity p.2 (p.1 i).1) ^ τ := by
    refine Measurable.pow_const ?_ τ
    refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
    exact measurable_uncurry_klCounterDensity.comp
      (measurable_snd.prodMk
        (measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_fst)))
  have hZ_meas : Measurable fun y : KlCounterSample n ↦
      powerPartition klCounterPrior τ (fun θ ↦ ∏ i : Fin n, klCounterDensity θ (y i).1) := by
    have hfun : (fun y : KlCounterSample n ↦
          powerPartition klCounterPrior τ (fun θ ↦ ∏ i : Fin n, klCounterDensity θ (y i).1)) =
        fun y : KlCounterSample n ↦
          ∫ θ, (∏ i : Fin n, klCounterDensity θ (y i).1) ^ τ ∂klCounterPrior := by
      ext y; exact powerPartition_def klCounterPrior τ _
    rw [hfun]
    exact (StronglyMeasurable.integral_prod_right' hlik_meas.stronglyMeasurable).measurable
  have hd_meas : Measurable fun p : KlCounterSample n × ℝ ↦ ENNReal.ofReal
      (powerDensity klCounterPrior τ (fun θ ↦ ∏ i : Fin n, klCounterDensity θ (p.1 i).1) p.2) := by
    simp only [powerDensity_apply]
    exact ((hZ_meas.comp measurable_fst).inv.mul hlik_meas).ennreal_ofReal
  have heq : (fun y : KlCounterSample n ↦
        powerPosterior klCounterPrior τ (fun θ ↦ ∏ i : Fin n, klCounterDensity θ (y i).1) s) =
      fun y : KlCounterSample n ↦ ∫⁻ θ in s, ENNReal.ofReal
        (powerDensity klCounterPrior τ (fun θ ↦ ∏ i : Fin n, klCounterDensity θ (y i).1) θ)
        ∂klCounterPrior := by
    ext y; rw [powerPosterior_apply _ _ _ hs]
  rw [heq]; exact hd_meas.lintegral_prod_right'

private lemma rpow_one_sub_sq_le_exp {n : ℕ} {τ θ : ℝ} (hτ : 0 ≤ τ)
    (hθ : θ ∈ Icc (0 : ℝ) (1 / 2 : ℝ)) :
    ((1 - θ ^ 2) ^ n) ^ τ ≤ Real.exp (-((n : ℝ) * τ * θ ^ 2)) := by
  have h1θ : 0 ≤ 1 - θ ^ 2 := by nlinarith [hθ.1, hθ.2]
  have h1_le : 1 - θ ^ 2 ≤ Real.exp (-θ ^ 2) := Real.one_sub_le_exp_neg (θ ^ 2)
  have hpow : (1 - θ ^ 2) ^ n ≤ Real.exp (-θ ^ 2) ^ n := pow_le_pow_left₀ h1θ h1_le n
  have hrpow : ((1 - θ ^ 2) ^ n) ^ τ ≤ (Real.exp (-θ ^ 2) ^ n) ^ τ :=
    Real.rpow_le_rpow (pow_nonneg h1θ n) hpow hτ
  refine hrpow.trans_eq ?_
  rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1; ring

private lemma rpow_one_sub_sq_ge_exp {n : ℕ} {τ θ : ℝ} (hτ : 0 ≤ τ)
    (hθ_le : θ ^ 2 ≤ 1 / 2) :
    Real.exp (-(2 * (n : ℝ) * τ * θ ^ 2)) ≤ ((1 - θ ^ 2) ^ n) ^ τ := by
  have h1θ_pos : 0 < 1 - θ ^ 2 := by linarith
  have hexp_le : Real.exp (-(2 * θ ^ 2)) ≤ 1 - θ ^ 2 := by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1θ_pos)
    have hdiv : (1 - θ ^ 2)⁻¹ - 1 ≤ 2 * θ ^ 2 := by
      have : (1 - θ ^ 2)⁻¹ - 1 = θ ^ 2 / (1 - θ ^ 2) := by
        field_simp [h1θ_pos.ne']; ring
      rw [this]
      exact (div_le_iff₀ h1θ_pos).mpr (by nlinarith [sq_nonneg θ])
    rw [Real.log_inv] at hlog
    have h2 : -(2 * θ ^ 2) ≤ Real.log (1 - θ ^ 2) := by linarith
    exact (Real.exp_le_exp.mpr h2).trans_eq (Real.exp_log h1θ_pos)
  have hpow : (Real.exp (-(2 * θ ^ 2))) ^ n ≤ (1 - θ ^ 2) ^ n :=
    pow_le_pow_left₀ (Real.exp_pos _).le hexp_le n
  have hrpow : ((Real.exp (-(2 * θ ^ 2))) ^ n) ^ τ ≤ ((1 - θ ^ 2) ^ n) ^ τ :=
    Real.rpow_le_rpow (pow_nonneg (Real.exp_pos _).le n) hpow hτ
  refine le_trans (le_of_eq ?_) hrpow
  rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1; ring

private lemma ae_mem_Ioc_klCounterPrior :
    ∀ᵐ θ ∂klCounterPrior, θ ∈ Ioc (0 : ℝ) (1 / 2 : ℝ) := by
  rw [ae_iff, klCounterPrior]
  change (Measure.sum fun k : ℕ ↦
      (ENNReal.ofReal (klCounterPriorMass k)) • Measure.dirac (klCounterAtom k))
      (Ioc (0 : ℝ) (1 / 2 : ℝ))ᶜ = 0
  rw [Measure.sum_apply _ measurableSet_Ioc.compl]
  have hpt : ∀ k : ℕ,
      ((ENNReal.ofReal (klCounterPriorMass k)) • Measure.dirac (klCounterAtom k))
        (Ioc (0 : ℝ) (1 / 2 : ℝ))ᶜ = 0 := fun k ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioc.compl,
      Set.indicator_of_notMem (notMem_compl_iff.mpr (klCounterAtom_mem_Ioc k)), mul_zero]
  simp_rw [hpt, tsum_zero]

lemma integral_klCounterPrior {g : ℝ → ℝ} (hg_int : Integrable g klCounterPrior) :
    ∫ θ, g θ ∂klCounterPrior = ∑' k : ℕ, klCounterPriorMass k * g (klCounterAtom k) := by
  rw [klCounterPrior] at hg_int ⊢
  rw [integral_sum_measure hg_int]
  refine tsum_congr fun k ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul]
  congr 1
  exact ENNReal.toReal_ofReal (div_nonneg (Real.exp_nonneg _) klCounterWeightSum_pos.le)

lemma exists_dyadic_pow_ge {x : ℝ} (hx : 1 ≤ x) :
    ∃ k : ℕ, x ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k < 2 * x := by
  have hnat : ∃ N : ℕ, x ≤ (2 : ℝ) ^ N := by
    obtain ⟨N, hN⟩ := exists_nat_gt x
    refine ⟨N, hN.le.trans ?_⟩
    exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  let k := Nat.find hnat
  have hk_spec : x ≤ (2 : ℝ) ^ k := Nat.find_spec hnat
  refine ⟨k, hk_spec, ?_⟩
  rcases eq_or_ne k 0 with hk0 | hk_ne
  · rw [hk0, pow_zero]; linarith
  · have hlt : (2 : ℝ) ^ (k - 1) < x :=
      not_le.mp (Nat.find_min hnat (Nat.sub_lt (Nat.pos_of_ne_zero hk_ne) zero_lt_one))
    have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk_ne)]
    linarith

private lemma klCounter_powerPosterior_tail_eq_zero {n : ℕ} {τ : ℝ} (hτ_pos : 0 < τ)
    (y : KlCounterSample n) {r : ℝ} (hr : 1 / 2 ≤ r) :
    (powerPosterior klCounterPrior τ (fun θ ↦ ∏ i : Fin n, klCounterDensity θ (y i).1)).real
        (paramBall (dist : ℝ → ℝ → ℝ) 0 r)ᶜ = 0 := by
  let lik : ℝ → ℝ := fun θ ↦ ∏ i : Fin n, klCounterDensity θ (y i).1
  have hlik_int := integrable_klCounter_rpow_of_nonneg y hτ_pos.le
  have hlik_nn : 0 ≤ᵐ[klCounterPrior] lik := ae_of_all _ fun θ ↦
    Finset.prod_nonneg fun i _ ↦ klCounterDensity_nonneg θ (y i).1
  have hAc_meas : MeasurableSet (paramBall (dist : ℝ → ℝ → ℝ) 0 r)ᶜ :=
    (measurableSet_paramBall (measurable_id.dist measurable_const) r).compl
  rw [powerPosterior_real_apply hAc_meas hlik_nn hlik_int]
  have hnum0 : ∫ θ in (paramBall (dist : ℝ → ℝ → ℝ) 0 r)ᶜ, lik θ ^ τ ∂klCounterPrior = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [ae_mem_Ioc_klCounterPrior] with θ hθ hθ_out
    exfalso
    have hnot : ¬ dist θ 0 ≤ r := by simpa [mem_compl_iff, mem_paramBall_iff] using hθ_out
    rw [Real.dist_eq, sub_zero, abs_of_pos hθ.1] at hnot
    linarith [hθ.2]
  rw [hnum0, zero_div]

private lemma klCounter_powerPosterior_tail_le {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ_pos : 0 < τ)
    (y : KlCounterSample n) {r : ℝ} (hr_pos : 0 < r) :
    (powerPosterior klCounterPrior τ (fun θ ↦ ∏ i : Fin n, klCounterDensity θ (y i).1)).real
        (paramBall (dist : ℝ → ℝ → ℝ) 0 r)ᶜ ≤
      klCounterWeightSum *
        Real.exp ((4 + τ / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) - (n : ℝ) * τ * r ^ 2) := by
  by_cases hr_half : 1 / 2 ≤ r
  · rw [klCounter_powerPosterior_tail_eq_zero hτ_pos y hr_half]
    exact mul_nonneg klCounterWeightSum_pos.le (Real.exp_nonneg _)
  · let lik : ℝ → ℝ := fun θ ↦ ∏ i : Fin n, klCounterDensity θ (y i).1
    have hlik_int := integrable_klCounter_rpow_of_nonneg y hτ_pos.le
    have hlik_nn : 0 ≤ᵐ[klCounterPrior] lik := ae_of_all _ fun θ ↦
      Finset.prod_nonneg fun i _ ↦ klCounterDensity_nonneg θ (y i).1
    have hAc_meas : MeasurableSet (paramBall (dist : ℝ → ℝ → ℝ) 0 r)ᶜ :=
      (measurableSet_paramBall (measurable_id.dist measurable_const) r).compl
    rw [powerPosterior_real_apply hAc_meas hlik_nn hlik_int]
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn14 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    obtain ⟨k, hk_ge, hk_lt⟩ := exists_dyadic_pow_ge hn14
    have hZ_lb : klCounterPriorMass k *
        Real.exp (-((τ / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))) ≤
        powerPartition klCounterPrior τ lik := by
      rw [powerPartition_def, integral_klCounterPrior hlik_int]
      have hterm : klCounterPriorMass k * (lik (klCounterAtom k)) ^ τ ≤
          ∑' j : ℕ, klCounterPriorMass j * (lik (klCounterAtom j)) ^ τ := by
        have hsum_bd :
            Summable (fun j : ℕ ↦ klCounterPriorMass j * (lik (klCounterAtom j)) ^ τ) := by
          refine (summable_klCounterWeight.div_const klCounterWeightSum).of_norm_bounded_eventually
            (Eventually.of_forall fun j ↦ ?_)
          have hm := klCounterAtom_mem_Ioc j
          have hlik_eq : lik (klCounterAtom j) = (1 - (klCounterAtom j) ^ 2) ^ n := by
            dsimp [lik]; rw [likelihood_klCounterSample_eq y, abs_of_pos hm.1, min_eq_left hm.2]
          have hle1 : (lik (klCounterAtom j)) ^ τ ≤ 1 := by
            rw [hlik_eq]
            have h01 : 0 ≤ (1 - klCounterAtom j ^ 2) ^ n :=
              pow_nonneg (by nlinarith [hm.1, hm.2]) n
            have h11 : (1 - klCounterAtom j ^ 2) ^ n ≤ 1 :=
              pow_le_one₀ (by nlinarith [hm.1, hm.2]) (by nlinarith [sq_nonneg (klCounterAtom j)])
            exact Real.rpow_le_one h01 h11 hτ_pos.le
          have hnn : 0 ≤ (lik (klCounterAtom j)) ^ τ := Real.rpow_nonneg
            (Finset.prod_nonneg fun _ _ ↦ klCounterDensity_nonneg _ _) τ
          have hpm_nn : 0 ≤ klCounterPriorMass j :=
            div_nonneg (Real.exp_nonneg _) klCounterWeightSum_pos.le
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpm_nn, abs_of_nonneg hnn]
          change klCounterPriorMass j * lik (klCounterAtom j) ^ τ ≤
            klCounterWeight j / klCounterWeightSum
          exact mul_le_of_le_one_right hpm_nn hle1
        exact hsum_bd.le_tsum k fun j _ ↦
          mul_nonneg (div_nonneg (Real.exp_nonneg _) klCounterWeightSum_pos.le)
            (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ klCounterDensity_nonneg _ _) τ)
      refine le_trans ?_ hterm
      refine mul_le_mul_of_nonneg_left ?_
        (div_nonneg (Real.exp_nonneg _) klCounterWeightSum_pos.le)
      have hm := klCounterAtom_mem_Ioc k
      have hlik_eq : lik (klCounterAtom k) = (1 - klCounterAtom k ^ 2) ^ n := by
        dsimp [lik]; rw [likelihood_klCounterSample_eq y, abs_of_pos hm.1, min_eq_left hm.2]
      rw [hlik_eq]
      have hak_le : klCounterAtom k ≤ (2 : ℝ)⁻¹ * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
        dsimp [klCounterAtom]
        rw [one_div, inv_pow, pow_succ', mul_inv]
        have hinv : ((2 : ℝ) ^ k)⁻¹ ≤ ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ :=
          (inv_le_inv₀ (by positivity) (by positivity)).mpr hk_ge
        rw [Real.rpow_neg hn_pos.le]
        nlinarith
      have hak_sq : klCounterAtom k ^ 2 ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have h1 := pow_le_pow_left₀ hm.1.le hak_le 2
        refine h1.trans_eq ?_
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul hn_pos.le]
        norm_num
      have hak_sq_half : klCounterAtom k ^ 2 ≤ 1 / 2 := by nlinarith [hm.1, hm.2]
      refine le_trans ?_ (rpow_one_sub_sq_ge_exp hτ_pos.le hak_sq_half)
      refine Real.exp_le_exp.mpr ?_
      have hn_mul : (n : ℝ) * klCounterAtom k ^ 2 ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        calc (n : ℝ) * klCounterAtom k ^ 2
            ≤ (n : ℝ) * ((1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hak_sq hn_pos.le
          _ = (1 / 4 : ℝ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
              rw [Real.rpow_one]; ring
          _ = (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_add hn_pos]; congr 1; norm_num
      nlinarith
    have hk_weight_lb : Real.exp (-(4 * (n : ℝ) ^ (1 / 2 : ℝ))) ≤ klCounterWeight k := by
      dsimp [klCounterWeight]
      refine Real.exp_le_exp.mpr ?_
      have h4k : (4 : ℝ) ^ k ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have h2k_sq : ((2 : ℝ) ^ k) ^ 2 ≤ (2 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hk_lt.le 2
        have h4eq : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
          rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
        have hnsq : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
        rw [h4eq]; nlinarith [hnsq]
      linarith
    have hZ_lb2 : (klCounterWeightSum)⁻¹ * Real.exp (-((4 + τ / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))) ≤
        powerPartition klCounterPrior τ lik := by
      have h1 : klCounterWeightSum⁻¹ *
            Real.exp (-((4 + τ / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))) =
          (klCounterWeightSum⁻¹ * Real.exp (-(4 * (n : ℝ) ^ (1 / 2 : ℝ)))) *
            Real.exp (-((τ / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [h1]
      have h2 : klCounterWeightSum⁻¹ * Real.exp (-(4 * (n : ℝ) ^ (1 / 2 : ℝ))) ≤
          klCounterPriorMass k := by
        have hk_w : klCounterWeightSum⁻¹ * Real.exp (-(4 * (n : ℝ) ^ (1 / 2 : ℝ))) ≤
            klCounterWeightSum⁻¹ * klCounterWeight k :=
          mul_le_mul_of_nonneg_left hk_weight_lb (inv_nonneg.mpr klCounterWeightSum_pos.le)
        refine hk_w.trans_eq ?_
        dsimp [klCounterPriorMass]; ring
      exact (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)).trans hZ_lb
    have hnum_ub : ∫ θ in (paramBall (dist : ℝ → ℝ → ℝ) 0 r)ᶜ, lik θ ^ τ ∂klCounterPrior ≤
        Real.exp (-((n : ℝ) * τ * r ^ 2)) := by
      have hpt : ∀ᵐ θ ∂klCounterPrior.restrict (paramBall (dist : ℝ → ℝ → ℝ) 0 r)ᶜ,
          lik θ ^ τ ≤ Real.exp (-((n : ℝ) * τ * r ^ 2)) := by
        filter_upwards [ae_restrict_mem hAc_meas,
          ae_restrict_of_ae ae_mem_Ioc_klCounterPrior] with θ hθ_out hθ_Ioc
        have hnot : ¬ dist θ 0 ≤ r := by simpa [mem_compl_iff, mem_paramBall_iff] using hθ_out
        rw [Real.dist_eq, sub_zero, abs_of_pos hθ_Ioc.1, not_le] at hnot
        have hθ_Icc : θ ∈ Icc (0 : ℝ) (1 / 2 : ℝ) := ⟨hθ_Ioc.1.le, hθ_Ioc.2⟩
        have hlik_eq : lik θ = (1 - θ ^ 2) ^ n := by
          dsimp [lik]; rw [likelihood_klCounterSample_eq y θ, abs_of_pos hθ_Ioc.1,
            min_eq_left hθ_Ioc.2]
        rw [hlik_eq]
        refine (rpow_one_sub_sq_le_exp hτ_pos.le hθ_Icc).trans (Real.exp_le_exp.mpr ?_)
        have hsq : r ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ hr_pos.le hnot.le 2
        have hmul : (n : ℝ) * τ * r ^ 2 ≤ (n : ℝ) * τ * θ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        linarith
      have hset : ∫ θ in (paramBall (dist : ℝ → ℝ → ℝ) 0 r)ᶜ, lik θ ^ τ ∂klCounterPrior ≤
          klCounterPrior.real (paramBall (dist : ℝ → ℝ → ℝ) 0 r)ᶜ *
            Real.exp (-((n : ℝ) * τ * r ^ 2)) := by
        calc ∫ θ in (paramBall (dist : ℝ → ℝ → ℝ) 0 r)ᶜ, lik θ ^ τ ∂klCounterPrior
            ≤ ∫ _ in (paramBall (dist : ℝ → ℝ → ℝ) 0 r)ᶜ,
                Real.exp (-((n : ℝ) * τ * r ^ 2)) ∂klCounterPrior :=
              integral_mono_ae hlik_int.integrableOn (integrable_const _) hpt
          _ = klCounterPrior.real (paramBall (dist : ℝ → ℝ → ℝ) 0 r)ᶜ *
                Real.exp (-((n : ℝ) * τ * r ^ 2)) := by rw [setIntegral_const, smul_eq_mul]
      have hprob_le1 : klCounterPrior.real (paramBall (dist : ℝ → ℝ → ℝ) 0 r)ᶜ ≤ 1 := by simp
      calc ∫ θ in (paramBall (dist : ℝ → ℝ → ℝ) 0 r)ᶜ, lik θ ^ τ ∂klCounterPrior
          ≤ klCounterPrior.real (paramBall (dist : ℝ → ℝ → ℝ) 0 r)ᶜ *
              Real.exp (-((n : ℝ) * τ * r ^ 2)) := hset
        _ ≤ 1 * Real.exp (-((n : ℝ) * τ * r ^ 2)) :=
              mul_le_mul_of_nonneg_right hprob_le1 (Real.exp_nonneg _)
        _ = Real.exp (-((n : ℝ) * τ * r ^ 2)) := one_mul _
    have hZ_lb2_pos : 0 < klCounterWeightSum⁻¹ *
        Real.exp (-((4 + τ / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))) := by
      have := klCounterWeightSum_pos; positivity
    calc (∫ θ in (paramBall (dist : ℝ → ℝ → ℝ) 0 r)ᶜ, lik θ ^ τ ∂klCounterPrior) /
          powerPartition klCounterPrior τ lik
        ≤ Real.exp (-((n : ℝ) * τ * r ^ 2)) /
            (klCounterWeightSum⁻¹ * Real.exp (-((4 + τ / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)))) :=
          div_le_div₀ (Real.exp_nonneg _) hnum_ub hZ_lb2_pos hZ_lb2
      _ = klCounterWeightSum *
            Real.exp ((4 + τ / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) - (n : ℝ) * τ * r ^ 2) := by
          rw [div_eq_mul_inv, mul_inv, inv_inv, Real.exp_neg, Real.exp_neg, inv_inv, Real.exp_sub]
          ring

/-- Piecewise concentration rate equal to `1` for `n < N₀` (so `K₀ * ε_n = 1 / 2` and the tail
outside `(0, 1 / 2]` vanishes identically) and `n ^ (-1 / 6)` for `n ≥ N₀`. -/
noncomputable def klCounterEps (N₀ n : ℕ) : ℝ :=
  if n < N₀ then 1 else ((max n 1 : ℕ) : ℝ) ^ (-(1 / 6 : ℝ))

private lemma klCounter_tail_const_threshold {τMin τMax : ℝ} (hτMin : 0 < τMin)
    (_hτ_le : τMin ≤ τMax) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {n : ℕ}, N₀ ≤ n → ∀ {τ : ℝ}, τ ∈ Icc τMin τMax →
      klCounterWeightSum * Real.exp ((4 + τ / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) ≤
        Real.exp ((1 / 8 : ℝ) * τ * (n : ℝ) ^ (2 / 3 : ℝ)) := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hdiff : Tendsto (fun n : ℕ ↦
      (4 + τMax / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) - (1 / 8 : ℝ) * τMin * (n : ℝ) ^ (2 / 3 : ℝ))
      atTop atBot := by
    have hcongr : (fun n : ℕ ↦
        (4 + τMax / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) -
          (1 / 8 : ℝ) * τMin * (n : ℝ) ^ (2 / 3 : ℝ)) =ᶠ[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (2 / 3 : ℝ) *
          ((4 + τMax / 2 : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ)) - (1 / 8 : ℝ) * τMin) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have hexp_eq : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ)) = (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      calc (4 + τMax / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) -
            (1 / 8 : ℝ) * τMin * (n : ℝ) ^ (2 / 3 : ℝ)
          = (4 + τMax / 2 : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ))) -
              (1 / 8 : ℝ) * τMin * (n : ℝ) ^ (2 / 3 : ℝ) := by rw [hexp_eq]
        _ = (n : ℝ) ^ (2 / 3 : ℝ) *
              ((4 + τMax / 2 : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ)) - (1 / 8 : ℝ) * τMin) := by ring
    refine Tendsto.congr' hcongr.symm ?_
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hnat
    have h2 : Tendsto (fun n : ℕ ↦
        (4 + τMax / 2 : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ)) - (1 / 8 : ℝ) * τMin)
        atTop (nhds (-((1 / 8 : ℝ) * τMin))) := by
      have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 6 : ℝ))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hnat
      simpa using (h0.const_mul (4 + τMax / 2 : ℝ)).sub_const ((1 / 8 : ℝ) * τMin)
    exact Tendsto.atTop_mul_neg (by linarith : -((1 / 8 : ℝ) * τMin) < 0) h1 h2
  have hexp0 : Tendsto (fun n : ℕ ↦ klCounterWeightSum *
      Real.exp ((4 + τMax / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) -
        (1 / 8 : ℝ) * τMin * (n : ℝ) ^ (2 / 3 : ℝ))) atTop (nhds 0) := by
    simpa using (tendsto_exp_atBot.comp hdiff).const_mul klCounterWeightSum
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hexp0.eventually (ge_mem_nhds zero_lt_one))
  refine ⟨max N₀ 1, le_max_right _ _, fun {n} hn {τ} hτ ↦ ?_⟩
  have hn_N₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hle1 : klCounterWeightSum * Real.exp ((4 + τ / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) -
      (1 / 8 : ℝ) * τ * (n : ℝ) ^ (2 / 3 : ℝ)) ≤ 1 := by
    have hle_max := hN₀ n hn_N₀
    refine le_trans ?_ hle_max
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) klCounterWeightSum_pos.le
    have h12 : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by positivity
    have h23 : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
    nlinarith [hτ.1, hτ.2]
  rw [Real.exp_sub] at hle1
  have hexp_pos : 0 < Real.exp ((1 / 8 : ℝ) * τ * (n : ℝ) ^ (2 / 3 : ℝ)) := Real.exp_pos _
  rw [mul_div_assoc', div_le_one hexp_pos] at hle1
  exact hle1

/-- There exists a positive sequence `ε n → 0` with `n * ε n ^ 2 / 4 → ∞` such that
`klCounterDensity` (with `klCounterPrior` and plug-in `0`) satisfies `HasPosteriorConcentration`
on `[τMin, τMax]` with `ε₀ = 1`, `M r = 4`, and `C = 1 / 8`. -/
theorem klCounter_hasPosteriorConcentration {τMin τMax : ℝ} (hτMin : 0 < τMin)
    (hτ_le : τMin ≤ τMax) :
    ∃ ε : ℕ → ℝ,
      HasPosteriorConcentration (fun n : ℕ ↦ klCounterDGP n)
        (fun n τ (y : KlCounterSample n) ↦ powerPosterior klCounterPrior τ
          (fun θ ↦ ∏ i : Fin n, klCounterDensity θ (y i).1))
        (fun _ _ ↦ 0) dist 0 τMin τMax (1 : ℝ) (fun _ ↦ 4) (1 / 8 : ℝ) ε (fun _ ↦ 0) := by
  obtain ⟨N₀, hN₀_ge1, hN₀⟩ := klCounter_tail_const_threshold hτMin hτ_le
  let ε : ℕ → ℝ := klCounterEps N₀
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨ε,
    { τMin_pos := hτMin
      τMin_le_τMax := hτ_le
      C_pos := by norm_num
      measurable_dist := measurable_id.dist measurable_const
      measurable_posterior := fun {n} _ {τ} _ ↦ measurable_powerPosterior_klCounter n τ
      isProbabilityMeasure_posterior := fun {n} _ {τ} hτ y ↦
        isProbabilityMeasure_powerPosterior_klCounter (lt_of_lt_of_le hτMin hτ.1).le y
      measurable_estimator_dist := fun {n} _ ↦ measurable_const
      ε_pos := fun n ↦ by
        dsimp [ε, klCounterEps]; split_ifs
        · exact zero_lt_one
        · exact Real.rpow_pos_of_pos
            (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right n 1))) _
      tendsto_ε := by
        have hmax : Tendsto (fun n : ℕ ↦ ((max n 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp
            (tendsto_atTop_mono (fun n ↦ le_max_left n 1) tendsto_id)
        have htail : Tendsto (fun n : ℕ ↦ ((max n 1 : ℕ) : ℝ) ^ (-(1 / 6 : ℝ)))
            atTop (nhds 0) :=
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hmax
        refine htail.congr' ?_
        filter_upwards [eventually_ge_atTop N₀] with n hn
        dsimp [ε, klCounterEps]; rw [ite_eq_right (not_lt.mpr hn)]
      tendsto_effective_rate := by
        have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        have hcongr : (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2 / 4) =ᶠ[atTop]
            fun n : ℕ ↦ (1 / 4 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
          filter_upwards [eventually_ge_atTop N₀] with n hn
          have hn_1 : 1 ≤ n := hN₀_ge1.trans hn
          have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_1
          dsimp [ε, klCounterEps]
          rw [ite_eq_right (not_lt.mpr hn), max_eq_left hn_1,
            ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 6 : ℝ))) 2, ← Real.rpow_mul hn_pos.le]
          conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]
          rw [show (1 : ℝ) + -(1 / 6 : ℝ) * ((2 : ℕ) : ℝ) = 2 / 3 by norm_num]; ring
        refine Tendsto.congr' hcongr.symm ?_
        exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hnat).const_mul_atTop
          (by norm_num)
      M_ε_pos := fun {n} _ ↦ by norm_num
      rescaled_ε_le := fun {n} _ ↦ by
        have hle1 : ε n ≤ 1 := by
          dsimp [ε, klCounterEps]; split_ifs
          · exact le_rfl
          · exact Real.rpow_le_one_of_one_le_of_nonpos
              (by exact_mod_cast le_max_right n 1) (by norm_num)
        rw [hsqrt4]; linarith
      M_rescaled_ε_le := fun {n} _ ↦ le_rfl
      posterior_tail := by
        refine ⟨(1 : ℝ) / 2, by norm_num, fun {n} _ ↦ ?_, fun {n} hn {τ} hτ {K} hK ↦ ?_⟩
        · rw [hsqrt4, one_div]
        have hτ_pos : 0 < τ := lt_of_lt_of_le hτMin hτ.1
        have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) hK
        have hε_pos : 0 < ε n := by
          dsimp [ε, klCounterEps]; split_ifs
          · exact zero_lt_one
          · exact Real.rpow_pos_of_pos
              (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right n 1))) _
        have hsub : 1 - Real.exp (-(1 / 8 : ℝ) * (n : ℝ) * τ * ε n ^ 2 * K ^ 2) ≤ 1 := by
          linarith [Real.exp_pos (-(1 / 8 : ℝ) * (n : ℝ) * τ * ε n ^ 2 * K ^ 2)]
        have hall : {y : KlCounterSample n |
            (powerPosterior klCounterPrior τ
              (fun θ ↦ ∏ i : Fin n, klCounterDensity θ (y i).1)).real
              (paramBall dist 0 (K * ε n))ᶜ ≤
            Real.exp (-(1 / 8 : ℝ) * (n : ℝ) * τ * ε n ^ 2 * K ^ 2)} = Set.univ := by
          refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
          change (powerPosterior klCounterPrior τ
              (fun θ ↦ ∏ i : Fin n, klCounterDensity θ (y i).1)).real
              (paramBall dist 0 (K * ε n))ᶜ ≤
            Real.exp (-(1 / 8 : ℝ) * (n : ℝ) * τ * ε n ^ 2 * K ^ 2)
          by_cases hn_lt : n < N₀
          · have hε_eq1 : ε n = 1 := by dsimp [ε, klCounterEps]; rw [ite_eq_left hn_lt]
            have hr_ge_half : (1 / 2 : ℝ) ≤ K * ε n := by rw [hε_eq1, mul_one]; exact hK
            rw [klCounter_powerPosterior_tail_eq_zero hτ_pos y hr_ge_half]
            exact Real.exp_nonneg _
          · have hn_ge : N₀ ≤ n := not_lt.mp hn_lt
            have hn_1 : 1 ≤ n := hN₀_ge1.trans hn_ge
            have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_1
            have hε_eq : ε n = (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
              dsimp [ε, klCounterEps]; rw [ite_eq_right hn_lt, max_eq_left hn_1]
            have hnε2 : (n : ℝ) * ε n ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
              rw [hε_eq, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 6 : ℝ))) 2,
                ← Real.rpow_mul hn_pos.le]
              conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
              rw [← Real.rpow_add hn_pos]; congr 1; norm_num
            have htail_le := klCounter_powerPosterior_tail_le hn hτ_pos y (mul_pos hK_pos hε_pos)
            refine htail_le.trans ?_
            have hpre := hN₀ hn_ge hτ
            have hexp_split :
                klCounterWeightSum *
                  Real.exp ((4 + τ / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) -
                    (n : ℝ) * τ * (K * ε n) ^ 2) =
                (klCounterWeightSum * Real.exp ((4 + τ / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))) *
                  Real.exp (-((n : ℝ) * τ * K ^ 2 * ε n ^ 2)) := by
              rw [mul_pow, Real.exp_sub, Real.exp_neg,
                show (n : ℝ) * τ * (K ^ 2 * ε n ^ 2) = (n : ℝ) * τ * K ^ 2 * ε n ^ 2 by ring]
              ring
            rw [hexp_split]
            have h1 := mul_le_mul_of_nonneg_right hpre
              (Real.exp_nonneg (-((n : ℝ) * τ * K ^ 2 * ε n ^ 2)))
            refine h1.trans ?_
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            rw [show (n : ℝ) * τ * K ^ 2 * ε n ^ 2 = ((n : ℝ) * ε n ^ 2) * τ * K ^ 2 by ring,
              show -(1 / 8 : ℝ) * (n : ℝ) * τ * ε n ^ 2 * K ^ 2 =
                -(1 / 8 : ℝ) * ((n : ℝ) * ε n ^ 2) * τ * K ^ 2 by ring,
              hnε2]
            have hkey : (1 / 8 : ℝ) * K ^ 2 ≤ K ^ 2 - 1 / 8 := by
              linarith [sq_nonneg K, (show (1 / 4 : ℝ) ≤ K ^ 2 by nlinarith)]
            have hnn : 0 ≤ τ * (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
            have hmul := mul_le_mul_of_nonneg_left hkey hnn
            linarith
        rw [hall, probReal_univ]
        exact hsub
      ν_nonneg := fun _ ↦ le_rfl
      tendsto_ν := tendsto_const_nhds
      M_ν_pos := fun {n} _ ↦ by norm_num
      rescaled_ν_le := fun {n} _ ↦ by rw [zero_div]; exact zero_le_one
      M_rescaled_ν_le := fun {n} _ ↦ le_rfl
      plugin_bound := fun {n} _ ↦ by
        have hset : {y : KlCounterSample n | dist (0 : ℝ) 0 ≤ 0 / √4} = Set.univ := by
          ext y; simp
        rw [hset, probReal_univ]; norm_num }⟩

end Discrepancy2Model

end Papers.arxiv_2408_08806
