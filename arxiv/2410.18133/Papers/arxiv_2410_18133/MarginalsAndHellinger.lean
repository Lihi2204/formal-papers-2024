module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Lanoiselée, Gianni Pagnini, Agnieszka
   Wyłomańska, "Super-resolved anomalous diffusion: deciphering the joint distribution of
   anomalous exponent and diffusion coefficient", arXiv:2410.18133 (v4),
   https://arxiv.org/abs/2410.18133, DOI: https://doi.org/10.1103/y5pn-5ynd. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18133.Basic
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Gaussian Marginals (Scaled-Shifted Beta & Pearson Type IV) and Corrected Hellinger Distance

Formalizes Annex Sections V and VI of the paper:
1. The scaled-shifted Beta distribution for `α̂` on `[α_min, α_max]` and its method-of-moments
   parametrization `(a, b) = (φ μ, φ (1 - μ))` matching arbitrary mean and variance.
2. The Pearson type IV distribution for `Ŷ` and its exact satisfaction of the Pearson
   differential equation
   `p'(x) / p(x) + ((x - μ) - a + b₁ / b₂) / (b₂ (x - μ)² + b₁ (x - μ) + b₀) = 0`.
3. The continuous Hellinger distance `H(d₁, d₂)` between probability densities, its bridge to
   `InformationTheory.hellingerSq`, and the finite-sample corrected Hellinger distance `H_corr`.

## Main declarations

- `scaledShiftedBetaPDF` and `scaledShiftedBetaPDF_eq_betaPDFReal`: scaled-shifted Beta density on
  `(α_min, α_max)` and its reduction to `ProbabilityTheory.betaPDFReal`.
- `betaMomMu`, `betaMomPhi`, `betaMomShapeA`, `betaMomShapeB`, and
  `betaMom_mean_and_variance_identities`: method-of-moments Beta parameters and exact mean and
  variance matching identities.
- `pearsonTypeIVScale`, `pearsonTypeIVShapeM`, `pearsonTypeIVSkewNu`, and
  `pearsonTypeIVUnnormPDF`: Pearson type IV parameters and unnormalized density.
- `pearsonTypeIVUnnormPDF_pos`, `hasDerivAt_pearsonTypeIVUnnormPDF`, and
  `pearsonTypeIVUnnormPDF_ode_sign_counterexample`: positivity, exact solution of the Pearson
  differential equation, and sign counterexample for line 804 of the source.
- `densityHellingerDist` and `correctedHellingerDist`: continuous Hellinger distance and
  finite-sample corrected Hellinger distance.
- `densityHellingerDist_sq_eq_hellingerSq`, `densityHellingerDist_le_sqrt_two`, and
  `expectation_correctedHellingerDist_eq_zero`: exact bridge to `InformationTheory.hellingerSq`,
  `√2` upper bound, and finite-sample unbiasedness.

## Source correspondence

- `scaledShiftedBetaPDF`, `betaMomMu`, `betaMomPhi`, `betaMomShapeA`, `betaMomShapeB`: Annex
  Section V.A (`Annex:sec:beta_pdf_for_exponent_pdf`, lines 774–785 of
  `main_arXiv_Final_2col.tex`).
- `pearsonTypeIVUnnormPDF`, `hasDerivAt_pearsonTypeIVUnnormPDF`: Annex Section V.B
  (`Annex:sec:Pearson_pdf_for_Y_pdf`, lines 802–812).
- `densityHellingerDist`, `correctedHellingerDist`: Annex Section VI.A (`Hellinger`, `Hellinger1`,
  `Hellinger_corrected`, lines 817–837).
-/

namespace Papers.arxiv_2410_18133

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

public section

/-- Scaled-shifted Beta probability density function on `(aMin, aMax)` with shape parameters
`a, b > 0`:
`((x - aMin) ^ (a - 1) * (aMax - x) ^ (b - 1)) / (beta a b * (aMax - aMin) ^ (a + b - 1))`
for `aMin < x < aMax`, and `0` otherwise. -/
noncomputable def scaledShiftedBetaPDF (aMin aMax a b x : ℝ) : ℝ :=
  if aMin < x ∧ x < aMax then
    ((x - aMin) ^ (a - 1) * (aMax - x) ^ (b - 1)) /
      (beta a b * (aMax - aMin) ^ (a + b - 1))
  else
    0

/-- Unfolding lemma for `scaledShiftedBetaPDF` inside `(aMin, aMax)`. -/
theorem scaledShiftedBetaPDF_of_mem_Ioo {aMin aMax a b x : ℝ}
    (hx1 : aMin < x) (hx2 : x < aMax) :
    scaledShiftedBetaPDF aMin aMax a b x =
      ((x - aMin) ^ (a - 1) * (aMax - x) ^ (b - 1)) /
        (beta a b * (aMax - aMin) ^ (a + b - 1)) := by
  unfold scaledShiftedBetaPDF
  simp [hx1, hx2]

/-- `scaledShiftedBetaPDF` vanishes outside `(aMin, aMax)`. -/
theorem scaledShiftedBetaPDF_of_not_mem_Ioo {aMin aMax a b x : ℝ}
    (hx : ¬ (aMin < x ∧ x < aMax)) :
    scaledShiftedBetaPDF aMin aMax a b x = 0 := by
  unfold scaledShiftedBetaPDF
  simp [hx]

/-- `scaledShiftedBetaPDF` is nonnegative whenever `0 < a` and `0 < b`. -/
theorem scaledShiftedBetaPDF_nonneg {aMin aMax a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    0 ≤ scaledShiftedBetaPDF aMin aMax a b x := by
  by_cases hx : aMin < x ∧ x < aMax
  · rw [scaledShiftedBetaPDF_of_mem_Ioo hx.1 hx.2]
    have hlen : 0 < aMax - aMin := by linarith
    refine div_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (by linarith) _)) ?_
    exact mul_nonneg (beta_pos ha hb).le (Real.rpow_nonneg hlen.le _)
  · rw [scaledShiftedBetaPDF_of_not_mem_Ioo hx]

/-- Relation between `scaledShiftedBetaPDF` and the standard `betaPDFReal` on `(0, 1)`. -/
theorem scaledShiftedBetaPDF_eq_betaPDFReal {aMin aMax a b x : ℝ}
    (hlen : 0 < aMax - aMin) :
    scaledShiftedBetaPDF aMin aMax a b x =
      (aMax - aMin)⁻¹ * betaPDFReal a b ((x - aMin) / (aMax - aMin)) := by
  by_cases hx : aMin < x ∧ x < aMax
  · have hu1 : 0 < (x - aMin) / (aMax - aMin) := div_pos (by linarith) hlen
    have hu2 : (x - aMin) / (aMax - aMin) < 1 := (div_lt_one hlen).mpr (by linarith)
    rw [scaledShiftedBetaPDF_of_mem_Ioo hx.1 hx.2]
    unfold betaPDFReal
    simp only [hu1, hu2, and_self, ↓reduceIte]
    have h1u : 1 - (x - aMin) / (aMax - aMin) = (aMax - x) / (aMax - aMin) := by
      field_simp [hlen.ne']
      ring
    rw [h1u, Real.div_rpow (by linarith) hlen.le, Real.div_rpow (by linarith) hlen.le]
    have hpow : (aMax - aMin) ^ (a + b - 1) =
        (aMax - aMin) * ((aMax - aMin) ^ (a - 1) * (aMax - aMin) ^ (b - 1)) := by
      have hexp : a + b - 1 = 1 + ((a - 1) + (b - 1)) := by ring
      rw [hexp, Real.rpow_add hlen, Real.rpow_one, Real.rpow_add hlen]
    rw [hpow]
    field_simp [hlen.ne', (Real.rpow_pos_of_pos hlen _).ne']
  · have hu : ¬ (0 < (x - aMin) / (aMax - aMin) ∧ (x - aMin) / (aMax - aMin) < 1) := by
      intro h
      apply hx
      refine ⟨?_, ?_⟩
      · have := (div_pos_iff_of_pos_right hlen).mp h.1
        linarith
      · have := (div_lt_one hlen).mp h.2
        linarith
    rw [scaledShiftedBetaPDF_of_not_mem_Ioo hx]
    unfold betaPDFReal
    simp [hu]

/-- Normalized location parameter `μ = (⟨α̂⟩ - α_min) / (α_max - α_min)`. -/
noncomputable def betaMomMu (aMin aMax meanAlpha : ℝ) : ℝ :=
  (meanAlpha - aMin) / (aMax - aMin)

/-- Unfolding lemma for `betaMomMu`. -/
theorem betaMomMu_def (aMin aMax meanAlpha : ℝ) :
    betaMomMu aMin aMax meanAlpha = (meanAlpha - aMin) / (aMax - aMin) := by
  unfold betaMomMu; rfl

/-- Concentration parameter `φ = (α_max - α_min)² * (μ (1 - μ) / var(α̂)) - 1`. -/
noncomputable def betaMomPhi (aMin aMax meanAlpha varAlpha : ℝ) : ℝ :=
  let μ := betaMomMu aMin aMax meanAlpha
  (aMax - aMin) ^ 2 * (μ * (1 - μ) / varAlpha) - 1

/-- Unfolding lemma for `betaMomPhi`. -/
theorem betaMomPhi_def (aMin aMax meanAlpha varAlpha : ℝ) :
    betaMomPhi aMin aMax meanAlpha varAlpha =
      (aMax - aMin) ^ 2 *
        (betaMomMu aMin aMax meanAlpha * (1 - betaMomMu aMin aMax meanAlpha) / varAlpha) - 1 := by
  unfold betaMomPhi; rfl

/-- Method-of-moments Beta shape parameter `a = φ μ`. -/
noncomputable def betaMomShapeA (aMin aMax meanAlpha varAlpha : ℝ) : ℝ :=
  betaMomPhi aMin aMax meanAlpha varAlpha * betaMomMu aMin aMax meanAlpha

/-- Unfolding lemma for `betaMomShapeA`. -/
theorem betaMomShapeA_def (aMin aMax meanAlpha varAlpha : ℝ) :
    betaMomShapeA aMin aMax meanAlpha varAlpha =
      betaMomPhi aMin aMax meanAlpha varAlpha * betaMomMu aMin aMax meanAlpha := by
  unfold betaMomShapeA; rfl

/-- Method-of-moments Beta shape parameter `b = φ (1 - μ)`. -/
noncomputable def betaMomShapeB (aMin aMax meanAlpha varAlpha : ℝ) : ℝ :=
  betaMomPhi aMin aMax meanAlpha varAlpha * (1 - betaMomMu aMin aMax meanAlpha)

/-- Unfolding lemma for `betaMomShapeB`. -/
theorem betaMomShapeB_def (aMin aMax meanAlpha varAlpha : ℝ) :
    betaMomShapeB aMin aMax meanAlpha varAlpha =
      betaMomPhi aMin aMax meanAlpha varAlpha * (1 - betaMomMu aMin aMax meanAlpha) := by
  unfold betaMomShapeB; rfl

/-- Exact algebraic mean and variance identities for the method-of-moments Beta parameters:
`aMin + (aMax - aMin) * (a / (a + b)) = meanAlpha` and
`(aMax - aMin)² * (a * b / ((a + b)² * (a + b + 1))) = varAlpha`. -/
theorem betaMom_mean_and_variance_identities
    {aMin aMax meanAlpha varAlpha : ℝ}
    (hlen : aMax - aMin ≠ 0) (hvar : varAlpha ≠ 0)
    (hphi : betaMomPhi aMin aMax meanAlpha varAlpha ≠ 0)
    (hphi1 : betaMomPhi aMin aMax meanAlpha varAlpha + 1 ≠ 0) :
    let a := betaMomShapeA aMin aMax meanAlpha varAlpha
    let b := betaMomShapeB aMin aMax meanAlpha varAlpha
    aMin + (aMax - aMin) * (a / (a + b)) = meanAlpha ∧
      (aMax - aMin) ^ 2 * (a * b / ((a + b) ^ 2 * (a + b + 1))) = varAlpha := by
  intro a b
  have hab : a + b = betaMomPhi aMin aMax meanAlpha varAlpha := by
    dsimp only [a, b]
    rw [betaMomShapeA_def, betaMomShapeB_def]
    ring
  refine ⟨?_, ?_⟩
  · dsimp only [a, b]
    rw [hab, betaMomShapeA_def, betaMomMu_def]
    field_simp [hphi, hlen]
    ring
  · dsimp only [a, b]
    rw [hab, betaMomShapeA_def, betaMomShapeB_def]
    have hphi_eq :
        betaMomPhi aMin aMax meanAlpha varAlpha + 1 =
          (aMax - aMin) ^ 2 *
            (betaMomMu aMin aMax meanAlpha * (1 - betaMomMu aMin aMax meanAlpha)) / varAlpha := by
      rw [betaMomPhi_def]
      ring
    have hmu_ne : betaMomMu aMin aMax meanAlpha * (1 - betaMomMu aMin aMax meanAlpha) ≠ 0 := by
      intro hzero
      apply hphi1
      rw [hphi_eq, hzero]
      ring
    calc (aMax - aMin) ^ 2 *
          ((betaMomPhi aMin aMax meanAlpha varAlpha * betaMomMu aMin aMax meanAlpha) *
            (betaMomPhi aMin aMax meanAlpha varAlpha * (1 - betaMomMu aMin aMax meanAlpha)) /
            (betaMomPhi aMin aMax meanAlpha varAlpha ^ 2 *
              (betaMomPhi aMin aMax meanAlpha varAlpha + 1)))
        = ((aMax - aMin) ^ 2 *
            (betaMomMu aMin aMax meanAlpha * (1 - betaMomMu aMin aMax meanAlpha))) /
            (betaMomPhi aMin aMax meanAlpha varAlpha + 1) := by
          field_simp [hphi, hphi1]
      _ = varAlpha := by
          rw [hphi_eq]
          field_simp [hvar, hphi1, hmu_ne]
          exact div_self hmu_ne

/-- Scale parameter `α_P = √(4 b₂ b₀ - b₁²) / (2 b₂)` for the Pearson type IV distribution. -/
noncomputable def pearsonTypeIVScale (b₀ b₁ b₂ : ℝ) : ℝ :=
  Real.sqrt (4 * b₂ * b₀ - b₁ ^ 2) / (2 * b₂)

/-- Unfolding lemma for `pearsonTypeIVScale`. -/
theorem pearsonTypeIVScale_def (b₀ b₁ b₂ : ℝ) :
    pearsonTypeIVScale b₀ b₁ b₂ = Real.sqrt (4 * b₂ * b₀ - b₁ ^ 2) / (2 * b₂) := by
  unfold pearsonTypeIVScale; rfl

/-- Shape exponent `m = 1 / (2 b₂)` for the Pearson type IV distribution. -/
noncomputable def pearsonTypeIVShapeM (b₂ : ℝ) : ℝ :=
  1 / (2 * b₂)

/-- Unfolding lemma for `pearsonTypeIVShapeM`. -/
theorem pearsonTypeIVShapeM_def (b₂ : ℝ) :
    pearsonTypeIVShapeM b₂ = 1 / (2 * b₂) := by
  unfold pearsonTypeIVShapeM; rfl

/-- Skewness parameter `ν = -(2 b₂ a - b₁) / (2 b₂² α_P)` for the Pearson type IV distribution. -/
noncomputable def pearsonTypeIVSkewNu (a b₀ b₁ b₂ : ℝ) : ℝ :=
  -((2 * b₂ * a - b₁) / (2 * b₂ ^ 2 * pearsonTypeIVScale b₀ b₁ b₂))

/-- Unfolding lemma for `pearsonTypeIVSkewNu`. -/
theorem pearsonTypeIVSkewNu_def (a b₀ b₁ b₂ : ℝ) :
    pearsonTypeIVSkewNu a b₀ b₁ b₂ =
      -((2 * b₂ * a - b₁) / (2 * b₂ ^ 2 * pearsonTypeIVScale b₀ b₁ b₂)) := by
  unfold pearsonTypeIVSkewNu; rfl

/-- Unnormalized Pearson type IV density
`p₀(x) = (1 + (y / α_P)²) ^ (-m) * exp(-ν arctan(y / α_P))` where `y = (x - μ) + b₁ / (2 b₂)`. -/
noncomputable def pearsonTypeIVUnnormPDF (μ a b₀ b₁ b₂ x : ℝ) : ℝ :=
  let αP := pearsonTypeIVScale b₀ b₁ b₂
  let m := pearsonTypeIVShapeM b₂
  let ν := pearsonTypeIVSkewNu a b₀ b₁ b₂
  let y := (x - μ) + b₁ / (2 * b₂)
  (1 + (y / αP) ^ 2) ^ (-m) * Real.exp (-ν * Real.arctan (y / αP))

/-- Unfolding lemma for `pearsonTypeIVUnnormPDF`. -/
theorem pearsonTypeIVUnnormPDF_def (μ a b₀ b₁ b₂ x : ℝ) :
    pearsonTypeIVUnnormPDF μ a b₀ b₁ b₂ x =
      (1 + (((x - μ) + b₁ / (2 * b₂)) / pearsonTypeIVScale b₀ b₁ b₂) ^ 2) ^
        (-pearsonTypeIVShapeM b₂) *
      Real.exp (-pearsonTypeIVSkewNu a b₀ b₁ b₂ *
        Real.arctan (((x - μ) + b₁ / (2 * b₂)) / pearsonTypeIVScale b₀ b₁ b₂)) := by
  unfold pearsonTypeIVUnnormPDF; rfl

/-- Strict positivity of the unnormalized Pearson type IV density everywhere on `ℝ`. -/
theorem pearsonTypeIVUnnormPDF_pos (μ a b₀ b₁ b₂ x : ℝ) :
    0 < pearsonTypeIVUnnormPDF μ a b₀ b₁ b₂ x := by
  rw [pearsonTypeIVUnnormPDF_def]
  have hbase : 0 < 1 + (((x - μ) + b₁ / (2 * b₂)) / pearsonTypeIVScale b₀ b₁ b₂) ^ 2 := by
    positivity
  exact mul_pos (Real.rpow_pos_of_pos hbase _) (Real.exp_pos _)

/-- Exact derivative and Pearson differential equation for the Pearson type IV density:
for `0 < b₂` and negative discriminant `b₁² - 4 b₂ b₀ < 0`, `p₀(x) = pearsonTypeIVUnnormPDF ... x`
satisfies
`p₀'(x) / p₀(x) + ((x - μ) - a + b₁ / b₂) / (b₂ (x - μ)² + b₁ (x - μ) + b₀) = 0`
for all `x ∈ ℝ`. -/
theorem hasDerivAt_pearsonTypeIVUnnormPDF
    {μ a b₀ b₁ b₂ : ℝ} (hb₂ : 0 < b₂) (hdisc : b₁ ^ 2 - 4 * b₂ * b₀ < 0) (x : ℝ) :
    let p := pearsonTypeIVUnnormPDF μ a b₀ b₁ b₂
    let rhs := -(((x - μ) - a + b₁ / b₂) / (b₂ * (x - μ) ^ 2 + b₁ * (x - μ) + b₀)) * p x
    HasDerivAt p rhs x := by
  intro p rhs
  have h4pos : 0 < 4 * b₂ * b₀ - b₁ ^ 2 := by linarith
  have hα_pos : 0 < pearsonTypeIVScale b₀ b₁ b₂ := by
    rw [pearsonTypeIVScale_def]
    exact div_pos (Real.sqrt_pos.mpr h4pos) (by positivity)
  set αP := pearsonTypeIVScale b₀ b₁ b₂
  set m := pearsonTypeIVShapeM b₂
  set ν := pearsonTypeIVSkewNu a b₀ b₁ b₂
  let u : ℝ → ℝ := fun t ↦ ((t - μ) + b₁ / (2 * b₂)) / αP
  have hu : HasDerivAt u αP⁻¹ x := by
    have h1 : HasDerivAt (fun t ↦ (t - μ) + b₁ / (2 * b₂)) 1 x :=
      ((hasDerivAt_id x).sub_const μ).add_const _
    simpa [u, div_eq_mul_inv] using h1.mul_const αP⁻¹
  have hbase_pos : ∀ t : ℝ, 0 < 1 + (u t) ^ 2 := fun t ↦ by positivity
  have hbase_deriv : HasDerivAt (fun t ↦ 1 + (u t) ^ 2) (2 * u x * αP⁻¹) x := by
    have hsq : HasDerivAt (fun t ↦ u t ^ 2) (2 * u x * αP⁻¹) x := by
      convert hu.mul hu using 1
      · ext t; simp [sq]
      · ring
    simpa using hsq.const_add 1
  have hpow_deriv :
      HasDerivAt (fun t ↦ (1 + (u t) ^ 2) ^ (-m))
        ((-m) * (1 + (u x) ^ 2) ^ (-m - 1) * (2 * u x * αP⁻¹)) x := by
    convert hbase_deriv.rpow_const (Or.inl (hbase_pos x).ne') using 1
    ring
  have hatan_deriv :
      HasDerivAt (fun t ↦ Real.exp (-ν * Real.arctan (u t)))
        (Real.exp (-ν * Real.arctan (u x)) * (-ν * ((1 + (u x) ^ 2)⁻¹ * αP⁻¹))) x := by
    have h1 : HasDerivAt (fun t ↦ Real.arctan (u t)) ((1 + (u x) ^ 2)⁻¹ * αP⁻¹) x := by
      convert (Real.hasDerivAt_arctan (u x)).comp x hu using 1
      · rfl
      · rw [one_div]
    exact (h1.const_mul (-ν)).exp
  have hprod :
      HasDerivAt p
        (((-m) * (1 + (u x) ^ 2) ^ (-m - 1) * (2 * u x * αP⁻¹)) *
          Real.exp (-ν * Real.arctan (u x)) +
          (1 + (u x) ^ 2) ^ (-m) *
            (Real.exp (-ν * Real.arctan (u x)) * (-ν * ((1 + (u x) ^ 2)⁻¹ * αP⁻¹)))) x := by
    have hp_eq : p = fun t ↦ (1 + (u t) ^ 2) ^ (-m) * Real.exp (-ν * Real.arctan (u t)) := by
      ext t
      dsimp only [p]
      rw [pearsonTypeIVUnnormPDF_def]
    rw [hp_eq]
    exact hpow_deriv.mul hatan_deriv
  have hrpow_split :
      (1 + (u x) ^ 2) ^ (-m - 1) = (1 + (u x) ^ 2) ^ (-m) * (1 + (u x) ^ 2)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add (hbase_pos x), Real.rpow_neg_one]
  have hα_sq : αP ^ 2 = (4 * b₂ * b₀ - b₁ ^ 2) / (4 * b₂ ^ 2) := by
    dsimp only [αP]
    rw [pearsonTypeIVScale_def, div_pow, Real.sq_sqrt h4pos.le]
    ring
  have hquad_pos : 0 < b₂ * (x - μ) ^ 2 + b₁ * (x - μ) + b₀ := by
    have hsq : 0 ≤ (2 * b₂ * (x - μ) + b₁) ^ 2 := sq_nonneg _
    nlinarith
  have hcoeff :
      ((-m) * (1 + (u x) ^ 2)⁻¹ * (2 * u x * αP⁻¹) + (-ν) * ((1 + (u x) ^ 2)⁻¹ * αP⁻¹)) =
        -(((x - μ) - a + b₁ / b₂) / (b₂ * (x - μ) ^ 2 + b₁ * (x - μ) + b₀)) := by
    have h1u_eq :
        αP ^ 2 * (1 + (u x) ^ 2) =
          (b₂ * (x - μ) ^ 2 + b₁ * (x - μ) + b₀) / b₂ := by
      dsimp only [u]
      have : αP ^ 2 * (1 + (((x - μ) + b₁ / (2 * b₂)) / αP) ^ 2) =
          αP ^ 2 + ((x - μ) + b₁ / (2 * b₂)) ^ 2 := by
        field_simp [hα_pos.ne']
      rw [this, hα_sq]
      field_simp [hb₂.ne']
      ring
    have h1u_pos : 0 < 1 + (u x) ^ 2 := hbase_pos x
    dsimp only [m, ν, u]
    rw [pearsonTypeIVShapeM_def, pearsonTypeIVSkewNu_def]
    have hnum :
        (-(1 / (2 * b₂))) * (2 * (((x - μ) + b₁ / (2 * b₂)) / αP) * αP⁻¹) +
          (-(-((2 * b₂ * a - b₁) / (2 * b₂ ^ 2 * αP)))) * αP⁻¹ =
        -(((x - μ) - a + b₁ / b₂) / (b₂ * αP ^ 2)) := by
      field_simp [hb₂.ne', hα_pos.ne']
      ring
    calc (-(1 / (2 * b₂))) * (1 + (((x - μ) + b₁ / (2 * b₂)) / αP) ^ 2)⁻¹ *
          (2 * (((x - μ) + b₁ / (2 * b₂)) / αP) * αP⁻¹) +
          (-(-((2 * b₂ * a - b₁) / (2 * b₂ ^ 2 * αP)))) *
            ((1 + (((x - μ) + b₁ / (2 * b₂)) / αP) ^ 2)⁻¹ * αP⁻¹)
        = (1 + (((x - μ) + b₁ / (2 * b₂)) / αP) ^ 2)⁻¹ *
            ((-(1 / (2 * b₂))) * (2 * (((x - μ) + b₁ / (2 * b₂)) / αP) * αP⁻¹) +
              (-(-((2 * b₂ * a - b₁) / (2 * b₂ ^ 2 * αP)))) * αP⁻¹) := by ring
      _ = (1 + (u x) ^ 2)⁻¹ * (-(((x - μ) - a + b₁ / b₂) / (b₂ * αP ^ 2))) := by
          dsimp only [u]; rw [hnum]
      _ = -(((x - μ) - a + b₁ / b₂) / (b₂ * (αP ^ 2 * (1 + (u x) ^ 2)))) := by
          field_simp [h1u_pos.ne', hb₂.ne', hα_pos.ne']
      _ = -(((x - μ) - a + b₁ / b₂) / (b₂ * (x - μ) ^ 2 + b₁ * (x - μ) + b₀)) := by
          rw [h1u_eq]
          field_simp [hb₂.ne', hquad_pos.ne']
  convert hprod using 1
  dsimp only [rhs, p]
  rw [pearsonTypeIVUnnormPDF_def, hrpow_split, ← hcoeff]
  dsimp only [u, αP, m, ν]
  ring

/-- Counterexample showing that at `μ = 0, a = 1, b₀ = 1, b₁ = 0, b₂ = 1, x = 0`, the derivative
`p₀'(0) = 1` does not satisfy `p₀'(0) + ((a + (0 - μ)) / (b₂ (0 - μ)² + b₁ (0 - μ) + b₀)) p₀(0) = 0`
(which would require `p₀'(0) = -1`). -/
theorem pearsonTypeIVUnnormPDF_ode_sign_counterexample :
    let p := pearsonTypeIVUnnormPDF 0 1 1 0 1
    HasDerivAt p 1 0 ∧
      1 + ((1 + ((0 : ℝ) - 0)) / (1 * ((0 : ℝ) - 0) ^ 2 + 0 * ((0 : ℝ) - 0) + 1)) * p 0 ≠ 0 := by
  intro p
  have hd := hasDerivAt_pearsonTypeIVUnnormPDF (μ := 0) (a := 1) (b₀ := 1) (b₁ := 0) (b₂ := 1)
    zero_lt_one (by norm_num) 0
  have hp0 : p 0 = 1 := by
    dsimp only [p]
    rw [pearsonTypeIVUnnormPDF_def]
    simp
  have hrhs : -((((0 : ℝ) - 0) - 1 + 0 / 1) / (1 * ((0 : ℝ) - 0) ^ 2 + 0 * ((0 : ℝ) - 0) + 1)) *
      p 0 = 1 := by
    rw [hp0]
    norm_num
  dsimp only at hd
  rw [hrhs] at hd
  refine ⟨hd, ?_⟩
  rw [hp0]
  norm_num

/-- Continuous Hellinger distance `H(d₁, d₂) = (∫ (√(d₁ x) - √(d₂ x))² dξ) ^ (1 / 2)` between two
nonnegative densities `d₁, d₂ : α → ℝ` with respect to reference measure `ξ`. -/
noncomputable def densityHellingerDist {α : Type*} [MeasurableSpace α]
    (ξ : Measure α) (d₁ d₂ : α → ℝ) : ℝ :=
  Real.sqrt (∫ x, (Real.sqrt (d₁ x) - Real.sqrt (d₂ x)) ^ 2 ∂ξ)

/-- Unfolding lemma for `densityHellingerDist`. -/
theorem densityHellingerDist_def {α : Type*} [MeasurableSpace α]
    (ξ : Measure α) (d₁ d₂ : α → ℝ) :
    densityHellingerDist ξ d₁ d₂ =
      Real.sqrt (∫ x, (Real.sqrt (d₁ x) - Real.sqrt (d₂ x)) ^ 2 ∂ξ) := by
  unfold densityHellingerDist; rfl

/-- `densityHellingerDist` is always nonnegative. -/
theorem densityHellingerDist_nonneg {α : Type*} [MeasurableSpace α]
    (ξ : Measure α) (d₁ d₂ : α → ℝ) :
    0 ≤ densityHellingerDist ξ d₁ d₂ :=
  Real.sqrt_nonneg _

/-- `densityHellingerDist ξ d d = 0`. -/
@[simp]
theorem densityHellingerDist_self {α : Type*} [MeasurableSpace α]
    (ξ : Measure α) (d : α → ℝ) :
    densityHellingerDist ξ d d = 0 := by
  rw [densityHellingerDist_def]
  simp

/-- Symmetry `densityHellingerDist ξ d₁ d₂ = densityHellingerDist ξ d₂ d₁`. -/
theorem densityHellingerDist_comm {α : Type*} [MeasurableSpace α]
    (ξ : Measure α) (d₁ d₂ : α → ℝ) :
    densityHellingerDist ξ d₁ d₂ = densityHellingerDist ξ d₂ d₁ := by
  rw [densityHellingerDist_def, densityHellingerDist_def]
  congr 2
  ext x
  ring

/-- Exact bridge between `densityHellingerDist` and `InformationTheory.hellingerSq` for
`ξ`-absolutely continuous finite measures `μ` and `ν`. -/
theorem densityHellingerDist_sq_eq_hellingerSq {α : Type*} [MeasurableSpace α]
    {ξ : Measure α} [SigmaFinite ξ] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ ≪ ξ) (hν : ν ≪ ξ) :
    densityHellingerDist ξ (fun x ↦ (μ.rnDeriv ξ x).toReal)
      (fun x ↦ (ν.rnDeriv ξ x).toReal) ^ 2 =
    InformationTheory.hellingerSq μ ν := by
  rw [densityHellingerDist_def,
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    InformationTheory.hellingerSq_eq_integral_of_ac hμ hν]

/-- Universal upper bound `H(d₁, d₂) ≤ √2` when `μ, ν` are probability measures absolutely
continuous with respect to `ξ`. -/
theorem densityHellingerDist_le_sqrt_two {α : Type*} [MeasurableSpace α]
    {ξ : Measure α} [SigmaFinite ξ] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : μ ≪ ξ) (hν : ν ≪ ξ) :
    densityHellingerDist ξ (fun x ↦ (μ.rnDeriv ξ x).toReal)
      (fun x ↦ (ν.rnDeriv ξ x).toReal) ≤ Real.sqrt 2 := by
  rw [← Real.sqrt_sq (densityHellingerDist_nonneg _ _ _),
    densityHellingerDist_sq_eq_hellingerSq hμ hν]
  exact Real.sqrt_le_sqrt (InformationTheory.hellingerSq_le_two μ ν)

/-- Finite-sample corrected Hellinger distance
`H_corr = H(d_emp, d_th) - p⁻¹ ∑_{i=1}^p H(d_RV^(i), d_th)` removing finite-sample histogram
bias. -/
noncomputable def correctedHellingerDist {α : Type*} [MeasurableSpace α] {p : ℕ}
    (ξ : Measure α) (dEmp dTh : α → ℝ) (dRV : Fin p → α → ℝ) : ℝ :=
  densityHellingerDist ξ dEmp dTh - ((p : ℝ))⁻¹ * ∑ i : Fin p, densityHellingerDist ξ (dRV i) dTh

/-- Unfolding lemma for `correctedHellingerDist`. -/
theorem correctedHellingerDist_def {α : Type*} [MeasurableSpace α] {p : ℕ}
    (ξ : Measure α) (dEmp dTh : α → ℝ) (dRV : Fin p → α → ℝ) :
    correctedHellingerDist ξ dEmp dTh dRV =
      densityHellingerDist ξ dEmp dTh -
        ((p : ℝ))⁻¹ * ∑ i : Fin p, densityHellingerDist ξ (dRV i) dTh := by
  unfold correctedHellingerDist; rfl

private lemma integrable_sum_fin {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hcongr : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω; exact Finset.sum_insert ha
      rw [hcongr]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_fin {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hcongr : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω; exact Finset.sum_insert ha
      rw [hcongr, integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_sum_fin s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Unbiasedness of `correctedHellingerDist`: when `d_emp` and each reference sample `d_RV^(i)`
share the same expected Hellinger distance `m = E[H(d_RV^(i), d_th)]` and `0 < p`, the expected
corrected Hellinger distance equals `0`. -/
theorem expectation_correctedHellingerDist_eq_zero {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
    {p : ℕ} (hp : 0 < p) (ξ : Measure α) (dTh : α → ℝ)
    (dEmp : Ω → α → ℝ) (dRV : Fin p → Ω → α → ℝ) {m : ℝ}
    (hintEmp : Integrable (fun ω ↦ densityHellingerDist ξ (dEmp ω) dTh) P)
    (hintRV : ∀ i : Fin p, Integrable (fun ω ↦ densityHellingerDist ξ (dRV i ω) dTh) P)
    (hmeanEmp : (∫ ω, densityHellingerDist ξ (dEmp ω) dTh ∂P) = m)
    (hmeanRV : ∀ i : Fin p, (∫ ω, densityHellingerDist ξ (dRV i ω) dTh ∂P) = m) :
    (∫ ω, correctedHellingerDist ξ (dEmp ω) dTh (fun i ↦ dRV i ω) ∂P) = 0 := by
  simp_rw [correctedHellingerDist_def]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hsum_int : Integrable
      (fun ω ↦ ((p : ℝ))⁻¹ * ∑ i : Fin p, densityHellingerDist ξ (dRV i ω) dTh) P :=
    (integrable_sum_fin Finset.univ _ fun i _ ↦ hintRV i).const_mul _
  rw [integral_sub hintEmp hsum_int, integral_const_mul,
    integral_sum_fin Finset.univ _ fun i _ ↦ hintRV i]
  simp_rw [hmeanEmp, hmeanRV, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hp_ne]
  ring

end

end Papers.arxiv_2410_18133
