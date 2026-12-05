module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Alberto Japón, Justo Puerto,
   Peter Zhang, "Optimal probabilistic feature shifts for reclassification in tree ensembles",
   arXiv:2412.03722 (arXiv:2412.03722v1), https://arxiv.org/abs/2412.03722v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2412_03722.Defs
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Node-Level Feature Perturbation Laws and Frequentist Branch Estimators

This module formalizes the continuous and binary feature perturbation probability measures and
Monte Carlo frequentist branch-probability estimators under standard Lean axioms:
- Continuous feature perturbation laws (`continuousNegHalfMeasure`, `continuousPosHalfMeasure`,
  `continuousBaseMeasure`, `continuousPosEffortMeasure`, `continuousNegEffortMeasure`) on
  $\mathbb{R}$ as normalized Lebesgue restrictions, proving exact equality between the symmetric
  Bernoulli($0.5$)-sign mixture of $x \pm U[0, \sigma]$ and `continuousBaseMeasure x σ`,
  `IsProbabilityMeasure`, branch complementarity, closed-form tail laws, and favorable-effort
  dominance.
- Binary feature perturbation laws (`binaryEffortSwitchProb`, `binaryBaseMeasure`,
  `binaryEffortMeasure`) on `Bool` via Dirac mixtures, proving `IsProbabilityMeasure`, exact
  beneficial-class probabilities, and beneficial-class dominance.
- Frequentist Monte Carlo branch estimators (`rightBranchSampleCount`, `leftBranchSampleCount`,
  `empiricalRightBranchProb`, `empiricalLeftBranchProb`) with complementarity and $[0, 1]$-bounds.

## Main declarations

- `Papers.arxiv_2412_03722.continuousBaseMeasure`,
  `Papers.arxiv_2412_03722.continuousBaseMeasure_eq_bernoulliSignMixture`,
  `Papers.arxiv_2412_03722.continuousPosEffortMeasure`,
  `Papers.arxiv_2412_03722.continuousNegEffortMeasure`,
  `Papers.arxiv_2412_03722.continuousBase_rightProb_le_posEffort_rightProb`,
  `Papers.arxiv_2412_03722.continuousBase_leftProb_le_negEffort_leftProb`.
- `Papers.arxiv_2412_03722.binaryEffortSwitchProb`,
  `Papers.arxiv_2412_03722.binaryBaseMeasure`,
  `Papers.arxiv_2412_03722.binaryEffortMeasure`,
  `Papers.arxiv_2412_03722.binaryBase_beneficialProb_le_effort`.
- `Papers.arxiv_2412_03722.rightBranchSampleCount`,
  `Papers.arxiv_2412_03722.leftBranchSampleCount`,
  `Papers.arxiv_2412_03722.empiricalRightBranchProb`,
  `Papers.arxiv_2412_03722.empiricalLeftBranchProb`.

## Source correspondence

Corresponds to `fs_arxiv.tex` (`arXiv:2412.03722v1`):
- `\label{sec:4}`, `\label{fig:3}`:
  `continuousNegHalfMeasure`, `continuousPosHalfMeasure`, `continuousBaseMeasure`,
  `continuousBaseMeasure_eq_bernoulliSignMixture`, `continuousPosEffortMeasure`,
  `continuousNegEffortMeasure`, `continuousBaseMeasure_leftProb_add_rightProb`,
  `continuousPosEffortMeasure_leftProb_add_rightProb`,
  `continuousNegEffortMeasure_leftProb_add_rightProb`, `binaryBaseMeasure`, `binaryEffortMeasure`,
  `empiricalLeftBranchProb`, `empiricalRightBranchProb`.

## Formalization Notes

None in Section 4.2.
-/

public section

namespace Papers.arxiv_2412_03722

open BinaryDecisionTree MeasureTheory

section ContinuousMeasures

/-- Negative-branch uniform perturbation measure on $[x - \sigma, x]$ modeling $x - \delta$ with
$\delta \sim U[0, \sigma]$. -/
noncomputable def continuousNegHalfMeasure (x σ : ℝ) : Measure ℝ :=
  (ENNReal.ofReal σ)⁻¹ • volume.restrict (Set.Icc (x - σ) x)
lemma continuousNegHalfMeasure_def (x σ : ℝ) : continuousNegHalfMeasure x σ =
    (ENNReal.ofReal σ)⁻¹ • volume.restrict (Set.Icc (x - σ) x) := by rfl
@[simp, grind =] lemma continuousNegHalfMeasure_apply (x σ : ℝ) (s : Set ℝ) :
    continuousNegHalfMeasure x σ s =
      (ENNReal.ofReal σ)⁻¹ * volume (s ∩ Set.Icc (x - σ) x) := by
  rw [continuousNegHalfMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Icc]

/-- Positive-branch uniform perturbation measure on $[x, x + \sigma]$ modeling $x + \delta$ with
$\delta \sim U[0, \sigma]$. -/
noncomputable def continuousPosHalfMeasure (x σ : ℝ) : Measure ℝ :=
  (ENNReal.ofReal σ)⁻¹ • volume.restrict (Set.Icc x (x + σ))
lemma continuousPosHalfMeasure_def (x σ : ℝ) : continuousPosHalfMeasure x σ =
    (ENNReal.ofReal σ)⁻¹ • volume.restrict (Set.Icc x (x + σ)) := by rfl
@[simp, grind =] lemma continuousPosHalfMeasure_apply (x σ : ℝ) (s : Set ℝ) :
    continuousPosHalfMeasure x σ s =
      (ENNReal.ofReal σ)⁻¹ * volume (s ∩ Set.Icc x (x + σ)) := by
  rw [continuousPosHalfMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Icc]

/-- Uniform perturbation measure on $[x - \sigma, x + \sigma]$ modeling $x \pm \delta$ with
symmetric Bernoulli($0.5$) sign and $\delta \sim U[0, \sigma]$. -/
noncomputable def continuousBaseMeasure (x σ : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (2 * σ))⁻¹ • volume.restrict (Set.Icc (x - σ) (x + σ))
lemma continuousBaseMeasure_def (x σ : ℝ) : continuousBaseMeasure x σ =
    (ENNReal.ofReal (2 * σ))⁻¹ • volume.restrict (Set.Icc (x - σ) (x + σ)) := by rfl
@[simp, grind =] lemma continuousBaseMeasure_apply (x σ : ℝ) (s : Set ℝ) :
    continuousBaseMeasure x σ s =
      (ENNReal.ofReal (2 * σ))⁻¹ * volume (s ∩ Set.Icc (x - σ) (x + σ)) := by
  rw [continuousBaseMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Icc]

/-- For $\sigma > 0$, the symmetric Bernoulli($0.5$) mixture of $x - \delta$ and $x + \delta$ with
$\delta \sim U[0, \sigma]$ equals `continuousBaseMeasure x σ`. -/
theorem continuousBaseMeasure_eq_bernoulliSignMixture {x σ : ℝ} (hσ : 0 < σ) :
    ENNReal.ofReal (1 / 2) • continuousNegHalfMeasure x σ +
        ENNReal.ofReal (1 / 2) • continuousPosHalfMeasure x σ =
      continuousBaseMeasure x σ := by
  ext s hs
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    continuousNegHalfMeasure_apply, continuousPosHalfMeasure_apply, continuousBaseMeasure_apply]
  have hico : volume (s ∩ Set.Icc (x - σ) x) = volume (s ∩ Set.Ico (x - σ) x) := by
    have hsub : s ∩ Set.Icc (x - σ) x ⊆ (s ∩ Set.Ico (x - σ) x) ∪ {x} := by
      intro y hy
      rcases lt_or_eq_of_le hy.2.2 with hlt | rfl
      · exact Or.inl ⟨hy.1, hy.2.1, hlt⟩
      · exact Or.inr rfl
    refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_right s Set.Ico_subset_Icc_self))
    calc volume (s ∩ Set.Icc (x - σ) x)
      _ ≤ volume ((s ∩ Set.Ico (x - σ) x) ∪ {x}) := measure_mono hsub
      _ ≤ volume (s ∩ Set.Ico (x - σ) x) + volume ({x} : Set ℝ) := measure_union_le _ _
      _ = volume (s ∩ Set.Ico (x - σ) x) := by rw [Real.volume_singleton, add_zero]
  have hunion : s ∩ Set.Icc (x - σ) (x + σ) =
      (s ∩ Set.Ico (x - σ) x) ∪ (s ∩ Set.Icc x (x + σ)) := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨hys, hlo, hhi⟩
      rcases lt_or_ge y x with hlt | hge
      · exact Or.inl ⟨hys, hlo, hlt⟩
      · exact Or.inr ⟨hys, hge, hhi⟩
    · rintro (⟨hys, hlo, hlt⟩ | ⟨hys, hge, hhi⟩)
      · exact ⟨hys, hlo, by linarith⟩
      · exact ⟨hys, by linarith, hhi⟩
  have hdisj : Disjoint (s ∩ Set.Ico (x - σ) x) (s ∩ Set.Icc x (x + σ)) := by
    rw [Set.disjoint_left]; intro y hy1 hy2; exact not_lt_of_ge hy2.2.1 hy1.2.2
  have hscalar : ENNReal.ofReal (1 / 2) * (ENNReal.ofReal σ)⁻¹ = (ENNReal.ofReal (2 * σ))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hσ, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1; ring
  rw [hico, hunion, measure_union hdisj (hs.inter measurableSet_Icc),
    ← mul_assoc, ← mul_assoc, ← mul_add, hscalar]

/-- Favorable positive-direction perturbation measure on $[x, x + \frac{3}{2}\sigma]$ modeling
$x + \delta$ with $\delta \sim U[0, 1.5\sigma]$. -/
noncomputable def continuousPosEffortMeasure (x σ : ℝ) : Measure ℝ :=
  (ENNReal.ofReal ((3 / 2 : ℝ) * σ))⁻¹ • volume.restrict (Set.Icc x (x + (3 / 2 : ℝ) * σ))
lemma continuousPosEffortMeasure_def (x σ : ℝ) : continuousPosEffortMeasure x σ =
    (ENNReal.ofReal ((3 / 2 : ℝ) * σ))⁻¹ •
      volume.restrict (Set.Icc x (x + (3 / 2 : ℝ) * σ)) := by rfl
@[simp, grind =] lemma continuousPosEffortMeasure_apply (x σ : ℝ) (s : Set ℝ) :
    continuousPosEffortMeasure x σ s =
      (ENNReal.ofReal ((3 / 2 : ℝ) * σ))⁻¹ *
        volume (s ∩ Set.Icc x (x + (3 / 2 : ℝ) * σ)) := by
  rw [continuousPosEffortMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Icc]

/-- Favorable negative-direction perturbation measure on $[x - \frac{3}{2}\sigma, x]$ modeling
$x - \delta$ with $\delta \sim U[0, 1.5\sigma]$. -/
noncomputable def continuousNegEffortMeasure (x σ : ℝ) : Measure ℝ :=
  (ENNReal.ofReal ((3 / 2 : ℝ) * σ))⁻¹ • volume.restrict (Set.Icc (x - (3 / 2 : ℝ) * σ) x)
lemma continuousNegEffortMeasure_def (x σ : ℝ) : continuousNegEffortMeasure x σ =
    (ENNReal.ofReal ((3 / 2 : ℝ) * σ))⁻¹ •
      volume.restrict (Set.Icc (x - (3 / 2 : ℝ) * σ) x) := by rfl
@[simp, grind =] lemma continuousNegEffortMeasure_apply (x σ : ℝ) (s : Set ℝ) :
    continuousNegEffortMeasure x σ s =
      (ENNReal.ofReal ((3 / 2 : ℝ) * σ))⁻¹ *
        volume (s ∩ Set.Icc (x - (3 / 2 : ℝ) * σ) x) := by
  rw [continuousNegEffortMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Icc]

private lemma isProbabilityMeasure_uniformIcc {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure ((ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b)) where
  measure_univ := by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
      ENNReal.ofReal_ne_top

private lemma uniformIcc_real_Ici {a b c : ℝ} (hab : a < b) :
    ((ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b)).real (Set.Ici c) =
      min 1 (max 0 ((b - c) / (b - a))) := by
  have hinter : Set.Ici c ∩ Set.Icc a b = Set.Icc (max a c) b := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc, max_le_iff]; tauto
  rw [Measure.real, smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Icc,
    hinter, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_pos.mpr hab).le, ENNReal.toReal_ofReal']
  have hlen : 0 < b - a := sub_pos.mpr hab
  by_cases hca : c ≤ a
  · have hge : 1 ≤ (b - c) / (b - a) := (one_le_div hlen).mpr (by linarith)
    rw [max_eq_left hca, max_eq_left (sub_nonneg.mpr hab.le), inv_mul_cancel₀ hlen.ne',
      max_eq_right (zero_le_one.trans hge), min_eq_left hge]
  · push Not at hca; rw [max_eq_right hca.le]
    by_cases hcb : c ≤ b
    · rw [max_eq_left (sub_nonneg.mpr hcb), inv_mul_eq_div,
        max_eq_right (div_nonneg (sub_nonneg.mpr hcb) hlen.le),
        min_eq_right ((div_le_one hlen).mpr (by linarith))]
    · push Not at hcb
      rw [max_eq_right (by linarith : b - c ≤ 0), mul_zero,
        max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hlen.le),
        min_eq_right zero_le_one]

private lemma uniformIcc_real_Iio {a b c : ℝ} (hab : a < b) :
    ((ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b)).real (Set.Iio c) =
      min 1 (max 0 ((c - a) / (b - a))) := by
  have hprob := isProbabilityMeasure_uniformIcc hab
  have hcompl : ((ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b)).real (Set.Iio c) +
      ((ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b)).real (Set.Ici c) = 1 := by
    simpa [Set.compl_Iio] using probReal_add_probReal_compl (μ :=
      (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b)) measurableSet_Iio
  have hici := uniformIcc_real_Ici (c := c) hab
  have hsub : 1 - (b - c) / (b - a) = (c - a) / (b - a) := by
    field_simp [(sub_pos.mpr hab).ne']; ring
  by_cases h1 : (b - c) / (b - a) ≤ 0
  · have h2 : 1 ≤ (c - a) / (b - a) := by linarith [hsub]
    rw [max_eq_left h1, min_eq_right zero_le_one] at hici
    rw [max_eq_right (zero_le_one.trans h2), min_eq_left h2]; linarith
  · push Not at h1
    by_cases h2 : (b - c) / (b - a) ≤ 1
    · rw [max_eq_right h1.le, min_eq_right h2] at hici
      rw [max_eq_right (by linarith [hsub]), min_eq_right (by linarith [hsub])]; linarith
    · push Not at h2
      rw [max_eq_right (zero_le_one.trans h2.le), min_eq_left h2.le] at hici
      rw [max_eq_left (by linarith [hsub]), min_eq_right zero_le_one]; linarith

private lemma clamped_half_le_three_halves (u : ℝ) :
    min 1 (max 0 ((1 - u) / 2)) ≤ min 1 (max 0 (1 - (2 / 3 : ℝ) * u)) := by
  by_cases hu0 : u ≤ 0
  · have hge : 1 ≤ 1 - (2 / 3 : ℝ) * u := by linarith
    rw [max_eq_right (zero_le_one.trans hge), min_eq_left hge]; exact min_le_left _ _
  · push Not at hu0
    by_cases hu1 : u ≤ 1
    · rw [max_eq_right (by linarith), min_eq_right (by linarith),
        max_eq_right (by linarith), min_eq_right (by linarith)]; linarith
    · push Not at hu1
      rw [max_eq_left (by linarith), min_eq_right zero_le_one]
      exact le_min zero_le_one (le_max_left _ _)

private lemma clamped_half_lt_three_halves {u : ℝ} (hlo : -1 < u) (hhi : u < 3 / 2) :
    min 1 (max 0 ((1 - u) / 2)) < min 1 (max 0 (1 - (2 / 3 : ℝ) * u)) := by
  by_cases hu0 : u ≤ 0
  · have hge : 1 ≤ 1 - (2 / 3 : ℝ) * u := by linarith
    have hlt1 : (1 - u) / 2 < 1 := by linarith
    rw [max_eq_right (zero_le_one.trans hge), min_eq_left hge,
      max_eq_right (by linarith), min_eq_right hlt1.le]; exact hlt1
  · push Not at hu0
    by_cases hu1 : u < 1
    · rw [max_eq_right (by linarith), min_eq_right (by linarith),
        max_eq_right (by linarith), min_eq_right (by linarith)]; linarith
    · push Not at hu1
      have hpos : 0 < 1 - (2 / 3 : ℝ) * u := by linarith
      rw [max_eq_left (by linarith), min_eq_right zero_le_one,
        max_eq_right hpos.le, min_eq_right (by linarith)]; exact hpos

/-- For $\sigma > 0$, `continuousBaseMeasure x σ` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_continuousBaseMeasure {x σ : ℝ} (hσ : 0 < σ) :
    IsProbabilityMeasure (continuousBaseMeasure x σ) := by
  have hlen : (x + σ) - (x - σ) = 2 * σ := by ring
  simpa only [continuousBaseMeasure_def, hlen] using
    isProbabilityMeasure_uniformIcc (by linarith : x - σ < x + σ)

/-- For $\sigma > 0$, `continuousPosEffortMeasure x σ` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_continuousPosEffortMeasure {x σ : ℝ} (hσ : 0 < σ) :
    IsProbabilityMeasure (continuousPosEffortMeasure x σ) := by
  have hlen : (x + (3 / 2 : ℝ) * σ) - x = (3 / 2 : ℝ) * σ := by ring
  simpa only [continuousPosEffortMeasure_def, hlen] using
    isProbabilityMeasure_uniformIcc (by linarith : x < x + (3 / 2 : ℝ) * σ)

/-- For $\sigma > 0$, `continuousNegEffortMeasure x σ` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_continuousNegEffortMeasure {x σ : ℝ} (hσ : 0 < σ) :
    IsProbabilityMeasure (continuousNegEffortMeasure x σ) := by
  have hlen : x - (x - (3 / 2 : ℝ) * σ) = (3 / 2 : ℝ) * σ := by ring
  simpa only [continuousNegEffortMeasure_def, hlen] using
    isProbabilityMeasure_uniformIcc (by linarith : x - (3 / 2 : ℝ) * σ < x)

/-- Left and right branch probabilities under `continuousBaseMeasure x σ` sum to $1$. -/
theorem continuousBaseMeasure_leftProb_add_rightProb {x σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    (continuousBaseMeasure x σ).real (Set.Iio c) +
      (continuousBaseMeasure x σ).real (Set.Ici c) = 1 := by
  have := isProbabilityMeasure_continuousBaseMeasure (x := x) hσ
  simpa [Set.compl_Iio] using
    probReal_add_probReal_compl (μ := continuousBaseMeasure x σ) measurableSet_Iio

/-- Left and right branch probabilities under `continuousPosEffortMeasure x σ` sum to $1$. -/
theorem continuousPosEffortMeasure_leftProb_add_rightProb {x σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    (continuousPosEffortMeasure x σ).real (Set.Iio c) +
      (continuousPosEffortMeasure x σ).real (Set.Ici c) = 1 := by
  have := isProbabilityMeasure_continuousPosEffortMeasure (x := x) hσ
  simpa [Set.compl_Iio] using
    probReal_add_probReal_compl (μ := continuousPosEffortMeasure x σ) measurableSet_Iio

/-- Left and right branch probabilities under `continuousNegEffortMeasure x σ` sum to $1$. -/
theorem continuousNegEffortMeasure_leftProb_add_rightProb {x σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    (continuousNegEffortMeasure x σ).real (Set.Iio c) +
      (continuousNegEffortMeasure x σ).real (Set.Ici c) = 1 := by
  have := isProbabilityMeasure_continuousNegEffortMeasure (x := x) hσ
  simpa [Set.compl_Iio] using
    probReal_add_probReal_compl (μ := continuousNegEffortMeasure x σ) measurableSet_Iio

/-- Right-branch probability under `continuousBaseMeasure x σ` lies in $[0, 1]$. -/
lemma isUnitIntervalVal_continuousBaseMeasure_right {x σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    IsUnitIntervalVal ((continuousBaseMeasure x σ).real (Set.Ici c)) := by
  have := isProbabilityMeasure_continuousBaseMeasure (x := x) hσ
  exact isUnitIntervalVal_iff.mpr ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Left-branch probability under `continuousBaseMeasure x σ` lies in $[0, 1]$. -/
lemma isUnitIntervalVal_continuousBaseMeasure_left {x σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    IsUnitIntervalVal ((continuousBaseMeasure x σ).real (Set.Iio c)) := by
  have := isProbabilityMeasure_continuousBaseMeasure (x := x) hσ
  exact isUnitIntervalVal_iff.mpr ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Right-branch probability under `continuousPosEffortMeasure x σ` lies in $[0, 1]$. -/
lemma isUnitIntervalVal_continuousPosEffortMeasure_right {x σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    IsUnitIntervalVal ((continuousPosEffortMeasure x σ).real (Set.Ici c)) := by
  have := isProbabilityMeasure_continuousPosEffortMeasure (x := x) hσ
  exact isUnitIntervalVal_iff.mpr ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Left-branch probability under `continuousPosEffortMeasure x σ` lies in $[0, 1]$. -/
lemma isUnitIntervalVal_continuousPosEffortMeasure_left {x σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    IsUnitIntervalVal ((continuousPosEffortMeasure x σ).real (Set.Iio c)) := by
  have := isProbabilityMeasure_continuousPosEffortMeasure (x := x) hσ
  exact isUnitIntervalVal_iff.mpr ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Right-branch probability under `continuousNegEffortMeasure x σ` lies in $[0, 1]$. -/
lemma isUnitIntervalVal_continuousNegEffortMeasure_right {x σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    IsUnitIntervalVal ((continuousNegEffortMeasure x σ).real (Set.Ici c)) := by
  have := isProbabilityMeasure_continuousNegEffortMeasure (x := x) hσ
  exact isUnitIntervalVal_iff.mpr ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Left-branch probability under `continuousNegEffortMeasure x σ` lies in $[0, 1]$. -/
lemma isUnitIntervalVal_continuousNegEffortMeasure_left {x σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    IsUnitIntervalVal ((continuousNegEffortMeasure x σ).real (Set.Iio c)) := by
  have := isProbabilityMeasure_continuousNegEffortMeasure (x := x) hσ
  exact isUnitIntervalVal_iff.mpr ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Closed-form clamped-linear formula for the baseline right-branch probability at $c$. -/
theorem continuousBaseMeasure_real_Ici {x σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    (continuousBaseMeasure x σ).real (Set.Ici c) = min 1 (max 0 ((x + σ - c) / (2 * σ))) := by
  have hlen : (x + σ) - (x - σ) = 2 * σ := by ring
  simpa only [continuousBaseMeasure_def, hlen] using
    uniformIcc_real_Ici (c := c) (by linarith : x - σ < x + σ)

/-- Closed-form clamped-linear formula for the baseline left-branch probability at $c$. -/
theorem continuousBaseMeasure_real_Iio {x σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    (continuousBaseMeasure x σ).real (Set.Iio c) =
      min 1 (max 0 ((c - (x - σ)) / (2 * σ))) := by
  have hlen : (x + σ) - (x - σ) = 2 * σ := by ring
  simpa only [continuousBaseMeasure_def, hlen] using
    uniformIcc_real_Iio (c := c) (by linarith : x - σ < x + σ)

/-- Closed-form clamped-linear formula for the positive-effort right-branch probability at $c$. -/
theorem continuousPosEffortMeasure_real_Ici {x σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    (continuousPosEffortMeasure x σ).real (Set.Ici c) =
      min 1 (max 0 ((x + (3 / 2 : ℝ) * σ - c) / ((3 / 2 : ℝ) * σ))) := by
  have hlen : (x + (3 / 2 : ℝ) * σ) - x = (3 / 2 : ℝ) * σ := by ring
  simpa only [continuousPosEffortMeasure_def, hlen] using
    uniformIcc_real_Ici (c := c) (by linarith : x < x + (3 / 2 : ℝ) * σ)

/-- Closed-form clamped-linear formula for the negative-effort left-branch probability at $c$. -/
theorem continuousNegEffortMeasure_real_Iio {x σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    (continuousNegEffortMeasure x σ).real (Set.Iio c) =
      min 1 (max 0 ((c - (x - (3 / 2 : ℝ) * σ)) / ((3 / 2 : ℝ) * σ))) := by
  have hlen : x - (x - (3 / 2 : ℝ) * σ) = (3 / 2 : ℝ) * σ := by ring
  simpa only [continuousNegEffortMeasure_def, hlen] using
    uniformIcc_real_Iio (c := c) (by linarith : x - (3 / 2 : ℝ) * σ < x)

private lemma posEffort_ratio_rewrite {x σ c : ℝ} (hσ : 0 < σ) :
    (x + σ - c) / (2 * σ) = (1 - (c - x) / σ) / 2 ∧
      (x + (3 / 2 : ℝ) * σ - c) / ((3 / 2 : ℝ) * σ) = 1 - (2 / 3 : ℝ) * ((c - x) / σ) := by
  constructor <;> · field_simp [hσ.ne']; ring

private lemma negEffort_ratio_rewrite {x σ c : ℝ} (hσ : 0 < σ) :
    (c - (x - σ)) / (2 * σ) = (1 - (x - c) / σ) / 2 ∧
      (c - (x - (3 / 2 : ℝ) * σ)) / ((3 / 2 : ℝ) * σ) =
        1 - (2 / 3 : ℝ) * ((x - c) / σ) := by
  constructor <;> · field_simp [hσ.ne']; ring

/-- Positive favorable effort never decreases the right-branch transition probability at any $c$. -/
theorem continuousBase_rightProb_le_posEffort_rightProb {x σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    (continuousBaseMeasure x σ).real (Set.Ici c) ≤
      (continuousPosEffortMeasure x σ).real (Set.Ici c) := by
  rw [continuousBaseMeasure_real_Ici hσ, continuousPosEffortMeasure_real_Ici hσ,
    (posEffort_ratio_rewrite (x := x) (c := c) hσ).1,
    (posEffort_ratio_rewrite (x := x) (c := c) hσ).2]
  exact clamped_half_le_three_halves ((c - x) / σ)

/-- On $(x - \sigma, x + \frac{3}{2}\sigma)$, positive effort strictly increases the right-branch
probability. -/
theorem continuousBase_rightProb_lt_posEffort_rightProb {x σ c : ℝ} (hσ : 0 < σ)
    (hlo : x - σ < c) (hhi : c < x + (3 / 2 : ℝ) * σ) :
    (continuousBaseMeasure x σ).real (Set.Ici c) <
      (continuousPosEffortMeasure x σ).real (Set.Ici c) := by
  rw [continuousBaseMeasure_real_Ici hσ, continuousPosEffortMeasure_real_Ici hσ,
    (posEffort_ratio_rewrite (x := x) (c := c) hσ).1,
    (posEffort_ratio_rewrite (x := x) (c := c) hσ).2]
  exact clamped_half_lt_three_halves ((lt_div_iff₀ hσ).mpr (by linarith))
    ((div_lt_iff₀ hσ).mpr (by linarith))

/-- At $c = x$, the baseline right-branch probability equals $1 / 2$. -/
theorem continuousBaseMeasure_rightProb_at_threshold {x σ : ℝ} (hσ : 0 < σ) :
    (continuousBaseMeasure x σ).real (Set.Ici x) = 1 / 2 := by
  rw [continuousBaseMeasure_real_Ici hσ, show (x + σ - x) / (2 * σ) = 1 / 2 by
    field_simp [hσ.ne']; ring]; norm_num

/-- At $c = x$, the positive-effort right-branch probability equals $1$. -/
theorem continuousPosEffortMeasure_rightProb_at_threshold {x σ : ℝ} (hσ : 0 < σ) :
    (continuousPosEffortMeasure x σ).real (Set.Ici x) = 1 := by
  rw [continuousPosEffortMeasure_real_Ici hσ, show (x + (3 / 2 : ℝ) * σ - x) / ((3 / 2 : ℝ) * σ) =
    1 by field_simp [hσ.ne']; ring]; norm_num

/-- Negative favorable effort never decreases the left-branch transition probability at any $c$. -/
theorem continuousBase_leftProb_le_negEffort_leftProb {x σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    (continuousBaseMeasure x σ).real (Set.Iio c) ≤
      (continuousNegEffortMeasure x σ).real (Set.Iio c) := by
  rw [continuousBaseMeasure_real_Iio hσ, continuousNegEffortMeasure_real_Iio hσ,
    (negEffort_ratio_rewrite (x := x) (c := c) hσ).1,
    (negEffort_ratio_rewrite (x := x) (c := c) hσ).2]
  exact clamped_half_le_three_halves ((x - c) / σ)

/-- On $(x - \frac{3}{2}\sigma, x + \sigma)$, negative effort strictly increases the left-branch
probability. -/
theorem continuousBase_leftProb_lt_negEffort_leftProb {x σ c : ℝ} (hσ : 0 < σ)
    (hlo : x - (3 / 2 : ℝ) * σ < c) (hhi : c < x + σ) :
    (continuousBaseMeasure x σ).real (Set.Iio c) <
      (continuousNegEffortMeasure x σ).real (Set.Iio c) := by
  rw [continuousBaseMeasure_real_Iio hσ, continuousNegEffortMeasure_real_Iio hσ,
    (negEffort_ratio_rewrite (x := x) (c := c) hσ).1,
    (negEffort_ratio_rewrite (x := x) (c := c) hσ).2]
  exact clamped_half_lt_three_halves ((lt_div_iff₀ hσ).mpr (by linarith))
    ((div_lt_iff₀ hσ).mpr (by linarith))

/-- At $c = x$, the baseline left-branch probability equals $1 / 2$. -/
theorem continuousBaseMeasure_leftProb_at_threshold {x σ : ℝ} (hσ : 0 < σ) :
    (continuousBaseMeasure x σ).real (Set.Iio x) = 1 / 2 := by
  rw [continuousBaseMeasure_real_Iio hσ, show (x - (x - σ)) / (2 * σ) = 1 / 2 by
    field_simp [hσ.ne']; ring]; norm_num

/-- At $c = x$, the negative-effort left-branch probability equals $1$. -/
theorem continuousNegEffortMeasure_leftProb_at_threshold {x σ : ℝ} (hσ : 0 < σ) :
    (continuousNegEffortMeasure x σ).real (Set.Iio x) = 1 := by
  rw [continuousNegEffortMeasure_real_Iio hσ, show (x - (x - (3 / 2 : ℝ) * σ)) /
    ((3 / 2 : ℝ) * σ) = 1 by field_simp [hσ.ne']; ring]; norm_num

end ContinuousMeasures

section BinaryMeasures

/-- Effort-boosted switch probability $\max(1 - p, 0.2)$ toward the beneficial category. -/
noncomputable def binaryEffortSwitchProb (p : ℝ) : ℝ := max (1 - p) (1 / 5)
lemma binaryEffortSwitchProb_def (p : ℝ) : binaryEffortSwitchProb p = max (1 - p) (1 / 5) := by rfl
@[simp, grind =] lemma binaryEffortSwitchProb_apply (p : ℝ) :
    binaryEffortSwitchProb p = max (1 - p) (1 / 5) := by rfl

/-- When $p \in [0, 1]$, the boosted switch probability $\max(1 - p, 1 / 5)$ lies in $[0, 1]$. -/
lemma isUnitIntervalVal_binaryEffortSwitchProb {p : ℝ} (hp : IsUnitIntervalVal p) :
    IsUnitIntervalVal (binaryEffortSwitchProb p) := by
  rw [isUnitIntervalVal_iff] at hp ⊢; rw [binaryEffortSwitchProb_apply]
  exact ⟨le_max_of_le_right (by norm_num), max_le (by linarith) (by norm_num)⟩

/-- Baseline binary perturbation measure on `Bool`: stays at $x$ with probability $p$ and
switches to $\neg x$ with probability $1 - p$. -/
noncomputable def binaryBaseMeasure (x : Bool) (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac x + ENNReal.ofReal (1 - p) • Measure.dirac (!x)
lemma binaryBaseMeasure_def (x : Bool) (p : ℝ) : binaryBaseMeasure x p =
    ENNReal.ofReal p • Measure.dirac x + ENNReal.ofReal (1 - p) • Measure.dirac (!x) := by rfl
@[simp, grind =] lemma binaryBaseMeasure_apply (x : Bool) (p : ℝ) (s : Set Bool) :
    binaryBaseMeasure x p s =
      ENNReal.ofReal p * s.indicator 1 x + ENNReal.ofReal (1 - p) * s.indicator 1 (!x) := by
  simp [binaryBaseMeasure_def]

/-- Effort-adjusted binary perturbation measure on `Bool` targeting `beneficial`. -/
noncomputable def binaryEffortMeasure (x beneficial : Bool) (p : ℝ) : Measure Bool :=
  if x = beneficial then Measure.dirac beneficial
  else ENNReal.ofReal (binaryEffortSwitchProb p) • Measure.dirac beneficial +
    ENNReal.ofReal (1 - binaryEffortSwitchProb p) • Measure.dirac x
lemma binaryEffortMeasure_def (x beneficial : Bool) (p : ℝ) : binaryEffortMeasure x beneficial p =
    if x = beneficial then Measure.dirac beneficial
    else ENNReal.ofReal (binaryEffortSwitchProb p) • Measure.dirac beneficial +
      ENNReal.ofReal (1 - binaryEffortSwitchProb p) • Measure.dirac x := by rfl
@[simp, grind =] lemma binaryEffortMeasure_apply (x beneficial : Bool) (p : ℝ) (s : Set Bool) :
    binaryEffortMeasure x beneficial p s =
      if x = beneficial then s.indicator 1 beneficial
      else ENNReal.ofReal (max (1 - p) (1 / 5)) * s.indicator 1 beneficial +
        ENNReal.ofReal (1 - max (1 - p) (1 / 5)) * s.indicator 1 x := by
  rw [binaryEffortMeasure_def]; split_ifs <;> simp [binaryEffortSwitchProb_apply]

private lemma isProbabilityMeasure_twoPoint {a b : Bool} {q : ℝ} (hq : IsUnitIntervalVal q) :
    IsProbabilityMeasure (ENNReal.ofReal q • Measure.dirac a +
      ENNReal.ofReal (1 - q) • Measure.dirac b) where
  measure_univ := by
    rw [isUnitIntervalVal_iff] at hq
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
      mul_one, ← ENNReal.ofReal_add hq.1 (sub_nonneg.mpr hq.2), add_sub_cancel, ENNReal.ofReal_one]

/-- When $p \in [0, 1]$, `binaryBaseMeasure x p` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_binaryBaseMeasure (x : Bool) {p : ℝ} (hp : IsUnitIntervalVal p) :
    IsProbabilityMeasure (binaryBaseMeasure x p) := by
  rw [binaryBaseMeasure_def]; exact isProbabilityMeasure_twoPoint hp

/-- When $p \in [0, 1]$, `binaryEffortMeasure x beneficial p` is a probability measure on
`Bool`. -/
theorem isProbabilityMeasure_binaryEffortMeasure (x beneficial : Bool) {p : ℝ}
    (hp : IsUnitIntervalVal p) : IsProbabilityMeasure (binaryEffortMeasure x beneficial p) := by
  rw [binaryEffortMeasure_def]
  split_ifs
  · infer_instance
  · exact isProbabilityMeasure_twoPoint (isUnitIntervalVal_binaryEffortSwitchProb hp)

/-- Exact probability of `{beneficial}` under `binaryBaseMeasure x p`. -/
theorem binaryBaseMeasure_real_singleton_beneficial (x beneficial : Bool) {p : ℝ}
    (hp : IsUnitIntervalVal p) :
    (binaryBaseMeasure x p).real {beneficial} = if x = beneficial then p else 1 - p := by
  rw [isUnitIntervalVal_iff] at hp; rw [Measure.real, binaryBaseMeasure_apply]
  cases x <;> cases beneficial <;> simp [ENNReal.toReal_ofReal, hp.1, sub_nonneg.mpr hp.2]

/-- Exact probability of `{beneficial}` under `binaryEffortMeasure x beneficial p`. -/
theorem binaryEffortMeasure_real_singleton_beneficial (x beneficial : Bool) {p : ℝ}
    (hp : IsUnitIntervalVal p) : (binaryEffortMeasure x beneficial p).real {beneficial} =
      if x = beneficial then 1 else binaryEffortSwitchProb p := by
  have hq := isUnitIntervalVal_binaryEffortSwitchProb hp
  rw [isUnitIntervalVal_iff, binaryEffortSwitchProb_apply] at hq
  rw [Measure.real, binaryEffortMeasure_apply, binaryEffortSwitchProb_apply]
  by_cases hx : x = beneficial
  · simp [hx]
  · have hmem : beneficial ∈ ({beneficial} : Set Bool) := Set.mem_singleton _
    have hnmem : x ∉ ({beneficial} : Set Bool) := fun h ↦ hx (Set.mem_singleton_iff.mp h)
    simp only [hx, ↓reduceIte, Set.indicator_of_mem hmem, Set.indicator_of_notMem hnmem,
      Pi.one_apply, mul_one, mul_zero, add_zero, ENNReal.toReal_ofReal hq.1]

/-- Effort never decreases the probability of landing in the beneficial binary category. -/
theorem binaryBase_beneficialProb_le_effort (x beneficial : Bool) {p : ℝ}
    (hp : IsUnitIntervalVal p) : (binaryBaseMeasure x p).real {beneficial} ≤
      (binaryEffortMeasure x beneficial p).real {beneficial} := by
  rw [binaryBaseMeasure_real_singleton_beneficial x beneficial hp,
    binaryEffortMeasure_real_singleton_beneficial x beneficial hp, binaryEffortSwitchProb_apply]
  rw [isUnitIntervalVal_iff] at hp; split_ifs <;> [exact hp.2; exact le_max_left _ _]

/-- Equivalence characterizing strict beneficial-category dominance for binary perturbations. -/
theorem binaryBase_beneficialProb_lt_effort_iff (x beneficial : Bool) {p : ℝ}
    (hp : IsUnitIntervalVal p) : (binaryBaseMeasure x p).real {beneficial} <
      (binaryEffortMeasure x beneficial p).real {beneficial} ↔
      (x = beneficial ∧ p < 1) ∨ (x ≠ beneficial ∧ 4 / 5 < p) := by
  rw [binaryBaseMeasure_real_singleton_beneficial x beneficial hp,
    binaryEffortMeasure_real_singleton_beneficial x beneficial hp, binaryEffortSwitchProb_apply]
  by_cases hx : x = beneficial
  · simp only [hx, ↓reduceIte, ne_eq, not_true_eq_false, false_and, or_false, true_and]
  · simp only [hx, ↓reduceIte, ne_eq, not_false_eq_true, false_and, true_and, false_or,
      lt_max_iff, lt_self_iff_false]
    constructor <;> intro h <;> linarith

/-- Sufficient conditions for effort to strictly increase beneficial-category probability. -/
theorem binaryBase_beneficialProb_lt_effort (x beneficial : Bool) {p : ℝ}
    (hp : IsUnitIntervalVal p) (h : (x = beneficial ∧ p < 1) ∨ (x ≠ beneficial ∧ 4 / 5 < p)) :
    (binaryBaseMeasure x p).real {beneficial} <
      (binaryEffortMeasure x beneficial p).real {beneficial} :=
  (binaryBase_beneficialProb_lt_effort_iff x beneficial hp).mpr h

end BinaryMeasures

section EmpiricalEstimator

/-- Number $n_r$ of simulated perturbations falling into the right branch $c \le \hat{x}$. -/
noncomputable def rightBranchSampleCount {n : ℕ} (samples : Fin n → ℝ) (c : ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ c ≤ samples i).card
lemma rightBranchSampleCount_def {n : ℕ} (samples : Fin n → ℝ) (c : ℝ) :
    rightBranchSampleCount samples c = (Finset.univ.filter fun i ↦ c ≤ samples i).card := by rfl
@[simp, grind =] lemma rightBranchSampleCount_apply {n : ℕ} (samples : Fin n → ℝ) (c : ℝ) :
    rightBranchSampleCount samples c = (Finset.univ.filter fun i ↦ c ≤ samples i).card := by rfl

/-- Number $n - n_r$ of simulated perturbations falling into the left branch $\hat{x} < c$. -/
noncomputable def leftBranchSampleCount {n : ℕ} (samples : Fin n → ℝ) (c : ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ samples i < c).card
lemma leftBranchSampleCount_def {n : ℕ} (samples : Fin n → ℝ) (c : ℝ) :
    leftBranchSampleCount samples c = (Finset.univ.filter fun i ↦ samples i < c).card := by rfl
@[simp, grind =] lemma leftBranchSampleCount_apply {n : ℕ} (samples : Fin n → ℝ) (c : ℝ) :
    leftBranchSampleCount samples c = (Finset.univ.filter fun i ↦ samples i < c).card := by rfl

/-- Frequentist empirical right-branch probability estimator $n_r / n$. -/
noncomputable def empiricalRightBranchProb {n : ℕ} (samples : Fin n → ℝ) (c : ℝ) : ℝ :=
  (rightBranchSampleCount samples c : ℝ) / (n : ℝ)
lemma empiricalRightBranchProb_def {n : ℕ} (samples : Fin n → ℝ) (c : ℝ) :
    empiricalRightBranchProb samples c = (rightBranchSampleCount samples c : ℝ) / (n : ℝ) := by rfl
@[simp, grind =] lemma empiricalRightBranchProb_apply {n : ℕ} (samples : Fin n → ℝ) (c : ℝ) :
    empiricalRightBranchProb samples c = (rightBranchSampleCount samples c : ℝ) / (n : ℝ) := by rfl

/-- Frequentist empirical left-branch probability estimator $(n - n_r) / n$. -/
noncomputable def empiricalLeftBranchProb {n : ℕ} (samples : Fin n → ℝ) (c : ℝ) : ℝ :=
  (leftBranchSampleCount samples c : ℝ) / (n : ℝ)
lemma empiricalLeftBranchProb_def {n : ℕ} (samples : Fin n → ℝ) (c : ℝ) :
    empiricalLeftBranchProb samples c = (leftBranchSampleCount samples c : ℝ) / (n : ℝ) := by rfl
@[simp, grind =] lemma empiricalLeftBranchProb_apply {n : ℕ} (samples : Fin n → ℝ) (c : ℝ) :
    empiricalLeftBranchProb samples c = (leftBranchSampleCount samples c : ℝ) / (n : ℝ) := by rfl

/-- The left-branch and right-branch sample counts partition the $n$ Monte Carlo draws. -/
theorem leftBranchSampleCount_add_rightBranchSampleCount {n : ℕ} (samples : Fin n → ℝ) (c : ℝ) :
    leftBranchSampleCount samples c + rightBranchSampleCount samples c = n := by
  rw [leftBranchSampleCount_apply, rightBranchSampleCount_apply]
  have hcomp : (Finset.univ.filter fun i : Fin n ↦ c ≤ samples i) =
      Finset.univ.filter fun i : Fin n ↦ ¬ samples i < c := by ext i; simp [not_lt]
  rw [hcomp, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- The empirical right-branch probability lies in $[0, 1]$. -/
theorem isUnitIntervalVal_empiricalRightBranchProb {n : ℕ} (samples : Fin n → ℝ) (c : ℝ) :
    IsUnitIntervalVal (empiricalRightBranchProb samples c) := by
  rw [isUnitIntervalVal_iff, empiricalRightBranchProb_apply]
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hle := leftBranchSampleCount_add_rightBranchSampleCount samples c
    exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr (by omega))

/-- The empirical left-branch probability lies in $[0, 1]$. -/
theorem isUnitIntervalVal_empiricalLeftBranchProb {n : ℕ} (samples : Fin n → ℝ) (c : ℝ) :
    IsUnitIntervalVal (empiricalLeftBranchProb samples c) := by
  rw [isUnitIntervalVal_iff, empiricalLeftBranchProb_apply]
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hle := leftBranchSampleCount_add_rightBranchSampleCount samples c
    exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr (by omega))

/-- For $n > 0$, the empirical left-branch and right-branch probabilities sum to $1$. -/
theorem empiricalLeftBranchProb_add_empiricalRightBranchProb {n : ℕ} (hn : 0 < n)
    (samples : Fin n → ℝ) (c : ℝ) :
    empiricalLeftBranchProb samples c + empiricalRightBranchProb samples c = 1 := by
  rw [empiricalLeftBranchProb_apply, empiricalRightBranchProb_apply, ← add_div, ← Nat.cast_add,
    leftBranchSampleCount_add_rightBranchSampleCount]
  exact div_self (Nat.cast_ne_zero.mpr hn.ne')

end EmpiricalEstimator

end Papers.arxiv_2412_03722
