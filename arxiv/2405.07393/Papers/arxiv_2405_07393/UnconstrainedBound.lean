module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meiyu Zhong, Ravi Tandon, "Intrinsic
   Fairness-Accuracy Tradeoffs under Equalized Odds", arXiv:2405.07393 (v1),
   https://arxiv.org/abs/2405.07393v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Papers.arxiv_2405_07393.Defs

import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Unconstrained Generalized Le Cam Accuracy Bound and Bayes Optimal Classifier (Theorem 1)

Formalizes Theorem 1, the Bayes optimal classifier analysis
(Equations (5)–(7)), and the balanced-prevalence minimization insight (Section III, lines 148–220)
of Meiyu Zhong and Ravi Tandon, *Intrinsic Fairness-Accuracy Tradeoffs under Equalized Odds*,
`arXiv:2405.07393v1`.

## Main declarations

- `Papers.arxiv_2405_07393.accuracy`, `Papers.arxiv_2405_07393.unconstrainedUpperBound`:
  binary classification accuracy $\mathrm{Acc}(f) = \mathbb{P}(f(X) = Y)$ and unconstrained upper
  bound $\overline{\mathrm{Acc}} = \max(1 - \alpha, \alpha) +
  \min(1 - \alpha, \alpha) \, d_{\mathrm{TV}}(P_1, P_0)$.
- `Papers.arxiv_2405_07393.accuracy_le_unconstrainedUpperBound`: Theorem 1, Part 1.
- `Papers.arxiv_2405_07393.half_add_half_tv_le_unconstrainedUpperBound`: minimum over
  $\alpha \in [0, 1]$ attained at balanced prevalence $\alpha = 1/2$ (Section III, line 162).
- `Papers.arxiv_2405_07393.posteriorProbOne`, `Papers.arxiv_2405_07393.bayesClassifier`,
  `Papers.arxiv_2405_07393.accuracy_le_accuracy_bayesClassifier`,
  `Papers.arxiv_2405_07393.accuracy_bayesClassifier_eq_integral_max`,
  `Papers.arxiv_2405_07393.accuracy_bayesClassifier_of_classCondDist_withDensity`,
  `Papers.arxiv_2405_07393.accuracy_bayesClassifier_eq_unconstrainedUpperBound`: Bayes optimal
  classifier, exact accuracy formulas (Equations (6)–(7)), and attainment at
  $\alpha \in \{0, 1/2, 1\}$ (Theorem 1, Part 2).

## Source correspondence

From `template_isit24.tex` (`arXiv:2405.07393v1`):
- `\label{The:generilized_le_cam}`, `\label{eq:unconstrained_acc}` (Theorem 1, lines 148–154):
  `unconstrainedUpperBound`, `accuracy_le_unconstrainedUpperBound`,
  `accuracy_bayesClassifier_eq_unconstrainedUpperBound`.
- Section III insight (line 162): `half_add_half_tv_le_unconstrainedUpperBound`.
- `\label{eq:gener_boun1}`, `\label{eq:gener_boun2}` (lines 165–205):
  `accuracy_eq_labelProbOne_mul_cond_add`, `accuracy_eq_form_a`, `accuracy_eq_form_b`,
  `accuracy_le_of_labelProbOne_le_half`, `accuracy_le_of_half_le_labelProbOne`.
- `\label{eq: bayes_optimal}`, `\label{eq:bayes_acc}` (lines 206–218): `posteriorProbOne`,
  `bayesClassifier`, `accuracy_bayesClassifier_eq_integral_max`,
  `accuracy_bayesClassifier_eq_half_add_half_integral_abs`,
  `accuracy_bayesClassifier_of_withDensity`,
  `accuracy_bayesClassifier_of_classCondDist_withDensity`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_07393

section UnconstrainedLeCamBound

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]

private lemma probReal_le_one_aux (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Set Ω) :
    μ.real s ≤ 1 := by
  calc
    μ.real s ≤ μ.real univ := measureReal_mono (subset_univ s)
    _ = 1 := probReal_univ

private lemma probReal_compl_aux (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Set Ω}
    (hs : MeasurableSet s) : μ.real sᶜ = 1 - μ.real s := by
  rw [measureReal_compl hs, probReal_univ]

/-- Classification accuracy $\mathrm{Acc}(f) = \mathbb{P}(f(X) = Y)$ of a binary classifier
$f : \mathcal{X} \to \mathrm{Fin}\,2$. -/
noncomputable def accuracy (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (f : 𝒳 → Fin 2) : ℝ :=
  μ.real {ω | f (X ω) = Y ω}

omit [MeasurableSpace 𝒳] in
theorem accuracy_def (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2) (f : 𝒳 → Fin 2) :
    accuracy μ X Y f = μ.real {ω | f (X ω) = Y ω} := by rfl

omit [MeasurableSpace 𝒳] in
@[simp]
theorem accuracy_nonneg (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2) (f : 𝒳 → Fin 2) :
    0 ≤ accuracy μ X Y f :=
  measureReal_nonneg

omit [MeasurableSpace 𝒳] in
/-- Under a probability measure $\mu$, $\mathrm{Acc}(f) \le 1$. -/
theorem accuracy_le_one (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → 𝒳)
    (Y : Ω → Fin 2) (f : 𝒳 → Fin 2) :
    accuracy μ X Y f ≤ 1 :=
  probReal_le_one_aux μ _

omit [MeasurableSpace 𝒳] in
/-- Under a probability measure $\mu$, $\mathrm{Acc}(f) \in [0, 1]$. -/
theorem accuracy_mem_Icc (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → 𝒳)
    (Y : Ω → Fin 2) (f : 𝒳 → Fin 2) :
    accuracy μ X Y f ∈ Icc (0 : ℝ) 1 :=
  ⟨accuracy_nonneg μ X Y f, accuracy_le_one μ X Y f⟩

/-- Indicator expectation representation $\mathrm{Acc}(f) = \mathbb{E}[\mathbbm{1}(f(X) = Y)]$. -/
theorem accuracy_eq_integral_indicator (μ : Measure Ω)
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {f : 𝒳 → Fin 2} (hf : Measurable f) :
    accuracy μ X Y f =
      ∫ ω, ({ω | f (X ω) = Y ω} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
  have hmeas : MeasurableSet {ω | f (X ω) = Y ω} := measurableSet_eq_fun (hf.comp hX) hY
  rw [integral_indicator_const 1 hmeas, smul_eq_mul, mul_one, accuracy_def]

/-- Partition of accuracy by true label $Y \in \{0, 1\}$:
$\mathrm{Acc}(f) = \mathbb{P}(Y = 1, f(X) = 1) + \mathbb{P}(Y = 0, f(X) = 0)$. -/
theorem accuracy_eq_add_inter (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {f : 𝒳 → Fin 2} (hf : Measurable f) :
    accuracy μ X Y f =
      μ.real (Y ⁻¹' {1} ∩ {ω | f (X ω) = 1}) +
        μ.real (Y ⁻¹' {0} ∩ {ω | f (X ω) = 0}) := by
  have h0 : MeasurableSet (Y ⁻¹' {0} ∩ {ω | f (X ω) = 0}) :=
    (hY (MeasurableSingletonClass.measurableSet_singleton 0)).inter
      ((hf.comp hX) (MeasurableSingletonClass.measurableSet_singleton 0))
  have hdisj : Disjoint (Y ⁻¹' {1} ∩ {ω | f (X ω) = 1}) (Y ⁻¹' {0} ∩ {ω | f (X ω) = 0}) := by
    rw [Set.disjoint_left]
    rintro ω ⟨hY1, _⟩ ⟨hY0, _⟩
    exact absurd (hY1.symm.trans hY0) (by decide)
  have hunion :
      {ω | f (X ω) = Y ω} =
        (Y ⁻¹' {1} ∩ {ω | f (X ω) = 1}) ∪ (Y ⁻¹' {0} ∩ {ω | f (X ω) = 0}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_singleton_iff]
    rcases Fin.exists_fin_two.mp ⟨Y ω, rfl⟩ with hYw | hYw <;> simp [hYw, eq_comm]
  rw [accuracy_def, hunion, measureReal_union hdisj h0]

/-- Total probability expansion of accuracy (Equation (2)):
$\mathrm{Acc}(f) = \alpha \, \mathbb{P}(f(X) = 1 \mid Y = 1) +
(1 - \alpha) \, \mathbb{P}(f(X) = 0 \mid Y = 0)$. -/
theorem accuracy_eq_labelProbOne_mul_cond_add (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {f : 𝒳 → Fin 2} (hf : Measurable f) :
    accuracy μ X Y f =
      labelProbOne μ Y * (μ[|Y ⁻¹' {1}]).real {ω | f (X ω) = 1} +
        (1 - labelProbOne μ Y) * (μ[|Y ⁻¹' {0}]).real {ω | f (X ω) = 0} := by
  have hY1 : MeasurableSet (Y ⁻¹' {(1 : Fin 2)}) :=
    hY (MeasurableSingletonClass.measurableSet_singleton 1)
  have hY0 : MeasurableSet (Y ⁻¹' {(0 : Fin 2)}) :=
    hY (MeasurableSingletonClass.measurableSet_singleton 0)
  rw [accuracy_eq_add_inter μ hX hY hf,
    ← measureReal_mul_cond_real μ hY1 {ω | f (X ω) = 1},
    ← measureReal_mul_cond_real μ hY0 {ω | f (X ω) = 0},
    measureReal_preimage_zero_eq_one_sub μ hY, ← labelProbOne_def]

/-- First rewritten form $(a)$ of accuracy in the proof of Theorem 1:
$\mathrm{Acc}(f) = \alpha \, \mathbb{P}(f(X) = 1 \mid Y = 1) +
(1 - \alpha) \, (1 - \mathbb{P}(f(X) = 1 \mid Y = 0))$. -/
theorem accuracy_eq_form_a (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {f : 𝒳 → Fin 2} (hf : Measurable f) :
    accuracy μ X Y f =
      labelProbOne μ Y * (μ[|Y ⁻¹' {1}]).real {ω | f (X ω) = 1} +
        (1 - labelProbOne μ Y) * (1 - (μ[|Y ⁻¹' {0}]).real {ω | f (X ω) = 1}) := by
  rw [accuracy_eq_labelProbOne_mul_cond_add μ hX hY hf]
  by_cases h0 : μ (Y ⁻¹' {0}) = 0
  · have hα : 1 - labelProbOne μ Y = 0 := by
      rw [← measureReal_preimage_zero_eq_one_sub μ hY, measureReal_def, h0, ENNReal.toReal_zero]
    simp [hα]
  · have : IsProbabilityMeasure (μ[|Y ⁻¹' {0}]) := cond_isProbabilityMeasure h0
    have hcompl : ({ω | f (X ω) = (1 : Fin 2)} : Set Ω)ᶜ = {ω | f (X ω) = 0} :=
      preimage_one_compl (f ∘ X)
    have hmeas1 : MeasurableSet {ω | f (X ω) = (1 : Fin 2)} :=
      (hf.comp hX) (MeasurableSingletonClass.measurableSet_singleton 1)
    rw [← hcompl, probReal_compl_aux _ hmeas1]

/-- Second rewritten form $(b)$ of accuracy in the proof of Theorem 1:
$\mathrm{Acc}(f) = \alpha \, (1 - \mathbb{P}(f(X) = 0 \mid Y = 1)) +
(1 - \alpha) \, \mathbb{P}(f(X) = 0 \mid Y = 0)$. -/
theorem accuracy_eq_form_b (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {f : 𝒳 → Fin 2} (hf : Measurable f) :
    accuracy μ X Y f =
      labelProbOne μ Y * (1 - (μ[|Y ⁻¹' {1}]).real {ω | f (X ω) = 0}) +
        (1 - labelProbOne μ Y) * (μ[|Y ⁻¹' {0}]).real {ω | f (X ω) = 0} := by
  rw [accuracy_eq_labelProbOne_mul_cond_add μ hX hY hf]
  by_cases h1 : μ (Y ⁻¹' {1}) = 0
  · have hα : labelProbOne μ Y = 0 := by
      rw [labelProbOne_def, measureReal_def, h1, ENNReal.toReal_zero]
    simp [hα]
  · have : IsProbabilityMeasure (μ[|Y ⁻¹' {1}]) := cond_isProbabilityMeasure h1
    have hcompl : ({ω | f (X ω) = (0 : Fin 2)} : Set Ω)ᶜ = {ω | f (X ω) = 1} :=
      preimage_zero_compl (f ∘ X)
    have hmeas0 : MeasurableSet {ω | f (X ω) = (0 : Fin 2)} :=
      (hf.comp hX) (MeasurableSingletonClass.measurableSet_singleton 0)
    rw [← hcompl, probReal_compl_aux _ hmeas0]

/-- Unconstrained generalized Le Cam accuracy upper bound (Equation `\label{eq:unconstrained_acc}`):
$\overline{\mathrm{Acc}} = \max(1 - \alpha, \alpha) +
\min(1 - \alpha, \alpha) \, d_{\mathrm{TV}}(P_1, P_0)$. -/
noncomputable def unconstrainedUpperBound (μ : Measure Ω) (X : Ω → 𝒳)
    (Y : Ω → Fin 2) : ℝ :=
  max (1 - labelProbOne μ Y) (labelProbOne μ Y) +
    min (1 - labelProbOne μ Y) (labelProbOne μ Y) *
      probTvDist (classCondDist μ X Y 1) (classCondDist μ X Y 0)

theorem unconstrainedUpperBound_def (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2) :
    unconstrainedUpperBound μ X Y =
      max (1 - labelProbOne μ Y) (labelProbOne μ Y) +
        min (1 - labelProbOne μ Y) (labelProbOne μ Y) *
          probTvDist (classCondDist μ X Y 1) (classCondDist μ X Y 0) := by rfl

/-- Low-prevalence ($\alpha \le 1/2$) unconstrained accuracy bound:
$\mathrm{Acc}(f) \le 1 - \alpha + \alpha \, d_{\mathrm{TV}}(P_0, P_1)$. -/
theorem accuracy_le_of_labelProbOne_le_half (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {f : 𝒳 → Fin 2} (hf : Measurable f) (hα : labelProbOne μ Y ≤ 1 / 2) :
    accuracy μ X Y f ≤
      1 - labelProbOne μ Y +
        labelProbOne μ Y * probTvDist (classCondDist μ X Y 0) (classCondDist μ X Y 1) := by
  by_cases h1 : μ (Y ⁻¹' {1}) = 0
  · have hα0 : labelProbOne μ Y = 0 := by
      rw [labelProbOne_def, measureReal_def, h1, ENNReal.toReal_zero]
    rw [hα0, sub_zero, zero_mul, add_zero]
    exact accuracy_le_one μ X Y f
  · have h0 : μ (Y ⁻¹' {0}) ≠ 0 := by
      intro h0_eq
      have hα1 : 1 - labelProbOne μ Y = 0 := by
        rw [← measureReal_preimage_zero_eq_one_sub μ hY, measureReal_def, h0_eq,
          ENNReal.toReal_zero]
      linarith
    have : IsProbabilityMeasure (classCondDist μ X Y 1) :=
      isProbabilityMeasure_classCondDist μ hX h1
    have : IsProbabilityMeasure (classCondDist μ X Y 0) :=
      isProbabilityMeasure_classCondDist μ hX h0
    have hP0_nonneg : 0 ≤ (μ[|Y ⁻¹' {0}]).real {ω | f (X ω) = 1} := measureReal_nonneg
    have hdiff :
        (μ[|Y ⁻¹' {1}]).real {ω | f (X ω) = 1} - (μ[|Y ⁻¹' {0}]).real {ω | f (X ω) = 1} ≤
          probTvDist (classCondDist μ X Y 0) (classCondDist μ X Y 1) := by
      rw [← classCondDist_real_preimage μ hX Y 1 hf 1,
        ← classCondDist_real_preimage μ hX Y 0 hf 1, probTvDist_comm]
      exact (le_abs_self _).trans
        (abs_measureReal_sub_le_probTvDist (classCondDist μ X Y 1) (classCondDist μ X Y 0)
          (hf (MeasurableSingletonClass.measurableSet_singleton 1)))
    rw [accuracy_eq_form_a μ hX hY hf]
    nlinarith [labelProbOne_nonneg μ Y]

/-- High-prevalence ($\alpha \ge 1/2$) unconstrained accuracy bound:
$\mathrm{Acc}(f) \le \alpha + (1 - \alpha) \, d_{\mathrm{TV}}(P_1, P_0)$. -/
theorem accuracy_le_of_half_le_labelProbOne (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {f : 𝒳 → Fin 2} (hf : Measurable f) (hα : 1 / 2 ≤ labelProbOne μ Y) :
    accuracy μ X Y f ≤
      labelProbOne μ Y +
        (1 - labelProbOne μ Y) * probTvDist (classCondDist μ X Y 1) (classCondDist μ X Y 0) := by
  by_cases h0 : μ (Y ⁻¹' {0}) = 0
  · have hα1 : labelProbOne μ Y = 1 := by
      have hsub : 1 - labelProbOne μ Y = 0 := by
        rw [← measureReal_preimage_zero_eq_one_sub μ hY, measureReal_def, h0, ENNReal.toReal_zero]
      linarith
    rw [hα1, sub_self, zero_mul, add_zero]
    exact accuracy_le_one μ X Y f
  · have h1 : μ (Y ⁻¹' {1}) ≠ 0 := by
      intro h1_eq
      have hα0 : labelProbOne μ Y = 0 := by
        rw [labelProbOne_def, measureReal_def, h1_eq, ENNReal.toReal_zero]
      linarith
    have : IsProbabilityMeasure (classCondDist μ X Y 1) :=
      isProbabilityMeasure_classCondDist μ hX h1
    have : IsProbabilityMeasure (classCondDist μ X Y 0) :=
      isProbabilityMeasure_classCondDist μ hX h0
    have hP1_nonneg : 0 ≤ (μ[|Y ⁻¹' {1}]).real {ω | f (X ω) = 0} := measureReal_nonneg
    have hdiff :
        (μ[|Y ⁻¹' {0}]).real {ω | f (X ω) = 0} - (μ[|Y ⁻¹' {1}]).real {ω | f (X ω) = 0} ≤
          probTvDist (classCondDist μ X Y 1) (classCondDist μ X Y 0) := by
      rw [← classCondDist_real_preimage μ hX Y 0 hf 0,
        ← classCondDist_real_preimage μ hX Y 1 hf 0, probTvDist_comm]
      exact (le_abs_self _).trans
        (abs_measureReal_sub_le_probTvDist (classCondDist μ X Y 0) (classCondDist μ X Y 1)
          (hf (MeasurableSingletonClass.measurableSet_singleton 0)))
    have h1sub : 0 ≤ 1 - labelProbOne μ Y := sub_nonneg.mpr (labelProbOne_le_one μ Y)
    rw [accuracy_eq_form_b μ hX hY hf]
    nlinarith

/-- **Theorem 1, Part 1** (`\label{The:generilized_le_cam}`, Unconstrained Upper Bound on Accuracy):
for any binary classifier $f : \mathcal{X} \to \mathrm{Fin}\,2$,
$\mathrm{Acc}(f) \le \overline{\mathrm{Acc}} = \max(1 - \alpha, \alpha) +
\min(1 - \alpha, \alpha) \, d_{\mathrm{TV}}(P_1, P_0)$. -/
theorem accuracy_le_unconstrainedUpperBound (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {f : 𝒳 → Fin 2} (hf : Measurable f) :
    accuracy μ X Y f ≤ unconstrainedUpperBound μ X Y := by
  rw [unconstrainedUpperBound_def]
  rcases le_total (labelProbOne μ Y) (1 / 2) with hα | hα
  · have hmax : max (1 - labelProbOne μ Y) (labelProbOne μ Y) = 1 - labelProbOne μ Y :=
      max_eq_left (by linarith)
    have hmin : min (1 - labelProbOne μ Y) (labelProbOne μ Y) = labelProbOne μ Y :=
      min_eq_right (by linarith)
    rw [hmax, hmin, probTvDist_comm]
    exact accuracy_le_of_labelProbOne_le_half μ hX hY hf hα
  · have hmax : max (1 - labelProbOne μ Y) (labelProbOne μ Y) = labelProbOne μ Y :=
      max_eq_right (by linarith)
    have hmin : min (1 - labelProbOne μ Y) (labelProbOne μ Y) = 1 - labelProbOne μ Y :=
      min_eq_left (by linarith)
    rw [hmax, hmin]
    exact accuracy_le_of_half_le_labelProbOne μ hX hY hf hα

/-- **Balanced-prevalence minimization insight** (Section III, line 162):
when $P_1, P_0$ are probability measures (so $d_{\mathrm{TV}}(P_1, P_0) \le 1$), the unconstrained
accuracy bound satisfies
$\frac{1}{2} + \frac{1}{2} \, d_{\mathrm{TV}}(P_1, P_0) \le \overline{\mathrm{Acc}}$,
with equality at balanced prevalence $\alpha = 1/2$. -/
theorem half_add_half_tv_le_unconstrainedUpperBound (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2}
    (h1 : μ (Y ⁻¹' {1}) ≠ 0) (h0 : μ (Y ⁻¹' {0}) ≠ 0) :
    (1 / 2 : ℝ) + (1 / 2 : ℝ) * probTvDist (classCondDist μ X Y 1) (classCondDist μ X Y 0) ≤
      unconstrainedUpperBound μ X Y := by
  have : IsProbabilityMeasure (classCondDist μ X Y 1) :=
    isProbabilityMeasure_classCondDist μ hX h1
  have : IsProbabilityMeasure (classCondDist μ X Y 0) :=
    isProbabilityMeasure_classCondDist μ hX h0
  have htv_le : probTvDist (classCondDist μ X Y 1) (classCondDist μ X Y 0) ≤ 1 :=
    probTvDist_le_one _ _
  rw [unconstrainedUpperBound_def]
  rcases le_total (labelProbOne μ Y) (1 / 2) with hα | hα
  · rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    nlinarith
  · rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    nlinarith

/-! ### Bayes Optimal Classifier and Attainment of the Unconstrained Bound -/

/-- Posterior class-$1$ probability $\phi(x) = \mathbb{P}(Y = 1 \mid X = x)$, defined as the
Radon–Nikodym derivative of $X_* (\mu\rvert_{Y = 1})$ with respect to $P = X_* \mu$. -/
noncomputable def posteriorProbOne (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (x : 𝒳) : ℝ :=
  ((Measure.map X (μ.restrict (Y ⁻¹' {1}))).rnDeriv (featureDist μ X) x).toReal

theorem posteriorProbOne_def (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2) (x : 𝒳) :
    posteriorProbOne μ X Y x =
      ((Measure.map X (μ.restrict (Y ⁻¹' {1}))).rnDeriv (featureDist μ X) x).toReal := by rfl

/-- The posterior class-$1$ probability $\phi(x) = \mathbb{P}(Y = 1 \mid X = x)$ is measurable. -/
@[fun_prop]
theorem measurable_posteriorProbOne (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2) :
    Measurable (posteriorProbOne μ X Y) := by
  change Measurable fun x ↦
    ((Measure.map X (μ.restrict (Y ⁻¹' {1}))).rnDeriv (featureDist μ X) x).toReal
  exact (Measure.measurable_rnDeriv _ _).ennreal_toReal

@[simp]
theorem posteriorProbOne_nonneg (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2) (x : 𝒳) :
    0 ≤ posteriorProbOne μ X Y x := by
  rw [posteriorProbOne_def]
  exact ENNReal.toReal_nonneg

private lemma integrable_posteriorProbOne (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → 𝒳) (Y : Ω → Fin 2) :
    Integrable (posteriorProbOne μ X Y) (featureDist μ X) := by
  have : IsFiniteMeasure (Measure.map X (μ.restrict (Y ⁻¹' {1}))) :=
    Measure.isFiniteMeasure_map _ X
  change Integrable
    (fun x ↦ ((Measure.map X (μ.restrict (Y ⁻¹' {1}))).rnDeriv (featureDist μ X) x).toReal)
    (featureDist μ X)
  exact Measure.integrable_toReal_rnDeriv

private lemma map_restrict_one_add_zero (μ : Measure Ω) {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → Fin 2} (hY : Measurable Y) :
    Measure.map X (μ.restrict (Y ⁻¹' {1})) + Measure.map X (μ.restrict (Y ⁻¹' {0})) =
      featureDist μ X := by
  have hY1 : MeasurableSet (Y ⁻¹' {(1 : Fin 2)}) :=
    hY (MeasurableSingletonClass.measurableSet_singleton 1)
  rw [featureDist_def, ← Measure.map_add _ _ hX, ← preimage_one_compl Y,
    Measure.restrict_add_restrict_compl hY1]

private lemma map_restrict_one_le_featureDist (μ : Measure Ω) {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → Fin 2} (hY : Measurable Y) :
    Measure.map X (μ.restrict (Y ⁻¹' {1})) ≤ featureDist μ X := by
  rw [← map_restrict_one_add_zero μ hX hY]
  exact Measure.le_add_right le_rfl

/-- The posterior class-$1$ probability satisfies $\phi(x) \le 1$ almost everywhere under
$P = X_* \mu$. -/
theorem posteriorProbOne_le_one_ae (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y) :
    ∀ᵐ x ∂featureDist μ X, posteriorProbOne μ X Y x ≤ 1 := by
  have : IsFiniteMeasure (featureDist μ X) := by
    rw [featureDist_def]; exact Measure.isFiniteMeasure_map μ X
  have hle := Measure.rnDeriv_le_one_of_le (map_restrict_one_le_featureDist μ hX hY)
  filter_upwards [hle] with x hx
  rw [posteriorProbOne_def]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hx).trans_eq ENNReal.toReal_one

private lemma setIntegral_posteriorProbOne (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y) (S : Set 𝒳) :
    ∫ x in S, posteriorProbOne μ X Y x ∂featureDist μ X =
      (Measure.map X (μ.restrict (Y ⁻¹' {1}))).real S := by
  have : IsFiniteMeasure (featureDist μ X) := by
    rw [featureDist_def]; exact Measure.isFiniteMeasure_map μ X
  have : IsFiniteMeasure (Measure.map X (μ.restrict (Y ⁻¹' {1}))) :=
    Measure.isFiniteMeasure_map _ X
  have hac : Measure.map X (μ.restrict (Y ⁻¹' {1})) ≪ featureDist μ X :=
    Measure.absolutelyContinuous_of_le (map_restrict_one_le_featureDist μ hX hY)
  exact Measure.setIntegral_toReal_rnDeriv hac S

private lemma measureReal_add_apply {ν₁ ν₂ : Measure 𝒳} [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] (S : Set 𝒳) :
    (ν₁ + ν₂).real S = ν₁.real S + ν₂.real S := by
  rw [measureReal_def, add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    measureReal_def, measureReal_def]

private lemma setIntegral_one_sub_posteriorProbOne (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    (S : Set 𝒳) :
    ∫ x in S, (1 - posteriorProbOne μ X Y x) ∂featureDist μ X =
      (Measure.map X (μ.restrict (Y ⁻¹' {0}))).real S := by
  have : IsFiniteMeasure (featureDist μ X) := by
    rw [featureDist_def]; exact Measure.isFiniteMeasure_map μ X
  have : IsFiniteMeasure (Measure.map X (μ.restrict (Y ⁻¹' {1}))) :=
    Measure.isFiniteMeasure_map _ X
  have : IsFiniteMeasure (Measure.map X (μ.restrict (Y ⁻¹' {0}))) :=
    Measure.isFiniteMeasure_map _ X
  have hint : Integrable (posteriorProbOne μ X Y) (featureDist μ X) :=
    integrable_posteriorProbOne μ X Y
  rw [integral_sub (integrableOn_const (measure_ne_top _ _)) hint.integrableOn,
    setIntegral_one_eq_measureReal, setIntegral_posteriorProbOne μ hX hY S,
    ← map_restrict_one_add_zero μ hX hY, measureReal_add_apply]
  ring

/-- Integral formula for the accuracy of any measurable binary classifier $f$ in terms of the
posterior $\phi(x) = \mathbb{P}(Y = 1 \mid X = x)$:
$\mathrm{Acc}(f) = \int_{f(x) = 1} \phi(x) \,\mathrm{d}P(x) +
\int_{f(x) = 0} (1 - \phi(x)) \,\mathrm{d}P(x)$. -/
theorem accuracy_eq_setIntegral_posteriorProbOne (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {f : 𝒳 → Fin 2} (hf : Measurable f) :
    accuracy μ X Y f =
      (∫ x in f ⁻¹' {1}, posteriorProbOne μ X Y x ∂featureDist μ X) +
        ∫ x in f ⁻¹' {0}, (1 - posteriorProbOne μ X Y x) ∂featureDist μ X := by
  have hS1 : MeasurableSet (f ⁻¹' {(1 : Fin 2)}) :=
    hf (MeasurableSingletonClass.measurableSet_singleton 1)
  have hS0 : MeasurableSet (f ⁻¹' {(0 : Fin 2)}) :=
    hf (MeasurableSingletonClass.measurableSet_singleton 0)
  have hY1 : MeasurableSet (Y ⁻¹' {(1 : Fin 2)}) :=
    hY (MeasurableSingletonClass.measurableSet_singleton 1)
  have hY0 : MeasurableSet (Y ⁻¹' {(0 : Fin 2)}) :=
    hY (MeasurableSingletonClass.measurableSet_singleton 0)
  rw [setIntegral_posteriorProbOne μ hX hY (f ⁻¹' {1}),
    setIntegral_one_sub_posteriorProbOne μ hX hY (f ⁻¹' {0}),
    accuracy_eq_add_inter μ hX hY hf]
  congr 1
  · symm
    rw [measureReal_def, Measure.map_apply hX hS1, Measure.restrict_apply' hY1, Set.inter_comm]
    rfl
  · symm
    rw [measureReal_def, Measure.map_apply hX hS0, Measure.restrict_apply' hY0, Set.inter_comm]
    rfl

/-- Bayes optimal classifier $f_{\mathrm{Bayes}}(x)$ (Equation `\label{eq: bayes_optimal}`):
predicts $1$ when $\phi(x) \ge 1 - \phi(x)$ and $0$ otherwise. -/
noncomputable def bayesClassifier (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (x : 𝒳) : Fin 2 := by
  classical
  exact if 1 - posteriorProbOne μ X Y x ≤ posteriorProbOne μ X Y x then 1 else 0

theorem bayesClassifier_def (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2) (x : 𝒳) :
    bayesClassifier μ X Y x =
      @ite _ (1 - posteriorProbOne μ X Y x ≤ posteriorProbOne μ X Y x)
        (Classical.propDecidable _) 1 0 := by rfl

/-- The Bayes optimal classifier $f_{\mathrm{Bayes}} : \mathcal{X} \to \mathrm{Fin}\,2$ is
measurable. -/
@[fun_prop]
theorem measurable_bayesClassifier (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2) :
    Measurable (bayesClassifier μ X Y) := by
  classical
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le (measurable_const.sub (measurable_posteriorProbOne μ X Y))
    (measurable_posteriorProbOne μ X Y)

@[simp]
theorem bayesClassifier_preimage_one (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2) :
    bayesClassifier μ X Y ⁻¹' {1} =
      {x | 1 - posteriorProbOne μ X Y x ≤ posteriorProbOne μ X Y x} := by
  ext x
  simp [bayesClassifier_def]

@[simp]
theorem bayesClassifier_preimage_zero (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2) :
    bayesClassifier μ X Y ⁻¹' {0} =
      {x | 1 - posteriorProbOne μ X Y x ≤ posteriorProbOne μ X Y x}ᶜ := by
  rw [← preimage_one_compl (bayesClassifier μ X Y), bayesClassifier_preimage_one]

/-- Exact expectation formula for the accuracy of the Bayes optimal classifier (Equation (6)):
$\mathrm{Acc}(f_{\mathrm{Bayes}}) = \mathbb{E}_X[\max(\phi(X), 1 - \phi(X))]$. -/
theorem accuracy_bayesClassifier_eq_integral_max (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y) :
    accuracy μ X Y (bayesClassifier μ X Y) =
      ∫ x, max (posteriorProbOne μ X Y x) (1 - posteriorProbOne μ X Y x) ∂featureDist μ X := by
  have : IsFiniteMeasure (featureDist μ X) := by
    rw [featureDist_def]; exact Measure.isFiniteMeasure_map μ X
  have hint_phi : Integrable (posteriorProbOne μ X Y) (featureDist μ X) :=
    integrable_posteriorProbOne μ X Y
  have hint_max :
      Integrable (fun x ↦ max (posteriorProbOne μ X Y x) (1 - posteriorProbOne μ X Y x))
        (featureDist μ X) :=
    hint_phi.sup ((integrable_const 1).sub hint_phi)
  let B₁ : Set 𝒳 := {x | 1 - posteriorProbOne μ X Y x ≤ posteriorProbOne μ X Y x}
  have hB₁ : MeasurableSet B₁ :=
    measurableSet_le (measurable_const.sub (measurable_posteriorProbOne μ X Y))
      (measurable_posteriorProbOne μ X Y)
  rw [accuracy_eq_setIntegral_posteriorProbOne μ hX hY (measurable_bayesClassifier μ X Y),
    bayesClassifier_preimage_one, bayesClassifier_preimage_zero,
    ← integral_add_compl hB₁ hint_max]
  congr 1
  · refine setIntegral_congr_fun hB₁ fun x hx ↦ ?_
    exact (max_eq_left hx).symm
  · refine setIntegral_congr_fun hB₁.compl fun x hx ↦ ?_
    exact (max_eq_right (le_of_not_ge hx)).symm

/-- **Bayes optimality**: every measurable binary classifier $f : \mathcal{X} \to \mathrm{Fin}\,2$
satisfies $\mathrm{Acc}(f) \le \mathrm{Acc}(f_{\mathrm{Bayes}})$. -/
theorem accuracy_le_accuracy_bayesClassifier (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {f : 𝒳 → Fin 2} (hf : Measurable f) :
    accuracy μ X Y f ≤ accuracy μ X Y (bayesClassifier μ X Y) := by
  have : IsFiniteMeasure (featureDist μ X) := by
    rw [featureDist_def]; exact Measure.isFiniteMeasure_map μ X
  have hint_phi : Integrable (posteriorProbOne μ X Y) (featureDist μ X) :=
    integrable_posteriorProbOne μ X Y
  have hint_sub : Integrable (fun x ↦ 1 - posteriorProbOne μ X Y x) (featureDist μ X) :=
    (integrable_const 1).sub hint_phi
  have hint_max :
      Integrable (fun x ↦ max (posteriorProbOne μ X Y x) (1 - posteriorProbOne μ X Y x))
        (featureDist μ X) :=
    hint_phi.sup hint_sub
  have hS1 : MeasurableSet (f ⁻¹' {(1 : Fin 2)}) :=
    hf (MeasurableSingletonClass.measurableSet_singleton 1)
  have hcompl : (f ⁻¹' {(1 : Fin 2)})ᶜ = f ⁻¹' {(0 : Fin 2)} := preimage_one_compl f
  rw [accuracy_eq_setIntegral_posteriorProbOne μ hX hY hf,
    accuracy_bayesClassifier_eq_integral_max μ hX hY,
    ← integral_add_compl hS1 hint_max, hcompl]
  refine add_le_add ?_ ?_
  · exact setIntegral_mono hint_phi.integrableOn hint_max.integrableOn fun x ↦ le_max_left _ _
  · exact setIntegral_mono hint_sub.integrableOn hint_max.integrableOn fun x ↦ le_max_right _ _

/-- Absolute-value expectation formula for the accuracy of the Bayes optimal classifier:
$\mathrm{Acc}(f_{\mathrm{Bayes}}) = \frac{1}{2} +
\frac{1}{2} \int |\phi(x) - (1 - \phi(x))| \,\mathrm{d}P(x)$. -/
theorem accuracy_bayesClassifier_eq_half_add_half_integral_abs (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → Fin 2} (hY : Measurable Y) :
    accuracy μ X Y (bayesClassifier μ X Y) =
      (1 / 2 : ℝ) +
        (1 / 2 : ℝ) *
          ∫ x, |posteriorProbOne μ X Y x - (1 - posteriorProbOne μ X Y x)| ∂featureDist μ X := by
  have : IsProbabilityMeasure (featureDist μ X) := isProbabilityMeasure_featureDist μ hX
  have hint_phi : Integrable (posteriorProbOne μ X Y) (featureDist μ X) :=
    integrable_posteriorProbOne μ X Y
  have hint_abs :
      Integrable (fun x ↦ |posteriorProbOne μ X Y x - (1 - posteriorProbOne μ X Y x)|)
        (featureDist μ X) :=
    (hint_phi.sub ((integrable_const 1).sub hint_phi)).abs
  have hpt (x : 𝒳) :
      max (posteriorProbOne μ X Y x) (1 - posteriorProbOne μ X Y x) =
        (1 / 2 : ℝ) +
          (1 / 2 : ℝ) * |posteriorProbOne μ X Y x - (1 - posteriorProbOne μ X Y x)| := by
    rcases le_total (posteriorProbOne μ X Y x) (1 - posteriorProbOne μ X Y x) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [accuracy_bayesClassifier_eq_integral_max μ hX hY]
  simp_rw [hpt]
  rw [integral_add (integrable_const _) (hint_abs.const_mul _), integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_const_mul]

/-- Total-variation representation of the Bayes optimal classifier accuracy:
$\mathrm{Acc}(f_{\mathrm{Bayes}}) = \frac{1}{2} +
\frac{1}{2} \, \mathrm{tvDist}(X_*(\mu\rvert_{Y=1}), X_*(\mu\rvert_{Y=0}))$. -/
theorem accuracy_bayesClassifier_eq_half_add_half_tvDist (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → Fin 2} (hY : Measurable Y) :
    accuracy μ X Y (bayesClassifier μ X Y) =
      (1 / 2 : ℝ) +
        (1 / 2 : ℝ) *
          tvDist (Measure.map X (μ.restrict (Y ⁻¹' {1})))
            (Measure.map X (μ.restrict (Y ⁻¹' {0}))) := by
  set M₁ := Measure.map X (μ.restrict (Y ⁻¹' {1}))
  set M₀ := Measure.map X (μ.restrict (Y ⁻¹' {0}))
  have : IsProbabilityMeasure (featureDist μ X) := isProbabilityMeasure_featureDist μ hX
  have : IsFiniteMeasure M₁ := Measure.isFiniteMeasure_map _ X
  have : IsFiniteMeasure M₀ := Measure.isFiniteMeasure_map _ X
  let B₁ : Set 𝒳 := {x | 1 - posteriorProbOne μ X Y x ≤ posteriorProbOne μ X Y x}
  have hB₁ : MeasurableSet B₁ :=
    measurableSet_le (measurable_const.sub (measurable_posteriorProbOne μ X Y))
      (measurable_posteriorProbOne μ X Y)
  have hint_phi : Integrable (posteriorProbOne μ X Y) (featureDist μ X) :=
    integrable_posteriorProbOne μ X Y
  have hint_sub : Integrable (fun x ↦ 1 - posteriorProbOne μ X Y x) (featureDist μ X) :=
    (integrable_const 1).sub hint_phi
  have hle_B₁ : M₀.restrict B₁ ≤ M₁.restrict B₁ := by
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    have hAB : MeasurableSet (A ∩ B₁) := hA.inter hB₁
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
      ← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _),
      ← measureReal_def, ← measureReal_def,
      ← setIntegral_posteriorProbOne μ hX hY (A ∩ B₁),
      ← setIntegral_one_sub_posteriorProbOne μ hX hY (A ∩ B₁)]
    exact setIntegral_mono_on hint_sub.integrableOn hint_phi.integrableOn hAB
      fun x hx ↦ hx.2
  have hle_B₁c : M₁.restrict B₁ᶜ ≤ M₀.restrict B₁ᶜ := by
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    have hAB : MeasurableSet (A ∩ B₁ᶜ) := hA.inter hB₁.compl
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
      ← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _),
      ← measureReal_def, ← measureReal_def,
      ← setIntegral_posteriorProbOne μ hX hY (A ∩ B₁ᶜ),
      ← setIntegral_one_sub_posteriorProbOne μ hX hY (A ∩ B₁ᶜ)]
    exact setIntegral_mono_on hint_phi.integrableOn hint_sub.integrableOn hAB
      fun x hx ↦ le_of_not_ge hx.2
  have htv :
      tvDist M₁ M₀ = (M₁.real B₁ - M₀.real B₁) + (M₀.real B₁ᶜ - M₁.real B₁ᶜ) := by
    rw [← tvDist_restrict_add_compl (μ := M₁) (ν := M₀) hB₁,
      tvDist_of_ge hle_B₁, tvDist_of_le hle_B₁c,
      measureReal_restrict_apply_univ, measureReal_restrict_apply_univ,
      measureReal_restrict_apply_univ, measureReal_restrict_apply_univ]
  have htot :
      (M₁.real B₁ + M₁.real B₁ᶜ) + (M₀.real B₁ + M₀.real B₁ᶜ) = 1 := by
    rw [measureReal_add_measureReal_compl hB₁, measureReal_add_measureReal_compl hB₁,
      ← measureReal_add_apply, map_restrict_one_add_zero μ hX hY, probReal_univ]
  have hacc :
      accuracy μ X Y (bayesClassifier μ X Y) = M₁.real B₁ + M₀.real B₁ᶜ := by
    rw [accuracy_eq_setIntegral_posteriorProbOne μ hX hY (measurable_bayesClassifier μ X Y),
      bayesClassifier_preimage_one, bayesClassifier_preimage_zero,
      setIntegral_posteriorProbOne μ hX hY B₁,
      setIntegral_one_sub_posteriorProbOne μ hX hY B₁ᶜ]
  linarith

/-- Density representation of the Bayes optimal classifier accuracy
(Equation (7)): when $X_*(\mu\rvert_{Y=1}) = \alpha p_1 \,\mathrm{d}\nu$
and $X_*(\mu\rvert_{Y=0}) = (1 - \alpha) p_0 \,\mathrm{d}\nu$,
$\mathrm{Acc}(f_{\mathrm{Bayes}}) = \frac{1}{2} +
\frac{1}{2} \int |\alpha p_1(x) - (1 - \alpha) p_0(x)| \,\mathrm{d}\nu(x)$. -/
theorem accuracy_bayesClassifier_of_withDensity (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    (ν : Measure 𝒳) {p₁ p₀ : 𝒳 → ℝ}
    (hp₁ : Integrable p₁ ν) (hp₀ : Integrable p₀ ν)
    (hp₁0 : ∀ᵐ x ∂ν, 0 ≤ p₁ x) (hp₀0 : ∀ᵐ x ∂ν, 0 ≤ p₀ x)
    (hM₁ : Measure.map X (μ.restrict (Y ⁻¹' {1})) =
      ν.withDensity fun x ↦ ENNReal.ofReal (labelProbOne μ Y * p₁ x))
    (hM₀ : Measure.map X (μ.restrict (Y ⁻¹' {0})) =
      ν.withDensity fun x ↦ ENNReal.ofReal ((1 - labelProbOne μ Y) * p₀ x)) :
    accuracy μ X Y (bayesClassifier μ X Y) =
      (1 / 2 : ℝ) +
        (1 / 2 : ℝ) *
          ∫ x, |labelProbOne μ Y * p₁ x - (1 - labelProbOne μ Y) * p₀ x| ∂ν := by
  have h1sub : 0 ≤ 1 - labelProbOne μ Y := sub_nonneg.mpr (labelProbOne_le_one μ Y)
  have htv := InformationTheory.probTvDist_withDensity_eq_half_integral ν
    (hp₁.const_mul (labelProbOne μ Y)) (hp₀.const_mul (1 - labelProbOne μ Y))
    (hp₁0.mono fun x hx ↦ mul_nonneg (labelProbOne_nonneg μ Y) hx)
    (hp₀0.mono fun x hx ↦ mul_nonneg h1sub hx)
  rw [accuracy_bayesClassifier_eq_half_add_half_tvDist μ hX hY, hM₁, hM₀]
  rw [probTvDist_def] at htv
  linarith

/-- Class-conditional density form of Equation (7): when
$P_1 = p_1 \,\mathrm{d}\nu$ and $P_0 = p_0 \,\mathrm{d}\nu$ are the class-conditional feature
densities, $\mathrm{Acc}(f_{\mathrm{Bayes}}) = \frac{1}{2} +
\frac{1}{2} \int |\alpha p_1(x) - (1 - \alpha) p_0(x)| \,\mathrm{d}\nu(x)$. -/
theorem accuracy_bayesClassifier_of_classCondDist_withDensity (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    (ν : Measure 𝒳) {p₁ p₀ : 𝒳 → ℝ}
    (hp₁ : Integrable p₁ ν) (hp₀ : Integrable p₀ ν)
    (hp₁0 : ∀ᵐ x ∂ν, 0 ≤ p₁ x) (hp₀0 : ∀ᵐ x ∂ν, 0 ≤ p₀ x)
    (h1 : μ (Y ⁻¹' {1}) ≠ 0) (h0 : μ (Y ⁻¹' {0}) ≠ 0)
    (hP₁ : classCondDist μ X Y 1 = ν.withDensity fun x ↦ ENNReal.ofReal (p₁ x))
    (hP₀ : classCondDist μ X Y 0 = ν.withDensity fun x ↦ ENNReal.ofReal (p₀ x)) :
    accuracy μ X Y (bayesClassifier μ X Y) =
      (1 / 2 : ℝ) +
        (1 / 2 : ℝ) *
          ∫ x, |labelProbOne μ Y * p₁ x - (1 - labelProbOne μ Y) * p₀ x| ∂ν := by
  have hsmul_wd (c : ENNReal) (hc : c ≠ ⊤) (g : 𝒳 → ENNReal) :
      c • ν.withDensity g = ν.withDensity fun x ↦ c * g x := by
    refine Measure.ext fun s hs ↦ ?_
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs,
      lintegral_const_mul' _ _ hc]
  have hM₁ : Measure.map X (μ.restrict (Y ⁻¹' {1})) =
      ν.withDensity fun x ↦ ENNReal.ofReal (labelProbOne μ Y * p₁ x) := by
    have hsmul : Measure.map X (μ.restrict (Y ⁻¹' {1})) =
        (μ (Y ⁻¹' {1})) • classCondDist μ X Y 1 := by
      rw [classCondDist_def, ProbabilityTheory.cond, ← Measure.map_smul, smul_smul,
        ENNReal.mul_inv_cancel h1 (measure_ne_top _ _), one_smul]
      exact hX.aemeasurable
    rw [hsmul, hP₁, hsmul_wd _ (measure_ne_top _ _),
      ← ofReal_measureReal (μ := μ) (s := Y ⁻¹' {1}), ← labelProbOne_def]
    refine withDensity_congr_ae ?_
    filter_upwards with x
    rw [ENNReal.ofReal_mul (labelProbOne_nonneg μ Y)]
  have hM₀ : Measure.map X (μ.restrict (Y ⁻¹' {0})) =
      ν.withDensity fun x ↦ ENNReal.ofReal ((1 - labelProbOne μ Y) * p₀ x) := by
    have h1sub : 0 ≤ 1 - labelProbOne μ Y := sub_nonneg.mpr (labelProbOne_le_one μ Y)
    have hsmul : Measure.map X (μ.restrict (Y ⁻¹' {0})) =
        (μ (Y ⁻¹' {0})) • classCondDist μ X Y 0 := by
      rw [classCondDist_def, ProbabilityTheory.cond, ← Measure.map_smul, smul_smul,
        ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_smul]
      exact hX.aemeasurable
    rw [hsmul, hP₀, hsmul_wd _ (measure_ne_top _ _),
      ← ofReal_measureReal (μ := μ) (s := Y ⁻¹' {0}),
      measureReal_preimage_zero_eq_one_sub μ hY]
    refine withDensity_congr_ae ?_
    filter_upwards with x
    rw [ENNReal.ofReal_mul h1sub]
  exact accuracy_bayesClassifier_of_withDensity μ hX hY ν hp₁ hp₀ hp₁0 hp₀0 hM₁ hM₀

/-- **Theorem 1, Part 2** (`\label{The:generilized_le_cam}`, Attainment by the Bayes Optimal
Classifier): when $\alpha \in \{0, 1/2, 1\}$, the Bayes optimal classifier attains the
unconstrained accuracy upper bound:
$\mathrm{Acc}(f_{\mathrm{Bayes}}) = \overline{\mathrm{Acc}}$. -/
theorem accuracy_bayesClassifier_eq_unconstrainedUpperBound (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → Fin 2} (hY : Measurable Y)
    (hα : labelProbOne μ Y = 0 ∨ labelProbOne μ Y = 1 / 2 ∨ labelProbOne μ Y = 1) :
    accuracy μ X Y (bayesClassifier μ X Y) = unconstrainedUpperBound μ X Y := by
  set M₁ := Measure.map X (μ.restrict (Y ⁻¹' {1}))
  set M₀ := Measure.map X (μ.restrict (Y ⁻¹' {0}))
  have : IsFiniteMeasure M₁ := Measure.isFiniteMeasure_map _ X
  have : IsFiniteMeasure M₀ := Measure.isFiniteMeasure_map _ X
  have hM₁_univ : M₁.real univ = labelProbOne μ Y := by
    rw [measureReal_def, Measure.map_apply hX MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, ← measureReal_def, labelProbOne_def]
  have hM₀_univ : M₀.real univ = 1 - labelProbOne μ Y := by
    rw [measureReal_def, Measure.map_apply hX MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, ← measureReal_def,
      measureReal_preimage_zero_eq_one_sub μ hY]
  have hacc_tv :
      accuracy μ X Y (bayesClassifier μ X Y) = (1 / 2 : ℝ) + (1 / 2 : ℝ) * tvDist M₁ M₀ :=
    accuracy_bayesClassifier_eq_half_add_half_tvDist μ hX hY
  rcases hα with h0 | hhalf | h1
  · have hM₁_zero : M₁ = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← measureReal_eq_zero_iff, hM₁_univ, h0]
    rw [hacc_tv, hM₁_zero, tvDist_zero_left, hM₀_univ, unconstrainedUpperBound_def, h0]
    norm_num
  · have hY1_ne : μ (Y ⁻¹' {1}) ≠ 0 := by
      intro h_eq
      have : labelProbOne μ Y = 0 := by
        rw [labelProbOne_def, measureReal_def, h_eq, ENNReal.toReal_zero]
      linarith
    have hY0_ne : μ (Y ⁻¹' {0}) ≠ 0 := by
      intro h_eq
      have : 1 - labelProbOne μ Y = 0 := by
        rw [← measureReal_preimage_zero_eq_one_sub μ hY, measureReal_def, h_eq,
          ENNReal.toReal_zero]
      linarith
    have hY1_meas : μ (Y ⁻¹' {1}) = (1 / 2 : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Y ⁻¹' {1})), ← measureReal_def,
        ← labelProbOne_def, hhalf, ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat]
    have hY0_meas : μ (Y ⁻¹' {0}) = (1 / 2 : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Y ⁻¹' {0})), ← measureReal_def,
        measureReal_preimage_zero_eq_one_sub μ hY, hhalf,
        (by norm_num : (1 : ℝ) - 1 / 2 = 1 / 2),
        ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    have hhalf_ne_zero : (1 / 2 : ℝ≥0∞) ≠ 0 := by simp
    have hhalf_ne_top : (1 / 2 : ℝ≥0∞) ≠ ∞ := by simp
    have hM₁_eq : M₁ = (1 / 2 : ℝ≥0∞) • classCondDist μ X Y 1 := by
      rw [classCondDist_def, ProbabilityTheory.cond, ← Measure.map_smul, smul_smul,
        hY1_meas, ENNReal.mul_inv_cancel hhalf_ne_zero hhalf_ne_top, one_smul]
      exact hX.aemeasurable
    have hM₀_eq : M₀ = (1 / 2 : ℝ≥0∞) • classCondDist μ X Y 0 := by
      rw [classCondDist_def, ProbabilityTheory.cond, ← Measure.map_smul, smul_smul,
        hY0_meas, ENNReal.mul_inv_cancel hhalf_ne_zero hhalf_ne_top, one_smul]
      exact hX.aemeasurable
    have : IsProbabilityMeasure (classCondDist μ X Y 1) :=
      isProbabilityMeasure_classCondDist μ hX hY1_ne
    have : IsProbabilityMeasure (classCondDist μ X Y 0) :=
      isProbabilityMeasure_classCondDist μ hX hY0_ne
    let B₁ : Set 𝒳 := {x | 1 - posteriorProbOne μ X Y x ≤ posteriorProbOne μ X Y x}
    have hB₁ : MeasurableSet B₁ :=
      measurableSet_le (measurable_const.sub (measurable_posteriorProbOne μ X Y))
        (measurable_posteriorProbOne μ X Y)
    have hacc :
        accuracy μ X Y (bayesClassifier μ X Y) = M₁.real B₁ + M₀.real B₁ᶜ := by
      rw [accuracy_eq_setIntegral_posteriorProbOne μ hX hY (measurable_bayesClassifier μ X Y),
        bayesClassifier_preimage_one, bayesClassifier_preimage_zero,
        setIntegral_posteriorProbOne μ hX hY B₁,
        setIntegral_one_sub_posteriorProbOne μ hX hY B₁ᶜ]
    have hM₁_apply (A : Set 𝒳) :
        M₁.real A = (1 / 2 : ℝ) * (classCondDist μ X Y 1).real A := by
      rw [hM₁_eq, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        measureReal_def, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    have hM₀_apply (A : Set 𝒳) :
        M₀.real A = (1 / 2 : ℝ) * (classCondDist μ X Y 0).real A := by
      rw [hM₀_eq, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        measureReal_def, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    have hlow :
        unconstrainedUpperBound μ X Y ≤ accuracy μ X Y (bayesClassifier μ X Y) := by
      have : IsProbabilityMeasure (featureDist μ X) := isProbabilityMeasure_featureDist μ hX
      have hint_phi : Integrable (posteriorProbOne μ X Y) (featureDist μ X) :=
        integrable_posteriorProbOne μ X Y
      have hint_sub : Integrable (fun x ↦ 1 - posteriorProbOne μ X Y x) (featureDist μ X) :=
        (integrable_const 1).sub hint_phi
      have hle_B₁ : (classCondDist μ X Y 0).restrict B₁ ≤ (classCondDist μ X Y 1).restrict B₁ := by
        refine Measure.le_iff.mpr fun A hA ↦ ?_
        have hAB : MeasurableSet (A ∩ B₁) := hA.inter hB₁
        rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
          ← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _),
          ← measureReal_def, ← measureReal_def]
        have h1 : M₀.real (A ∩ B₁) ≤ M₁.real (A ∩ B₁) := by
          rw [← setIntegral_posteriorProbOne μ hX hY (A ∩ B₁),
            ← setIntegral_one_sub_posteriorProbOne μ hX hY (A ∩ B₁)]
          exact setIntegral_mono_on hint_sub.integrableOn hint_phi.integrableOn hAB
            fun x hx ↦ hx.2
        rw [hM₀_apply, hM₁_apply] at h1
        linarith
      have hle_B₁c :
          (classCondDist μ X Y 1).restrict B₁ᶜ ≤ (classCondDist μ X Y 0).restrict B₁ᶜ := by
        refine Measure.le_iff.mpr fun A hA ↦ ?_
        have hAB : MeasurableSet (A ∩ B₁ᶜ) := hA.inter hB₁.compl
        rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
          ← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _),
          ← measureReal_def, ← measureReal_def]
        have h1 : M₁.real (A ∩ B₁ᶜ) ≤ M₀.real (A ∩ B₁ᶜ) := by
          rw [← setIntegral_posteriorProbOne μ hX hY (A ∩ B₁ᶜ),
            ← setIntegral_one_sub_posteriorProbOne μ hX hY (A ∩ B₁ᶜ)]
          exact setIntegral_mono_on hint_phi.integrableOn hint_sub.integrableOn hAB
            fun x hx ↦ le_of_not_ge hx.2
        rw [hM₁_apply, hM₀_apply] at h1
        linarith
      have htvP :
          tvDist (classCondDist μ X Y 1) (classCondDist μ X Y 0) =
            ((classCondDist μ X Y 1).real B₁ - (classCondDist μ X Y 0).real B₁) +
              ((classCondDist μ X Y 0).real B₁ᶜ - (classCondDist μ X Y 1).real B₁ᶜ) := by
        rw [← tvDist_restrict_add_compl
            (μ := classCondDist μ X Y 1) (ν := classCondDist μ X Y 0) hB₁,
          tvDist_of_ge hle_B₁, tvDist_of_le hle_B₁c,
          measureReal_restrict_apply_univ, measureReal_restrict_apply_univ,
          measureReal_restrict_apply_univ, measureReal_restrict_apply_univ]
      have hP0_compl :
          (classCondDist μ X Y 0).real B₁ + (classCondDist μ X Y 0).real B₁ᶜ = 1 := by
        rw [measureReal_add_measureReal_compl hB₁, probReal_univ]
      have hP1_compl :
          (classCondDist μ X Y 1).real B₁ + (classCondDist μ X Y 1).real B₁ᶜ = 1 := by
        rw [measureReal_add_measureReal_compl hB₁, probReal_univ]
      rw [unconstrainedUpperBound_def, hhalf,
        (by norm_num : max (1 - (1 / 2 : ℝ)) (1 / 2) = 1 / 2),
        (by norm_num : min (1 - (1 / 2 : ℝ)) (1 / 2) = 1 / 2),
        probTvDist_def, htvP, hacc, hM₁_apply, hM₀_apply]
      linarith
    exact le_antisymm
      (accuracy_le_unconstrainedUpperBound μ hX hY (measurable_bayesClassifier μ X Y)) hlow
  · have hM₀_zero : M₀ = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← measureReal_eq_zero_iff, hM₀_univ, h1, sub_self]
    rw [hacc_tv, hM₀_zero, tvDist_zero_right, hM₁_univ, unconstrainedUpperBound_def, h1]
    norm_num

end UnconstrainedLeCamBound

end Papers.arxiv_2405_07393
