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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2405_07393.UnconstrainedBound

/-!
# Equalized-Odds Fairness-Accuracy Tradeoff Bound, Operational Analysis, and Euclidean Witness

Formalizes Theorem 2, Remarks 1–2, and a concrete Euclidean
intended-domain joint non-vacuity and strict-tightness witness for
Meiyu Zhong and Ravi Tandon, *Intrinsic Fairness-Accuracy Tradeoffs under Equalized Odds*,
`arXiv:2405.07393v1`:

1. **Equalized-Odds Constrained Upper Bound on Accuracy**
   (Theorem 2, Equations (8)–(16)):
   - Subgroup linear branches
     $T_1(\epsilon_{\mathrm{EO}}) = \min(1 - \alpha, \alpha) \, d_{\mathrm{TV}}(P_1^b, P_0^b) +
     \beta \epsilon_{\mathrm{EO}}$ (`eoTermB`) and
     $T_2(\epsilon_{\mathrm{EO}}) = \min(1 - \alpha, \alpha) \, d_{\mathrm{TV}}(P_1^a, P_0^a) +
     (1 - \beta) \epsilon_{\mathrm{EO}}$ (`eoTermA`), and the EO-constrained accuracy upper bound
     $\overline{\mathrm{Acc}}(\epsilon_{\mathrm{EO}}) = \max(1 - \alpha, \alpha) +
     \min(T_1(\epsilon_{\mathrm{EO}}), T_2(\epsilon_{\mathrm{EO}}))$ (`eoConstrainedUpperBound`).
   - Conditional total-probability expansions over sensitive subgroups $Z \in \{a, b\}$ given
     $Y = 1$ and $Y = 0$, the equalized-odds perturbation inequalities, the subgroup-reduced
     accuracy inequalities,
     the low-prevalence ($\alpha \le 1/2$) and high-prevalence
     ($\alpha \ge 1/2$) total-variation bounds, and the main theorem
     $\mathrm{Acc}(f) \le \overline{\mathrm{Acc}}(\epsilon_{\mathrm{EO}})$
     (`accuracy_le_eoConstrainedUpperBound`), together with the joint envelope
     $\mathrm{Acc}(f) \le \min(\overline{\mathrm{Acc}},
     \overline{\mathrm{Acc}}(\epsilon_{\mathrm{EO}}))$
     (`accuracy_le_min_unconstrained_eoConstrained`).
2. **Operational Interpretation** (Remarks 1–2):
   - Remark 1: piece-wise linear dependence on $\epsilon_{\mathrm{EO}}$, monotonicity
     (`eoConstrainedUpperBound_mono`), and the perfect equalized-odds specialization
     $\epsilon_{\mathrm{EO}} = 0$ (`eoConstrainedUpperBound_zero`).
   - Remark 2: slope structure $(\beta, 1 - \beta)$ of $(T_1, T_2)$ (`eoTermB_sub_eoTermB`,
     `eoTermA_sub_eoTermA`), crossing threshold $\epsilon_{\mathrm{EO}}^*$ (`eoCrossingThreshold`),
     regime characterizations (`eoConstrainedUpperBound_eq_groupB_of_threshold_le`,
     `eoConstrainedUpperBound_eq_groupA_of_le_threshold`), and existence of a nonnegative threshold
     above which the majority subgroup dictates the bound (`exists_nonneg_threshold_eq_groupB`).
3. **Intended-Domain Joint Non-Vacuity and Sharpness**:
   - Concrete probability space with feature map into
     $\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,1)$ satisfying all hypotheses of
     Theorems 1 and 2 with strictly positive cell probabilities, strict tightness
     $\overline{\mathrm{Acc}}(0) < \overline{\mathrm{Acc}}$, and exact attainment of
     $\overline{\mathrm{Acc}}(0)$ by a perfect-EO classifier
     (`exists_euclidean_eo_tradeoff_witness`).

## Main declarations

- `Papers.arxiv_2405_07393.eoTermB`, `Papers.arxiv_2405_07393.eoTermA`,
  `Papers.arxiv_2405_07393.eoConstrainedUpperBound`: $T_1$, $T_2$, and
  $\overline{\mathrm{Acc}}(\epsilon_{\mathrm{EO}})$.
- `Papers.arxiv_2405_07393.cond_pred_one_given_one_le_groupB`,
  `Papers.arxiv_2405_07393.cond_pred_one_given_zero_ge_groupB`,
  `Papers.arxiv_2405_07393.accuracy_le_groupB_linear_add_eo`,
  `Papers.arxiv_2405_07393.accuracy_le_groupB_of_labelProbOne_le_half`,
  `Papers.arxiv_2405_07393.accuracy_le_groupB_of_half_le_labelProbOne`: intermediate steps
  (12)–(16) of the proof of Theorem 2.
- `Papers.arxiv_2405_07393.accuracy_le_eoConstrainedUpperBound`,
  `Papers.arxiv_2405_07393.accuracy_le_min_unconstrained_eoConstrained`: Theorem 2 and combined
  Theorem 1–2 upper bound.
- `Papers.arxiv_2405_07393.eoConstrainedUpperBound_zero`,
  `Papers.arxiv_2405_07393.eoConstrainedUpperBound_mono`,
  `Papers.arxiv_2405_07393.eoCrossingThreshold`,
  `Papers.arxiv_2405_07393.eoConstrainedUpperBound_eq_groupB_of_threshold_le`,
  `Papers.arxiv_2405_07393.exists_nonneg_threshold_eq_groupB`: Remarks 1 and 2.
- `Papers.arxiv_2405_07393.exists_euclidean_eo_tradeoff_witness`: intended-domain joint
  non-vacuity and strict-tightness witness on
  $\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,1)$.

## Source correspondence

From `template_isit24.tex` (`arXiv:2405.07393v1`):
- `\label{the:tradeoff_acc_fair}` (Theorem 2, lines 250–263): `eoTermB`, `eoTermA`,
  `eoConstrainedUpperBound`, `accuracy_le_eoConstrainedUpperBound`,
  `accuracy_le_min_unconstrained_eoConstrained`.
- Remark 1 (lines 266–268): `eoConstrainedUpperBound_zero`, `eoConstrainedUpperBound_mono`.
- Remark 2 (lines 270–272): `eoTermB_sub_eoTermB`, `eoTermA_sub_eoTermA`, `eoCrossingThreshold`,
  `eoConstrainedUpperBound_eq_groupB_of_threshold_le`,
  `eoConstrainedUpperBound_eq_groupA_of_le_threshold`, `exists_nonneg_threshold_eq_groupB`.
- `\label{eq:separate}`, `\label{eq: eouppbound2}` (Proof of Theorem 2, lines 295–357):
  `cond_given_one_eq_eta_mul_add`, `cond_given_zero_eq_gamma_mul_add`,
  `cond_pred_one_given_one_le_groupB`, `cond_pred_one_given_zero_ge_groupB`,
  `accuracy_le_groupB_linear_add_eo`, `accuracy_le_groupB_of_labelProbOne_le_half`,
  `accuracy_le_groupB_of_half_le_labelProbOne`, `accuracy_le_max_add_eoTermB`,
  `accuracy_le_max_add_eoTermA`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_07393

/-! ### Theorem 2 Definitions and Subgroup Total-Probability Decompositions -/

section EqualizedOddsTradeoff

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]

/-- First linear branch $T_1(\epsilon_{\mathrm{EO}}) \triangleq
\min(1 - \alpha, \alpha) \, d_{\mathrm{TV}}(P_1^b, P_0^b) + \beta \epsilon_{\mathrm{EO}}$
in Theorem 2 (Equation (9)). -/
noncomputable def eoTermB (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (Z : Ω → SensitiveGroup) (εEO : ℝ) : ℝ :=
  min (1 - labelProbOne μ Y) (labelProbOne μ Y) *
      probTvDist (groupClassCondDist μ X Y Z 1 .b) (groupClassCondDist μ X Y Z 0 .b) +
    groupProbA μ Z * εEO

theorem eoTermB_def (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (Z : Ω → SensitiveGroup) (εEO : ℝ) :
    eoTermB μ X Y Z εEO =
      min (1 - labelProbOne μ Y) (labelProbOne μ Y) *
          probTvDist (groupClassCondDist μ X Y Z 1 .b) (groupClassCondDist μ X Y Z 0 .b) +
        groupProbA μ Z * εEO := by rfl

/-- Second linear branch $T_2(\epsilon_{\mathrm{EO}}) \triangleq
\min(1 - \alpha, \alpha) \, d_{\mathrm{TV}}(P_1^a, P_0^a) + (1 - \beta) \epsilon_{\mathrm{EO}}$
in Theorem 2 (Equation (10)). -/
noncomputable def eoTermA (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (Z : Ω → SensitiveGroup) (εEO : ℝ) : ℝ :=
  min (1 - labelProbOne μ Y) (labelProbOne μ Y) *
      probTvDist (groupClassCondDist μ X Y Z 1 .a) (groupClassCondDist μ X Y Z 0 .a) +
    (1 - groupProbA μ Z) * εEO

theorem eoTermA_def (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (Z : Ω → SensitiveGroup) (εEO : ℝ) :
    eoTermA μ X Y Z εEO =
      min (1 - labelProbOne μ Y) (labelProbOne μ Y) *
          probTvDist (groupClassCondDist μ X Y Z 1 .a) (groupClassCondDist μ X Y Z 0 .a) +
        (1 - groupProbA μ Z) * εEO := by rfl

/-- Equalized-odds constrained accuracy upper bound
$\overline{\mathrm{Acc}}(\epsilon_{\mathrm{EO}}) = \max(1 - \alpha, \alpha) + \min(T_1, T_2)$
in Theorem 2 (Equation (8)). -/
noncomputable def eoConstrainedUpperBound (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (Z : Ω → SensitiveGroup) (εEO : ℝ) : ℝ :=
  max (1 - labelProbOne μ Y) (labelProbOne μ Y) +
    min (eoTermB μ X Y Z εEO) (eoTermA μ X Y Z εEO)

theorem eoConstrainedUpperBound_def (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (Z : Ω → SensitiveGroup) (εEO : ℝ) :
    eoConstrainedUpperBound μ X Y Z εEO =
      max (1 - labelProbOne μ Y) (labelProbOne μ Y) +
        min (eoTermB μ X Y Z εEO) (eoTermA μ X Y Z εEO) := by rfl

omit [MeasurableSpace 𝒳] in
/-- Conditional law of total probability over sensitive subgroups $Z \in \{a, b\}$ given $Y = 1$:
$\mathbb{P}(t \mid Y = 1) = \eta \, \mathbb{P}(t \mid Y = 1, Z = a) +
(1 - \eta) \, \mathbb{P}(t \mid Y = 1, Z = b)$. -/
theorem cond_given_one_eq_eta_mul_add (μ : Measure Ω) [IsFiniteMeasure μ]
    {Y : Ω → Fin 2} (hY : Measurable Y) {Z : Ω → SensitiveGroup} (hZ : Measurable Z)
    (h1 : μ (Y ⁻¹' {1}) ≠ 0) (t : Set Ω) :
    (μ[|Y ⁻¹' {1}]).real t =
      condGroupProbOne μ Y Z * (μ[|Y ⁻¹' {1} ∩ Z ⁻¹' {.a}]).real t +
        (1 - condGroupProbOne μ Y Z) * (μ[|Y ⁻¹' {1} ∩ Z ⁻¹' {.b}]).real t := by
  have hY1 : MeasurableSet (Y ⁻¹' {(1 : Fin 2)}) :=
    hY (MeasurableSingletonClass.measurableSet_singleton 1)
  have hZa : MeasurableSet (Z ⁻¹' {SensitiveGroup.a}) :=
    hZ (MeasurableSingletonClass.measurableSet_singleton SensitiveGroup.a)
  have hZb : MeasurableSet (Z ⁻¹' {SensitiveGroup.b}) :=
    hZ (MeasurableSingletonClass.measurableSet_singleton SensitiveGroup.b)
  set ν := μ[|Y ⁻¹' {1}]
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure h1
  have htot := cond_add_cond_compl_eq (t := t) hZa ν
  rw [SensitiveGroup.preimage_a_compl Z, cond_cond_eq_cond_inter hY1 hZa μ,
    cond_cond_eq_cond_inter hY1 hZb μ] at htot
  have hreal := congrArg ENNReal.toReal htot
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at hreal
  rw [← measureReal_def, ← measureReal_def, ← measureReal_def, ← measureReal_def,
    ← measureReal_def, cond_preimage_b_given_one_eq_one_sub μ hZ h1,
    ← condGroupProbOne_def] at hreal
  linarith

omit [MeasurableSpace 𝒳] in
/-- Conditional law of total probability over sensitive subgroups $Z \in \{a, b\}$ given $Y = 0$:
$\mathbb{P}(t \mid Y = 0) = \gamma \, \mathbb{P}(t \mid Y = 0, Z = a) +
(1 - \gamma) \, \mathbb{P}(t \mid Y = 0, Z = b)$. -/
theorem cond_given_zero_eq_gamma_mul_add (μ : Measure Ω) [IsFiniteMeasure μ]
    {Y : Ω → Fin 2} (hY : Measurable Y) {Z : Ω → SensitiveGroup} (hZ : Measurable Z)
    (h0 : μ (Y ⁻¹' {0}) ≠ 0) (t : Set Ω) :
    (μ[|Y ⁻¹' {0}]).real t =
      condGroupProbZero μ Y Z * (μ[|Y ⁻¹' {0} ∩ Z ⁻¹' {.a}]).real t +
        (1 - condGroupProbZero μ Y Z) * (μ[|Y ⁻¹' {0} ∩ Z ⁻¹' {.b}]).real t := by
  have hY0 : MeasurableSet (Y ⁻¹' {(0 : Fin 2)}) :=
    hY (MeasurableSingletonClass.measurableSet_singleton 0)
  have hZa : MeasurableSet (Z ⁻¹' {SensitiveGroup.a}) :=
    hZ (MeasurableSingletonClass.measurableSet_singleton SensitiveGroup.a)
  have hZb : MeasurableSet (Z ⁻¹' {SensitiveGroup.b}) :=
    hZ (MeasurableSingletonClass.measurableSet_singleton SensitiveGroup.b)
  set ν := μ[|Y ⁻¹' {0}]
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure h0
  have htot := cond_add_cond_compl_eq (t := t) hZa ν
  rw [SensitiveGroup.preimage_a_compl Z, cond_cond_eq_cond_inter hY0 hZa μ,
    cond_cond_eq_cond_inter hY0 hZb μ] at htot
  have hreal := congrArg ENNReal.toReal htot
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at hreal
  rw [← measureReal_def, ← measureReal_def, ← measureReal_def, ← measureReal_def,
    ← measureReal_def, cond_preimage_b_given_zero_eq_one_sub μ hZ h0,
    ← condGroupProbZero_def] at hreal
  linarith

omit [MeasurableSpace 𝒳] in
/-- Subgroup-$b$ upper bound on the true positive rate under $\epsilon_{\mathrm{EO}}$-Equalized
Odds (Equation (12)):
$\mathbb{P}(f(X) = 1 \mid Y = 1) \le \eta \epsilon_{\mathrm{EO}} +
\mathbb{P}(f(X) = 1 \mid Y = 1, Z = b)$. -/
theorem cond_pred_one_given_one_le_groupB (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → 𝒳} {Y : Ω → Fin 2} (hY : Measurable Y)
    {Z : Ω → SensitiveGroup} (hZ : Measurable Z) {f : 𝒳 → Fin 2} {εEO : ℝ}
    (hEO : SatisfiesEqualizedOdds μ X Y Z f εEO) (h1 : μ (Y ⁻¹' {1}) ≠ 0) :
    (μ[|Y ⁻¹' {1}]).real {ω | f (X ω) = 1} ≤
      condGroupProbOne μ Y Z * εEO +
        (μ[|Y ⁻¹' {1} ∩ Z ⁻¹' {.b}]).real {ω | f (X ω) = 1} := by
  have habs := (abs_le.mp (hEO.abs_sub_le 1)).2
  have hη : 0 ≤ condGroupProbOne μ Y Z := condGroupProbOne_nonneg μ Y Z
  rw [cond_given_one_eq_eta_mul_add μ hY hZ h1 {ω | f (X ω) = 1}]
  nlinarith

omit [MeasurableSpace 𝒳] in
/-- Subgroup-$b$ lower bound on the false positive rate under $\epsilon_{\mathrm{EO}}$-Equalized
Odds (Equation (13)):
$\mathbb{P}(f(X) = 1 \mid Y = 0) \ge -\gamma \epsilon_{\mathrm{EO}} +
\mathbb{P}(f(X) = 1 \mid Y = 0, Z = b)$. -/
theorem cond_pred_one_given_zero_ge_groupB (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → 𝒳} {Y : Ω → Fin 2} (hY : Measurable Y)
    {Z : Ω → SensitiveGroup} (hZ : Measurable Z) {f : 𝒳 → Fin 2} {εEO : ℝ}
    (hEO : SatisfiesEqualizedOdds μ X Y Z f εEO) (h0 : μ (Y ⁻¹' {0}) ≠ 0) :
    -condGroupProbZero μ Y Z * εEO +
        (μ[|Y ⁻¹' {0} ∩ Z ⁻¹' {.b}]).real {ω | f (X ω) = 1} ≤
      (μ[|Y ⁻¹' {0}]).real {ω | f (X ω) = 1} := by
  have habs := (abs_le.mp (hEO.abs_sub_le 0)).1
  have hγ : 0 ≤ condGroupProbZero μ Y Z := condGroupProbZero_nonneg μ Y Z
  rw [cond_given_zero_eq_gamma_mul_add μ hY hZ h0 {ω | f (X ω) = 1}]
  nlinarith

omit [MeasurableSpace 𝒳] in
/-- Subgroup-$a$ upper bound on the true positive rate under $\epsilon_{\mathrm{EO}}$-Equalized
Odds (symmetric counterpart to Equation (12)):
$\mathbb{P}(f(X) = 1 \mid Y = 1) \le (1 - \eta) \epsilon_{\mathrm{EO}} +
\mathbb{P}(f(X) = 1 \mid Y = 1, Z = a)$. -/
theorem cond_pred_one_given_one_le_groupA (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → 𝒳} {Y : Ω → Fin 2} (hY : Measurable Y)
    {Z : Ω → SensitiveGroup} (hZ : Measurable Z) {f : 𝒳 → Fin 2} {εEO : ℝ}
    (hEO : SatisfiesEqualizedOdds μ X Y Z f εEO) (h1 : μ (Y ⁻¹' {1}) ≠ 0) :
    (μ[|Y ⁻¹' {1}]).real {ω | f (X ω) = 1} ≤
      (1 - condGroupProbOne μ Y Z) * εEO +
        (μ[|Y ⁻¹' {1} ∩ Z ⁻¹' {.a}]).real {ω | f (X ω) = 1} := by
  have habs := (abs_le.mp (hEO.abs_sub_le 1)).1
  have hη : 0 ≤ 1 - condGroupProbOne μ Y Z :=
    sub_nonneg.mpr (condGroupProbOne_le_one μ Y Z)
  rw [cond_given_one_eq_eta_mul_add μ hY hZ h1 {ω | f (X ω) = 1}]
  nlinarith

omit [MeasurableSpace 𝒳] in
/-- Subgroup-$a$ lower bound on the false positive rate under $\epsilon_{\mathrm{EO}}$-Equalized
Odds (symmetric counterpart to Equation (13)):
$\mathbb{P}(f(X) = 1 \mid Y = 0) \ge -(1 - \gamma) \epsilon_{\mathrm{EO}} +
\mathbb{P}(f(X) = 1 \mid Y = 0, Z = a)$. -/
theorem cond_pred_one_given_zero_ge_groupA (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → 𝒳} {Y : Ω → Fin 2} (hY : Measurable Y)
    {Z : Ω → SensitiveGroup} (hZ : Measurable Z) {f : 𝒳 → Fin 2} {εEO : ℝ}
    (hEO : SatisfiesEqualizedOdds μ X Y Z f εEO) (h0 : μ (Y ⁻¹' {0}) ≠ 0) :
    -(1 - condGroupProbZero μ Y Z) * εEO +
        (μ[|Y ⁻¹' {0} ∩ Z ⁻¹' {.a}]).real {ω | f (X ω) = 1} ≤
      (μ[|Y ⁻¹' {0}]).real {ω | f (X ω) = 1} := by
  have habs := (abs_le.mp (hEO.abs_sub_le 0)).2
  have hγ : 0 ≤ 1 - condGroupProbZero μ Y Z :=
    sub_nonneg.mpr (condGroupProbZero_le_one μ Y Z)
  rw [cond_given_zero_eq_gamma_mul_add μ hY hZ h0 {ω | f (X ω) = 1}]
  nlinarith

/-- Subgroup-$b$ linear accuracy bound under $\epsilon_{\mathrm{EO}}$-Equalized Odds
(Equation (14)):
$\mathrm{Acc}(f) \le (1 - \alpha) + \alpha \mathbb{P}(f(X) = 1 \mid Y = 1, Z = b) -
(1 - \alpha) \mathbb{P}(f(X) = 1 \mid Y = 0, Z = b) + \beta \epsilon_{\mathrm{EO}}$. -/
theorem accuracy_le_groupB_linear_add_eo (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {Z : Ω → SensitiveGroup} (hZ : Measurable Z) {f : 𝒳 → Fin 2} (hf : Measurable f)
    {εEO : ℝ} (hEO : SatisfiesEqualizedOdds μ X Y Z f εEO)
    (h1 : μ (Y ⁻¹' {1}) ≠ 0) (h0 : μ (Y ⁻¹' {0}) ≠ 0) :
    accuracy μ X Y f ≤
      (1 - labelProbOne μ Y) +
        labelProbOne μ Y * (μ[|Y ⁻¹' {1} ∩ Z ⁻¹' {.b}]).real {ω | f (X ω) = 1} -
        (1 - labelProbOne μ Y) * (μ[|Y ⁻¹' {0} ∩ Z ⁻¹' {.b}]).real {ω | f (X ω) = 1} +
        groupProbA μ Z * εEO := by
  have hb1 := cond_pred_one_given_one_le_groupB μ hY hZ hEO h1
  have hb0 := cond_pred_one_given_zero_ge_groupB μ hY hZ hEO h0
  have hα0 : 0 ≤ labelProbOne μ Y := labelProbOne_nonneg μ Y
  have hα1 : 0 ≤ 1 - labelProbOne μ Y := sub_nonneg.mpr (labelProbOne_le_one μ Y)
  have hβ := groupProbA_eq_labelProbOne_mul_add μ hY Z
  rw [accuracy_eq_form_a μ hX hY hf, hβ]
  nlinarith

/-- Subgroup-$a$ linear accuracy bound under $\epsilon_{\mathrm{EO}}$-Equalized Odds
(symmetric counterpart to Equation (14)):
$\mathrm{Acc}(f) \le (1 - \alpha) + \alpha \mathbb{P}(f(X) = 1 \mid Y = 1, Z = a) -
(1 - \alpha) \mathbb{P}(f(X) = 1 \mid Y = 0, Z = a) + (1 - \beta) \epsilon_{\mathrm{EO}}$. -/
theorem accuracy_le_groupA_linear_add_eo (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {Z : Ω → SensitiveGroup} (hZ : Measurable Z) {f : 𝒳 → Fin 2} (hf : Measurable f)
    {εEO : ℝ} (hEO : SatisfiesEqualizedOdds μ X Y Z f εEO)
    (h1 : μ (Y ⁻¹' {1}) ≠ 0) (h0 : μ (Y ⁻¹' {0}) ≠ 0) :
    accuracy μ X Y f ≤
      (1 - labelProbOne μ Y) +
        labelProbOne μ Y * (μ[|Y ⁻¹' {1} ∩ Z ⁻¹' {.a}]).real {ω | f (X ω) = 1} -
        (1 - labelProbOne μ Y) * (μ[|Y ⁻¹' {0} ∩ Z ⁻¹' {.a}]).real {ω | f (X ω) = 1} +
        (1 - groupProbA μ Z) * εEO := by
  have ha1 := cond_pred_one_given_one_le_groupA μ hY hZ hEO h1
  have ha0 := cond_pred_one_given_zero_ge_groupA μ hY hZ hEO h0
  have hα0 : 0 ≤ labelProbOne μ Y := labelProbOne_nonneg μ Y
  have hα1 : 0 ≤ 1 - labelProbOne μ Y := sub_nonneg.mpr (labelProbOne_le_one μ Y)
  have hβ := groupProbA_eq_labelProbOne_mul_add μ hY Z
  rw [accuracy_eq_form_a μ hX hY hf, hβ]
  nlinarith

/-- Subgroup-$b$ low-prevalence ($\alpha \le 1/2$) equalized-odds accuracy bound
(Equation (15)):
$\mathrm{Acc}(f) \le (1 - \alpha) + \alpha \, d_{\mathrm{TV}}(P_1^b, P_0^b) +
\beta \epsilon_{\mathrm{EO}}$. -/
theorem accuracy_le_groupB_of_labelProbOne_le_half (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {Z : Ω → SensitiveGroup} (hZ : Measurable Z) {f : 𝒳 → Fin 2} (hf : Measurable f)
    {εEO : ℝ} (hEO : SatisfiesEqualizedOdds μ X Y Z f εEO)
    (h1b : μ (Y ⁻¹' {1} ∩ Z ⁻¹' {.b}) ≠ 0) (h0b : μ (Y ⁻¹' {0} ∩ Z ⁻¹' {.b}) ≠ 0)
    (hα : labelProbOne μ Y ≤ 1 / 2) :
    accuracy μ X Y f ≤
      (1 - labelProbOne μ Y) +
        labelProbOne μ Y *
          probTvDist (groupClassCondDist μ X Y Z 1 .b) (groupClassCondDist μ X Y Z 0 .b) +
        groupProbA μ Z * εEO := by
  have h1 : μ (Y ⁻¹' {1}) ≠ 0 :=
    fun h ↦ h1b (measure_mono_null Set.inter_subset_left h)
  have h0 : μ (Y ⁻¹' {0}) ≠ 0 :=
    fun h ↦ h0b (measure_mono_null Set.inter_subset_left h)
  have : IsProbabilityMeasure (groupClassCondDist μ X Y Z 1 .b) :=
    isProbabilityMeasure_groupClassCondDist μ hX h1b
  have : IsProbabilityMeasure (groupClassCondDist μ X Y Z 0 .b) :=
    isProbabilityMeasure_groupClassCondDist μ hX h0b
  have hlin := accuracy_le_groupB_linear_add_eo μ hX hY hZ hf hEO h1 h0
  have hP0_nonneg : 0 ≤ (μ[|Y ⁻¹' {0} ∩ Z ⁻¹' {.b}]).real {ω | f (X ω) = 1} :=
    measureReal_nonneg
  have hdiff :
      (μ[|Y ⁻¹' {1} ∩ Z ⁻¹' {.b}]).real {ω | f (X ω) = 1} -
          (μ[|Y ⁻¹' {0} ∩ Z ⁻¹' {.b}]).real {ω | f (X ω) = 1} ≤
        probTvDist (groupClassCondDist μ X Y Z 1 .b) (groupClassCondDist μ X Y Z 0 .b) := by
    rw [← groupClassCondDist_real_preimage μ hX Y Z 1 .b hf 1,
      ← groupClassCondDist_real_preimage μ hX Y Z 0 .b hf 1]
    exact (le_abs_self _).trans
      (abs_measureReal_sub_le_probTvDist
        (groupClassCondDist μ X Y Z 1 .b) (groupClassCondDist μ X Y Z 0 .b)
        (hf (MeasurableSingletonClass.measurableSet_singleton 1)))
  nlinarith [labelProbOne_nonneg μ Y]

/-- Subgroup-$b$ high-prevalence ($\alpha \ge 1/2$) equalized-odds accuracy bound
(Equation (16)):
$\mathrm{Acc}(f) \le \alpha + (1 - \alpha) \, d_{\mathrm{TV}}(P_1^b, P_0^b) +
\beta \epsilon_{\mathrm{EO}}$. -/
theorem accuracy_le_groupB_of_half_le_labelProbOne (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {Z : Ω → SensitiveGroup} (hZ : Measurable Z) {f : 𝒳 → Fin 2} (hf : Measurable f)
    {εEO : ℝ} (hEO : SatisfiesEqualizedOdds μ X Y Z f εEO)
    (h1b : μ (Y ⁻¹' {1} ∩ Z ⁻¹' {.b}) ≠ 0) (h0b : μ (Y ⁻¹' {0} ∩ Z ⁻¹' {.b}) ≠ 0)
    (hα : 1 / 2 ≤ labelProbOne μ Y) :
    accuracy μ X Y f ≤
      labelProbOne μ Y +
        (1 - labelProbOne μ Y) *
          probTvDist (groupClassCondDist μ X Y Z 1 .b) (groupClassCondDist μ X Y Z 0 .b) +
        groupProbA μ Z * εEO := by
  have h1 : μ (Y ⁻¹' {1}) ≠ 0 :=
    fun h ↦ h1b (measure_mono_null Set.inter_subset_left h)
  have h0 : μ (Y ⁻¹' {0}) ≠ 0 :=
    fun h ↦ h0b (measure_mono_null Set.inter_subset_left h)
  have : IsProbabilityMeasure (μ[|Y ⁻¹' {1} ∩ Z ⁻¹' {.b}]) := cond_isProbabilityMeasure h1b
  have : IsProbabilityMeasure (μ[|Y ⁻¹' {0} ∩ Z ⁻¹' {.b}]) := cond_isProbabilityMeasure h0b
  have : IsProbabilityMeasure (groupClassCondDist μ X Y Z 1 .b) :=
    isProbabilityMeasure_groupClassCondDist μ hX h1b
  have : IsProbabilityMeasure (groupClassCondDist μ X Y Z 0 .b) :=
    isProbabilityMeasure_groupClassCondDist μ hX h0b
  have hlin := accuracy_le_groupB_linear_add_eo μ hX hY hZ hf hEO h1 h0
  have hmeas0 : MeasurableSet {ω | f (X ω) = (0 : Fin 2)} :=
    (hf.comp hX) (MeasurableSingletonClass.measurableSet_singleton 0)
  have hcompl : ({ω | f (X ω) = (0 : Fin 2)} : Set Ω)ᶜ = {ω | f (X ω) = 1} :=
    preimage_zero_compl (f ∘ X)
  have hc1 :
      (μ[|Y ⁻¹' {1} ∩ Z ⁻¹' {.b}]).real {ω | f (X ω) = 1} =
        1 - (μ[|Y ⁻¹' {1} ∩ Z ⁻¹' {.b}]).real {ω | f (X ω) = 0} := by
    rw [← hcompl, measureReal_compl hmeas0, probReal_univ]
  have hc0 :
      (μ[|Y ⁻¹' {0} ∩ Z ⁻¹' {.b}]).real {ω | f (X ω) = 1} =
        1 - (μ[|Y ⁻¹' {0} ∩ Z ⁻¹' {.b}]).real {ω | f (X ω) = 0} := by
    rw [← hcompl, measureReal_compl hmeas0, probReal_univ]
  have hP1_nonneg : 0 ≤ (μ[|Y ⁻¹' {1} ∩ Z ⁻¹' {.b}]).real {ω | f (X ω) = 0} :=
    measureReal_nonneg
  have hdiff :
      (μ[|Y ⁻¹' {0} ∩ Z ⁻¹' {.b}]).real {ω | f (X ω) = 0} -
          (μ[|Y ⁻¹' {1} ∩ Z ⁻¹' {.b}]).real {ω | f (X ω) = 0} ≤
        probTvDist (groupClassCondDist μ X Y Z 1 .b) (groupClassCondDist μ X Y Z 0 .b) := by
    rw [← groupClassCondDist_real_preimage μ hX Y Z 0 .b hf 0,
      ← groupClassCondDist_real_preimage μ hX Y Z 1 .b hf 0, probTvDist_comm]
    exact (le_abs_self _).trans
      (abs_measureReal_sub_le_probTvDist
        (groupClassCondDist μ X Y Z 0 .b) (groupClassCondDist μ X Y Z 1 .b)
        (hf (MeasurableSingletonClass.measurableSet_singleton 0)))
  have h1sub : 0 ≤ 1 - labelProbOne μ Y := sub_nonneg.mpr (labelProbOne_le_one μ Y)
  rw [hc1, hc0] at hlin
  nlinarith

/-- Subgroup-$b$ combined branch bound (line 350):
$\mathrm{Acc}(f) \le \max(1 - \alpha, \alpha) + T_1(\epsilon_{\mathrm{EO}})$. -/
theorem accuracy_le_max_add_eoTermB (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {Z : Ω → SensitiveGroup} (hZ : Measurable Z) {f : 𝒳 → Fin 2} (hf : Measurable f)
    {εEO : ℝ} (hEO : SatisfiesEqualizedOdds μ X Y Z f εEO)
    (h1b : μ (Y ⁻¹' {1} ∩ Z ⁻¹' {.b}) ≠ 0) (h0b : μ (Y ⁻¹' {0} ∩ Z ⁻¹' {.b}) ≠ 0) :
    accuracy μ X Y f ≤ max (1 - labelProbOne μ Y) (labelProbOne μ Y) + eoTermB μ X Y Z εEO := by
  rw [eoTermB_def]
  rcases le_total (labelProbOne μ Y) (1 / 2) with hα | hα
  · have hmax : max (1 - labelProbOne μ Y) (labelProbOne μ Y) = 1 - labelProbOne μ Y :=
      max_eq_left (by linarith)
    have hmin : min (1 - labelProbOne μ Y) (labelProbOne μ Y) = labelProbOne μ Y :=
      min_eq_right (by linarith)
    rw [hmax, hmin, ← add_assoc]
    exact accuracy_le_groupB_of_labelProbOne_le_half μ hX hY hZ hf hEO h1b h0b hα
  · have hmax : max (1 - labelProbOne μ Y) (labelProbOne μ Y) = labelProbOne μ Y :=
      max_eq_right (by linarith)
    have hmin : min (1 - labelProbOne μ Y) (labelProbOne μ Y) = 1 - labelProbOne μ Y :=
      min_eq_left (by linarith)
    rw [hmax, hmin, ← add_assoc]
    exact accuracy_le_groupB_of_half_le_labelProbOne μ hX hY hZ hf hEO h1b h0b hα

/-- Subgroup-$a$ combined branch bound (line 354):
$\mathrm{Acc}(f) \le \max(1 - \alpha, \alpha) + T_2(\epsilon_{\mathrm{EO}})$. -/
theorem accuracy_le_max_add_eoTermA (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {Z : Ω → SensitiveGroup} (hZ : Measurable Z) {f : 𝒳 → Fin 2} (hf : Measurable f)
    {εEO : ℝ} (hEO : SatisfiesEqualizedOdds μ X Y Z f εEO)
    (h1a : μ (Y ⁻¹' {1} ∩ Z ⁻¹' {.a}) ≠ 0) (h0a : μ (Y ⁻¹' {0} ∩ Z ⁻¹' {.a}) ≠ 0) :
    accuracy μ X Y f ≤ max (1 - labelProbOne μ Y) (labelProbOne μ Y) + eoTermA μ X Y Z εEO := by
  have h1 : μ (Y ⁻¹' {1}) ≠ 0 :=
    fun h ↦ h1a (measure_mono_null Set.inter_subset_left h)
  have h0 : μ (Y ⁻¹' {0}) ≠ 0 :=
    fun h ↦ h0a (measure_mono_null Set.inter_subset_left h)
  have : IsProbabilityMeasure (μ[|Y ⁻¹' {1} ∩ Z ⁻¹' {.a}]) := cond_isProbabilityMeasure h1a
  have : IsProbabilityMeasure (μ[|Y ⁻¹' {0} ∩ Z ⁻¹' {.a}]) := cond_isProbabilityMeasure h0a
  have : IsProbabilityMeasure (groupClassCondDist μ X Y Z 1 .a) :=
    isProbabilityMeasure_groupClassCondDist μ hX h1a
  have : IsProbabilityMeasure (groupClassCondDist μ X Y Z 0 .a) :=
    isProbabilityMeasure_groupClassCondDist μ hX h0a
  have hlin := accuracy_le_groupA_linear_add_eo μ hX hY hZ hf hEO h1 h0
  rw [eoTermA_def]
  rcases le_total (labelProbOne μ Y) (1 / 2) with hα | hα
  · have hmax : max (1 - labelProbOne μ Y) (labelProbOne μ Y) = 1 - labelProbOne μ Y :=
      max_eq_left (by linarith)
    have hmin : min (1 - labelProbOne μ Y) (labelProbOne μ Y) = labelProbOne μ Y :=
      min_eq_right (by linarith)
    have hP0_nonneg : 0 ≤ (μ[|Y ⁻¹' {0} ∩ Z ⁻¹' {.a}]).real {ω | f (X ω) = 1} :=
      measureReal_nonneg
    have hdiff :
        (μ[|Y ⁻¹' {1} ∩ Z ⁻¹' {.a}]).real {ω | f (X ω) = 1} -
            (μ[|Y ⁻¹' {0} ∩ Z ⁻¹' {.a}]).real {ω | f (X ω) = 1} ≤
          probTvDist (groupClassCondDist μ X Y Z 1 .a) (groupClassCondDist μ X Y Z 0 .a) := by
      rw [← groupClassCondDist_real_preimage μ hX Y Z 1 .a hf 1,
        ← groupClassCondDist_real_preimage μ hX Y Z 0 .a hf 1]
      exact (le_abs_self _).trans
        (abs_measureReal_sub_le_probTvDist
          (groupClassCondDist μ X Y Z 1 .a) (groupClassCondDist μ X Y Z 0 .a)
          (hf (MeasurableSingletonClass.measurableSet_singleton 1)))
    rw [hmax, hmin]
    nlinarith [labelProbOne_nonneg μ Y]
  · have hmax : max (1 - labelProbOne μ Y) (labelProbOne μ Y) = labelProbOne μ Y :=
      max_eq_right (by linarith)
    have hmin : min (1 - labelProbOne μ Y) (labelProbOne μ Y) = 1 - labelProbOne μ Y :=
      min_eq_left (by linarith)
    have hmeas0 : MeasurableSet {ω | f (X ω) = (0 : Fin 2)} :=
      (hf.comp hX) (MeasurableSingletonClass.measurableSet_singleton 0)
    have hcompl : ({ω | f (X ω) = (0 : Fin 2)} : Set Ω)ᶜ = {ω | f (X ω) = 1} :=
      preimage_zero_compl (f ∘ X)
    have hc1 :
        (μ[|Y ⁻¹' {1} ∩ Z ⁻¹' {.a}]).real {ω | f (X ω) = 1} =
          1 - (μ[|Y ⁻¹' {1} ∩ Z ⁻¹' {.a}]).real {ω | f (X ω) = 0} := by
      rw [← hcompl, measureReal_compl hmeas0, probReal_univ]
    have hc0 :
        (μ[|Y ⁻¹' {0} ∩ Z ⁻¹' {.a}]).real {ω | f (X ω) = 1} =
          1 - (μ[|Y ⁻¹' {0} ∩ Z ⁻¹' {.a}]).real {ω | f (X ω) = 0} := by
      rw [← hcompl, measureReal_compl hmeas0, probReal_univ]
    have hP1_nonneg : 0 ≤ (μ[|Y ⁻¹' {1} ∩ Z ⁻¹' {.a}]).real {ω | f (X ω) = 0} :=
      measureReal_nonneg
    have hdiff :
        (μ[|Y ⁻¹' {0} ∩ Z ⁻¹' {.a}]).real {ω | f (X ω) = 0} -
            (μ[|Y ⁻¹' {1} ∩ Z ⁻¹' {.a}]).real {ω | f (X ω) = 0} ≤
          probTvDist (groupClassCondDist μ X Y Z 1 .a) (groupClassCondDist μ X Y Z 0 .a) := by
      rw [← groupClassCondDist_real_preimage μ hX Y Z 0 .a hf 0,
        ← groupClassCondDist_real_preimage μ hX Y Z 1 .a hf 0, probTvDist_comm]
      exact (le_abs_self _).trans
        (abs_measureReal_sub_le_probTvDist
          (groupClassCondDist μ X Y Z 0 .a) (groupClassCondDist μ X Y Z 1 .a)
          (hf (MeasurableSingletonClass.measurableSet_singleton 0)))
    have h1sub : 0 ≤ 1 - labelProbOne μ Y := sub_nonneg.mpr (labelProbOne_le_one μ Y)
    rw [hc1, hc0] at hlin
    rw [hmax, hmin]
    nlinarith

/-- **Theorem 2** (`\label{the:tradeoff_acc_fair}`, Equalized-Odds Upper Bound on Accuracy):
for any measurable binary classifier $f : \mathcal{X} \to \mathrm{Fin}\,2$ satisfying
$\epsilon_{\mathrm{EO}}$-Equalized Odds ($\Delta_{\mathrm{EO}}(f) \le \epsilon_{\mathrm{EO}}$),
when all four subgroup-class cells $(Y = y, Z = z)$ have positive probability,
$\mathrm{Acc}(f) \le \overline{\mathrm{Acc}}(\epsilon_{\mathrm{EO}}) =
\max(1 - \alpha, \alpha) + \min(T_1(\epsilon_{\mathrm{EO}}), T_2(\epsilon_{\mathrm{EO}}))$. -/
theorem accuracy_le_eoConstrainedUpperBound (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {Z : Ω → SensitiveGroup} (hZ : Measurable Z) {f : 𝒳 → Fin 2} (hf : Measurable f)
    {εEO : ℝ} (hEO : SatisfiesEqualizedOdds μ X Y Z f εEO)
    (hpos : ∀ (y : Fin 2) (z : SensitiveGroup), μ (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) ≠ 0) :
    accuracy μ X Y f ≤ eoConstrainedUpperBound μ X Y Z εEO := by
  rw [eoConstrainedUpperBound_def, add_min]
  exact le_min
    (accuracy_le_max_add_eoTermB μ hX hY hZ hf hEO (hpos 1 .b) (hpos 0 .b))
    (accuracy_le_max_add_eoTermA μ hX hY hZ hf hEO (hpos 1 .a) (hpos 0 .a))

/-- Combined Theorem 1 and Theorem 2 accuracy envelope: any $\epsilon_{\mathrm{EO}}$-Equalized
Odds binary classifier satisfies
$\mathrm{Acc}(f) \le
\min(\overline{\mathrm{Acc}}, \overline{\mathrm{Acc}}(\epsilon_{\mathrm{EO}}))$. -/
theorem accuracy_le_min_unconstrained_eoConstrained (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {Z : Ω → SensitiveGroup} (hZ : Measurable Z) {f : 𝒳 → Fin 2} (hf : Measurable f)
    {εEO : ℝ} (hEO : SatisfiesEqualizedOdds μ X Y Z f εEO)
    (hpos : ∀ (y : Fin 2) (z : SensitiveGroup), μ (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) ≠ 0) :
    accuracy μ X Y f ≤
      min (unconstrainedUpperBound μ X Y) (eoConstrainedUpperBound μ X Y Z εEO) :=
  le_min
    (accuracy_le_unconstrainedUpperBound μ hX hY hf)
    (accuracy_le_eoConstrainedUpperBound μ hX hY hZ hf hEO hpos)

/-! ### Operational Analysis of the Tradeoff Bound (Remarks 1 and 2) -/

/-- **Remark 1** (Perfect Equalized Odds specialization $\epsilon_{\mathrm{EO}} = 0$):
when $\epsilon_{\mathrm{EO}} = 0$, the upper bound reduces to
$\overline{\mathrm{Acc}}(0) = \max(1 - \alpha, \alpha) +
\min(1 - \alpha, \alpha) \, \min(d_{\mathrm{TV}}(P_1^b, P_0^b), d_{\mathrm{TV}}(P_1^a, P_0^a))$,
so accuracy is limited by the subgroup with the smaller class-conditional TV distance. -/
theorem eoConstrainedUpperBound_zero (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → 𝒳) (Y : Ω → Fin 2) (Z : Ω → SensitiveGroup) :
    eoConstrainedUpperBound μ X Y Z 0 =
      max (1 - labelProbOne μ Y) (labelProbOne μ Y) +
        min (1 - labelProbOne μ Y) (labelProbOne μ Y) *
          min (probTvDist (groupClassCondDist μ X Y Z 1 .b) (groupClassCondDist μ X Y Z 0 .b))
            (probTvDist (groupClassCondDist μ X Y Z 1 .a) (groupClassCondDist μ X Y Z 0 .a)) := by
  have hmin_nonneg : 0 ≤ min (1 - labelProbOne μ Y) (labelProbOne μ Y) :=
    le_min (sub_nonneg.mpr (labelProbOne_le_one μ Y)) (labelProbOne_nonneg μ Y)
  rw [eoConstrainedUpperBound_def, eoTermB_def, eoTermA_def, mul_zero, add_zero, mul_zero, add_zero,
    mul_min_of_nonneg _ _ hmin_nonneg]

/-- **Remark 1** (Monotonicity in the fairness budget $\epsilon_{\mathrm{EO}}$):
relaxing the Equalized Odds fairness budget ($\epsilon_1 \le \epsilon_2$) monotonically increases
the accuracy upper bound $\overline{\mathrm{Acc}}(\epsilon_{\mathrm{EO}})$. -/
theorem eoConstrainedUpperBound_mono (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → 𝒳) (Y : Ω → Fin 2) (Z : Ω → SensitiveGroup)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    eoConstrainedUpperBound μ X Y Z ε₁ ≤ eoConstrainedUpperBound μ X Y Z ε₂ := by
  have hβ0 : 0 ≤ groupProbA μ Z := groupProbA_nonneg μ Z
  have hβ1 : 0 ≤ 1 - groupProbA μ Z := sub_nonneg.mpr (groupProbA_le_one μ Z)
  have hT1 : eoTermB μ X Y Z ε₁ ≤ eoTermB μ X Y Z ε₂ := by
    rw [eoTermB_def, eoTermB_def]
    linarith [mul_le_mul_of_nonneg_left hε hβ0]
  have hT2 : eoTermA μ X Y Z ε₁ ≤ eoTermA μ X Y Z ε₂ := by
    rw [eoTermA_def, eoTermA_def]
    linarith [mul_le_mul_of_nonneg_left hε hβ1]
  rw [eoConstrainedUpperBound_def, eoConstrainedUpperBound_def]
  exact add_le_add_right (min_le_min hT1 hT2) _

/-- **Remark 2** (Linear slope $\beta = \mathbb{P}(Z = a)$ of $T_1$):
$T_1(\epsilon_2) - T_1(\epsilon_1) = \beta (\epsilon_2 - \epsilon_1)$. -/
theorem eoTermB_sub_eoTermB (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (Z : Ω → SensitiveGroup) (ε₁ ε₂ : ℝ) :
    eoTermB μ X Y Z ε₂ - eoTermB μ X Y Z ε₁ = groupProbA μ Z * (ε₂ - ε₁) := by
  rw [eoTermB_def, eoTermB_def]
  ring

/-- **Remark 2** (Linear slope $1 - \beta = \mathbb{P}(Z = b)$ of $T_2$):
$T_2(\epsilon_2) - T_2(\epsilon_1) = (1 - \beta) (\epsilon_2 - \epsilon_1)$. -/
theorem eoTermA_sub_eoTermA (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (Z : Ω → SensitiveGroup) (ε₁ ε₂ : ℝ) :
    eoTermA μ X Y Z ε₂ - eoTermA μ X Y Z ε₁ = (1 - groupProbA μ Z) * (ε₂ - ε₁) := by
  rw [eoTermA_def, eoTermA_def]
  ring

/-- **Remark 2** (Crossing threshold $\epsilon_{\mathrm{EO}}^*$ between the two linear branches
$T_1$ and $T_2$): when $\beta \ne 1 - \beta$, the lines $T_1(\epsilon_{\mathrm{EO}})$ (with slope
$\beta$) and $T_2(\epsilon_{\mathrm{EO}})$ (with slope $1 - \beta$) intersect at
$\epsilon_{\mathrm{EO}}^* = \frac{\min(1 - \alpha, \alpha) \,
(d_{\mathrm{TV}}(P_1^b, P_0^b) - d_{\mathrm{TV}}(P_1^a, P_0^a))}{1 - 2\beta}$. -/
noncomputable def eoCrossingThreshold (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (Z : Ω → SensitiveGroup) : ℝ :=
  min (1 - labelProbOne μ Y) (labelProbOne μ Y) *
    (probTvDist (groupClassCondDist μ X Y Z 1 .b) (groupClassCondDist μ X Y Z 0 .b) -
      probTvDist (groupClassCondDist μ X Y Z 1 .a) (groupClassCondDist μ X Y Z 0 .a)) /
    (1 - 2 * groupProbA μ Z)

theorem eoCrossingThreshold_def (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (Z : Ω → SensitiveGroup) :
    eoCrossingThreshold μ X Y Z =
      min (1 - labelProbOne μ Y) (labelProbOne μ Y) *
        (probTvDist (groupClassCondDist μ X Y Z 1 .b) (groupClassCondDist μ X Y Z 0 .b) -
          probTvDist (groupClassCondDist μ X Y Z 1 .a) (groupClassCondDist μ X Y Z 0 .a)) /
        (1 - 2 * groupProbA μ Z) := by rfl

/-- **Remark 2** (Minority-to-majority transition above $\epsilon_{\mathrm{EO}}^*$):
when subgroup $a$ is a minority group ($\beta < 1 - \beta$), for every fairness budget
$\epsilon_{\mathrm{EO}} \ge \epsilon_{\mathrm{EO}}^*$ the accuracy upper bound is dictated by the
majority subgroup $b$:
$\overline{\mathrm{Acc}}(\epsilon_{\mathrm{EO}}) =
\max(1 - \alpha, \alpha) + T_1(\epsilon_{\mathrm{EO}})$. -/
theorem eoConstrainedUpperBound_eq_groupB_of_threshold_le (μ : Measure Ω)
    (X : Ω → 𝒳) (Y : Ω → Fin 2) (Z : Ω → SensitiveGroup)
    (hβ : groupProbA μ Z < 1 - groupProbA μ Z) {εEO : ℝ}
    (hε : eoCrossingThreshold μ X Y Z ≤ εEO) :
    eoConstrainedUpperBound μ X Y Z εEO =
      max (1 - labelProbOne μ Y) (labelProbOne μ Y) + eoTermB μ X Y Z εEO := by
  have h12β : 0 < 1 - 2 * groupProbA μ Z := by linarith
  rw [eoCrossingThreshold_def, div_le_iff₀ h12β] at hε
  have hle : eoTermB μ X Y Z εEO ≤ eoTermA μ X Y Z εEO := by
    rw [eoTermB_def, eoTermA_def]
    linarith
  rw [eoConstrainedUpperBound_def, min_eq_left hle]

/-- **Remark 2** (Subgroup-$a$ regime below $\epsilon_{\mathrm{EO}}^*$):
when subgroup $a$ is a minority group ($\beta < 1 - \beta$), for every fairness budget
$\epsilon_{\mathrm{EO}} \le \epsilon_{\mathrm{EO}}^*$ the accuracy upper bound is dictated by
subgroup $a$:
$\overline{\mathrm{Acc}}(\epsilon_{\mathrm{EO}}) =
\max(1 - \alpha, \alpha) + T_2(\epsilon_{\mathrm{EO}})$. -/
theorem eoConstrainedUpperBound_eq_groupA_of_le_threshold (μ : Measure Ω)
    (X : Ω → 𝒳) (Y : Ω → Fin 2) (Z : Ω → SensitiveGroup)
    (hβ : groupProbA μ Z < 1 - groupProbA μ Z) {εEO : ℝ}
    (hε : εEO ≤ eoCrossingThreshold μ X Y Z) :
    eoConstrainedUpperBound μ X Y Z εEO =
      max (1 - labelProbOne μ Y) (labelProbOne μ Y) + eoTermA μ X Y Z εEO := by
  have h12β : 0 < 1 - 2 * groupProbA μ Z := by linarith
  rw [eoCrossingThreshold_def, le_div_iff₀ h12β] at hε
  have hle : eoTermA μ X Y Z εEO ≤ eoTermB μ X Y Z εEO := by
    rw [eoTermB_def, eoTermA_def]
    linarith
  rw [eoConstrainedUpperBound_def, min_eq_right hle]

/-- **Remark 2** (Existence of a nonnegative threshold for minority subgroup $a$):
whenever $\beta < 1 - \beta$, there exists a threshold $\epsilon_0 \ge 0$ such that for all
$\epsilon_{\mathrm{EO}} \ge \epsilon_0$, $\overline{\mathrm{Acc}}(\epsilon_{\mathrm{EO}})$ is
dictated by the majority subgroup $b$. -/
theorem exists_nonneg_threshold_eq_groupB (μ : Measure Ω)
    (X : Ω → 𝒳) (Y : Ω → Fin 2) (Z : Ω → SensitiveGroup)
    (hβ : groupProbA μ Z < 1 - groupProbA μ Z) :
    ∃ ε₀ : ℝ, 0 ≤ ε₀ ∧ ∀ εEO : ℝ, ε₀ ≤ εEO →
      eoConstrainedUpperBound μ X Y Z εEO =
        max (1 - labelProbOne μ Y) (labelProbOne μ Y) + eoTermB μ X Y Z εEO :=
  ⟨max 0 (eoCrossingThreshold μ X Y Z), le_max_left _ _, fun _ hε ↦
    eoConstrainedUpperBound_eq_groupB_of_threshold_le μ X Y Z hβ
      ((le_max_right _ _).trans hε)⟩

end EqualizedOddsTradeoff

/-! ### Intended-Domain Joint Non-Vacuity and Sharpness on Euclidean Feature Space -/

section IntendedDomainWitness

/-- Non-degenerate intended-domain probability model on $\Omega = \mathrm{Fin}\,2 \times
\mathrm{SensitiveGroup}$ with feature vectors in
$\mathcal{X} = \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,1)$ witnessing joint consistency
and strict tightness of Theorems 1 and 2:
- Subgroup $a$ ($\beta = 1/4$) has non-separable features $X(1, a) = X(0, a) = 0$, so
  $P_1^a = P_0^a$ and $d_{\mathrm{TV}}(P_1^a, P_0^a) = 0$.
- Subgroup $b$ ($1 - \beta = 3/4$) has separated features $X(0, b) = 0$ and $X(1, b) = e_0$, so
  $d_{\mathrm{TV}}(P_1^b, P_0^b) = 1$.
- All four subgroup-class cells $(Y = y, Z = z)$ have strictly positive probability,
  $\alpha = \mathbb{P}(Y = 1) = 1/2$, $\overline{\mathrm{Acc}}(0) = 1/2 <
  \overline{\mathrm{Acc}} = 7/8$, and the constant-zero classifier $f_0$ satisfies perfect
  Equalized Odds ($\Delta_{\mathrm{EO}}(f_0) = 0$) and attains
  $\mathrm{Acc}(f_0) = \overline{\mathrm{Acc}}(0) = 1/2$. -/
theorem exists_euclidean_eo_tradeoff_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Ω → EuclideanSpace ℝ (Fin 1)) (Y : Ω → Fin 2) (Z : Ω → SensitiveGroup)
      (f₀ : EuclideanSpace ℝ (Fin 1) → Fin 2),
      Measurable X ∧ Measurable Y ∧ Measurable Z ∧ Measurable f₀ ∧
      (∀ (y : Fin 2) (z : SensitiveGroup), μ (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) ≠ 0) ∧
      labelProbOne μ Y = 1 / 2 ∧
      groupProbA μ Z = 1 / 4 ∧
      SatisfiesEqualizedOdds μ X Y Z f₀ 0 ∧
      accuracy μ X Y f₀ = eoConstrainedUpperBound μ X Y Z 0 ∧
      eoConstrainedUpperBound μ X Y Z 0 = 1 / 2 ∧
      eoConstrainedUpperBound μ X Y Z 0 < unconstrainedUpperBound μ X Y := by
  classical
  let Ω := Fin 2 × SensitiveGroup
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hx10 : x₁ ≠ x₀ := by
    intro h
    have h0 : x₁ 0 = x₀ 0 := by rw [h]
    simp [x₁, x₀] at h0
  let μ : Measure Ω :=
    (1 / 8 : ℝ≥0∞) • Measure.dirac (1, SensitiveGroup.a) +
      (1 / 8 : ℝ≥0∞) • Measure.dirac (0, SensitiveGroup.a) +
      (3 / 8 : ℝ≥0∞) • Measure.dirac (1, SensitiveGroup.b) +
      (3 / 8 : ℝ≥0∞) • Measure.dirac (0, SensitiveGroup.b)
  have hμ_apply (s : Set Ω) (hs : MeasurableSet s) :
      μ s =
        (1 / 8 : ℝ≥0∞) * s.indicator 1 (1, SensitiveGroup.a) +
          (1 / 8 : ℝ≥0∞) * s.indicator 1 (0, SensitiveGroup.a) +
          (3 / 8 : ℝ≥0∞) * s.indicator 1 (1, SensitiveGroup.b) +
          (3 / 8 : ℝ≥0∞) * s.indicator 1 (0, SensitiveGroup.b) := by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  have hμ_prob : IsProbabilityMeasure μ := by
    constructor
    rw [hμ_apply Set.univ MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.add_div, ← ENNReal.add_div, ← ENNReal.add_div,
      (by norm_num : (1 : ℝ≥0∞) + 1 + 3 + 3 = 8),
      ENNReal.div_self (by norm_num) (by norm_num)]
  let X : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦
    match ω with
    | (1, .b) => x₁
    | _ => x₀
  let Y : Ω → Fin 2 := Prod.fst
  let Z : Ω → SensitiveGroup := Prod.snd
  let f₀ : EuclideanSpace ℝ (Fin 1) → Fin 2 := fun _ ↦ 0
  have hX : Measurable X := Measurable.of_discrete
  have hY : Measurable Y := measurable_fst
  have hZ : Measurable Z := measurable_snd
  have hf₀ : Measurable f₀ := measurable_const
  have hcell_1a : μ (Y ⁻¹' {1} ∩ Z ⁻¹' {.a}) = 1 / 8 := by
    rw [hμ_apply _ (MeasurableSet.of_discrete)]
    simp [Y, Z, Set.indicator_of_mem, Set.indicator_of_notMem]
  have hcell_0a : μ (Y ⁻¹' {0} ∩ Z ⁻¹' {.a}) = 1 / 8 := by
    rw [hμ_apply _ (MeasurableSet.of_discrete)]
    simp [Y, Z, Set.indicator_of_mem, Set.indicator_of_notMem]
  have hcell_1b : μ (Y ⁻¹' {1} ∩ Z ⁻¹' {.b}) = 3 / 8 := by
    rw [hμ_apply _ (MeasurableSet.of_discrete)]
    simp [Y, Z, Set.indicator_of_mem, Set.indicator_of_notMem]
  have hcell_0b : μ (Y ⁻¹' {0} ∩ Z ⁻¹' {.b}) = 3 / 8 := by
    rw [hμ_apply _ (MeasurableSet.of_discrete)]
    simp [Y, Z, Set.indicator_of_mem, Set.indicator_of_notMem]
  have hpos : ∀ (y : Fin 2) (z : SensitiveGroup), μ (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) ≠ 0 := by
    intro y z
    rcases Fin.exists_fin_two.mp ⟨y, rfl⟩ with rfl | rfl <;> cases z
    · rw [hcell_0a]; norm_num
    · rw [hcell_0b]; norm_num
    · rw [hcell_1a]; norm_num
    · rw [hcell_1b]; norm_num
  have h18_lt : (1 / 8 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have h38_lt : (3 / 8 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hY1_meas : μ (Y ⁻¹' {1}) = (1 / 8 : ℝ≥0∞) + 3 / 8 := by
    rw [hμ_apply _ (MeasurableSet.of_discrete)]
    simp [Y, Set.indicator_of_mem, Set.indicator_of_notMem]
  have hY0_meas : μ (Y ⁻¹' {0}) = (1 / 8 : ℝ≥0∞) + 3 / 8 := by
    rw [hμ_apply _ (MeasurableSet.of_discrete)]
    simp [Y, Set.indicator_of_mem, Set.indicator_of_notMem]
  have hα : labelProbOne μ Y = 1 / 2 := by
    rw [labelProbOne_def, measureReal_def, hY1_meas, ENNReal.toReal_add h18_lt h38_lt]
    norm_num
  have hZa_meas : μ (Z ⁻¹' {.a}) = (1 / 8 : ℝ≥0∞) + 1 / 8 := by
    rw [hμ_apply _ (MeasurableSet.of_discrete)]
    simp [Z, Set.indicator_of_mem, Set.indicator_of_notMem]
  have hβ : groupProbA μ Z = 1 / 4 := by
    rw [groupProbA_def, measureReal_def, hZa_meas, ENNReal.toReal_add h18_lt h18_lt]
    norm_num
  have hEO_f₀ : SatisfiesEqualizedOdds μ X Y Z f₀ 0 := by
    rw [satisfiesEqualizedOdds_iff]
    intro y
    have hempty : {ω : Ω | f₀ (X ω) = 1} = ∅ := by
      ext ω
      simp [f₀]
    simp [hempty]
  have hacc_f₀ : accuracy μ X Y f₀ = 1 / 2 := by
    have hset : {ω : Ω | f₀ (X ω) = Y ω} = Y ⁻¹' {0} := by
      ext ω
      simp [f₀, eq_comm]
    rw [accuracy_def, hset, measureReal_def, hY0_meas, ENNReal.toReal_add h18_lt h38_lt]
    norm_num
  have hPa_eq : groupClassCondDist μ X Y Z 1 .a = groupClassCondDist μ X Y Z 0 .a := by
    have hcond1a : μ[|Y ⁻¹' {1} ∩ Z ⁻¹' {.a}] = Measure.dirac (1, SensitiveGroup.a) := by
      ext s hs
      rw [cond_apply (MeasurableSet.of_discrete) μ s, hcell_1a]
      by_cases hmem : (1, SensitiveGroup.a) ∈ s
      · have hinter : Y ⁻¹' {1} ∩ Z ⁻¹' {.a} ∩ s = Y ⁻¹' {1} ∩ Z ⁻¹' {.a} := by
          ext ⟨y, z⟩
          simp only [Y, Z, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            and_iff_left_iff_imp]
          rintro ⟨rfl, rfl⟩
          exact hmem
        rw [hinter, hcell_1a, ENNReal.inv_mul_cancel (by norm_num) h18_lt,
          Measure.dirac_apply' _ hs, Set.indicator_of_mem hmem, Pi.one_apply]
      · have hinter : Y ⁻¹' {1} ∩ Z ⁻¹' {.a} ∩ s = ∅ := by
          ext ⟨y, z⟩
          simp only [Y, Z, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          rintro ⟨rfl, rfl⟩
          exact hmem
        rw [hinter, measure_empty, mul_zero, Measure.dirac_apply' _ hs,
          Set.indicator_of_notMem hmem]
    have hcond0a : μ[|Y ⁻¹' {0} ∩ Z ⁻¹' {.a}] = Measure.dirac (0, SensitiveGroup.a) := by
      ext s hs
      rw [cond_apply (MeasurableSet.of_discrete) μ s, hcell_0a]
      by_cases hmem : (0, SensitiveGroup.a) ∈ s
      · have hinter : Y ⁻¹' {0} ∩ Z ⁻¹' {.a} ∩ s = Y ⁻¹' {0} ∩ Z ⁻¹' {.a} := by
          ext ⟨y, z⟩
          simp only [Y, Z, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            and_iff_left_iff_imp]
          rintro ⟨rfl, rfl⟩
          exact hmem
        rw [hinter, hcell_0a, ENNReal.inv_mul_cancel (by norm_num) h18_lt,
          Measure.dirac_apply' _ hs, Set.indicator_of_mem hmem, Pi.one_apply]
      · have hinter : Y ⁻¹' {0} ∩ Z ⁻¹' {.a} ∩ s = ∅ := by
          ext ⟨y, z⟩
          simp only [Y, Z, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          rintro ⟨rfl, rfl⟩
          exact hmem
        rw [hinter, measure_empty, mul_zero, Measure.dirac_apply' _ hs,
          Set.indicator_of_notMem hmem]
    rw [groupClassCondDist_def, groupClassCondDist_def, hcond1a, hcond0a,
      Measure.map_dirac' hX, Measure.map_dirac' hX]
    rfl
  have htva :
      probTvDist (groupClassCondDist μ X Y Z 1 .a) (groupClassCondDist μ X Y Z 0 .a) = 0 := by
    rw [hPa_eq, probTvDist_self]
  have hEO0 : eoConstrainedUpperBound μ X Y Z 0 = 1 / 2 := by
    have htvb_nonneg :
        0 ≤ probTvDist (groupClassCondDist μ X Y Z 1 .b) (groupClassCondDist μ X Y Z 0 .b) :=
      probTvDist_nonneg _ _
    rw [eoConstrainedUpperBound_zero, hα, htva, min_eq_right htvb_nonneg]
    norm_num
  have htv_pos : 0 < probTvDist (classCondDist μ X Y 1) (classCondDist μ X Y 0) := by
    have h1 : μ (Y ⁻¹' {1}) ≠ 0 :=
      fun h ↦ hpos 1 .a (measure_mono_null Set.inter_subset_left h)
    have h0 : μ (Y ⁻¹' {0}) ≠ 0 :=
      fun h ↦ hpos 0 .a (measure_mono_null Set.inter_subset_left h)
    have : IsProbabilityMeasure (classCondDist μ X Y 1) :=
      isProbabilityMeasure_classCondDist μ hX h1
    have : IsProbabilityMeasure (classCondDist μ X Y 0) :=
      isProbabilityMeasure_classCondDist μ hX h0
    have hmeas_x1 : MeasurableSet ({x₁} : Set (EuclideanSpace ℝ (Fin 1))) :=
      MeasurableSingletonClass.measurableSet_singleton x₁
    have hle := abs_measureReal_sub_le_probTvDist
      (classCondDist μ X Y 1) (classCondDist μ X Y 0) hmeas_x1
    have hP1_x1 : (classCondDist μ X Y 1).real {x₁} = 3 / 4 := by
      have hmul := measureReal_mul_cond_real μ (s := Y ⁻¹' {1})
        (MeasurableSet.of_discrete) (X ⁻¹' {x₁})
      have hinter : Y ⁻¹' {1} ∩ X ⁻¹' {x₁} = Y ⁻¹' {1} ∩ Z ⁻¹' {.b} := by
        ext ⟨y, z⟩
        rcases Fin.exists_fin_two.mp ⟨y, rfl⟩ with rfl | rfl <;>
          cases z <;> simp [Y, Z, X, Ne.symm hx10]
      have hreal_inter : μ.real (Y ⁻¹' {1} ∩ X ⁻¹' {x₁}) = 3 / 8 := by
        rw [hinter, measureReal_def, hcell_1b]
        norm_num
      rw [← labelProbOne_def, hα, hreal_inter] at hmul
      rw [classCondDist_def, map_measureReal_apply hX hmeas_x1]
      linarith
    have hP0_x1 : (classCondDist μ X Y 0).real {x₁} = 0 := by
      rw [classCondDist_def, map_measureReal_apply hX hmeas_x1, measureReal_def,
        cond_apply (MeasurableSet.of_discrete) μ (X ⁻¹' {x₁})]
      have hinter : Y ⁻¹' {0} ∩ X ⁻¹' {x₁} = ∅ := by
        ext ⟨y, z⟩
        rcases Fin.exists_fin_two.mp ⟨y, rfl⟩ with rfl | rfl <;>
          cases z <;> simp [Y, X, Ne.symm hx10]
      rw [hinter, measure_empty, mul_zero, ENNReal.toReal_zero]
    rw [hP1_x1, hP0_x1] at hle
    linarith [abs_nonneg ((3 : ℝ) / 4 - 0)]
  have hstrict : eoConstrainedUpperBound μ X Y Z 0 < unconstrainedUpperBound μ X Y := by
    rw [hEO0, unconstrainedUpperBound_def, hα,
      (by norm_num : max (1 - (1 / 2 : ℝ)) (1 / 2) = 1 / 2),
      (by norm_num : min (1 - (1 / 2 : ℝ)) (1 / 2) = 1 / 2)]
    linarith
  exact ⟨Ω, inferInstance, μ, hμ_prob, X, Y, Z, f₀, hX, hY, hZ, hf₀, hpos, hα, hβ,
    hEO_f₀, hacc_f₀.trans hEO0.symm, hEO0, hstrict⟩

end IntendedDomainWitness

end Papers.arxiv_2405_07393
