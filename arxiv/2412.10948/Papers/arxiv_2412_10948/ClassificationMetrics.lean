module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Le,
   "Generative Modeling with Diffusion", arXiv:2412.10948 (v1),
   https://arxiv.org/abs/2412.10948. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.10948/README.md.
-/

public import Mathlib.Data.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classification Metrics and Fixed-Test-Set Precision--Recall Tradeoffs

Formalization of binary classification evaluation metrics (precision, recall, harmonic mean, and
$F_1$ score), fixed-test-set precision--recall tradeoff characterizations, and dataset prevalence
from Section 4 of Justin Le's *"Generative Modeling with Diffusion"* (`arXiv:2412.10948v1`).

## Main declarations

- `Papers.«arxiv-2412.10948».ConfusionCounts`, `ConfusionCounts.precision`,
  `ConfusionCounts.recall`, `Papers.«arxiv-2412.10948».harmonicMean`,
  `ConfusionCounts.f1Score`: binary confusion matrix counts and classification metrics with `_def`
  and `@[simp, grind =] _apply` lemmas.
- `ConfusionCounts.precision_nonneg`, `ConfusionCounts.precision_le_one`,
  `ConfusionCounts.precision_pos`, `ConfusionCounts.recall_nonneg`, `ConfusionCounts.recall_le_one`,
  `ConfusionCounts.recall_pos`, `ConfusionCounts.f1Score_nonneg`, `ConfusionCounts.f1Score_le_one`,
  `ConfusionCounts.f1Score_pos`, `ConfusionCounts.f1Score_eq_two_tp_div`: range bounds, positivity,
  and algebraic identities for precision, recall, and $F_1$ score.
- `harmonicMean_eq_two_div`, `min_le_harmonicMean`, `harmonicMean_le_max`,
  `harmonicMean_eq_left_iff`, `harmonicMean_lt_harmonicMean_iff`,
  `ConfusionCounts.min_precision_recall_le_f1Score`,
  `ConfusionCounts.f1Score_le_max_precision_recall`: harmonic mean bounds, equality
  characterization, and monotonicity.
- `ConfusionCounts.recall_lt_iff_of_same_positives`,
  `ConfusionCounts.precision_lt_iff`, `ConfusionCounts.f1Score_lt_iff`: exact comparisons of
  recall, precision, and $F_1$ score across two classifiers evaluated on the same fixed test set
  (`c₁.tp + c₁.fn = c₂.tp + c₂.fn` and `c₁.fp + c₁.tn = c₂.fp + c₂.tn`), plus
  `ConfusionCounts.exampleBaseline` / `ConfusionCounts.exampleAugmented` and
  `ConfusionCounts.example_fixedTestSet_tradeoff`.
- `Papers.«arxiv-2412.10948».creditCardTotal`, `Papers.«arxiv-2412.10948».creditCardFraud`,
  `creditCardPrevalence_approx`: dataset transaction count (`284,807`), fraudulent count (`492`),
  and prevalence rate ($\approx 1.73 \cdot 10^{-3}$).

## Source correspondence

- `main.tex` (`\label{sec:classifier_section}`):
  - Dataset prevalence (`284,807` transactions, `492` fraudulent,
    rate $\approx 1.73 \cdot 10^{-3}$): `creditCardTotal`, `creditCardFraud`,
    `creditCardPrevalence_approx`.
  - Precision and recall definitions: `ConfusionCounts`, `ConfusionCounts.precision`,
    `ConfusionCounts.recall`.
- `main.tex` (`\label{sec:classifier_results}`):
  - $F_1$ score as harmonic mean and fixed-test-set precision--recall tradeoff: `harmonicMean`,
    `ConfusionCounts.f1Score`, `ConfusionCounts.recall_lt_iff_of_same_positives`,
    `ConfusionCounts.precision_lt_iff`, `ConfusionCounts.f1Score_lt_iff`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2412_10948

section MetricsDefs

/-- Binary classification confusion matrix counts `(tp, fp, fn, tn)`. -/
@[ext]
structure ConfusionCounts where
  /-- Construct confusion counts from true positives, false positives, false negatives, and
  true negatives. -/
  mk ::
  /-- Number of true positive predictions. -/
  tp : ℕ
  /-- Number of false positive predictions. -/
  fp : ℕ
  /-- Number of false negative predictions. -/
  fn : ℕ
  /-- Number of true negative predictions. -/
  tn : ℕ

/-- Precision `tp / (tp + fp)` of binary classification counts `c`. -/
def ConfusionCounts.precision (c : ConfusionCounts) : ℝ :=
  (c.tp : ℝ) / ((c.tp : ℝ) + (c.fp : ℝ))

/-- Definitional unfolding of `ConfusionCounts.precision`. -/
theorem ConfusionCounts.precision_def (c : ConfusionCounts) :
    c.precision = (c.tp : ℝ) / ((c.tp : ℝ) + (c.fp : ℝ)) := rfl

/-- Evaluation of `ConfusionCounts.precision` on counts `c`. -/
@[simp, grind =]
theorem ConfusionCounts.precision_apply (c : ConfusionCounts) :
    c.precision = (c.tp : ℝ) / ((c.tp : ℝ) + (c.fp : ℝ)) := rfl

/-- Recall `tp / (tp + fn)` of binary classification counts `c`. -/
def ConfusionCounts.recall (c : ConfusionCounts) : ℝ :=
  (c.tp : ℝ) / ((c.tp : ℝ) + (c.fn : ℝ))

/-- Definitional unfolding of `ConfusionCounts.recall`. -/
theorem ConfusionCounts.recall_def (c : ConfusionCounts) :
    c.recall = (c.tp : ℝ) / ((c.tp : ℝ) + (c.fn : ℝ)) := rfl

/-- Evaluation of `ConfusionCounts.recall` on counts `c`. -/
@[simp, grind =]
theorem ConfusionCounts.recall_apply (c : ConfusionCounts) :
    c.recall = (c.tp : ℝ) / ((c.tp : ℝ) + (c.fn : ℝ)) := rfl

/-- Harmonic mean `2 * x * y / (x + y)` of two real numbers `x` and `y`. -/
def harmonicMean (x y : ℝ) : ℝ :=
  2 * x * y / (x + y)

/-- Definitional unfolding of `harmonicMean`. -/
theorem harmonicMean_def (x y : ℝ) :
    harmonicMean x y = 2 * x * y / (x + y) := rfl

/-- Evaluation of `harmonicMean` at `x` and `y`. -/
@[simp, grind =]
theorem harmonicMean_apply (x y : ℝ) :
    harmonicMean x y = 2 * x * y / (x + y) := rfl

/-- $F_1$ score of binary classification counts `c`, defined as the harmonic mean of
`c.precision` and `c.recall`. -/
def ConfusionCounts.f1Score (c : ConfusionCounts) : ℝ :=
  harmonicMean c.precision c.recall

/-- Definitional unfolding of `ConfusionCounts.f1Score`. -/
theorem ConfusionCounts.f1Score_def (c : ConfusionCounts) :
    c.f1Score = harmonicMean c.precision c.recall := rfl

/-- Evaluation of `ConfusionCounts.f1Score` on counts `c`. -/
@[simp, grind =]
theorem ConfusionCounts.f1Score_apply (c : ConfusionCounts) :
    c.f1Score = harmonicMean c.precision c.recall := rfl

end MetricsDefs

section GeneralProperties

/-- Precision of any classification counts `c` is nonnegative. -/
theorem ConfusionCounts.precision_nonneg (c : ConfusionCounts) : 0 ≤ c.precision := by
  rw [precision_apply]
  positivity

/-- Precision of any classification counts `c` is at most `1`. -/
theorem ConfusionCounts.precision_le_one (c : ConfusionCounts) : c.precision ≤ 1 := by
  rw [precision_apply]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (Nat.cast_nonneg c.fp)) (by positivity)

/-- Precision of classification counts `c` is strictly positive whenever `0 < c.tp`. -/
theorem ConfusionCounts.precision_pos (c : ConfusionCounts) (htp : 0 < c.tp) :
    0 < c.precision := by
  have htp_pos : (0 : ℝ) < c.tp := Nat.cast_pos.mpr htp
  rw [precision_apply]
  positivity

/-- Recall of any classification counts `c` is nonnegative. -/
theorem ConfusionCounts.recall_nonneg (c : ConfusionCounts) : 0 ≤ c.recall := by
  rw [recall_apply]
  positivity

/-- Recall of any classification counts `c` is at most `1`. -/
theorem ConfusionCounts.recall_le_one (c : ConfusionCounts) : c.recall ≤ 1 := by
  rw [recall_apply]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (Nat.cast_nonneg c.fn)) (by positivity)

/-- Recall of classification counts `c` is strictly positive whenever `0 < c.tp`. -/
theorem ConfusionCounts.recall_pos (c : ConfusionCounts) (htp : 0 < c.tp) :
    0 < c.recall := by
  have htp_pos : (0 : ℝ) < c.tp := Nat.cast_pos.mpr htp
  rw [recall_apply]
  positivity

/-- For positive `x` and `y`, `harmonicMean x y` equals `2 / (x⁻¹ + y⁻¹)`. -/
theorem harmonicMean_eq_two_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    harmonicMean x y = 2 / (x⁻¹ + y⁻¹) := by
  rw [harmonicMean_apply]
  field_simp
  ring

/-- The harmonic mean of two positive real numbers is at least their minimum. -/
theorem min_le_harmonicMean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    min x y ≤ harmonicMean x y := by
  rw [harmonicMean_apply, le_div_iff₀ (add_pos hx hy)]
  have h1 : min x y * x ≤ x * y := by
    rw [mul_comm (min x y) x]
    exact mul_le_mul_of_nonneg_left (min_le_right x y) hx.le
  have h2 : min x y * y ≤ x * y :=
    mul_le_mul_of_nonneg_right (min_le_left x y) hy.le
  linarith

/-- The harmonic mean of two positive real numbers is at most their maximum. -/
theorem harmonicMean_le_max {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    harmonicMean x y ≤ max x y := by
  rw [harmonicMean_apply, div_le_iff₀ (add_pos hx hy)]
  have h1 : x * y ≤ max x y * x := by
    rw [mul_comm x y]
    exact mul_le_mul_of_nonneg_right (le_max_right x y) hx.le
  have h2 : x * y ≤ max x y * y :=
    mul_le_mul_of_nonneg_right (le_max_left x y) hy.le
  linarith

/-- For positive `x` and `y`, `harmonicMean x y = x` if and only if `x = y`. -/
theorem harmonicMean_eq_left_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    harmonicMean x y = x ↔ x = y := by
  rw [harmonicMean_apply, div_eq_iff (add_pos hx hy).ne']
  constructor
  · intro h
    have hmul : x * x = x * y := by linarith
    exact mul_left_cancel₀ hx.ne' hmul
  · rintro rfl
    ring

/-- For positive `p₁`, `r₁`, `p₂`, `r₂`, `harmonicMean p₁ r₁ < harmonicMean p₂ r₂` if and only if
`p₂⁻¹ + r₂⁻¹ < p₁⁻¹ + r₁⁻¹`. -/
theorem harmonicMean_lt_harmonicMean_iff {p₁ r₁ p₂ r₂ : ℝ}
    (hp₁ : 0 < p₁) (hr₁ : 0 < r₁) (hp₂ : 0 < p₂) (hr₂ : 0 < r₂) :
    harmonicMean p₁ r₁ < harmonicMean p₂ r₂ ↔ p₂⁻¹ + r₂⁻¹ < p₁⁻¹ + r₁⁻¹ := by
  rw [harmonicMean_eq_two_div hp₁ hr₁, harmonicMean_eq_two_div hp₂ hr₂]
  have h₁ : 0 < p₁⁻¹ + r₁⁻¹ := by positivity
  have h₂ : 0 < p₂⁻¹ + r₂⁻¹ := by positivity
  rw [div_lt_div_iff₀ h₁ h₂]
  constructor <;> intro h <;> linarith

/-- $F_1$ score of any classification counts `c` is nonnegative. -/
theorem ConfusionCounts.f1Score_nonneg (c : ConfusionCounts) : 0 ≤ c.f1Score := by
  rw [f1Score_apply, harmonicMean_apply]
  have hp : 0 ≤ c.precision := c.precision_nonneg
  have hr : 0 ≤ c.recall := c.recall_nonneg
  positivity

/-- $F_1$ score of any classification counts `c` is at most `1`. -/
theorem ConfusionCounts.f1Score_le_one (c : ConfusionCounts) : c.f1Score ≤ 1 := by
  rw [f1Score_apply, harmonicMean_apply]
  have hp0 : 0 ≤ c.precision := c.precision_nonneg
  have hp1 : c.precision ≤ 1 := c.precision_le_one
  have hr0 : 0 ≤ c.recall := c.recall_nonneg
  have hr1 : c.recall ≤ 1 := c.recall_le_one
  have hpr1 : c.precision * c.recall ≤ c.precision := mul_le_of_le_one_right hp0 hr1
  have hpr2 : c.precision * c.recall ≤ c.recall := mul_le_of_le_one_left hr0 hp1
  exact div_le_one_of_le₀ (by linarith) (by positivity)

/-- $F_1$ score of classification counts `c` is strictly positive whenever `0 < c.tp`. -/
theorem ConfusionCounts.f1Score_pos (c : ConfusionCounts) (htp : 0 < c.tp) :
    0 < c.f1Score := by
  have hp : 0 < c.precision := c.precision_pos htp
  have hr : 0 < c.recall := c.recall_pos htp
  rw [f1Score_apply, harmonicMean_apply]
  positivity

/-- When `0 < c.tp`, `c.f1Score` equals `2 * tp / (2 * tp + fp + fn)`. -/
theorem ConfusionCounts.f1Score_eq_two_tp_div (c : ConfusionCounts) (htp : 0 < c.tp) :
    c.f1Score = 2 * (c.tp : ℝ) / (2 * (c.tp : ℝ) + (c.fp : ℝ) + (c.fn : ℝ)) := by
  rw [f1Score_apply, harmonicMean_eq_two_div (c.precision_pos htp) (c.recall_pos htp),
    precision_apply, recall_apply]
  have htp_pos : (0 : ℝ) < c.tp := Nat.cast_pos.mpr htp
  field_simp
  ring

/-- When `0 < c.tp`, `c.f1Score` is at least `min c.precision c.recall`. -/
theorem ConfusionCounts.min_precision_recall_le_f1Score (c : ConfusionCounts)
    (htp : 0 < c.tp) : min c.precision c.recall ≤ c.f1Score := by
  rw [f1Score_apply]
  exact min_le_harmonicMean (c.precision_pos htp) (c.recall_pos htp)

/-- When `0 < c.tp`, `c.f1Score` is at most `max c.precision c.recall`. -/
theorem ConfusionCounts.f1Score_le_max_precision_recall (c : ConfusionCounts)
    (htp : 0 < c.tp) : c.f1Score ≤ max c.precision c.recall := by
  rw [f1Score_apply]
  exact harmonicMean_le_max (c.precision_pos htp) (c.recall_pos htp)

/-- For two classifiers `c₁` and `c₂` evaluated on the same nonempty positive class
(`0 < c₁.tp + c₁.fn` and `c₁.tp + c₁.fn = c₂.tp + c₂.fn`), `c₁.recall < c₂.recall` holds if and
only if `c₁.tp < c₂.tp`. -/
theorem ConfusionCounts.recall_lt_iff_of_same_positives (c₁ c₂ : ConfusionCounts)
    (hpos : 0 < c₁.tp + c₁.fn) (hsame : c₁.tp + c₁.fn = c₂.tp + c₂.fn) :
    c₁.recall < c₂.recall ↔ c₁.tp < c₂.tp := by
  rw [recall_apply, recall_apply]
  have hden₁ : (0 : ℝ) < (c₁.tp : ℝ) + (c₁.fn : ℝ) := by exact_mod_cast hpos
  have hsameR : (c₁.tp : ℝ) + (c₁.fn : ℝ) = (c₂.tp : ℝ) + (c₂.fn : ℝ) := by exact_mod_cast hsame
  rw [← hsameR, div_lt_div_iff_of_pos_right hden₁]
  exact Nat.cast_lt

/-- For two classifiers `c₁` and `c₂` with positive predicted-fraud counts (`0 < c₁.tp + c₁.fp`
and `0 < c₂.tp + c₂.fp`), `c₂.precision < c₁.precision` holds if and only if
`c₂.tp * c₁.fp < c₂.fp * c₁.tp`. -/
theorem ConfusionCounts.precision_lt_iff (c₁ c₂ : ConfusionCounts)
    (hc₁ : 0 < c₁.tp + c₁.fp) (hc₂ : 0 < c₂.tp + c₂.fp) :
    c₂.precision < c₁.precision ↔ c₂.tp * c₁.fp < c₂.fp * c₁.tp := by
  rw [precision_apply, precision_apply]
  have hden₁ : (0 : ℝ) < (c₁.tp : ℝ) + (c₁.fp : ℝ) := by exact_mod_cast hc₁
  have hden₂ : (0 : ℝ) < (c₂.tp : ℝ) + (c₂.fp : ℝ) := by exact_mod_cast hc₂
  rw [div_lt_div_iff₀ hden₂ hden₁]
  have hiff :
      (c₂.tp : ℝ) * ((c₁.tp : ℝ) + (c₁.fp : ℝ)) <
        (c₁.tp : ℝ) * ((c₂.tp : ℝ) + (c₂.fp : ℝ)) ↔
      (c₂.tp : ℝ) * (c₁.fp : ℝ) < (c₂.fp : ℝ) * (c₁.tp : ℝ) := by
    constructor <;> intro h <;> linarith
  rw [hiff]
  exact_mod_cast Iff.rfl

/-- For two classifiers `c₁` and `c₂` with `0 < c₁.tp` and `0 < c₂.tp`,
`c₁.f1Score < c₂.f1Score` holds if and only if
`c₁.tp * (c₂.fp + c₂.fn) < c₂.tp * (c₁.fp + c₁.fn)`. -/
theorem ConfusionCounts.f1Score_lt_iff (c₁ c₂ : ConfusionCounts)
    (htp₁ : 0 < c₁.tp) (htp₂ : 0 < c₂.tp) :
    c₁.f1Score < c₂.f1Score ↔ c₁.tp * (c₂.fp + c₂.fn) < c₂.tp * (c₁.fp + c₁.fn) := by
  rw [f1Score_eq_two_tp_div c₁ htp₁, f1Score_eq_two_tp_div c₂ htp₂]
  have h₁ : (0 : ℝ) < c₁.tp := Nat.cast_pos.mpr htp₁
  have h₂ : (0 : ℝ) < c₂.tp := Nat.cast_pos.mpr htp₂
  have hden₁ : (0 : ℝ) < 2 * (c₁.tp : ℝ) + (c₁.fp : ℝ) + (c₁.fn : ℝ) := by positivity
  have hden₂ : (0 : ℝ) < 2 * (c₂.tp : ℝ) + (c₂.fp : ℝ) + (c₂.fn : ℝ) := by positivity
  rw [div_lt_div_iff₀ hden₁ hden₂]
  have hiff :
      2 * (c₁.tp : ℝ) * (2 * (c₂.tp : ℝ) + (c₂.fp : ℝ) + (c₂.fn : ℝ)) <
        2 * (c₂.tp : ℝ) * (2 * (c₁.tp : ℝ) + (c₁.fp : ℝ) + (c₁.fn : ℝ)) ↔
      (c₁.tp : ℝ) * ((c₂.fp : ℝ) + (c₂.fn : ℝ)) <
        (c₂.tp : ℝ) * ((c₁.fp : ℝ) + (c₁.fn : ℝ)) := by
    constructor <;> intro h <;> linarith
  rw [hiff]
  exact_mod_cast Iff.rfl

/-- Concrete baseline `ConfusionCounts` witness on a test set with `10` actual positives and
`100` actual negatives (`tp = 6, fp = 1, fn = 4, tn = 99`). -/
def ConfusionCounts.exampleBaseline : ConfusionCounts := ⟨6, 1, 4, 99⟩

/-- Concrete minority-augmented `ConfusionCounts` witness on the same test set (`10` actual
positives, `100` actual negatives: `tp = 8, fp = 2, fn = 2, tn = 98`). -/
def ConfusionCounts.exampleAugmented : ConfusionCounts := ⟨8, 2, 2, 98⟩

/-- Joint non-vacuity witness: on the same fixed test set (`tp + fn = 10` and `fp + tn = 100`),
`ConfusionCounts.exampleAugmented` strictly increases both recall and $F_1$ score while strictly
decreasing precision relative to `ConfusionCounts.exampleBaseline`. -/
theorem ConfusionCounts.example_fixedTestSet_tradeoff :
    ConfusionCounts.exampleBaseline.tp + ConfusionCounts.exampleBaseline.fn =
      ConfusionCounts.exampleAugmented.tp + ConfusionCounts.exampleAugmented.fn ∧
    ConfusionCounts.exampleBaseline.fp + ConfusionCounts.exampleBaseline.tn =
      ConfusionCounts.exampleAugmented.fp + ConfusionCounts.exampleAugmented.tn ∧
    ConfusionCounts.exampleAugmented.precision < ConfusionCounts.exampleBaseline.precision ∧
    ConfusionCounts.exampleBaseline.recall < ConfusionCounts.exampleAugmented.recall ∧
    ConfusionCounts.exampleBaseline.f1Score < ConfusionCounts.exampleAugmented.f1Score := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · exact (precision_lt_iff exampleBaseline exampleAugmented (by decide) (by decide)).mpr
      (by decide)
  · exact (recall_lt_iff_of_same_positives exampleBaseline exampleAugmented (by decide) rfl).mpr
      (by decide)
  · exact (f1Score_lt_iff exampleBaseline exampleAugmented (by decide) (by decide)).mpr
      (by decide)

end GeneralProperties

section CreditCardDataset

/-- Total number of transactions in the credit card fraud detection dataset (`284,807`). -/
def creditCardTotal : ℕ := 284807

/-- Definitional unfolding of `creditCardTotal`. -/
theorem creditCardTotal_def : creditCardTotal = 284807 := rfl

/-- Number of fraudulent transactions in the credit card fraud detection dataset (`492`). -/
def creditCardFraud : ℕ := 492

/-- Definitional unfolding of `creditCardFraud`. -/
theorem creditCardFraud_def : creditCardFraud = 492 := rfl

/-- The dataset fraud prevalence `492 / 284807` agrees with `1.73 * 10⁻³` within `10⁻⁵`. -/
theorem creditCardPrevalence_approx :
    |(creditCardFraud : ℝ) / (creditCardTotal : ℝ) - 173 / 100000| < 1 / 100000 := by
  rw [creditCardFraud_def, creditCardTotal_def]
  norm_num

end CreditCardDataset

end Papers.arxiv_2412_10948
