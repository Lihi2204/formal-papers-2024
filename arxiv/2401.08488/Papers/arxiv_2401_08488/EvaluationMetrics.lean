module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Duc Anh, Tran Anh Tuan, Tran Ngoc Thang,
   Nguyen Thi Ngoc Anh, "A Novel Approach in Solving Stochastic Generalized Linear Regression
   via Nonconvex Programming", arXiv:2401.08488 (v1), https://arxiv.org/abs/2401.08488v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Classification.RocAuc
public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.Real.Sqrt

/-!
# Classification Evaluation Metrics for Stochastic Logistic Regression

Formalization of the binary classification confusion matrix, the ten confusion-matrix scalar
evaluation metrics, and the ROC-AUC and PR-AUC metrics from Section 4, Table 1 of
Anh, Tuan, Thang, and Anh (`arXiv:2401.08488v1`), together with logistic threshold prediction
equivalence, exact bridges to `ProbabilityTheory.classificationAccuracy`,
`ProbabilityTheory.empiricalAuc`, and `ProbabilityTheory.trapezoidalRocArea`, unit-interval
bounds, complement and swap identities, $F_1$ harmonic-mean characterizations, the Cauchy--Schwarz
bound $|MCC| \le 1$, and a concrete 90-sample validation benchmark evaluation.

## Main declarations

- `ConfusionCounts`, `ConfusionCounts.total`, `ConfusionCounts.total_def`,
  `ConfusionCounts.total_apply`, `ConfusionCounts.total_eq_zero_iff`: binary confusion matrix counts
  ($TP, TN, FP, FN$) and total sample size.
- `confusionCountsOfPred`, `confusionCountsOfPred_def`, `confusionCountsOfPred_tp`,
  `confusionCountsOfPred_tn`, `confusionCountsOfPred_fp`, `confusionCountsOfPred_fn`,
  `total_confusionCountsOfPred`, `accuracy_confusionCountsOfPred_eq_classificationAccuracy`:
  empirical confusion counts from binary prediction and ground-truth vectors, total count
  identity, and exact equivalence with `ProbabilityTheory.classificationAccuracy`.
- `logisticPredict`, `logisticPredict_def`, `logisticPredict_apply`, `logisticProbPredict`,
  `logisticProbPredict_def`, `logisticProbPredict_apply`,
  `logisticProbPredict_eq_logisticPredict`: linear-score and logistic-sigmoid half-threshold
  classifiers and their exact boolean equivalence.
- `accuracy`, `accuracy_def`, `accuracy_apply`, `sensitivity`, `sensitivity_def`,
  `sensitivity_apply`, `specificity`, `specificity_def`, `specificity_apply`, `precision`,
  `precision_def`, `precision_apply`, `f1Score`, `f1Score_def`, `f1Score_apply`,
  `negativePredictiveValue`, `negativePredictiveValue_def`, `negativePredictiveValue_apply`,
  `falsePositiveRate`, `falsePositiveRate_def`, `falsePositiveRate_apply`,
  `falseDiscoveryRate`, `falseDiscoveryRate_def`, `falseDiscoveryRate_apply`,
  `falseNegativeRate`, `falseNegativeRate_def`, `falseNegativeRate_apply`,
  `matthewsCorrCoeff`, `matthewsCorrCoeff_def`, `matthewsCorrCoeff_apply`: all ten scalar
  confusion-matrix evaluation metrics from Table 1.
- `accuracy_nonneg`, `accuracy_le_one`, `sensitivity_nonneg`, `sensitivity_le_one`,
  `specificity_nonneg`, `specificity_le_one`, `precision_nonneg`, `precision_le_one`,
  `f1Score_nonneg`, `f1Score_le_one`, `negativePredictiveValue_nonneg`,
  `negativePredictiveValue_le_one`, `falsePositiveRate_nonneg`, `falsePositiveRate_le_one`,
  `falseDiscoveryRate_nonneg`, `falseDiscoveryRate_le_one`, `falseNegativeRate_nonneg`,
  `falseNegativeRate_le_one`: unconditional $[0, 1]$ bounds for all nine rate metrics.
- `sensitivity_add_falseNegativeRate`, `specificity_add_falsePositiveRate`,
  `precision_add_falseDiscoveryRate`: guarded rate-complement identities $TPR + FNR = 1$,
  $TNR + FPR = 1$, and $PPV + FDR = 1$.
- `f1Score_eq_two_mul_precision_mul_sensitivity_div`, `min_precision_sensitivity_le_f1Score`,
  `f1Score_le_max_precision_sensitivity`, `f1Score_le_mean_precision_sensitivity`: harmonic-mean
  representation of $F_1$ and sandwich bounds $\min(P, R) \le F_1 \le \max(P, R)$ and
  $F_1 \le (P + R) / 2$.
- `mcc_denom_sq_sub_num_sq`, `abs_matthewsCorrCoeff_le_one`, `neg_one_le_matthewsCorrCoeff`,
  `matthewsCorrCoeff_le_one`, `matthewsCorrCoeff_eq_one_of_perfect`,
  `matthewsCorrCoeff_eq_neg_one_of_anti`: exact algebraic Cauchy--Schwarz identity for MCC,
  sharp $[-1, 1]$ bounds, and perfect / anti-correlated sharpness witnesses.
- `rocAuc`, `rocAuc_def`, `rocAuc_apply`, `rocAuc_nonneg`, `rocAuc_le_one`, `rocAuc_mem_Icc`,
  `rocAuc_add_swap`, `rocAuc_eq_trapezoidalRocArea`: empirical ROC-AUC metric from Table 1,
  unit-interval bounds, sample-swap complement identity, and equivalence with Fawcett's
  trapezoidal area under the ROC curve on any separating threshold grid.
- `empiricalPrecision`, `empiricalPrecision_def`, `empiricalPrecision_apply`,
  `empiricalPrecision_nonneg`, `empiricalPrecision_le_one`, `empiricalPrecision_mem_Icc`,
  `empiricalPrecision_eq_one_of_forall_le`, `trapezoidalPrArea`, `trapezoidalPrArea_def`,
  `trapezoidalPrArea_nonneg`, `trapezoidalPrArea_le_one`, `trapezoidalPrArea_mem_Icc`,
  `trapezoidalPrArea_eq_one_of_separated`: threshold-grid precision and trapezoidal area under
  the empirical precision-recall curve (`PR AUC`, Table 1), unit-interval bounds, and
  perfect-separation sharpness witness.
- `heartFailureValidationCounts`, `total_heartFailureValidationCounts`,
  `exists_pred_heartFailureValidationCounts`, `accuracy_heartFailureValidationCounts`,
  `precision_heartFailureValidationCounts`, `sensitivity_heartFailureValidationCounts`,
  `f1Score_heartFailureValidationCounts`, `specificity_heartFailureValidationCounts`,
  `negativePredictiveValue_heartFailureValidationCounts`,
  `falsePositiveRate_heartFailureValidationCounts`,
  `falseDiscoveryRate_heartFailureValidationCounts`,
  `falseNegativeRate_heartFailureValidationCounts`,
  `matthewsCorrCoeff_heartFailureValidationCounts_pos`: concrete non-vacuous evaluation on a
  90-sample validation confusion matrix matching the Heart Failure validation split size.

## Source correspondence

Anchored to `templateArxiv.tex` (Section 4):

- `\label{t1}` (lines 727–747): `ConfusionCounts`, `accuracy`, `sensitivity`, `specificity`,
  `precision`, `f1Score`, `negativePredictiveValue`, `falsePositiveRate`, `falseDiscoveryRate`,
  `falseNegativeRate`, `matthewsCorrCoeff`.
- `\label{t1}` (line 742, PR AUC): `empiricalPrecision`, `trapezoidalPrArea` (formalizing
  "Precision-recall under the curve" via threshold-grid trapezoidal precision-recall integration).
- `\label{t1}` (line 744, ROC AUC): `rocAuc`, `rocAuc_def`, `rocAuc_apply`, `rocAuc_nonneg`,
  `rocAuc_le_one`, `rocAuc_mem_Icc`, `rocAuc_add_swap`, `rocAuc_eq_trapezoidalRocArea`.
- `\label{obj2}` & Algorithm 3 (lines 151–162, 536): `logisticPredict`, `logisticProbPredict`,
  `logisticProbPredict_eq_logisticPredict`.
- `\label{t4}` (lines 611, 793–809): `heartFailureValidationCounts` and exact rational metric
  evaluations on the 90-sample Heart Failure validation split.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_08488

/-! ### Confusion Matrix Counts and Empirical Binary Predictions -/

/-- Binary classification confusion matrix counts: true positives (`tp`), true negatives (`tn`),
false positives (`fp`), and false negatives (`fn`). -/
@[ext]
structure ConfusionCounts where
  /-- True positives ($TP$): positive instances predicted positive. -/
  tp : ℕ
  /-- True negatives ($TN$): negative instances predicted negative. -/
  tn : ℕ
  /-- False positives ($FP$): negative instances predicted positive. -/
  fp : ℕ
  /-- False negatives ($FN$): positive instances predicted negative. -/
  fn : ℕ

/-- Total sample count $TP + TN + FP + FN$ of a binary confusion matrix. -/
def ConfusionCounts.total (c : ConfusionCounts) : ℕ :=
  c.tp + c.tn + c.fp + c.fn

/-- Unfolding formula for `ConfusionCounts.total`. -/
lemma ConfusionCounts.total_def (c : ConfusionCounts) :
    c.total = c.tp + c.tn + c.fp + c.fn := rfl

/-- Evaluation formula for `ConfusionCounts.total`. -/
lemma ConfusionCounts.total_apply (c : ConfusionCounts) :
    c.total = c.tp + c.tn + c.fp + c.fn := rfl

/-- A confusion matrix has zero total count if and only if all four entries vanish. -/
theorem ConfusionCounts.total_eq_zero_iff (c : ConfusionCounts) :
    c.total = 0 ↔ c.tp = 0 ∧ c.tn = 0 ∧ c.fp = 0 ∧ c.fn = 0 := by
  rw [ConfusionCounts.total_def]
  omega

/-- Empirical confusion matrix counts induced by ground-truth labels `yTrue` and predicted labels
`yPred` on `Fin M`. -/
def confusionCountsOfPred {M : ℕ} (yTrue yPred : Fin M → Bool) : ConfusionCounts where
  tp := (Finset.univ.filter fun i : Fin M ↦ yTrue i = true ∧ yPred i = true).card
  tn := (Finset.univ.filter fun i : Fin M ↦ yTrue i = false ∧ yPred i = false).card
  fp := (Finset.univ.filter fun i : Fin M ↦ yTrue i = false ∧ yPred i = true).card
  fn := (Finset.univ.filter fun i : Fin M ↦ yTrue i = true ∧ yPred i = false).card

/-- Unfolding formula for `confusionCountsOfPred`. -/
lemma confusionCountsOfPred_def {M : ℕ} (yTrue yPred : Fin M → Bool) :
    confusionCountsOfPred yTrue yPred =
      { tp := (Finset.univ.filter fun i : Fin M ↦ yTrue i = true ∧ yPred i = true).card
        tn := (Finset.univ.filter fun i : Fin M ↦ yTrue i = false ∧ yPred i = false).card
        fp := (Finset.univ.filter fun i : Fin M ↦ yTrue i = false ∧ yPred i = true).card
        fn := (Finset.univ.filter fun i : Fin M ↦ yTrue i = true ∧ yPred i = false).card } := rfl

/-- True positive count of `confusionCountsOfPred`. -/
@[simp, grind =]
lemma confusionCountsOfPred_tp {M : ℕ} (yTrue yPred : Fin M → Bool) :
    (confusionCountsOfPred yTrue yPred).tp =
      (Finset.univ.filter fun i : Fin M ↦ yTrue i = true ∧ yPred i = true).card := rfl

/-- True negative count of `confusionCountsOfPred`. -/
@[simp, grind =]
lemma confusionCountsOfPred_tn {M : ℕ} (yTrue yPred : Fin M → Bool) :
    (confusionCountsOfPred yTrue yPred).tn =
      (Finset.univ.filter fun i : Fin M ↦ yTrue i = false ∧ yPred i = false).card := rfl

/-- False positive count of `confusionCountsOfPred`. -/
@[simp, grind =]
lemma confusionCountsOfPred_fp {M : ℕ} (yTrue yPred : Fin M → Bool) :
    (confusionCountsOfPred yTrue yPred).fp =
      (Finset.univ.filter fun i : Fin M ↦ yTrue i = false ∧ yPred i = true).card := rfl

/-- False negative count of `confusionCountsOfPred`. -/
@[simp, grind =]
lemma confusionCountsOfPred_fn {M : ℕ} (yTrue yPred : Fin M → Bool) :
    (confusionCountsOfPred yTrue yPred).fn =
      (Finset.univ.filter fun i : Fin M ↦ yTrue i = true ∧ yPred i = false).card := rfl

/-- The four empirical confusion counts of any `M`-sample binary prediction partition `Fin M`,
summing to `M`. -/
@[simp]
theorem total_confusionCountsOfPred {M : ℕ} (yTrue yPred : Fin M → Bool) :
    (confusionCountsOfPred yTrue yPred).total = M := by
  rw [ConfusionCounts.total_def, confusionCountsOfPred_tp, confusionCountsOfPred_tn,
    confusionCountsOfPred_fp, confusionCountsOfPred_fn]
  have hpos :
      (Finset.univ.filter fun i : Fin M ↦ yTrue i = true ∧ yPred i = true).card +
        (Finset.univ.filter fun i : Fin M ↦ yTrue i = true ∧ yPred i = false).card =
      (Finset.univ.filter fun i : Fin M ↦ yTrue i = true).card := by
    have hfn_eq :
        (Finset.univ.filter fun i : Fin M ↦ yTrue i = true ∧ yPred i = false) =
          (Finset.univ.filter fun i : Fin M ↦ yTrue i = true ∧ ¬ yPred i = true) := by
      ext i
      cases yPred i <;> simp
    rw [hfn_eq, ← Finset.filter_filter, ← Finset.filter_filter]
    exact Finset.card_filter_add_card_filter_not _
  have hneg :
      (Finset.univ.filter fun i : Fin M ↦ yTrue i = false ∧ yPred i = false).card +
        (Finset.univ.filter fun i : Fin M ↦ yTrue i = false ∧ yPred i = true).card =
      (Finset.univ.filter fun i : Fin M ↦ yTrue i = false).card := by
    have hfp_eq :
        (Finset.univ.filter fun i : Fin M ↦ yTrue i = false ∧ yPred i = true) =
          (Finset.univ.filter fun i : Fin M ↦ yTrue i = false ∧ ¬ yPred i = false) := by
      ext i
      cases yPred i <;> simp
    rw [hfp_eq, ← Finset.filter_filter, ← Finset.filter_filter]
    exact Finset.card_filter_add_card_filter_not _
  have hall :
      (Finset.univ.filter fun i : Fin M ↦ yTrue i = true).card +
        (Finset.univ.filter fun i : Fin M ↦ yTrue i = false).card = M := by
    have hf_eq :
        (Finset.univ.filter fun i : Fin M ↦ yTrue i = false) =
          (Finset.univ.filter fun i : Fin M ↦ ¬ yTrue i = true) := by
      ext i
      cases yTrue i <;> simp
    rw [hf_eq]
    simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
      (fun i ↦ yTrue i = true)
  omega

/-- Hard-threshold linear binary classifier `0 ≤ ⟪w, x⟫` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def logisticPredict {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) : Bool :=
  decide (0 ≤ inner ℝ w x)

/-- Unfolding formula for `logisticPredict`. -/
lemma logisticPredict_def {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) :
    logisticPredict w x = decide (0 ≤ inner ℝ w x) := rfl

/-- Pointwise evaluation of `logisticPredict`. -/
@[simp, grind =]
lemma logisticPredict_apply {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) :
    logisticPredict w x = decide (0 ≤ inner ℝ w x) := rfl

/-- Half-threshold logistic sigmoid probability classifier `(1 / 2 : ℝ) ≤ Real.sigmoid ⟪w, x⟫`
on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def logisticProbPredict {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) : Bool :=
  decide ((1 / 2 : ℝ) ≤ Real.sigmoid (inner ℝ w x))

/-- Unfolding formula for `logisticProbPredict`. -/
lemma logisticProbPredict_def {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) :
    logisticProbPredict w x = decide ((1 / 2 : ℝ) ≤ Real.sigmoid (inner ℝ w x)) := rfl

/-- Pointwise evaluation of `logisticProbPredict`. -/
@[simp, grind =]
lemma logisticProbPredict_apply {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) :
    logisticProbPredict w x = decide ((1 / 2 : ℝ) ≤ Real.sigmoid (inner ℝ w x)) := rfl

/-- Thresholding the logistic sigmoid score `Real.sigmoid ⟪w, x⟫` at `1 / 2` agrees identically
with thresholding the linear score `⟪w, x⟫` at `0`. -/
theorem logisticProbPredict_eq_logisticPredict {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) :
    logisticProbPredict w x = logisticPredict w x := by
  rw [logisticProbPredict_apply, logisticPredict_apply, decide_eq_decide]
  have hhalf : (1 / 2 : ℝ) = Real.sigmoid 0 := by norm_num [Real.sigmoid_zero]
  rw [hhalf, Real.sigmoid_le_iff]

/-! ### Evaluation Metrics -/

/-- Classification accuracy $(TP + TN) / (TP + TN + FP + FN)$. -/
noncomputable def accuracy (c : ConfusionCounts) : ℝ :=
  ((c.tp + c.tn : ℕ) : ℝ) / (c.total : ℝ)

/-- Unfolding formula for `accuracy`. -/
lemma accuracy_def (c : ConfusionCounts) :
    accuracy c = ((c.tp + c.tn : ℕ) : ℝ) / (c.total : ℝ) := rfl

/-- Pointwise evaluation of `accuracy`. -/
@[simp, grind =]
lemma accuracy_apply (c : ConfusionCounts) :
    accuracy c = ((c.tp : ℝ) + (c.tn : ℝ)) / (c.total : ℝ) := by
  simp [accuracy_def]

/-- Empirical accuracy computed from `confusionCountsOfPred` agrees identically with
`ProbabilityTheory.classificationAccuracy` on `Finset.univ`. -/
theorem accuracy_confusionCountsOfPred_eq_classificationAccuracy
    {M : ℕ} (yTrue yPred : Fin M → Bool) :
    accuracy (confusionCountsOfPred yTrue yPred) =
      ProbabilityTheory.classificationAccuracy Finset.univ yPred yTrue := by
  rw [accuracy_def, total_confusionCountsOfPred, ProbabilityTheory.classificationAccuracy_apply]
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin M ↦ yTrue i = true ∧ yPred i = true)
      (Finset.univ.filter fun i : Fin M ↦ yTrue i = false ∧ yPred i = false) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    rw [hi₁.1] at hi₂
    exact Bool.false_ne_true hi₂.1.symm
  have hunion :
      (Finset.univ.filter fun i : Fin M ↦ yTrue i = true ∧ yPred i = true) ∪
        (Finset.univ.filter fun i : Fin M ↦ yTrue i = false ∧ yPred i = false) =
      (Finset.univ.filter fun i : Fin M ↦ yPred i = yTrue i) := by
    ext i
    cases h1 : yTrue i <;> cases h2 : yPred i <;> simp [h1, h2]
  have hcard :
      (confusionCountsOfPred yTrue yPred).tp + (confusionCountsOfPred yTrue yPred).tn =
        (Finset.univ.filter fun i : Fin M ↦ yPred i = yTrue i).card := by
    rw [confusionCountsOfPred_tp, confusionCountsOfPred_tn,
      ← Finset.card_union_of_disjoint hdisj, hunion]
  rw [hcard, Finset.card_univ, Fintype.card_fin]

/-- Sensitivity, also called true positive rate (TPR) or recall: $TP / (TP + FN)$. -/
noncomputable def sensitivity (c : ConfusionCounts) : ℝ :=
  (c.tp : ℝ) / ((c.tp + c.fn : ℕ) : ℝ)

/-- Unfolding formula for `sensitivity`. -/
lemma sensitivity_def (c : ConfusionCounts) :
    sensitivity c = (c.tp : ℝ) / ((c.tp + c.fn : ℕ) : ℝ) := rfl

/-- Pointwise evaluation of `sensitivity`. -/
@[simp, grind =]
lemma sensitivity_apply (c : ConfusionCounts) :
    sensitivity c = (c.tp : ℝ) / ((c.tp : ℝ) + (c.fn : ℝ)) := by
  simp [sensitivity_def]

/-- Specificity, also called true negative rate (TNR): $TN / (TN + FP)$. -/
noncomputable def specificity (c : ConfusionCounts) : ℝ :=
  (c.tn : ℝ) / ((c.tn + c.fp : ℕ) : ℝ)

/-- Unfolding formula for `specificity`. -/
lemma specificity_def (c : ConfusionCounts) :
    specificity c = (c.tn : ℝ) / ((c.tn + c.fp : ℕ) : ℝ) := rfl

/-- Pointwise evaluation of `specificity`. -/
@[simp, grind =]
lemma specificity_apply (c : ConfusionCounts) :
    specificity c = (c.tn : ℝ) / ((c.tn : ℝ) + (c.fp : ℝ)) := by
  simp [specificity_def]

/-- Precision, also called positive predictive value (PPV): $TP / (TP + FP)$. -/
noncomputable def precision (c : ConfusionCounts) : ℝ :=
  (c.tp : ℝ) / ((c.tp + c.fp : ℕ) : ℝ)

/-- Unfolding formula for `precision`. -/
lemma precision_def (c : ConfusionCounts) :
    precision c = (c.tp : ℝ) / ((c.tp + c.fp : ℕ) : ℝ) := rfl

/-- Pointwise evaluation of `precision`. -/
@[simp, grind =]
lemma precision_apply (c : ConfusionCounts) :
    precision c = (c.tp : ℝ) / ((c.tp : ℝ) + (c.fp : ℝ)) := by
  simp [precision_def]

/-- $F_1$ score: $2 \cdot TP / (2 \cdot TP + FP + FN)$. -/
noncomputable def f1Score (c : ConfusionCounts) : ℝ :=
  (2 * (c.tp : ℝ)) / ((2 * c.tp + c.fp + c.fn : ℕ) : ℝ)

/-- Unfolding formula for `f1Score`. -/
lemma f1Score_def (c : ConfusionCounts) :
    f1Score c = (2 * (c.tp : ℝ)) / ((2 * c.tp + c.fp + c.fn : ℕ) : ℝ) := rfl

/-- Pointwise evaluation of `f1Score`. -/
@[simp, grind =]
lemma f1Score_apply (c : ConfusionCounts) :
    f1Score c = 2 * (c.tp : ℝ) / (2 * (c.tp : ℝ) + (c.fp : ℝ) + (c.fn : ℝ)) := by
  simp [f1Score_def]

/-- Negative predictive value (NPV): $TN / (TN + FN)$. -/
noncomputable def negativePredictiveValue (c : ConfusionCounts) : ℝ :=
  (c.tn : ℝ) / ((c.tn + c.fn : ℕ) : ℝ)

/-- Unfolding formula for `negativePredictiveValue`. -/
lemma negativePredictiveValue_def (c : ConfusionCounts) :
    negativePredictiveValue c = (c.tn : ℝ) / ((c.tn + c.fn : ℕ) : ℝ) := rfl

/-- Pointwise evaluation of `negativePredictiveValue`. -/
@[simp, grind =]
lemma negativePredictiveValue_apply (c : ConfusionCounts) :
    negativePredictiveValue c = (c.tn : ℝ) / ((c.tn : ℝ) + (c.fn : ℝ)) := by
  simp [negativePredictiveValue_def]

/-- False positive rate (FPR): $FP / (TN + FP)$. -/
noncomputable def falsePositiveRate (c : ConfusionCounts) : ℝ :=
  (c.fp : ℝ) / ((c.tn + c.fp : ℕ) : ℝ)

/-- Unfolding formula for `falsePositiveRate`. -/
lemma falsePositiveRate_def (c : ConfusionCounts) :
    falsePositiveRate c = (c.fp : ℝ) / ((c.tn + c.fp : ℕ) : ℝ) := rfl

/-- Pointwise evaluation of `falsePositiveRate`. -/
@[simp, grind =]
lemma falsePositiveRate_apply (c : ConfusionCounts) :
    falsePositiveRate c = (c.fp : ℝ) / ((c.tn : ℝ) + (c.fp : ℝ)) := by
  simp [falsePositiveRate_def]

/-- False discovery rate (FDR): $FP / (TP + FP)$. -/
noncomputable def falseDiscoveryRate (c : ConfusionCounts) : ℝ :=
  (c.fp : ℝ) / ((c.tp + c.fp : ℕ) : ℝ)

/-- Unfolding formula for `falseDiscoveryRate`. -/
lemma falseDiscoveryRate_def (c : ConfusionCounts) :
    falseDiscoveryRate c = (c.fp : ℝ) / ((c.tp + c.fp : ℕ) : ℝ) := rfl

/-- Pointwise evaluation of `falseDiscoveryRate`. -/
@[simp, grind =]
lemma falseDiscoveryRate_apply (c : ConfusionCounts) :
    falseDiscoveryRate c = (c.fp : ℝ) / ((c.tp : ℝ) + (c.fp : ℝ)) := by
  simp [falseDiscoveryRate_def]

/-- False negative rate (FNR): $FN / (TP + FN)$. -/
noncomputable def falseNegativeRate (c : ConfusionCounts) : ℝ :=
  (c.fn : ℝ) / ((c.tp + c.fn : ℕ) : ℝ)

/-- Unfolding formula for `falseNegativeRate`. -/
lemma falseNegativeRate_def (c : ConfusionCounts) :
    falseNegativeRate c = (c.fn : ℝ) / ((c.tp + c.fn : ℕ) : ℝ) := rfl

/-- Pointwise evaluation of `falseNegativeRate`. -/
@[simp, grind =]
lemma falseNegativeRate_apply (c : ConfusionCounts) :
    falseNegativeRate c = (c.fn : ℝ) / ((c.tp : ℝ) + (c.fn : ℝ)) := by
  simp [falseNegativeRate_def]

/-- Matthews correlation coefficient (MCC):
$(TP \cdot TN - FP \cdot FN) / \sqrt{(TP + FP)(TP + FN)(TN + FP)(TN + FN)}$. -/
noncomputable def matthewsCorrCoeff (c : ConfusionCounts) : ℝ :=
  ((c.tp : ℝ) * (c.tn : ℝ) - (c.fp : ℝ) * (c.fn : ℝ)) /
    Real.sqrt
      (((c.tp + c.fp : ℕ) : ℝ) * ((c.tp + c.fn : ℕ) : ℝ) *
        ((c.tn + c.fp : ℕ) : ℝ) * ((c.tn + c.fn : ℕ) : ℝ))

/-- Unfolding formula for `matthewsCorrCoeff`. -/
lemma matthewsCorrCoeff_def (c : ConfusionCounts) :
    matthewsCorrCoeff c =
      ((c.tp : ℝ) * (c.tn : ℝ) - (c.fp : ℝ) * (c.fn : ℝ)) /
        Real.sqrt
          (((c.tp + c.fp : ℕ) : ℝ) * ((c.tp + c.fn : ℕ) : ℝ) *
            ((c.tn + c.fp : ℕ) : ℝ) * ((c.tn + c.fn : ℕ) : ℝ)) := rfl

/-- Pointwise evaluation of `matthewsCorrCoeff`. -/
@[simp, grind =]
lemma matthewsCorrCoeff_apply (c : ConfusionCounts) :
    matthewsCorrCoeff c =
      ((c.tp : ℝ) * (c.tn : ℝ) - (c.fp : ℝ) * (c.fn : ℝ)) /
        Real.sqrt
          (((c.tp : ℝ) + (c.fp : ℝ)) * ((c.tp : ℝ) + (c.fn : ℝ)) *
            ((c.tn : ℝ) + (c.fp : ℝ)) * ((c.tn : ℝ) + (c.fn : ℝ))) := by
  simp [matthewsCorrCoeff_def]

/-! ### Unit-Interval Bounds and Rate-Complement Identities -/

private lemma natCast_div_le_one {m n : ℕ} (h : m ≤ n) : (m : ℝ) / (n : ℝ) ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.mpr h) (Nat.cast_nonneg n)

/-- Nonnegativity of `accuracy`. -/
lemma accuracy_nonneg (c : ConfusionCounts) : 0 ≤ accuracy c := by
  rw [accuracy_def]; positivity

/-- Upper bound `accuracy c ≤ 1`. -/
lemma accuracy_le_one (c : ConfusionCounts) : accuracy c ≤ 1 := by
  rw [accuracy_def]
  exact natCast_div_le_one (by rw [ConfusionCounts.total_def]; omega)

/-- Nonnegativity of `sensitivity`. -/
lemma sensitivity_nonneg (c : ConfusionCounts) : 0 ≤ sensitivity c := by
  rw [sensitivity_def]; positivity

/-- Upper bound `sensitivity c ≤ 1`. -/
lemma sensitivity_le_one (c : ConfusionCounts) : sensitivity c ≤ 1 := by
  rw [sensitivity_def]; exact natCast_div_le_one (Nat.le_add_right _ _)

/-- Nonnegativity of `specificity`. -/
lemma specificity_nonneg (c : ConfusionCounts) : 0 ≤ specificity c := by
  rw [specificity_def]; positivity

/-- Upper bound `specificity c ≤ 1`. -/
lemma specificity_le_one (c : ConfusionCounts) : specificity c ≤ 1 := by
  rw [specificity_def]; exact natCast_div_le_one (Nat.le_add_right _ _)

/-- Nonnegativity of `precision`. -/
lemma precision_nonneg (c : ConfusionCounts) : 0 ≤ precision c := by
  rw [precision_def]; positivity

/-- Upper bound `precision c ≤ 1`. -/
lemma precision_le_one (c : ConfusionCounts) : precision c ≤ 1 := by
  rw [precision_def]; exact natCast_div_le_one (Nat.le_add_right _ _)

/-- Nonnegativity of `f1Score`. -/
lemma f1Score_nonneg (c : ConfusionCounts) : 0 ≤ f1Score c := by
  rw [f1Score_def]; positivity

/-- Upper bound `f1Score c ≤ 1`. -/
lemma f1Score_le_one (c : ConfusionCounts) : f1Score c ≤ 1 := by
  rw [f1Score_def]
  have hcast : 2 * (c.tp : ℝ) = ((2 * c.tp : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  exact natCast_div_le_one (by omega)

/-- Nonnegativity of `negativePredictiveValue`. -/
lemma negativePredictiveValue_nonneg (c : ConfusionCounts) : 0 ≤ negativePredictiveValue c := by
  rw [negativePredictiveValue_def]; positivity

/-- Upper bound `negativePredictiveValue c ≤ 1`. -/
lemma negativePredictiveValue_le_one (c : ConfusionCounts) : negativePredictiveValue c ≤ 1 := by
  rw [negativePredictiveValue_def]; exact natCast_div_le_one (Nat.le_add_right _ _)

/-- Nonnegativity of `falsePositiveRate`. -/
lemma falsePositiveRate_nonneg (c : ConfusionCounts) : 0 ≤ falsePositiveRate c := by
  rw [falsePositiveRate_def]; positivity

/-- Upper bound `falsePositiveRate c ≤ 1`. -/
lemma falsePositiveRate_le_one (c : ConfusionCounts) : falsePositiveRate c ≤ 1 := by
  rw [falsePositiveRate_def]; exact natCast_div_le_one (Nat.le_add_left _ _)

/-- Nonnegativity of `falseDiscoveryRate`. -/
lemma falseDiscoveryRate_nonneg (c : ConfusionCounts) : 0 ≤ falseDiscoveryRate c := by
  rw [falseDiscoveryRate_def]; positivity

/-- Upper bound `falseDiscoveryRate c ≤ 1`. -/
lemma falseDiscoveryRate_le_one (c : ConfusionCounts) : falseDiscoveryRate c ≤ 1 := by
  rw [falseDiscoveryRate_def]; exact natCast_div_le_one (Nat.le_add_left _ _)

/-- Nonnegativity of `falseNegativeRate`. -/
lemma falseNegativeRate_nonneg (c : ConfusionCounts) : 0 ≤ falseNegativeRate c := by
  rw [falseNegativeRate_def]; positivity

/-- Upper bound `falseNegativeRate c ≤ 1`. -/
lemma falseNegativeRate_le_one (c : ConfusionCounts) : falseNegativeRate c ≤ 1 := by
  rw [falseNegativeRate_def]; exact natCast_div_le_one (Nat.le_add_left _ _)

/-- Sensitivity (true positive rate) and false negative rate sum to $1$ whenever $TP + FN > 0$. -/
theorem sensitivity_add_falseNegativeRate (c : ConfusionCounts) (h : 0 < c.tp + c.fn) :
    sensitivity c + falseNegativeRate c = 1 := by
  have hpos : (0 : ℝ) < (c.tp : ℝ) + (c.fn : ℝ) := by exact_mod_cast h
  simp only [sensitivity_apply, falseNegativeRate_apply, ← add_div]
  exact div_self hpos.ne'

/-- Specificity (true negative rate) and false positive rate sum to $1$ whenever $TN + FP > 0$. -/
theorem specificity_add_falsePositiveRate (c : ConfusionCounts) (h : 0 < c.tn + c.fp) :
    specificity c + falsePositiveRate c = 1 := by
  have hpos : (0 : ℝ) < (c.tn : ℝ) + (c.fp : ℝ) := by exact_mod_cast h
  simp only [specificity_apply, falsePositiveRate_apply, ← add_div]
  exact div_self hpos.ne'

/-- Precision (positive predictive value) and false discovery rate sum to $1$ whenever
$TP + FP > 0$. -/
theorem precision_add_falseDiscoveryRate (c : ConfusionCounts) (h : 0 < c.tp + c.fp) :
    precision c + falseDiscoveryRate c = 1 := by
  have hpos : (0 : ℝ) < (c.tp : ℝ) + (c.fp : ℝ) := by exact_mod_cast h
  simp only [precision_apply, falseDiscoveryRate_apply, ← add_div]
  exact div_self hpos.ne'

/-! ### Harmonic-Mean Characterization and Bounds for the $F_1$ Score -/

/-- Whenever $TP > 0$, the $F_1$ score equals the harmonic mean
$2 \cdot \mathrm{precision} \cdot \mathrm{sensitivity} /
(\mathrm{precision} + \mathrm{sensitivity})$. -/
theorem f1Score_eq_two_mul_precision_mul_sensitivity_div
    (c : ConfusionCounts) (htp : 0 < c.tp) :
    f1Score c = (2 * precision c * sensitivity c) / (precision c + sensitivity c) := by
  have htpR : (0 : ℝ) < (c.tp : ℝ) := Nat.cast_pos.mpr htp
  have hfpR : (0 : ℝ) ≤ (c.fp : ℝ) := Nat.cast_nonneg c.fp
  have hfnR : (0 : ℝ) ≤ (c.fn : ℝ) := Nat.cast_nonneg c.fn
  have hpfp : (c.tp : ℝ) + (c.fp : ℝ) ≠ 0 := by linarith
  have hpfn : (c.tp : ℝ) + (c.fn : ℝ) ≠ 0 := by linarith
  have hden : 2 * (c.tp : ℝ) + (c.fp : ℝ) + (c.fn : ℝ) ≠ 0 := by linarith
  simp only [f1Score_apply, precision_apply, sensitivity_apply]
  field_simp [hpfp, hpfn, hden]
  ring

private lemma f1Score_eq_harmonic_of_tp_ne_zero (c : ConfusionCounts) (htp : c.tp ≠ 0) :
    0 < precision c ∧ 0 < sensitivity c ∧
      f1Score c = (2 * precision c * sensitivity c) / (precision c + sensitivity c) := by
  have htp_pos : 0 < c.tp := Nat.pos_of_ne_zero htp
  refine ⟨?_, ?_, f1Score_eq_two_mul_precision_mul_sensitivity_div c htp_pos⟩
  · rw [precision_apply]
    exact div_pos (Nat.cast_pos.mpr htp_pos) (by positivity)
  · rw [sensitivity_apply]
    exact div_pos (Nat.cast_pos.mpr htp_pos) (by positivity)

/-- The $F_1$ score is bounded below by $\min(\mathrm{precision}, \mathrm{sensitivity})$. -/
theorem min_precision_sensitivity_le_f1Score (c : ConfusionCounts) :
    min (precision c) (sensitivity c) ≤ f1Score c := by
  by_cases htp : c.tp = 0
  · simp [htp, precision_apply, sensitivity_apply, f1Score_apply]
  · obtain ⟨hp, hr, hf1⟩ := f1Score_eq_harmonic_of_tp_ne_zero c htp
    rw [hf1, le_div_iff₀ (by linarith)]
    rcases le_total (precision c) (sensitivity c) with hle | hle
    · rw [min_eq_left hle]; nlinarith
    · rw [min_eq_right hle]; nlinarith

/-- The $F_1$ score is bounded above by $\max(\mathrm{precision}, \mathrm{sensitivity})$. -/
theorem f1Score_le_max_precision_sensitivity (c : ConfusionCounts) :
    f1Score c ≤ max (precision c) (sensitivity c) := by
  by_cases htp : c.tp = 0
  · simp [htp, precision_apply, sensitivity_apply, f1Score_apply]
  · obtain ⟨hp, hr, hf1⟩ := f1Score_eq_harmonic_of_tp_ne_zero c htp
    rw [hf1, div_le_iff₀ (by linarith)]
    rcases le_total (precision c) (sensitivity c) with hle | hle
    · rw [max_eq_right hle]; nlinarith
    · rw [max_eq_left hle]; nlinarith

/-- By the AM--GM inequality, the $F_1$ score never exceeds the arithmetic mean
$(\mathrm{precision} + \mathrm{sensitivity}) / 2$. -/
theorem f1Score_le_mean_precision_sensitivity (c : ConfusionCounts) :
    f1Score c ≤ (precision c + sensitivity c) / 2 := by
  by_cases htp : c.tp = 0
  · simp [htp, precision_apply, sensitivity_apply, f1Score_apply]
  · obtain ⟨hp, hr, hf1⟩ := f1Score_eq_harmonic_of_tp_ne_zero c htp
    rw [hf1, div_le_div_iff₀ (by linarith) two_pos]
    nlinarith [sq_nonneg (precision c - sensitivity c)]

/-! ### Cauchy--Schwarz Identity and Sharp Bounds for Matthews Correlation Coefficient -/

/-- Exact polynomial Cauchy--Schwarz identity for the squared denominator minus squared numerator
of the Matthews correlation coefficient. -/
theorem mcc_denom_sq_sub_num_sq (c : ConfusionCounts) :
    ((c.tp + c.fp : ℕ) : ℝ) * ((c.tp + c.fn : ℕ) : ℝ) *
        ((c.tn + c.fp : ℕ) : ℝ) * ((c.tn + c.fn : ℕ) : ℝ) -
      ((c.tp : ℝ) * (c.tn : ℝ) - (c.fp : ℝ) * (c.fn : ℝ)) ^ 2 =
      (c.total : ℝ) * ((c.tp : ℝ) * (c.fp : ℝ) * (c.tn : ℝ) +
        (c.tp : ℝ) * (c.fn : ℝ) * (c.tn : ℝ) +
        (c.tp : ℝ) * (c.fp : ℝ) * (c.fn : ℝ) +
        (c.tn : ℝ) * (c.fp : ℝ) * (c.fn : ℝ)) := by
  rw [ConfusionCounts.total_def]
  push_cast
  ring

/-- The Matthews correlation coefficient satisfies $|MCC| \le 1$ unconditionally. -/
theorem abs_matthewsCorrCoeff_le_one (c : ConfusionCounts) :
    |matthewsCorrCoeff c| ≤ 1 := by
  rw [matthewsCorrCoeff_def]
  set num : ℝ := (c.tp : ℝ) * (c.tn : ℝ) - (c.fp : ℝ) * (c.fn : ℝ)
  set rad : ℝ :=
    ((c.tp + c.fp : ℕ) : ℝ) * ((c.tp + c.fn : ℕ) : ℝ) *
      ((c.tn + c.fp : ℕ) : ℝ) * ((c.tn + c.fn : ℕ) : ℝ)
  have hrad_nn : 0 ≤ rad := by positivity
  rcases eq_or_lt_of_le hrad_nn with hrad0 | hrad_pos
  · rw [← hrad0, Real.sqrt_zero, div_zero, abs_zero]
    exact zero_le_one
  · have hdiff : 0 ≤ rad - num ^ 2 := by
      rw [mcc_denom_sq_sub_num_sq c]
      positivity
    have hsq : num ^ 2 ≤ rad := sub_nonneg.mp hdiff
    have habs : |num| ≤ Real.sqrt rad := by
      calc |num| = Real.sqrt (num ^ 2) := (Real.sqrt_sq_eq_abs num).symm
        _ ≤ Real.sqrt rad := Real.sqrt_le_sqrt hsq
    have hsqrt_pos : 0 < Real.sqrt rad := Real.sqrt_pos.mpr hrad_pos
    rw [abs_div, abs_of_pos hsqrt_pos]
    exact (div_le_one hsqrt_pos).mpr habs

/-- Lower bound $-1 \le MCC$. -/
theorem neg_one_le_matthewsCorrCoeff (c : ConfusionCounts) :
    -1 ≤ matthewsCorrCoeff c :=
  (abs_le.mp (abs_matthewsCorrCoeff_le_one c)).1

/-- Upper bound $MCC \le 1$. -/
theorem matthewsCorrCoeff_le_one (c : ConfusionCounts) :
    matthewsCorrCoeff c ≤ 1 :=
  (abs_le.mp (abs_matthewsCorrCoeff_le_one c)).2

/-- Sharpness witness for $MCC = 1$: when $FP = FN = 0$ and both classes appear ($TP > 0$,
$TN > 0$), the Matthews correlation coefficient equals $1$. -/
theorem matthewsCorrCoeff_eq_one_of_perfect (c : ConfusionCounts)
    (hfp : c.fp = 0) (hfn : c.fn = 0) (htp : 0 < c.tp) (htn : 0 < c.tn) :
    matthewsCorrCoeff c = 1 := by
  have htp_pos : (0 : ℝ) < (c.tp : ℝ) := Nat.cast_pos.mpr htp
  have htn_pos : (0 : ℝ) < (c.tn : ℝ) := Nat.cast_pos.mpr htn
  have hprod_pos : (0 : ℝ) < (c.tp : ℝ) * (c.tn : ℝ) := mul_pos htp_pos htn_pos
  rw [matthewsCorrCoeff_apply, hfp, hfn]
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero]
  have hsq :
      (c.tp : ℝ) * (c.tp : ℝ) * (c.tn : ℝ) * (c.tn : ℝ) =
        ((c.tp : ℝ) * (c.tn : ℝ)) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq hprod_pos.le, div_self hprod_pos.ne']

/-- Sharpness witness for $MCC = -1$: when $TP = TN = 0$ and both error counts are positive
($FP > 0$, $FN > 0$), the Matthews correlation coefficient equals $-1$. -/
theorem matthewsCorrCoeff_eq_neg_one_of_anti (c : ConfusionCounts)
    (htp : c.tp = 0) (htn : c.tn = 0) (hfp : 0 < c.fp) (hfn : 0 < c.fn) :
    matthewsCorrCoeff c = -1 := by
  have hfp_pos : (0 : ℝ) < (c.fp : ℝ) := Nat.cast_pos.mpr hfp
  have hfn_pos : (0 : ℝ) < (c.fn : ℝ) := Nat.cast_pos.mpr hfn
  have hprod_pos : (0 : ℝ) < (c.fp : ℝ) * (c.fn : ℝ) := mul_pos hfp_pos hfn_pos
  rw [matthewsCorrCoeff_apply, htp, htn]
  simp only [Nat.cast_zero, mul_zero, zero_sub, zero_add]
  have hsq :
      (c.fp : ℝ) * (c.fn : ℝ) * (c.fp : ℝ) * (c.fn : ℝ) =
        ((c.fp : ℝ) * (c.fn : ℝ)) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq hprod_pos.le, neg_div, div_self hprod_pos.ne']

/-! ### Receiver Operating Characteristic Area Under the Curve (ROC-AUC) -/

/-- Empirical ROC-AUC (area under the receiver operating characteristic curve): the
Mann--Whitney--Wilcoxon pairwise concordance statistic `ProbabilityTheory.empiricalAuc` for
finite positive-class scores `pos` and negative-class scores `neg`. -/
noncomputable def rocAuc {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) : ℝ :=
  ProbabilityTheory.empiricalAuc pos neg

/-- Unfolding formula for `rocAuc`. -/
lemma rocAuc_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) :
    rocAuc pos neg = ProbabilityTheory.empiricalAuc pos neg := rfl

/-- Pointwise evaluation of `rocAuc`. -/
@[simp, grind =]
lemma rocAuc_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) :
    rocAuc pos neg = ProbabilityTheory.empiricalAuc pos neg := rfl

/-- Nonnegativity of `rocAuc`. -/
lemma rocAuc_nonneg {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) : 0 ≤ rocAuc pos neg :=
  ProbabilityTheory.empiricalAuc_nonneg pos neg

/-- Upper bound `rocAuc pos neg ≤ 1`. -/
lemma rocAuc_le_one {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) : rocAuc pos neg ≤ 1 :=
  ProbabilityTheory.empiricalAuc_le_one pos neg

/-- Unit-interval containment `rocAuc pos neg ∈ Set.Icc 0 1`. -/
lemma rocAuc_mem_Icc {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) : rocAuc pos neg ∈ Set.Icc 0 1 :=
  ProbabilityTheory.empiricalAuc_mem_Icc pos neg

/-- Swapping positive and negative score samples reflects `rocAuc` across `1 / 2`:
`rocAuc pos neg + rocAuc neg pos = 1`. -/
theorem rocAuc_add_swap {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Nonempty ι₁] [Nonempty ι₂] (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) :
    rocAuc pos neg + rocAuc neg pos = 1 :=
  ProbabilityTheory.empiricalAuc_add_swap pos neg

/-- Exact equivalence between `rocAuc` and Fawcett's trapezoidal area under the empirical ROC
polyline `ProbabilityTheory.trapezoidalRocArea` on any strictly increasing threshold grid `t`
covering all negative scores and separating distinct positive and negative scores across
half-open grid intervals `(t k.castSucc, t k.succ]`. -/
theorem rocAuc_eq_trapezoidalRocArea {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) {m : ℕ} (t : Fin (m + 1) → ℝ)
    (hmono : StrictMono t)
    (hneg : ∀ j, t 0 < neg j ∧ neg j ≤ t (Fin.last m))
    (hsep : ∀ k : Fin m, ∀ i j, t k.castSucc < pos i → pos i ≤ t k.succ →
      t k.castSucc < neg j → neg j ≤ t k.succ → pos i = neg j) :
    rocAuc pos neg = ProbabilityTheory.trapezoidalRocArea pos neg t :=
  (ProbabilityTheory.trapezoidalRocArea_eq_empiricalAuc pos neg t hmono hneg hsep).symm

/-! ### Precision-Recall Area Under the Curve (PR-AUC) -/

/-- Empirical threshold precision for positive-class scores `pos` and negative-class scores `neg`
at decision threshold `t`, returning $TP(t) / (TP(t) + FP(t))$ when $TP(t) + FP(t) > 0$ and the
standard zero-recall endpoint value `1` when no observations exceed `t`. -/
noncomputable def empiricalPrecision {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) (t : ℝ) : ℝ :=
  let tp := (Finset.univ.filter fun i : ι₁ ↦ t < pos i).card
  let fp := (Finset.univ.filter fun j : ι₂ ↦ t < neg j).card
  if tp + fp = 0 then 1 else (tp : ℝ) / ((tp + fp : ℕ) : ℝ)

/-- Unfolding formula for `empiricalPrecision`. -/
lemma empiricalPrecision_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) (t : ℝ) :
    empiricalPrecision pos neg t =
      let tp := (Finset.univ.filter fun i : ι₁ ↦ t < pos i).card
      let fp := (Finset.univ.filter fun j : ι₂ ↦ t < neg j).card
      if tp + fp = 0 then 1 else (tp : ℝ) / ((tp + fp : ℕ) : ℝ) := rfl

/-- Pointwise evaluation of `empiricalPrecision`. -/
@[simp, grind =]
lemma empiricalPrecision_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) (t : ℝ) :
    empiricalPrecision pos neg t =
      if (Finset.univ.filter fun i : ι₁ ↦ t < pos i).card +
          (Finset.univ.filter fun j : ι₂ ↦ t < neg j).card = 0 then 1
      else ((Finset.univ.filter fun i : ι₁ ↦ t < pos i).card : ℝ) /
        (((Finset.univ.filter fun i : ι₁ ↦ t < pos i).card +
          (Finset.univ.filter fun j : ι₂ ↦ t < neg j).card : ℕ) : ℝ) := rfl

/-- Nonnegativity of `empiricalPrecision`. -/
lemma empiricalPrecision_nonneg {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) (t : ℝ) :
    0 ≤ empiricalPrecision pos neg t := by
  rw [empiricalPrecision_apply]
  split_ifs
  · exact zero_le_one
  · positivity

/-- Upper bound `empiricalPrecision pos neg t ≤ 1`. -/
lemma empiricalPrecision_le_one {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) (t : ℝ) :
    empiricalPrecision pos neg t ≤ 1 := by
  rw [empiricalPrecision_apply]
  split_ifs
  · exact le_rfl
  · exact natCast_div_le_one (Nat.le_add_right _ _)

/-- Unit-interval containment `empiricalPrecision pos neg t ∈ Set.Icc 0 1`. -/
lemma empiricalPrecision_mem_Icc {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) (t : ℝ) :
    empiricalPrecision pos neg t ∈ Set.Icc 0 1 :=
  ⟨empiricalPrecision_nonneg pos neg t, empiricalPrecision_le_one pos neg t⟩

/-- Whenever all negative scores are at most `t`, `empiricalPrecision pos neg t = 1`. -/
theorem empiricalPrecision_eq_one_of_forall_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (pos : ι₁ → ℝ) {neg : ι₂ → ℝ} {t : ℝ} (hneg : ∀ j, neg j ≤ t) :
    empiricalPrecision pos neg t = 1 := by
  have hfp : (Finset.univ.filter fun j : ι₂ ↦ t < neg j).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun j _ ↦ not_lt.mpr (hneg j)
  rw [empiricalPrecision_apply, hfp, add_zero]
  split_ifs with htp
  · rfl
  · simp [Nat.cast_ne_zero.mpr htp]

/-- Trapezoidal area under the empirical precision-recall curve
`(ProbabilityTheory.empiricalTpr pos (t k), empiricalPrecision pos neg (t k))` evaluated along a
threshold grid `t : Fin (m + 1) → ℝ`. -/
noncomputable def trapezoidalPrArea {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) {m : ℕ} (t : Fin (m + 1) → ℝ) : ℝ :=
  ∑ k : Fin m, (1 / 2 : ℝ) * (empiricalPrecision pos neg (t k.castSucc) +
    empiricalPrecision pos neg (t k.succ)) *
    (ProbabilityTheory.empiricalTpr pos (t k.castSucc) -
      ProbabilityTheory.empiricalTpr pos (t k.succ))

/-- Unfolding formula for `trapezoidalPrArea`. -/
lemma trapezoidalPrArea_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) {m : ℕ} (t : Fin (m + 1) → ℝ) :
    trapezoidalPrArea pos neg t =
      ∑ k : Fin m, (1 / 2 : ℝ) * (empiricalPrecision pos neg (t k.castSucc) +
        empiricalPrecision pos neg (t k.succ)) *
        (ProbabilityTheory.empiricalTpr pos (t k.castSucc) -
          ProbabilityTheory.empiricalTpr pos (t k.succ)) := rfl

private lemma sum_fin_succ_sub : ∀ {m : ℕ} (g : Fin (m + 1) → ℝ),
    ∑ k : Fin m, (g k.castSucc - g k.succ) = g 0 - g (Fin.last m)
  | 0, g => by simp
  | m + 1, g => by
    rw [Fin.sum_univ_castSucc]
    simp only [← Fin.castSucc_succ]
    rw [sum_fin_succ_sub (fun i : Fin (m + 1) ↦ g i.castSucc)]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    ring

/-- Nonnegativity of `trapezoidalPrArea` along any monotone threshold grid `t`. -/
theorem trapezoidalPrArea_nonneg {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) {m : ℕ} {t : Fin (m + 1) → ℝ} (hmono : Monotone t) :
    0 ≤ trapezoidalPrArea pos neg t := by
  rw [trapezoidalPrArea_def]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (by norm_num) ?_) ?_
  · exact add_nonneg (empiricalPrecision_nonneg pos neg _) (empiricalPrecision_nonneg pos neg _)
  · exact sub_nonneg.mpr
      (ProbabilityTheory.empiricalTpr_antitone pos (hmono (Fin.castSucc_le_succ k)))

/-- Upper bound `trapezoidalPrArea pos neg t ≤ 1` along any monotone threshold grid `t`. -/
theorem trapezoidalPrArea_le_one {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) {m : ℕ} {t : Fin (m + 1) → ℝ} (hmono : Monotone t) :
    trapezoidalPrArea pos neg t ≤ 1 := by
  rw [trapezoidalPrArea_def]
  have hterm : ∀ k : Fin m,
      (1 / 2 : ℝ) * (empiricalPrecision pos neg (t k.castSucc) +
        empiricalPrecision pos neg (t k.succ)) *
        (ProbabilityTheory.empiricalTpr pos (t k.castSucc) -
          ProbabilityTheory.empiricalTpr pos (t k.succ)) ≤
        ProbabilityTheory.empiricalTpr pos (t k.castSucc) -
          ProbabilityTheory.empiricalTpr pos (t k.succ) := fun k ↦ by
    have hd : 0 ≤ ProbabilityTheory.empiricalTpr pos (t k.castSucc) -
        ProbabilityTheory.empiricalTpr pos (t k.succ) :=
      sub_nonneg.mpr
        (ProbabilityTheory.empiricalTpr_antitone pos (hmono (Fin.castSucc_le_succ k)))
    have hp : (1 / 2 : ℝ) * (empiricalPrecision pos neg (t k.castSucc) +
        empiricalPrecision pos neg (t k.succ)) ≤ 1 := by
      linarith [empiricalPrecision_le_one pos neg (t k.castSucc),
        empiricalPrecision_le_one pos neg (t k.succ)]
    nlinarith
  calc
    ∑ k : Fin m, (1 / 2 : ℝ) * (empiricalPrecision pos neg (t k.castSucc) +
        empiricalPrecision pos neg (t k.succ)) *
        (ProbabilityTheory.empiricalTpr pos (t k.castSucc) -
          ProbabilityTheory.empiricalTpr pos (t k.succ))
        ≤ ∑ k : Fin m, (ProbabilityTheory.empiricalTpr pos (t k.castSucc) -
            ProbabilityTheory.empiricalTpr pos (t k.succ)) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ProbabilityTheory.empiricalTpr pos (t 0) -
          ProbabilityTheory.empiricalTpr pos (t (Fin.last m)) :=
          sum_fin_succ_sub (fun i ↦ ProbabilityTheory.empiricalTpr pos (t i))
    _ ≤ 1 - 0 := sub_le_sub (ProbabilityTheory.empiricalTpr_le_one pos _)
          (ProbabilityTheory.empiricalTpr_nonneg pos _)
    _ = 1 := sub_zero 1

/-- Unit-interval containment `trapezoidalPrArea pos neg t ∈ Set.Icc 0 1` along any monotone
threshold grid `t`. -/
theorem trapezoidalPrArea_mem_Icc {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) {m : ℕ} {t : Fin (m + 1) → ℝ} (hmono : Monotone t) :
    trapezoidalPrArea pos neg t ∈ Set.Icc 0 1 :=
  ⟨trapezoidalPrArea_nonneg pos neg hmono, trapezoidalPrArea_le_one pos neg hmono⟩

/-- Perfect-separation sharpness witness for PR-AUC: when `[Nonempty ι₁]` and a separating
two-point threshold grid `t : Fin 2 → ℝ` places all negative scores at or below `t 0` and all
positive scores in `(t 0, t 1]`, `trapezoidalPrArea pos neg t = 1`. -/
theorem trapezoidalPrArea_eq_one_of_separated {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Nonempty ι₁] (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) (t : Fin 2 → ℝ)
    (hneg₀ : ∀ j, neg j ≤ t 0) (hpos₀ : ∀ i, t 0 < pos i)
    (hpos₁ : ∀ i, pos i ≤ t 1) (hneg₁ : ∀ j, neg j ≤ t 1) :
    trapezoidalPrArea pos neg t = 1 := by
  rw [trapezoidalPrArea_def, Fin.sum_univ_one]
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
  rw [empiricalPrecision_eq_one_of_forall_le pos hneg₀,
    empiricalPrecision_eq_one_of_forall_le pos hneg₁,
    (ProbabilityTheory.empiricalTpr_eq_one_iff pos (t 0)).mpr hpos₀,
    (ProbabilityTheory.empiricalTpr_eq_zero_iff pos (t 1)).mpr hpos₁]
  norm_num

/-! ### Concrete Non-Vacuous 90-Sample Validation Benchmark -/

/-- Nontrivial 90-sample confusion matrix ($TP = 18$, $TN = 59$, $FP = 5$, $FN = 8$) matching the
30% validation split size (`90` patients) of the 299-patient Heart Failure Clinical Records
dataset. -/
def heartFailureValidationCounts : ConfusionCounts :=
  ⟨18, 59, 5, 8⟩

/-- Total sample count of `heartFailureValidationCounts` is `90`. -/
theorem total_heartFailureValidationCounts :
    heartFailureValidationCounts.total = 90 := by
  decide

/-- Realizability witness: `heartFailureValidationCounts` arises from explicit 90-sample boolean
ground-truth and prediction vectors via `confusionCountsOfPred`. -/
theorem exists_pred_heartFailureValidationCounts :
    ∃ yTrue yPred : Fin 90 → Bool,
      confusionCountsOfPred yTrue yPred = heartFailureValidationCounts := by
  refine ⟨fun i ↦ decide (i.val < 26),
    fun i ↦ decide (i.val < 18 ∨ (26 ≤ i.val ∧ i.val < 31)), ?_⟩
  ext <;> decide

/-- Exact accuracy `77 / 90` on `heartFailureValidationCounts`. -/
theorem accuracy_heartFailureValidationCounts :
    accuracy heartFailureValidationCounts = 77 / 90 := by
  rw [accuracy_apply, total_heartFailureValidationCounts, heartFailureValidationCounts]
  norm_num

/-- Exact precision `18 / 23` on `heartFailureValidationCounts`. -/
theorem precision_heartFailureValidationCounts :
    precision heartFailureValidationCounts = 18 / 23 := by
  rw [precision_apply, heartFailureValidationCounts]
  norm_num

/-- Exact sensitivity (recall) `18 / 26` on `heartFailureValidationCounts`. -/
theorem sensitivity_heartFailureValidationCounts :
    sensitivity heartFailureValidationCounts = 18 / 26 := by
  rw [sensitivity_apply, heartFailureValidationCounts]
  norm_num

/-- Exact $F_1$ score `36 / 49` on `heartFailureValidationCounts`. -/
theorem f1Score_heartFailureValidationCounts :
    f1Score heartFailureValidationCounts = 36 / 49 := by
  rw [f1Score_apply, heartFailureValidationCounts]
  norm_num

/-- Exact specificity `59 / 64` on `heartFailureValidationCounts`. -/
theorem specificity_heartFailureValidationCounts :
    specificity heartFailureValidationCounts = 59 / 64 := by
  rw [specificity_apply, heartFailureValidationCounts]
  norm_num

/-- Exact negative predictive value `59 / 67` on `heartFailureValidationCounts`. -/
theorem negativePredictiveValue_heartFailureValidationCounts :
    negativePredictiveValue heartFailureValidationCounts = 59 / 67 := by
  rw [negativePredictiveValue_apply, heartFailureValidationCounts]
  norm_num

/-- Exact false positive rate `5 / 64` on `heartFailureValidationCounts`. -/
theorem falsePositiveRate_heartFailureValidationCounts :
    falsePositiveRate heartFailureValidationCounts = 5 / 64 := by
  rw [falsePositiveRate_apply, heartFailureValidationCounts]
  norm_num

/-- Exact false discovery rate `5 / 23` on `heartFailureValidationCounts`. -/
theorem falseDiscoveryRate_heartFailureValidationCounts :
    falseDiscoveryRate heartFailureValidationCounts = 5 / 23 := by
  rw [falseDiscoveryRate_apply, heartFailureValidationCounts]
  norm_num

/-- Exact false negative rate `8 / 26` on `heartFailureValidationCounts`. -/
theorem falseNegativeRate_heartFailureValidationCounts :
    falseNegativeRate heartFailureValidationCounts = 8 / 26 := by
  rw [falseNegativeRate_apply, heartFailureValidationCounts]
  norm_num

/-- Strict positivity `0 < matthewsCorrCoeff heartFailureValidationCounts` on the 90-sample
validation benchmark. -/
theorem matthewsCorrCoeff_heartFailureValidationCounts_pos :
    0 < matthewsCorrCoeff heartFailureValidationCounts := by
  rw [matthewsCorrCoeff_apply, heartFailureValidationCounts]
  dsimp only
  exact div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))

end Papers.arxiv_2401_08488
