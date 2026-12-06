module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Ghandwani, Neeraj Sarna, Yuanyuan Li,
   Yang Lin, "An In-Depth Examination of Risk Assessment in Multi-Class Classification
   Algorithms", arXiv:2412.04166 (v1), https://arxiv.org/abs/2412.04166v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Statistics.IsotonicRegression.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field

/-!
# Calibration Methods: Histogram Binning, Isotonic Regression, and Temperature Scaling

Formalization under standard Lean axioms of the three post-hoc probability calibration
methods in Subsection 2.1 of Disha Ghandwani, Neeraj Sarna, Yuanyuan Li,
and Yang Lin, *An In-Depth Examination of Risk Assessment in Multi-Class Classification
Algorithms* (`arXiv:2412.04166v1`):

1. **Histogram Binning**: closed-interval bin index sets (`histBinIndices`), empirical
   squared-error objective (`histBinObjective`), empirical bin means (`histBinOptimalWeights`),
   exact Pythagorean within/between-bin decomposition (`histBinObjective_eq_add_sq`), global
   optimality (`histBinObjective_optimal_le`), `[0, 1]` range preservation
   (`histBinOptimalWeights_mem_Icc`), half-open disjoint partition evaluator (`histBinEval`) with
   calibration-in-the-large (`sum_histBinEval_eq_sum`), and interior boundary overlap witness
   (`histBinClosedInterval_overlap_witness`).
2. **Isotonic Regression**: monotone partition predicate (`IsMonotonePartition`), unit-weight
   isotonic least-squares calibration estimator (`isotoneCalibrationEstimator`) bridged to
   `ProbabilityTheory.isotoneLSE`, monotonicity (`isotoneCalibrationEstimator_monotone`), global
   optimality over all monotone partition evaluators (`isotoneCalibrationEstimator_sqLoss_le`),
   realization by a finite monotone partition (`exists_monotonePartition_realizing_isotoneLSE`),
   and `[0, 1]` range preservation (`isotoneCalibrationEstimator_mem_Icc`).
3. **Temperature Scaling**: binary temperature-scaled probability (`tempScaledBinaryProb`, using
   `Real.sigmoid`), multi-class temperature-scaled softmax (`tempScaledSoftmax`, using
   `Finset.softmax`), binary and multi-class negative log-likelihoods (`binaryNLL`,
   `multiclassNLL`), strict monotonicity and top-1 argmax preservation for `0 < T`
   (`tempScaledBinaryProb_strictMono`, `tempScaledSoftmax_le_iff`), log-partition identity
   (`binaryNLL_eq_sum_log_one_add_exp_sub`), global convexity in inverse temperature `β = T⁻¹`
   (`convexOn_binaryNLL_invTemp`, `convexOn_multiclassNLL_invTemp`), high-temperature uniform
   limits as `T → ∞` (`tendsto_tempScaledBinaryProb_atTop`, `tendsto_tempScaledSoftmax_atTop`),
   and zero-temperature point-mass limits as `T → 0⁺`
   (`tendsto_tempScaledBinaryProb_nhdsGT_zero_of_pos`,
   `tendsto_tempScaledBinaryProb_nhdsGT_zero_of_neg`,
   `tendsto_tempScaledSoftmax_nhdsGT_zero_argmax`,
   `tendsto_tempScaledSoftmax_nhdsGT_zero_non_argmax`).

## Main declarations

- `Papers.arxiv_2412_04166.histBinIndices`, `Papers.arxiv_2412_04166.histBinObjective`,
  `Papers.arxiv_2412_04166.histBinOptimalWeights`,
  `Papers.arxiv_2412_04166.histBinObjective_eq_add_sq`,
  `Papers.arxiv_2412_04166.histBinObjective_optimal_le`,
  `Papers.arxiv_2412_04166.histBinOptimalWeights_mem_Icc`,
  `Papers.arxiv_2412_04166.histHalfOpenBinIndices`,
  `Papers.arxiv_2412_04166.histBinHalfOpenWeights`,
  `Papers.arxiv_2412_04166.histBinEval`,
  `Papers.arxiv_2412_04166.histBinEval_mem_Icc`,
  `Papers.arxiv_2412_04166.sum_histBinEval_eq_sum`,
  `Papers.arxiv_2412_04166.histBinClosedInterval_overlap_witness`.
- `Papers.arxiv_2412_04166.IsMonotonePartition`,
  `Papers.arxiv_2412_04166.isotoneCalibrationEstimator`,
  `Papers.arxiv_2412_04166.isotoneCalibrationEstimator_monotone`,
  `Papers.arxiv_2412_04166.isotoneCalibrationEstimator_sqLoss_le_of_monotone`,
  `Papers.arxiv_2412_04166.isotoneCalibrationEstimator_sqLoss_le`,
  `Papers.arxiv_2412_04166.exists_monotonePartition_realizing_isotoneLSE`,
  `Papers.arxiv_2412_04166.isotoneCalibrationEstimator_mem_Icc`.
- `Papers.arxiv_2412_04166.tempScaledBinaryProb`,
  `Papers.arxiv_2412_04166.tempScaledSoftmax`,
  `Papers.arxiv_2412_04166.binaryNLL`,
  `Papers.arxiv_2412_04166.multiclassNLL`,
  `Papers.arxiv_2412_04166.tempScaledBinaryProb_strictMono`,
  `Papers.arxiv_2412_04166.tempScaledSoftmax_le_iff`,
  `Papers.arxiv_2412_04166.tempScaledSoftmax_lt_iff`,
  `Papers.arxiv_2412_04166.tempScaledSoftmax_argmax_iff`,
  `Papers.arxiv_2412_04166.binaryNLL_eq_sum_log_one_add_exp_sub`,
  `Papers.arxiv_2412_04166.convexOn_binaryNLL_invTemp`,
  `Papers.arxiv_2412_04166.convexOn_multiclassNLL_invTemp`,
  `Papers.arxiv_2412_04166.tendsto_tempScaledBinaryProb_atTop`,
  `Papers.arxiv_2412_04166.tendsto_tempScaledSoftmax_atTop`,
  `Papers.arxiv_2412_04166.tendsto_tempScaledBinaryProb_nhdsGT_zero_of_pos`,
  `Papers.arxiv_2412_04166.tendsto_tempScaledBinaryProb_nhdsGT_zero_of_neg`,
  `Papers.arxiv_2412_04166.tendsto_tempScaledSoftmax_nhdsGT_zero_argmax`,
  `Papers.arxiv_2412_04166.tendsto_tempScaledSoftmax_nhdsGT_zero_non_argmax`.

## Source correspondence

From `final_version.tex` (`arXiv:2412.04166v1`), Subsection 2.1:

- Histogram binning: `histBinIndices`, `histBinObjective`,
  `histBinOptimalWeights`, `histBinObjective_eq_add_sq`, `histBinObjective_optimal_le`,
  `histBinOptimalWeights_mem_Icc`, `histBinEval`, `histBinEval_mem_Icc`, `sum_histBinEval_eq_sum`,
  `histBinClosedInterval_overlap_witness`.
- Isotonic regression: `IsMonotonePartition`,
  `isotoneCalibrationEstimator`, `isotoneCalibrationEstimator_monotone`,
  `isotoneCalibrationEstimator_sqLoss_le_of_monotone`, `isotoneCalibrationEstimator_sqLoss_le`,
  `exists_monotonePartition_realizing_isotoneLSE`, `isotoneCalibrationEstimator_mem_Icc`.
- Temperature scaling: `tempScaledBinaryProb`, `tempScaledSoftmax`,
  `binaryNLL`, `multiclassNLL`, `tempScaledBinaryProb_strictMono`, `tempScaledSoftmax_le_iff`,
  `tempScaledSoftmax_lt_iff`, `tempScaledSoftmax_argmax_iff`,
  `binaryNLL_eq_sum_log_one_add_exp_sub`, `convexOn_binaryNLL_invTemp`,
  `convexOn_multiclassNLL_invTemp`, `tendsto_tempScaledBinaryProb_atTop`,
  `tendsto_tempScaledSoftmax_atTop`, `tendsto_tempScaledBinaryProb_nhdsGT_zero_of_pos`,
  `tendsto_tempScaledBinaryProb_nhdsGT_zero_of_neg`,
  `tendsto_tempScaledSoftmax_nhdsGT_zero_argmax`,
  `tendsto_tempScaledSoftmax_nhdsGT_zero_non_argmax`.

## Formalization Notes

None. (Formalization note: the histogram binning objective Eq. (4) writes closed
inequalities `a_j ≤ \hat{p}(X_i) ≤ a_{j+1}`, which overlap at interior boundary points as
witnessed by `histBinClosedInterval_overlap_witness`; non-overlapping bin evaluation on `[0, 1]`
uses half-open intervals `[a_j, a_{j+1})` for `j < M` and `[a_M, a_{M+1}]` for `j = M` in
`histBinEval`.)
-/

public section

namespace Papers.arxiv_2412_04166

/-! ### Histogram binning -/

section HistogramBinning

/-- Calibration sample indices `i : Fin n` whose uncalibrated score `p i` falls in the closed
interval `[lo, hi]`. -/
noncomputable def histBinIndices {n : ℕ} (p : Fin n → ℝ) (lo hi : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ lo ≤ p i ∧ p i ≤ hi

/-- Definitional expansion of `histBinIndices`. -/
theorem histBinIndices_def {n : ℕ} (p : Fin n → ℝ) (lo hi : ℝ) :
    histBinIndices p lo hi = Finset.univ.filter fun i ↦ lo ≤ p i ∧ p i ≤ hi := by rfl

@[simp, grind =] theorem mem_histBinIndices_iff {n : ℕ} {p : Fin n → ℝ} {lo hi : ℝ}
    {i : Fin n} : i ∈ histBinIndices p lo hi ↔ lo ≤ p i ∧ p i ≤ hi := by
  simp only [histBinIndices_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Histogram binning squared-error objective over `M` closed bins `[a j, a (j + 1)]` and
calibration pairs `(p i, y i)`. -/
noncomputable def histBinObjective {n M : ℕ} (p y : Fin n → ℝ) (a : Fin (M + 1) → ℝ)
    (θ : Fin M → ℝ) : ℝ :=
  ∑ j : Fin M, ∑ i : Fin n, if a j.castSucc ≤ p i ∧ p i ≤ a j.succ then (θ j - y i) ^ 2 else 0

/-- Definitional expansion of `histBinObjective`. -/
theorem histBinObjective_def {n M : ℕ} (p y : Fin n → ℝ) (a : Fin (M + 1) → ℝ)
    (θ : Fin M → ℝ) :
    histBinObjective p y a θ =
      ∑ j : Fin M, ∑ i : Fin n,
        if a j.castSucc ≤ p i ∧ p i ≤ a j.succ then (θ j - y i) ^ 2 else 0 := by rfl

/-- Rewrite `histBinObjective` as a nested sum over the filtered index sets `histBinIndices`. -/
theorem histBinObjective_eq_sum_histBinIndices {n M : ℕ} (p y : Fin n → ℝ)
    (a : Fin (M + 1) → ℝ) (θ : Fin M → ℝ) :
    histBinObjective p y a θ =
      ∑ j : Fin M, ∑ i ∈ histBinIndices p (a j.castSucc) (a j.succ), (θ j - y i) ^ 2 := by
  rw [histBinObjective_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [histBinIndices_def, Finset.sum_filter]

/-- Empirical mean calibrated probability in each closed histogram bin (defaulting to `0` when
a bin contains no calibration points). -/
noncomputable def histBinOptimalWeights {n M : ℕ} (p y : Fin n → ℝ)
    (a : Fin (M + 1) → ℝ) : Fin M → ℝ :=
  fun j ↦ ((histBinIndices p (a j.castSucc) (a j.succ)).card : ℝ)⁻¹ *
    ∑ i ∈ histBinIndices p (a j.castSucc) (a j.succ), y i

/-- Definitional expansion of `histBinOptimalWeights`. -/
theorem histBinOptimalWeights_def {n M : ℕ} (p y : Fin n → ℝ) (a : Fin (M + 1) → ℝ) :
    histBinOptimalWeights p y a = fun j ↦
      ((histBinIndices p (a j.castSucc) (a j.succ)).card : ℝ)⁻¹ *
        ∑ i ∈ histBinIndices p (a j.castSucc) (a j.succ), y i := by rfl

@[simp, grind =] theorem histBinOptimalWeights_apply {n M : ℕ} (p y : Fin n → ℝ)
    (a : Fin (M + 1) → ℝ) (j : Fin M) :
    histBinOptimalWeights p y a j =
      ((histBinIndices p (a j.castSucc) (a j.succ)).card : ℝ)⁻¹ *
        ∑ i ∈ histBinIndices p (a j.castSucc) (a j.succ), y i := by rfl

private lemma inv_natCast_mul_le_one (k : ℕ) : (k : ℝ)⁻¹ * (k : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
  · exact (inv_mul_le_one₀ (Nat.cast_pos.mpr hk)).mpr le_rfl

private lemma sum_sub_sq_eq_mean_add {ι : Type*} (S : Finset ι) (y : ι → ℝ) (t : ℝ) :
    let μ : ℝ := ((S.card : ℝ)⁻¹ * ∑ i ∈ S, y i)
    ∑ i ∈ S, (t - y i) ^ 2 = (∑ i ∈ S, (μ - y i) ^ 2) + (S.card : ℝ) * (t - μ) ^ 2 := by
  intro μ
  have hzero : ∑ i ∈ S, (μ - y i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rcases eq_or_ne S.card 0 with h0 | hne
    · have hemp : S = ∅ := Finset.card_eq_zero.mp h0
      rw [h0, hemp]
      simp
    · have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne
      dsimp only [μ]
      rw [mul_inv_cancel_left₀ hcard, sub_self]
  calc ∑ i ∈ S, (t - y i) ^ 2 =
      ∑ i ∈ S, ((μ - y i) ^ 2 + 2 * (t - μ) * (μ - y i) + (t - μ) ^ 2) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ i ∈ S, (μ - y i) ^ 2) + 2 * (t - μ) * (∑ i ∈ S, (μ - y i)) +
          (S.card : ℝ) * (t - μ) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          nsmul_eq_mul]
    _ = (∑ i ∈ S, (μ - y i) ^ 2) + (S.card : ℝ) * (t - μ) ^ 2 := by
        rw [hzero, mul_zero, add_zero]

/-- Exact orthogonal within- and between-bin decomposition of `histBinObjective` around
`histBinOptimalWeights p y a`. -/
theorem histBinObjective_eq_add_sq {n M : ℕ} (p y : Fin n → ℝ) (a : Fin (M + 1) → ℝ)
    (θ : Fin M → ℝ) :
    histBinObjective p y a θ =
      histBinObjective p y a (histBinOptimalWeights p y a) +
        ∑ j : Fin M, ((histBinIndices p (a j.castSucc) (a j.succ)).card : ℝ) *
          (θ j - histBinOptimalWeights p y a j) ^ 2 := by
  rw [histBinObjective_eq_sum_histBinIndices, histBinObjective_eq_sum_histBinIndices,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa only [histBinOptimalWeights_apply] using
    sum_sub_sq_eq_mean_add (histBinIndices p (a j.castSucc) (a j.succ)) y (θ j)

/-- Global optimality of `histBinOptimalWeights p y a` for `histBinObjective p y a`. -/
theorem histBinObjective_optimal_le {n M : ℕ} (p y : Fin n → ℝ) (a : Fin (M + 1) → ℝ)
    (θ : Fin M → ℝ) :
    histBinObjective p y a (histBinOptimalWeights p y a) ≤ histBinObjective p y a θ := by
  rw [histBinObjective_eq_add_sq p y a θ]
  have hnonneg : 0 ≤ ∑ j : Fin M, ((histBinIndices p (a j.castSucc) (a j.succ)).card : ℝ) *
      (θ j - histBinOptimalWeights p y a j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  linarith

/-- Whenever all calibration labels `y i` lie in `[0, 1]`, every optimal bin weight
`histBinOptimalWeights p y a j` also lies in `[0, 1]`. -/
theorem histBinOptimalWeights_mem_Icc {n M : ℕ} (p y : Fin n → ℝ) (a : Fin (M + 1) → ℝ)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) (j : Fin M) :
    histBinOptimalWeights p y a j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [histBinOptimalWeights_apply]
  set S := histBinIndices p (a j.castSucc) (a j.succ)
  refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ (hy i).1), ?_⟩
  have hsum_le : ∑ i ∈ S, y i ≤ (S.card : ℝ) := by
    calc ∑ i ∈ S, y i ≤ ∑ _ ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hy i).2
      _ = (S.card : ℝ) := by simp
  calc ((S.card : ℝ)⁻¹ * ∑ i ∈ S, y i)
      ≤ (S.card : ℝ)⁻¹ * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ 1 := inv_natCast_mul_le_one S.card

/-- Predicate testing whether `x : ℝ` lies in the `j`-th bin of a half-open/closed partition
`[a j, a (j + 1))` (`j.1 + 1 < M`) or `[a (M - 1), a M]` (`j.1 + 1 = M`). -/
def histHalfOpenBinMem {M : ℕ} (a : Fin (M + 1) → ℝ) (j : Fin M) (x : ℝ) : Prop :=
  a j.castSucc ≤ x ∧ (if j.1 + 1 < M then x < a j.succ else x ≤ a j.succ)

/-- Definitional expansion of `histHalfOpenBinMem`. -/
theorem histHalfOpenBinMem_def {M : ℕ} (a : Fin (M + 1) → ℝ) (j : Fin M) (x : ℝ) :
    histHalfOpenBinMem a j x ↔
      a j.castSucc ≤ x ∧ (if j.1 + 1 < M then x < a j.succ else x ≤ a j.succ) := by
  exact Iff.rfl

@[simp, grind =] theorem histHalfOpenBinMem_iff {M : ℕ} {a : Fin (M + 1) → ℝ} {j : Fin M}
    {x : ℝ} :
    histHalfOpenBinMem a j x ↔
      a j.castSucc ≤ x ∧ (if j.1 + 1 < M then x < a j.succ else x ≤ a j.succ) := by
  exact Iff.rfl

/-- Calibration sample indices `i : Fin n` falling into the `j`-th half-open/closed bin. -/
noncomputable def histHalfOpenBinIndices {n M : ℕ} (p : Fin n → ℝ) (a : Fin (M + 1) → ℝ)
    (j : Fin M) : Finset (Fin n) :=
  @Finset.filter _ (fun i ↦ histHalfOpenBinMem a j (p i)) (Classical.decPred _) Finset.univ

/-- Definitional expansion of `histHalfOpenBinIndices`. -/
theorem histHalfOpenBinIndices_def {n M : ℕ} (p : Fin n → ℝ) (a : Fin (M + 1) → ℝ)
    (j : Fin M) :
    histHalfOpenBinIndices p a j =
      @Finset.filter _ (fun i ↦ histHalfOpenBinMem a j (p i)) (Classical.decPred _)
        Finset.univ := by rfl

@[simp, grind =] theorem mem_histHalfOpenBinIndices_iff {n M : ℕ} {p : Fin n → ℝ}
    {a : Fin (M + 1) → ℝ} {j : Fin M} {i : Fin n} :
    i ∈ histHalfOpenBinIndices p a j ↔ histHalfOpenBinMem a j (p i) := by
  simp only [histHalfOpenBinIndices_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Empirical mean calibrated probability in each disjoint half-open/closed histogram bin. -/
noncomputable def histBinHalfOpenWeights {n M : ℕ} (p y : Fin n → ℝ)
    (a : Fin (M + 1) → ℝ) : Fin M → ℝ :=
  fun j ↦ ((histHalfOpenBinIndices p a j).card : ℝ)⁻¹ *
    ∑ i ∈ histHalfOpenBinIndices p a j, y i

/-- Definitional expansion of `histBinHalfOpenWeights`. -/
theorem histBinHalfOpenWeights_def {n M : ℕ} (p y : Fin n → ℝ) (a : Fin (M + 1) → ℝ) :
    histBinHalfOpenWeights p y a = fun j ↦
      ((histHalfOpenBinIndices p a j).card : ℝ)⁻¹ *
        ∑ i ∈ histHalfOpenBinIndices p a j, y i := by rfl

@[simp, grind =] theorem histBinHalfOpenWeights_apply {n M : ℕ} (p y : Fin n → ℝ)
    (a : Fin (M + 1) → ℝ) (j : Fin M) :
    histBinHalfOpenWeights p y a j =
      ((histHalfOpenBinIndices p a j).card : ℝ)⁻¹ *
        ∑ i ∈ histHalfOpenBinIndices p a j, y i := by rfl

/-- Half-open disjoint partition evaluator on `[0, 1]`: assigns `θ j` on `[a j, a (j + 1))`
for `j.1 + 1 < M`, `θ j` on `[a (M - 1), a M]` for `j.1 + 1 = M`, and `0` outside all bins. -/
noncomputable def histBinEval {M : ℕ} (a : Fin (M + 1) → ℝ) (θ : Fin M → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin M,
    @ite _ (histHalfOpenBinMem a j x) (Classical.dec _) (θ j) 0

/-- Definitional expansion of `histBinEval`. -/
theorem histBinEval_def {M : ℕ} (a : Fin (M + 1) → ℝ) (θ : Fin M → ℝ) (x : ℝ) :
    histBinEval a θ x =
      ∑ j : Fin M, @ite _ (histHalfOpenBinMem a j x) (Classical.dec _) (θ j) 0 := by rfl

private lemma histHalfOpenBinMem_inj {M : ℕ} {a : Fin (M + 1) → ℝ} (ha : Monotone a)
    {j₁ j₂ : Fin M} {x : ℝ} (h₁ : histHalfOpenBinMem a j₁ x)
    (h₂ : histHalfOpenBinMem a j₂ x) : j₁ = j₂ := by
  by_contra hne
  rw [histHalfOpenBinMem_iff] at h₁ h₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hj₁ : j₁.1 + 1 < M := Nat.lt_of_le_of_lt hlt j₂.2
    split_ifs at h₁
    have ha_le : a j₁.succ ≤ a j₂.castSucc :=
      ha (Fin.le_def.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; omega))
    linarith
  · have hj₂ : j₂.1 + 1 < M := Nat.lt_of_le_of_lt hgt j₁.2
    split_ifs at h₂
    have ha_le : a j₂.succ ≤ a j₁.castSucc :=
      ha (Fin.le_def.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; omega))
    linarith

private lemma exists_histHalfOpenBinMem {M : ℕ} (hM : 0 < M) {a : Fin (M + 1) → ℝ}
    (ha : Monotone a) {x : ℝ} (hx0 : a 0 ≤ x) (hxM : x ≤ a (Fin.last M)) :
    ∃ j : Fin M, histHalfOpenBinMem a j x := by
  rcases eq_or_lt_of_le hxM with rfl | hx_lt
  · let jLast : Fin M := ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
    have hj_not : ¬ (jLast.1 + 1 < M) := by simp [jLast]; omega
    have hsucc : jLast.succ = Fin.last M := Fin.ext (by simp [jLast]; omega)
    refine ⟨jLast, (histHalfOpenBinMem_iff).mpr ⟨?_, ?_⟩⟩
    · rw [← hsucc]; exact ha (Fin.castSucc_le_succ jLast)
    · split_ifs
      rw [hsucc]
  · classical
    let S := Finset.univ.filter fun j : Fin M ↦ a j.castSucc ≤ x
    have hSne : S.Nonempty := ⟨⟨0, hM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rwa [show (⟨0, hM⟩ : Fin M).castSucc = 0 from Fin.ext rfl]⟩⟩
    let j := S.max' hSne
    refine ⟨j, (histHalfOpenBinMem_iff).mpr
      ⟨(Finset.mem_filter.mp (Finset.max'_mem S hSne)).2, ?_⟩⟩
    split_ifs with hj
    · by_contra hnot; push Not at hnot
      let j' : Fin M := ⟨j.1 + 1, hj⟩
      have hj'_mem : j' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rwa [show j'.castSucc = j.succ from Fin.ext rfl]⟩
      exact Nat.lt_irrefl j.1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self j.1)
        (Finset.le_max' S j' hj'_mem))
    · rw [show j.succ = Fin.last M from Fin.ext (by simp; omega)]
      exact hx_lt.le

/-- When `Monotone a` and `x` lies in bin `j`, `histBinEval a θ x` evaluates to `θ j`. -/
theorem histBinEval_eq_of_mem {M : ℕ} {a : Fin (M + 1) → ℝ} (ha : Monotone a)
    (θ : Fin M → ℝ) {j : Fin M} {x : ℝ} (hx : histHalfOpenBinMem a j x) :
    histBinEval a θ x = θ j := by
  classical
  rw [histBinEval_def, Finset.sum_eq_single j]
  · split_ifs
    rfl
  · intro k _ hkj
    split_ifs with hk
    · exact absurd (histHalfOpenBinMem_inj ha hk hx) hkj
    · rfl
  · intro hj_mem
    exact absurd (Finset.mem_univ j) hj_mem

/-- Whenever `Monotone a` and every bin weight `θ j` lies in `[0, 1]`, `histBinEval a θ x`
lies in `[0, 1]` for all `x : ℝ`. -/
theorem histBinEval_mem_Icc {M : ℕ} {a : Fin (M + 1) → ℝ} (ha : Monotone a)
    {θ : Fin M → ℝ} (hθ : ∀ j, θ j ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    histBinEval a θ x ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  by_cases hx : ∃ j : Fin M, histHalfOpenBinMem a j x
  · obtain ⟨j, hj⟩ := hx
    rw [histBinEval_eq_of_mem ha θ hj]
    exact hθ j
  · push Not at hx
    have hzero : histBinEval a θ x = 0 := by
      rw [histBinEval_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with h
      · exact absurd h (hx j)
      · rfl
    rw [hzero]
    exact ⟨le_rfl, zero_le_one⟩

/-- Calibration-in-the-large on `[0, 1]`: summing `histBinEval a (histBinHalfOpenWeights p y a)`
over all calibration samples `p i ∈ [0, 1]` reproduces `∑ i, y i`. -/
theorem sum_histBinEval_eq_sum {n M : ℕ} (hM : 0 < M) (p y : Fin n → ℝ)
    (a : Fin (M + 1) → ℝ) (ha_mono : Monotone a) (ha0 : a 0 = 0)
    (haM : a (Fin.last M) = 1) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i : Fin n, histBinEval a (histBinHalfOpenWeights p y a) (p i) = ∑ i : Fin n, y i := by
  classical
  have hpart :
      Finset.univ.biUnion (histHalfOpenBinIndices p a) = (Finset.univ : Finset (Fin n)) := by
    refine Finset.eq_univ_iff_forall.mpr fun i ↦ ?_
    obtain ⟨j, hj⟩ := exists_histHalfOpenBinMem hM ha_mono (ha0 ▸ (hp i).1) (haM ▸ (hp i).2)
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, mem_histHalfOpenBinIndices_iff.mpr hj⟩
  have hdisj : ∀ j₁ ∈ (Finset.univ : Finset (Fin M)), ∀ j₂ ∈ (Finset.univ : Finset (Fin M)),
      j₁ ≠ j₂ → Disjoint (histHalfOpenBinIndices p a j₁) (histHalfOpenBinIndices p a j₂) := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ hne (histHalfOpenBinMem_inj ha_mono
      (mem_histHalfOpenBinIndices_iff.mp hi₁) (mem_histHalfOpenBinIndices_iff.mp hi₂))
  calc ∑ i : Fin n, histBinEval a (histBinHalfOpenWeights p y a) (p i)
      = ∑ i : Fin n, ∑ j : Fin M,
          (if i ∈ histHalfOpenBinIndices p a j then histBinHalfOpenWeights p y a j else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [histBinEval_def]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [mem_histHalfOpenBinIndices_iff]
    _ = ∑ j : Fin M, ∑ i : Fin n,
          (if i ∈ histHalfOpenBinIndices p a j then histBinHalfOpenWeights p y a j else 0) :=
            Finset.sum_comm
    _ = ∑ j : Fin M, ((histHalfOpenBinIndices p a j).card : ℝ) *
          histBinHalfOpenWeights p y a j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul]
    _ = ∑ j : Fin M, ∑ i ∈ histHalfOpenBinIndices p a j, y i := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [histBinHalfOpenWeights_apply]
            rcases eq_or_ne (histHalfOpenBinIndices p a j).card 0 with h0 | hne
            · have hemp : histHalfOpenBinIndices p a j = ∅ := Finset.card_eq_zero.mp h0
              rw [h0, hemp]
              simp
            · exact mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hne) _
    _ = ∑ i : Fin n, y i := by
            rw [← Finset.sum_biUnion hdisj, hpart]

/-- Closed-interval overlap witness: for any `Monotone a` and any interior boundary index
`j : Fin M` with `j.1 + 1 < M`, the boundary point `a j.succ` lies in both closed intervals
`[a j.castSucc, a j.succ]` and `[a j'.castSucc, a j'.succ]` where `j' = ⟨j.1 + 1, hj⟩`. -/
theorem histBinClosedInterval_overlap_witness {M : ℕ} (a : Fin (M + 1) → ℝ)
    (ha : Monotone a) {j : Fin M} (hj : j.1 + 1 < M) :
    ∃ j' : Fin M, j ≠ j' ∧
      (a j.castSucc ≤ a j.succ ∧ a j.succ ≤ a j.succ) ∧
      (a j'.castSucc ≤ a j.succ ∧ a j.succ ≤ a j'.succ) := by
  let j' : Fin M := ⟨j.1 + 1, hj⟩
  have hcast : j'.castSucc = j.succ := Fin.ext rfl
  refine ⟨j', fun h ↦ by have hv : j.1 = j'.1 := congrArg Fin.val h; simp [j'] at hv,
    ⟨ha (Fin.castSucc_le_succ j), le_rfl⟩, ?_⟩
  rw [hcast]
  exact ⟨le_rfl, ha (Fin.castSucc_le_succ j')⟩

end HistogramBinning

/-! ### Isotonic regression -/

section IsotonicRegression

/-- Validity predicate for a monotone `M`-bin partition of `[0, 1]` with boundary points
`0 = a 0 ≤ a 1 ≤ ... ≤ a M = 1` and non-decreasing bin values `θ 0 ≤ ... ≤ θ (M - 1)`. -/
def IsMonotonePartition {M : ℕ} (a : Fin (M + 1) → ℝ) (θ : Fin M → ℝ) : Prop :=
  a 0 = 0 ∧ a (Fin.last M) = 1 ∧ Monotone a ∧ Monotone θ

/-- Definitional expansion of `IsMonotonePartition`. -/
theorem isMonotonePartition_def {M : ℕ} (a : Fin (M + 1) → ℝ) (θ : Fin M → ℝ) :
    IsMonotonePartition a θ ↔ a 0 = 0 ∧ a (Fin.last M) = 1 ∧ Monotone a ∧ Monotone θ := by
  exact Iff.rfl

@[simp, grind =] theorem isMonotonePartition_iff {M : ℕ} {a : Fin (M + 1) → ℝ}
    {θ : Fin M → ℝ} :
    IsMonotonePartition a θ ↔ a 0 = 0 ∧ a (Fin.last M) = 1 ∧ Monotone a ∧ Monotone θ := by
  exact Iff.rfl

/-- Isotonic regression calibration estimator on `n` calibration pairs `(p i, y i)`, defined
as the unit-weight isotonic least-squares projection `ProbabilityTheory.isotoneLSE`. -/
noncomputable def isotoneCalibrationEstimator {n : ℕ} (p y : Fin n → ℝ) : Fin n → ℝ :=
  ProbabilityTheory.isotoneLSE p (fun _ ↦ 1) y

/-- Definitional expansion of `isotoneCalibrationEstimator`. -/
theorem isotoneCalibrationEstimator_def {n : ℕ} (p y : Fin n → ℝ) :
    isotoneCalibrationEstimator p y = ProbabilityTheory.isotoneLSE p (fun _ ↦ 1) y := by rfl

@[simp, grind =] theorem isotoneCalibrationEstimator_apply {n : ℕ} (p y : Fin n → ℝ)
    (i : Fin n) :
    isotoneCalibrationEstimator p y i = ProbabilityTheory.isotoneLSE p (fun _ ↦ 1) y i := by rfl

/-- Monotonicity of `isotoneCalibrationEstimator p y` with respect to the uncalibrated scores `p`.
-/
theorem isotoneCalibrationEstimator_monotone {n : ℕ} (p y : Fin n → ℝ) :
    ∀ ⦃i k : Fin n⦄, p i ≤ p k →
      isotoneCalibrationEstimator p y i ≤ isotoneCalibrationEstimator p y k :=
  ProbabilityTheory.mem_isotoneCone_iff.mp
    (ProbabilityTheory.isotoneLSE_mem_isotoneCone p (fun _ ↦ 1) y)

/-- Global optimality of `isotoneCalibrationEstimator p y` over any function `f : ℝ → ℝ` that is
monotone on `[0, 1]` when `∀ i, p i ∈ [0, 1]`. -/
theorem isotoneCalibrationEstimator_sqLoss_le_of_monotoneOn {n : ℕ} (p y : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Icc (0 : ℝ) 1)) :
    ∑ i : Fin n, (isotoneCalibrationEstimator p y i - y i) ^ 2 ≤
      ∑ i : Fin n, (f (p i) - y i) ^ 2 := by
  have hcone : (fun i ↦ f (p i)) ∈ ProbabilityTheory.isotoneCone p := by
    rw [ProbabilityTheory.mem_isotoneCone_iff]
    intro i k hik
    exact hf (hp i) (hp k) hik
  have hmin := ProbabilityTheory.isMinOn_weightedSqLoss_isotoneLSE
    (x := p) (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) y hcone
  change ProbabilityTheory.weightedSqLoss (fun _ ↦ 1) y (isotoneCalibrationEstimator p y) ≤
    ProbabilityTheory.weightedSqLoss (fun _ ↦ 1) y (fun i ↦ f (p i)) at hmin
  rw [ProbabilityTheory.weightedSqLoss_def, ProbabilityTheory.weightedSqLoss_def] at hmin
  have h1 : (∑ i : Fin n, (isotoneCalibrationEstimator p y i - y i) ^ 2) =
      ∑ i : Fin n, (1 : ℝ) * (y i - isotoneCalibrationEstimator p y i) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ i : Fin n, (f (p i) - y i) ^ 2) =
      ∑ i : Fin n, (1 : ℝ) * (y i - f (p i)) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Global optimality of `isotoneCalibrationEstimator p y` over any globally monotone function
`f : ℝ → ℝ`. -/
theorem isotoneCalibrationEstimator_sqLoss_le_of_monotone {n : ℕ} (p y : Fin n → ℝ)
    {f : ℝ → ℝ} (hf : Monotone f) :
    ∑ i : Fin n, (isotoneCalibrationEstimator p y i - y i) ^ 2 ≤
      ∑ i : Fin n, (f (p i) - y i) ^ 2 := by
  have hcone : (fun i ↦ f (p i)) ∈ ProbabilityTheory.isotoneCone p := by
    rw [ProbabilityTheory.mem_isotoneCone_iff]
    intro i k hik
    exact hf hik
  have hmin := ProbabilityTheory.isMinOn_weightedSqLoss_isotoneLSE
    (x := p) (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) y hcone
  change ProbabilityTheory.weightedSqLoss (fun _ ↦ 1) y (isotoneCalibrationEstimator p y) ≤
    ProbabilityTheory.weightedSqLoss (fun _ ↦ 1) y (fun i ↦ f (p i)) at hmin
  rw [ProbabilityTheory.weightedSqLoss_def, ProbabilityTheory.weightedSqLoss_def] at hmin
  have h1 : (∑ i : Fin n, (isotoneCalibrationEstimator p y i - y i) ^ 2) =
      ∑ i : Fin n, (1 : ℝ) * (y i - isotoneCalibrationEstimator p y i) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ i : Fin n, (f (p i) - y i) ^ 2) =
      ∑ i : Fin n, (1 : ℝ) * (y i - f (p i)) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Any function `f : ℝ → ℝ` taking non-decreasing bin values `θ j` on a monotone partition
`0 = a 0 ≤ ... ≤ a M = 1` (`1 ≤ M`) is monotone on `[0, 1]`. -/
theorem monotoneOn_Icc_of_isMonotonePartition {M : ℕ} (hM : 1 ≤ M)
    {a : Fin (M + 1) → ℝ} {θ : Fin M → ℝ} (hpart : IsMonotonePartition a θ)
    {f : ℝ → ℝ}
    (hf : ∀ (j : Fin M) (x : ℝ), histHalfOpenBinMem a j x → f x = θ j) :
    MonotoneOn f (Set.Icc (0 : ℝ) 1) := by
  rcases hpart with ⟨ha0, haM, ha_mono, hθ_mono⟩
  intro x hx y hy hxy
  obtain ⟨jx, hjx⟩ := exists_histHalfOpenBinMem hM ha_mono (ha0 ▸ hx.1) (haM ▸ hx.2)
  obtain ⟨jy, hjy⟩ := exists_histHalfOpenBinMem hM ha_mono (ha0 ▸ hy.1) (haM ▸ hy.2)
  rw [hf jx x hjx, hf jy y hjy]
  refine hθ_mono ?_
  by_contra hlt; push Not at hlt
  have hjy' : jy.1 + 1 < M := Nat.lt_of_le_of_lt hlt jx.2
  rw [histHalfOpenBinMem_iff] at hjy hjx
  split_ifs at hjy
  have ha_le : a jy.succ ≤ a jx.castSucc :=
    ha_mono (Fin.le_def.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; omega))
  linarith

/-- Global optimality of `isotoneCalibrationEstimator p y` over all monotone `M`-bin partition
evaluators (`M ≥ 1`, `IsMonotonePartition a θ`) when `∀ i, p i ∈ [0, 1]`. -/
theorem isotoneCalibrationEstimator_sqLoss_le {n M : ℕ} (hM : 1 ≤ M)
    (p y : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (a : Fin (M + 1) → ℝ) (θ : Fin M → ℝ) (hpart : IsMonotonePartition a θ)
    (f : ℝ → ℝ)
    (hf : ∀ (j : Fin M) (x : ℝ), histHalfOpenBinMem a j x → f x = θ j) :
    ∑ i : Fin n, (isotoneCalibrationEstimator p y i - y i) ^ 2 ≤
      ∑ i : Fin n, (f (p i) - y i) ^ 2 :=
  isotoneCalibrationEstimator_sqLoss_le_of_monotoneOn p y hp
    (monotoneOn_Icc_of_isMonotonePartition hM hpart hf)

/-- Realization of `isotoneCalibrationEstimator p y` by a finite monotone partition: when `0 < n`
and `∀ i, p i ∈ [0, 1]`, there exist `M ≥ 1`, `a : Fin (M + 1) → ℝ`, `θ : Fin M → ℝ`, and a
piecewise constant evaluator `f : ℝ → ℝ` satisfying `IsMonotonePartition a θ` and
`∀ i, f (p i) = isotoneCalibrationEstimator p y i`. -/
theorem exists_monotonePartition_realizing_isotoneLSE {n : ℕ} (hn : 0 < n)
    (p y : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (M : ℕ), 1 ≤ M ∧ ∃ (a : Fin (M + 1) → ℝ) (θ : Fin M → ℝ) (f : ℝ → ℝ),
      IsMonotonePartition a θ ∧
      (∀ (j : Fin M) (x : ℝ), histHalfOpenBinMem a j x → f x = θ j) ∧
      (∀ i : Fin n, f (p i) = isotoneCalibrationEstimator p y i) := by
  classical
  let g := isotoneCalibrationEstimator p y
  let S : Finset ℝ := Finset.univ.image p
  have hSne : S.Nonempty := ⟨p ⟨0, hn⟩, Finset.mem_image_of_mem p (Finset.mem_univ _)⟩
  let M : ℕ := S.card
  have hM : 1 ≤ M := Finset.card_pos.mpr hSne
  let L : List ℝ := S.sort (· ≤ ·)
  have hL_len : L.length = M := Finset.length_sort _
  have hL_pair : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hL_nodup : L.Nodup := Finset.sort_nodup S (· ≤ ·)
  let q : Fin M → ℝ := fun j ↦ L[j.1]'(hL_len.symm ▸ j.2)
  have hq_strict : StrictMono q := fun j₁ j₂ hlt ↦ lt_of_le_of_ne
    (List.pairwise_iff_getElem.mp hL_pair j₁.1 j₂.1 _ _ hlt)
    (fun heq ↦ absurd (Fin.ext ((hL_nodup.getElem_inj_iff).mp heq)) hlt.ne)
  have hq_mem_S : ∀ j : Fin M, q j ∈ S := fun j ↦
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hq_mem_Icc : ∀ j : Fin M, q j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hq_mem_S j)
    exact hi ▸ hp i
  let idxOf : Fin M → Fin n := fun j ↦ (Finset.mem_image.mp (hq_mem_S j)).choose
  have hidxOf : ∀ j : Fin M, p (idxOf j) = q j := fun j ↦
    (Finset.mem_image.mp (hq_mem_S j)).choose_spec.2
  let θ : Fin M → ℝ := fun j ↦ g (idxOf j)
  have hθ_mono : Monotone θ := fun j₁ j₂ hj ↦
    isotoneCalibrationEstimator_monotone p y
      (by rw [hidxOf j₁, hidxOf j₂]; exact hq_strict.monotone hj)
  let a : Fin (M + 1) → ℝ := fun t ↦
    if t.1 = 0 then 0 else if h : t.1 < M then q ⟨t.1, h⟩ else 1
  have ha0 : a 0 = 0 := by simp [a]
  have haM : a (Fin.last M) = 1 := by
    have hne0 : (Fin.last M : Fin (M + 1)).1 ≠ 0 := by simp; omega
    have hnlt : ¬ ((Fin.last M : Fin (M + 1)).1 < M) := by simp
    simp only [a, hne0, ↓reduceIte, hnlt, ↓reduceDIte]
  have ha_mono : Monotone a := by
    intro t₁ t₂ ht
    dsimp only [a]
    by_cases ht₁0 : t₁.1 = 0
    · simp only [ht₁0, ↓reduceIte]
      split_ifs with ht₂0 ht₂M
      · exact le_rfl
      · exact (hq_mem_Icc _).1
      · exact zero_le_one
    · have ht₂0 : t₂.1 ≠ 0 := fun h ↦ ht₁0 (Nat.eq_zero_of_le_zero (h ▸ ht))
      simp only [ht₁0, ht₂0, ↓reduceIte]
      by_cases ht₁M : t₁.1 < M <;> by_cases ht₂M : t₂.1 < M
      · simp only [ht₁M, ht₂M, ↓reduceDIte]
        exact hq_strict.monotone ht
      · simp only [ht₁M, ht₂M, ↓reduceDIte]
        exact (hq_mem_Icc _).2
      · exfalso
        exact ht₁M (Nat.lt_of_le_of_lt ht ht₂M)
      · simp only [ht₁M, ht₂M, ↓reduceDIte]
        exact le_rfl
  have hpart : IsMonotonePartition a θ := ⟨ha0, haM, ha_mono, hθ_mono⟩
  let f : ℝ → ℝ := histBinEval a θ
  refine ⟨M, hM, a, θ, f, hpart, fun j x hx ↦ histBinEval_eq_of_mem ha_mono θ hx, fun i ↦ ?_⟩
  have hp_mem_L : p i ∈ L :=
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem p (Finset.mem_univ i))
  obtain ⟨k, hk_len, hk_eq⟩ := List.mem_iff_getElem.mp hp_mem_L
  let j : Fin M := ⟨k, hL_len ▸ hk_len⟩
  have hqj : q j = p i := hk_eq
  have hbin : histHalfOpenBinMem a j (p i) := by
    rw [histHalfOpenBinMem_iff, ← hqj]
    refine ⟨?_, ?_⟩
    · dsimp only [a]
      by_cases hj0 : (j.castSucc).1 = 0
      · simp only [hj0, ↓reduceIte]; exact (hq_mem_Icc j).1
      · have hjM : (j.castSucc).1 < M := j.2
        simp only [hj0, ↓reduceIte, hjM, ↓reduceDIte]
        exact le_rfl
    · split_ifs with hj1
      · have hne0 : (j.succ).1 ≠ 0 := by simp
        have hjM : (j.succ).1 < M := hj1
        have ha_succ : a j.succ = q ⟨j.1 + 1, hj1⟩ := by
          dsimp only [a]; simp only [hne0, ↓reduceIte, hjM, ↓reduceDIte]; rfl
        rw [ha_succ]
        exact hq_strict (Nat.lt_succ_self j.1)
      · have hne0 : (j.succ).1 ≠ 0 := by simp
        have hnlt : ¬ ((j.succ).1 < M) := hj1
        have ha_succ : a j.succ = 1 := by
          dsimp only [a]; simp only [hne0, ↓reduceIte, hnlt, ↓reduceDIte]
        rw [ha_succ]
        exact (hq_mem_Icc j).2
  change histBinEval a θ (p i) = g i
  rw [histBinEval_eq_of_mem ha_mono θ hbin]
  dsimp only [θ]
  exact le_antisymm
    (isotoneCalibrationEstimator_monotone p y (by rw [hidxOf j, hqj]))
    (isotoneCalibrationEstimator_monotone p y (by rw [hidxOf j, hqj]))

/-- Whenever all calibration labels `y i` lie in `[0, 1]`, the isotonic calibration estimator
`isotoneCalibrationEstimator p y i` also lies in `[0, 1]`. -/
theorem isotoneCalibrationEstimator_mem_Icc {n : ℕ} (p y : Fin n → ℝ)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    isotoneCalibrationEstimator p y i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [isotoneCalibrationEstimator_apply, ProbabilityTheory.isotoneLSE_apply]
  have hw : ∀ _ : Fin n, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hlo : (-1 : ℝ) ≤ ProbabilityTheory.antitoneLSE p (fun _ ↦ 1) (-y) i :=
    ProbabilityTheory.le_antitoneLSE_of_forall_le hw (fun k ↦ by simp [(hy k).2]) i
  have hhi : ProbabilityTheory.antitoneLSE p (fun _ ↦ 1) (-y) i ≤ 0 :=
    ProbabilityTheory.antitoneLSE_le_of_forall_le hw (fun k ↦ by simp [(hy k).1]) i
  exact ⟨by linarith, by linarith⟩

end IsotonicRegression

/-! ### Temperature scaling -/

section TemperatureScaling

/-- Binary temperature-scaled calibrated probability `Real.sigmoid (z / T)`. -/
noncomputable def tempScaledBinaryProb (z T : ℝ) : ℝ := Real.sigmoid (z / T)

/-- Definitional expansion of `tempScaledBinaryProb`. -/
theorem tempScaledBinaryProb_def (z T : ℝ) :
    tempScaledBinaryProb z T = Real.sigmoid (z / T) := by rfl

@[simp, grind =] theorem tempScaledBinaryProb_apply (z T : ℝ) :
    tempScaledBinaryProb z T = Real.sigmoid (z / T) := by rfl

/-- For any positive temperature `0 < T`, `z ↦ tempScaledBinaryProb z T` is strictly monotone. -/
theorem tempScaledBinaryProb_strictMono {T : ℝ} (hT : 0 < T) :
    StrictMono (fun z : ℝ ↦ tempScaledBinaryProb z T) := by
  exact fun _ _ hz ↦ Real.sigmoid_strictMono (div_lt_div_of_pos_right hz hT)

/-- Multi-class temperature-scaled softmax probability for class `k : Fin K`, defined via
`Finset.softmax`. -/
noncomputable def tempScaledSoftmax {K : ℕ} (z : Fin K → ℝ) (T : ℝ) (k : Fin K) : ℝ :=
  (Finset.univ : Finset (Fin K)).softmax (fun j ↦ z j / T) k

/-- Definitional expansion of `tempScaledSoftmax`. -/
theorem tempScaledSoftmax_def {K : ℕ} (z : Fin K → ℝ) (T : ℝ) (k : Fin K) :
    tempScaledSoftmax z T k = (Finset.univ : Finset (Fin K)).softmax (fun j ↦ z j / T) k := by
  rfl

@[simp, grind =] theorem tempScaledSoftmax_apply {K : ℕ} (z : Fin K → ℝ) (T : ℝ) (k : Fin K) :
    tempScaledSoftmax z T k = Real.exp (z k / T) / ∑ j : Fin K, Real.exp (z j / T) := by
  exact Finset.softmax_apply _ _ k

/-- For any positive temperature `0 < T`, `tempScaledSoftmax z T` preserves the order of logits
and therefore preserves the top-1 argmax class. -/
theorem tempScaledSoftmax_le_iff {K : ℕ} (z : Fin K → ℝ) {T : ℝ} (hT : 0 < T) (j k : Fin K) :
    tempScaledSoftmax z T j ≤ tempScaledSoftmax z T k ↔ z j ≤ z k := by
  have hS : 0 < ∑ i : Fin K, Real.exp (z i / T) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
  rw [tempScaledSoftmax_apply, tempScaledSoftmax_apply, div_le_div_iff_of_pos_right hS,
    Real.exp_le_exp, div_le_div_iff_of_pos_right hT]

/-- For any positive temperature `0 < T`, `tempScaledSoftmax z T` preserves strict order of
logits. -/
theorem tempScaledSoftmax_lt_iff {K : ℕ} (z : Fin K → ℝ) {T : ℝ} (hT : 0 < T) (j k : Fin K) :
    tempScaledSoftmax z T j < tempScaledSoftmax z T k ↔ z j < z k := by
  have hS : 0 < ∑ i : Fin K, Real.exp (z i / T) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
  rw [tempScaledSoftmax_apply, tempScaledSoftmax_apply, div_lt_div_iff_of_pos_right hS,
    Real.exp_lt_exp, div_lt_div_iff_of_pos_right hT]

/-- Top-1 argmax class invariance under positive temperature scaling `0 < T`. -/
theorem tempScaledSoftmax_argmax_iff {K : ℕ} (z : Fin K → ℝ) {T : ℝ} (hT : 0 < T)
    (kStar : Fin K) :
    (∀ j : Fin K, tempScaledSoftmax z T j ≤ tempScaledSoftmax z T kStar) ↔
      ∀ j : Fin K, z j ≤ z kStar :=
  forall_congr' fun j ↦ tempScaledSoftmax_le_iff z hT j kStar

/-- Binary negative log-likelihood (NLL) over `n` calibration pairs `(z i, y i)` at temperature
`T`. -/
noncomputable def binaryNLL {n : ℕ} (z y : Fin n → ℝ) (T : ℝ) : ℝ :=
  -∑ i : Fin n,
    (y i * Real.log (tempScaledBinaryProb (z i) T) +
      (1 - y i) * Real.log (1 - tempScaledBinaryProb (z i) T))

/-- Definitional expansion of `binaryNLL`. -/
theorem binaryNLL_def {n : ℕ} (z y : Fin n → ℝ) (T : ℝ) :
    binaryNLL z y T =
      -∑ i : Fin n,
        (y i * Real.log (tempScaledBinaryProb (z i) T) +
          (1 - y i) * Real.log (1 - tempScaledBinaryProb (z i) T)) := by rfl

/-- Multi-class negative log-likelihood (NLL) over `n` calibration pairs `(z i, y i)` at
temperature `T`. -/
noncomputable def multiclassNLL {n K : ℕ} (z : Fin n → Fin K → ℝ) (y : Fin n → Fin K)
    (T : ℝ) : ℝ :=
  -∑ i : Fin n, Real.log (tempScaledSoftmax (z i) T (y i))

/-- Definitional expansion of `multiclassNLL`. -/
theorem multiclassNLL_def {n K : ℕ} (z : Fin n → Fin K → ℝ) (y : Fin n → Fin K) (T : ℝ) :
    multiclassNLL z y T = -∑ i : Fin n, Real.log (tempScaledSoftmax (z i) T (y i)) := by rfl

private lemma binaryNLL_term_eq (y η : ℝ) :
    -(y * Real.log (Real.sigmoid η) + (1 - y) * Real.log (1 - Real.sigmoid η)) =
      Real.log (1 + Real.exp η) - y * η := by
  have h1pe : 0 < 1 + Real.exp η := by positivity
  have h1 : 1 - Real.sigmoid η = (1 + Real.exp η)⁻¹ := by
    rw [← Real.sigmoid_neg, Real.sigmoid_def, neg_neg]
  have h2 : Real.sigmoid η = Real.exp η / (1 + Real.exp η) := by
    rw [Real.sigmoid_def, Real.exp_neg]
    field_simp
    ring
  rw [h1, h2, Real.log_inv, Real.log_div (Real.exp_ne_zero η) h1pe.ne', Real.log_exp]
  ring

/-- Log-partition representation of `binaryNLL` for temperature `T`. -/
theorem binaryNLL_eq_sum_log_one_add_exp_sub {n : ℕ} (z y : Fin n → ℝ) (T : ℝ) :
    binaryNLL z y T =
      ∑ i : Fin n, (Real.log (1 + Real.exp (z i / T)) - y i * (z i / T)) := by
  rw [binaryNLL_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tempScaledBinaryProb_apply, binaryNLL_term_eq]

private lemma convexOn_univ_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, ConvexOn ℝ Set.univ (g i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) (convex_univ (E := ℝ))
  | insert i t hi ih =>
    have heq : (fun x ↦ ∑ j ∈ insert i t, g j x) = g i + fun x ↦ ∑ j ∈ t, g j x := by
      ext x
      simp [Finset.sum_insert hi]
    rw [heq]
    exact (hg i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Global convexity of the binary NLL in inverse temperature `β = T⁻¹` on `Set.univ`. -/
theorem convexOn_binaryNLL_invTemp {n : ℕ} (z y : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (fun β : ℝ ↦ binaryNLL z y β⁻¹) := by
  let g : Fin n → ℝ → ℝ := fun i β ↦
    (Finset.univ : Finset (Fin 2)).logSumExp ![0, β * z i] + -(y i * z i) * β
  have heq : (fun β : ℝ ↦ binaryNLL z y β⁻¹) = fun β ↦ ∑ i : Fin n, g i β := by
    ext β
    rw [binaryNLL_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tempScaledBinaryProb_apply, div_inv_eq_mul, mul_comm (z i) β, binaryNLL_term_eq]
    dsimp only [g]
    rw [Finset.logSumExp_def, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.exp_zero]
    ring
  rw [heq]
  refine convexOn_univ_finset_sum Finset.univ g fun i _ ↦ ?_
  let L : ℝ →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.pi ![0, z i • LinearMap.id]
  have hL : ∀ β : ℝ, L β = ![0, β * z i] := fun β ↦ by
    ext k
    fin_cases k <;> simp [L, mul_comm]
  have hlse :
      ConvexOn ℝ Set.univ
        (fun β : ℝ ↦ (Finset.univ : Finset (Fin 2)).logSumExp ![0, β * z i]) := by
    have hcomp :=
      (Finset.convexOn_univ_logSumExp (Finset.univ_nonempty (α := Fin 2))).comp_linearMap L
    simpa only [Set.preimage_univ, Function.comp_def, hL] using hcomp
  exact hlse.add ((LinearMap.mul ℝ ℝ (-(y i * z i))).convexOn convex_univ)

/-- Global convexity of the multi-class NLL in inverse temperature `β = T⁻¹` on `Set.univ`. -/
theorem convexOn_multiclassNLL_invTemp {n K : ℕ} (z : Fin n → Fin K → ℝ)
    (y : Fin n → Fin K) :
    ConvexOn ℝ Set.univ (fun β : ℝ ↦ multiclassNLL z y β⁻¹) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [multiclassNLL_def, Finset.univ_eq_empty, Finset.sum_empty, neg_zero]
    exact convexOn_const 0 convex_univ
  · have hKne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨y ⟨0, hn⟩, Finset.mem_univ _⟩
    let g : Fin n → ℝ → ℝ := fun i β ↦
      (Finset.univ : Finset (Fin K)).logSumExp (fun j ↦ β * z i j) + (-z i (y i)) * β
    have heq : (fun β : ℝ ↦ multiclassNLL z y β⁻¹) = fun β ↦ ∑ i : Fin n, g i β := by
      ext β
      rw [multiclassNLL_def, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [tempScaledSoftmax_apply]
      have hS : 0 < ∑ j : Fin K, Real.exp (z i j / β⁻¹) :=
        Finset.sum_pos (fun j _ ↦ Real.exp_pos _) hKne
      rw [Real.log_div (Real.exp_ne_zero _) hS.ne', Real.log_exp]
      dsimp only [g]
      rw [Finset.logSumExp_def]
      simp only [div_inv_eq_mul, mul_comm _ β]
      ring
    rw [heq]
    refine convexOn_univ_finset_sum Finset.univ g fun i _ ↦ ?_
    let L : ℝ →ₗ[ℝ] (Fin K → ℝ) := LinearMap.pi fun j ↦ z i j • LinearMap.id
    have hL : ∀ β : ℝ, L β = fun j ↦ β * z i j := fun β ↦ by
      ext j
      simp [L, mul_comm]
    have hlse :
        ConvexOn ℝ Set.univ
          (fun β : ℝ ↦ (Finset.univ : Finset (Fin K)).logSumExp (fun j ↦ β * z i j)) := by
      have hcomp := (Finset.convexOn_univ_logSumExp hKne).comp_linearMap L
      simpa only [Set.preimage_univ, Function.comp_def, hL] using hcomp
    exact hlse.add ((LinearMap.mul ℝ ℝ (-z i (y i))).convexOn convex_univ)

/-- High-temperature limit for binary temperature scaling: as `T → ∞`, the calibrated
probability converges to `1 / 2`. -/
theorem tendsto_tempScaledBinaryProb_atTop (z : ℝ) :
    Filter.Tendsto (fun T : ℝ ↦ tempScaledBinaryProb z T) Filter.atTop (nhds (1 / 2)) := by
  have hinv : Filter.Tendsto (fun T : ℝ ↦ T⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
  have hdiv : Filter.Tendsto (fun T : ℝ ↦ z / T) Filter.atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hinv
  have hneg : Filter.Tendsto (fun T : ℝ ↦ -(z / T)) Filter.atTop (nhds 0) := by
    simpa only [neg_zero] using hdiv.neg
  have hexp : Filter.Tendsto (fun T : ℝ ↦ 1 + Real.exp (-(z / T))) Filter.atTop (nhds 2) := by
    have h1 := (Filter.Tendsto.comp Real.continuous_exp.continuousAt.tendsto hneg).const_add 1
    simpa only [Real.exp_zero, one_add_one_eq_two, Function.comp_def] using h1
  simpa only [tempScaledBinaryProb_apply, Real.sigmoid_def, one_div] using
    hexp.inv₀ two_ne_zero

/-- High-temperature limit for multi-class temperature scaling: as `T → ∞`, the calibrated
softmax probability for each class converges to the uniform distribution `(K : ℝ)⁻¹`. -/
theorem tendsto_tempScaledSoftmax_atTop {K : ℕ} (hK : 0 < K) (z : Fin K → ℝ) (k : Fin K) :
    Filter.Tendsto (fun T : ℝ ↦ tempScaledSoftmax z T k) Filter.atTop (nhds ((K : ℝ)⁻¹)) := by
  have hinv : Filter.Tendsto (fun T : ℝ ↦ T⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
  have hexp : ∀ j : Fin K,
      Filter.Tendsto (fun T : ℝ ↦ Real.exp (z j / T)) Filter.atTop (nhds 1) := fun j ↦ by
    have hdiv : Filter.Tendsto (fun T : ℝ ↦ z j / T) Filter.atTop (nhds 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hinv
    simpa only [Real.exp_zero, Function.comp_def] using
      Filter.Tendsto.comp Real.continuous_exp.continuousAt.tendsto hdiv
  have hsum : Filter.Tendsto (fun T : ℝ ↦ ∑ j : Fin K, Real.exp (z j / T)) Filter.atTop
      (nhds (K : ℝ)) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
      tendsto_finsetSum Finset.univ fun j _ ↦ hexp j
  have hdiv : Filter.Tendsto
      (fun T : ℝ ↦ Real.exp (z k / T) / ∑ j : Fin K, Real.exp (z j / T)) Filter.atTop
      (nhds (1 / (K : ℝ))) :=
    (hexp k).div hsum (Nat.cast_ne_zero.mpr hK.ne')
  simpa only [tempScaledSoftmax_apply, one_div] using hdiv

/-- Zero-temperature limit for binary temperature scaling with positive logit `0 < z`: as
`T → 0⁺`, `tempScaledBinaryProb z T → 1`. -/
theorem tendsto_tempScaledBinaryProb_nhdsGT_zero_of_pos {z : ℝ} (hz : 0 < z) :
    Filter.Tendsto (fun T : ℝ ↦ tempScaledBinaryProb z T)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hdiv : Filter.Tendsto (fun T : ℝ ↦ z / T) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hz
  exact Real.tendsto_sigmoid_atTop.comp hdiv

/-- Zero-temperature limit for binary temperature scaling with negative logit `z < 0`: as
`T → 0⁺`, `tempScaledBinaryProb z T → 0`. -/
theorem tendsto_tempScaledBinaryProb_nhdsGT_zero_of_neg {z : ℝ} (hz : z < 0) :
    Filter.Tendsto (fun T : ℝ ↦ tempScaledBinaryProb z T)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hdiv : Filter.Tendsto (fun T : ℝ ↦ z / T) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hz
  exact Real.tendsto_sigmoid_atBot.comp hdiv

/-- Zero-temperature limit for multi-class temperature scaling at a strict argmax class `kStar`:
as `T → 0⁺`, `tempScaledSoftmax z T kStar → 1`. -/
theorem tendsto_tempScaledSoftmax_nhdsGT_zero_argmax {K : ℕ} (z : Fin K → ℝ)
    (kStar : Fin K) (hk : ∀ j : Fin K, j ≠ kStar → z j < z kStar) :
    Filter.Tendsto (fun T : ℝ ↦ tempScaledSoftmax z T kStar)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hrewrite : (fun T : ℝ ↦ tempScaledSoftmax z T kStar) =
      fun T : ℝ ↦ (1 + ∑ j ∈ Finset.univ.erase kStar, Real.exp ((z j - z kStar) / T))⁻¹ := by
    ext T
    rw [tempScaledSoftmax_apply]
    have hsplit : ∑ j : Fin K, Real.exp (z j / T) =
        Real.exp (z kStar / T) + ∑ j ∈ Finset.univ.erase kStar, Real.exp (z j / T) := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ Real.exp (z j / T)) (Finset.mem_univ kStar)]
    have hfact : Real.exp (z kStar / T) *
        (1 + ∑ j ∈ Finset.univ.erase kStar, Real.exp ((z j - z kStar) / T)) =
        ∑ j : Fin K, Real.exp (z j / T) := by
      rw [hsplit, mul_add, mul_one, Finset.mul_sum]
      refine congrArg (Real.exp (z kStar / T) + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← hfact, div_mul_cancel_left₀ (Real.exp_ne_zero _)]
  rw [hrewrite]
  have hzero : ∀ j ∈ Finset.univ.erase kStar,
      Filter.Tendsto (fun T : ℝ ↦ Real.exp ((z j - z kStar) / T))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := fun j hj ↦ by
    have hneg : z j - z kStar < 0 := sub_neg.mpr (hk j (Finset.ne_of_mem_erase hj))
    have hdiv : Filter.Tendsto (fun T : ℝ ↦ (z j - z kStar) / T)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
      simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hneg
    exact Real.tendsto_exp_atBot.comp hdiv
  have hsum : Filter.Tendsto
      (fun T : ℝ ↦ 1 + ∑ j ∈ Finset.univ.erase kStar, Real.exp ((z j - z kStar) / T))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa only [Finset.sum_const_zero, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_finsetSum _ hzero)
  simpa only [inv_one] using hsum.inv₀ one_ne_zero

/-- Zero-temperature limit for multi-class temperature scaling at any non-argmax class `k`
(`z k < z kStar`): as `T → 0⁺`, `tempScaledSoftmax z T k → 0`. -/
theorem tendsto_tempScaledSoftmax_nhdsGT_zero_non_argmax {K : ℕ} (z : Fin K → ℝ)
    (k kStar : Fin K) (hk : z k < z kStar) :
    Filter.Tendsto (fun T : ℝ ↦ tempScaledSoftmax z T k)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hneg : z k - z kStar < 0 := sub_neg.mpr hk
  have hdiv : Filter.Tendsto (fun T : ℝ ↦ (z k - z kStar) / T)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hneg
  have hexp : Filter.Tendsto (fun T : ℝ ↦ Real.exp ((z k - z kStar) / T))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    Real.tendsto_exp_atBot.comp hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp (fun T ↦ ?_) (fun T ↦ ?_)
  · rw [tempScaledSoftmax_apply]
    exact div_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)
  · rw [tempScaledSoftmax_apply]
    have hle : Real.exp (z kStar / T) ≤ ∑ j : Fin K, Real.exp (z j / T) :=
      Finset.single_le_sum (fun j _ ↦ Real.exp_nonneg (z j / T)) (Finset.mem_univ kStar)
    calc Real.exp (z k / T) / ∑ j : Fin K, Real.exp (z j / T)
        ≤ Real.exp (z k / T) / Real.exp (z kStar / T) :=
          div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.exp_pos _) hle
      _ = Real.exp ((z k - z kStar) / T) := by
          rw [← Real.exp_sub]; congr 1; ring

end TemperatureScaling

end Papers.arxiv_2412_04166
