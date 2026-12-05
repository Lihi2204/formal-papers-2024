module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Pham, Hoang Ta, Hoa T. Vu,
   "Constructing Decision Trees from Data Streams", arXiv:2403.19867,
   https://arxiv.org/abs/2403.19867. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Decision Tree Splits in Data Streams

This module formalizes the core mathematical problem definitions from Section 1 of
"Constructing Decision Trees from Data Streams" (`arXiv:2403.19867`, `main.tex` lines 69–109,
192–225, 257–264, 295–314):

- Regression split means (`regMeanLeft`, `regMeanRight`), left/right squared errors
  (`regErrLeft`, `regErrRight`), mean squared error loss (`regLoss`), and optimal regression loss
  (`regOpt`).
- Numerical classification counts (`classCount`, `classCountLeft`, `classCountRight`), left/right
  misclassification counts (`classErrLeft`, `classErrRight`), misclassification rate (`classLoss`),
  and optimal misclassification rate (`classOpt`).
- Categorical classification misclassification rate (`catClassLoss`) and optimal partition loss
  (`catClassOpt`).
- Multi-attribute optimal split reduction (`multiAttrBestSplit`).
- General set/family mean (`setMean`) and sum of squared deviations (`sumSqDev`) for the
  monotonicity lemma (`lem:monotonicity`).
-/

public section

namespace Papers.arxiv_2403_19867

open Finset

/-! ### Range counts and distinct observations -/

/-- Number of observations `x i` falling in a finite subset `R ⊆ ℕ` (`f_R`, `main.tex:311`). -/
def subsetCount {m : ℕ} (x : Fin m → ℕ) (R : Finset ℕ) : ℕ :=
  #{i : Fin m | x i ∈ R}

/-- Number of observations `x i` falling in the closed interval `[a, b]`
(`f_{[a, b]}`, `main.tex:297`). -/
def rangeCount {m : ℕ} (x : Fin m → ℕ) (a b : ℕ) : ℕ :=
  #{i : Fin m | a ≤ x i ∧ x i ≤ b}

/-- Number of observations `x i` falling in the half-open interval `(a, b]`. -/
def iocCount {m : ℕ} (x : Fin m → ℕ) (a b : ℕ) : ℕ :=
  #{i : Fin m | a < x i ∧ x i ≤ b}

/-- Number of distinct observation values `D = |{x_1, ..., x_m}|` (`main.tex:86`). -/
def distinctCount {m : ℕ} (x : Fin m → ℕ) : ℕ :=
  (Finset.univ.image x).card

/-- Characterization of `subsetCount` as a filtered cardinality. -/
theorem subsetCount_eq_card {m : ℕ} (x : Fin m → ℕ) (R : Finset ℕ) :
    subsetCount x R = #{i : Fin m | x i ∈ R} := by rfl

/-- Characterization of `rangeCount` as a filtered cardinality. -/
theorem rangeCount_eq_card {m : ℕ} (x : Fin m → ℕ) (a b : ℕ) :
    rangeCount x a b = #{i : Fin m | a ≤ x i ∧ x i ≤ b} := by rfl

/-- Characterization of `iocCount` as a filtered cardinality. -/
theorem iocCount_eq_card {m : ℕ} (x : Fin m → ℕ) (a b : ℕ) :
    iocCount x a b = #{i : Fin m | a < x i ∧ x i ≤ b} := by rfl

/-- Characterization of `distinctCount` as the cardinality of the image finset. -/
theorem distinctCount_eq_card_image {m : ℕ} (x : Fin m → ℕ) :
    distinctCount x = (Finset.univ.image x).card := by rfl

/-- The subset count never exceeds the total stream length `m`. -/
theorem subsetCount_le {m : ℕ} (x : Fin m → ℕ) (R : Finset ℕ) :
    subsetCount x R ≤ m := by
  simpa only [subsetCount, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun i => x i ∈ R)

/-- Closed interval count equals subset count on `Finset.Icc a b`. -/
theorem rangeCount_eq_subsetCount {m : ℕ} (x : Fin m → ℕ) (a b : ℕ) :
    rangeCount x a b = subsetCount x (Finset.Icc a b) := by
  simp only [rangeCount, subsetCount, Finset.mem_Icc]

/-- Closed interval count never exceeds `m`. -/
theorem rangeCount_le {m : ℕ} (x : Fin m → ℕ) (a b : ℕ) :
    rangeCount x a b ≤ m := by
  rw [rangeCount_eq_subsetCount]
  exact subsetCount_le x _

/-- Half-open count on `(a, b]` equals closed interval count on `[a + 1, b]`. -/
theorem iocCount_eq_rangeCount {m : ℕ} (x : Fin m → ℕ) (a b : ℕ) :
    iocCount x a b = rangeCount x (a + 1) b := by
  simp only [iocCount, rangeCount]
  rfl

/-- Half-open interval count never exceeds `m`. -/
theorem iocCount_le {m : ℕ} (x : Fin m → ℕ) (a b : ℕ) :
    iocCount x a b ≤ m := by
  rw [iocCount_eq_rangeCount]
  exact rangeCount_le x _ _

/-- Closed interval count is monotone in its right endpoint. -/
theorem rangeCount_mono_right {m : ℕ} (x : Fin m → ℕ) {a b₁ b₂ : ℕ} (h : b₁ ≤ b₂) :
    rangeCount x a b₁ ≤ rangeCount x a b₂ := by
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨hi.1, hi.2.trans h⟩

/-- Half-open interval count is antitone in its left endpoint. -/
theorem iocCount_mono_left {m : ℕ} (x : Fin m → ℕ) {a₁ a₂ b : ℕ} (h : a₁ ≤ a₂) :
    iocCount x a₂ b ≤ iocCount x a₁ b := by
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨lt_of_le_of_lt h hi.1, hi.2⟩

/-- Splitting `[a, c]` at `b ∈ [a, c]` partitions the interval count into `[a, b]` and
`[b + 1, c]`. -/
theorem rangeCount_eq_sum_disjoint {m : ℕ} (x : Fin m → ℕ) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    rangeCount x a c = rangeCount x a b + rangeCount x (b + 1) c := by
  unfold rangeCount
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega

/-- Number of distinct observations in `[1, N]` is at most `N`. -/
theorem distinctCount_le_card {m N : ℕ} (x : Fin m → ℕ) (hx : ∀ i, 1 ≤ x i ∧ x i ≤ N) :
    distinctCount x ≤ N := by
  have hsub : Finset.univ.image x ⊆ Finset.Icc 1 N := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
    exact Finset.mem_Icc.mpr (hx i)
  exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])

/-- Number of distinct observations never exceeds `m`. -/
theorem distinctCount_le_m {m : ℕ} (x : Fin m → ℕ) :
    distinctCount x ≤ m := by
  simpa only [distinctCount, Finset.card_univ, Fintype.card_fin] using
    Finset.card_image_le (f := x) (s := Finset.univ)

/-! ### Sum of squared deviations about the mean -/

/-- Arithmetic mean of a real-valued family `z` over a finite index set `s` (`μ(S)` in
`main.tex:373`). Evaluates to `0` when `s = ∅`. -/
noncomputable def setMean {ι : Type*} (s : Finset ι) (z : ι → ℝ) : ℝ :=
  (∑ i ∈ s, z i) / (s.card : ℝ)

/-- Sum of squared deviations from the mean (`g(S) = ∑_{i ∈ s} (z_i - μ(S))^2`,
`main.tex:375`). -/
noncomputable def sumSqDev {ι : Type*} (s : Finset ι) (z : ι → ℝ) : ℝ :=
  ∑ i ∈ s, (z i - setMean s z) ^ 2

/-- Expression for `setMean` as sum divided by cardinality. -/
theorem setMean_eq_div {ι : Type*} (s : Finset ι) (z : ι → ℝ) :
    setMean s z = (∑ i ∈ s, z i) / (s.card : ℝ) := by rfl

/-- Expression for `sumSqDev` as a sum of squared deviations from `setMean`. -/
theorem sumSqDev_eq_sum {ι : Type*} (s : Finset ι) (z : ι → ℝ) :
    sumSqDev s z = ∑ i ∈ s, (z i - setMean s z) ^ 2 := by rfl

/-- The mean of the empty index set is `0`. -/
@[simp] theorem setMean_empty {ι : Type*} (z : ι → ℝ) :
    setMean (∅ : Finset ι) z = 0 := by
  simp [setMean]

/-- The sum of squared deviations over the empty index set is `0`. -/
@[simp] theorem sumSqDev_empty {ι : Type*} (z : ι → ℝ) :
    sumSqDev (∅ : Finset ι) z = 0 := by
  simp [sumSqDev]

/-- The sum of squared deviations is nonnegative. -/
theorem sumSqDev_nonneg {ι : Type*} (s : Finset ι) (z : ι → ℝ) :
    0 ≤ sumSqDev s z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Deviations from the sample mean sum to `0`. -/
theorem sum_sub_setMean_eq_zero {ι : Type*} (s : Finset ι) (z : ι → ℝ) :
    ∑ i ∈ s, (z i - setMean s z) = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hpos : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, setMean]
    rw [mul_div_cancel₀ _ hpos, sub_self]

/-- Bias-variance decomposition of squared deviations around an arbitrary center `c`. -/
theorem sum_sq_sub_eq_sumSqDev_add {ι : Type*} (s : Finset ι) (z : ι → ℝ) (c : ℝ) :
    ∑ i ∈ s, (z i - c) ^ 2 = sumSqDev s z + (s.card : ℝ) * (setMean s z - c) ^ 2 := by
  have hexp : ∀ i ∈ s,
      (z i - c) ^ 2 = (z i - setMean s z) ^ 2 + (setMean s z - c) ^ 2 +
        2 * (setMean s z - c) * (z i - setMean s z) := by
    intro i _
    ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_sub_setMean_eq_zero, mul_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, sumSqDev]

/-- The sample mean minimizes the sum of squared deviations. -/
theorem sumSqDev_le_sum_sq_sub {ι : Type*} (s : Finset ι) (z : ι → ℝ) (c : ℝ) :
    sumSqDev s z ≤ ∑ i ∈ s, (z i - c) ^ 2 := by
  rw [sum_sq_sub_eq_sumSqDev_add]
  have h : 0 ≤ (s.card : ℝ) * (setMean s z - c) ^ 2 := by positivity
  linarith

/-- If every entry of `z` on a nonempty finite set `s` lies in `[a, b]`, so does its mean. -/
theorem setMean_mem_Icc {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {z : ι → ℝ} {a b : ℝ}
    (hz : ∀ i ∈ s, z i ∈ Set.Icc a b) :
    setMean s z ∈ Set.Icc a b := by
  have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  constructor
  · rw [setMean, le_div_iff₀ hpos]
    calc a * (s.card : ℝ) = ∑ _i ∈ s, a := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ s, z i := Finset.sum_le_sum fun i hi => (hz i hi).1
  · rw [setMean, div_le_iff₀ hpos]
    calc ∑ i ∈ s, z i ≤ ∑ _i ∈ s, b := Finset.sum_le_sum fun i hi => (hz i hi).2
      _ = b * (s.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- For values in `[0, M]`, the sum of squared deviations over `s` is at most `|s| * M ^ 2`. -/
theorem sumSqDev_le_card_mul_sq {ι : Type*} (s : Finset ι) {z : ι → ℝ} {M : ℝ}
    (hz : ∀ i ∈ s, 0 ≤ z i ∧ z i ≤ M) :
    sumSqDev s z ≤ (s.card : ℝ) * M ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hμ := setMean_mem_Icc hs hz
    calc sumSqDev s z
        = ∑ i ∈ s, (z i - setMean s z) ^ 2 := rfl
      _ ≤ ∑ _i ∈ s, M ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have h1 : |z i - setMean s z| ≤ M := by
            rw [abs_le]
            exact ⟨by linarith [(hz i hi).1, hμ.2], by linarith [(hz i hi).2, hμ.1]⟩
          rw [← sq_abs (z i - setMean s z)]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (s.card : ℝ) * M ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ### Regression split objective (`main.tex:88–109`) -/

/-- Indices with `x_i ≤ j`. -/
def leftIdx {m : ℕ} (x : Fin m → ℕ) (j : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => x i ≤ j

/-- Indices with `x_i > j`. -/
def rightIdx {m : ℕ} (x : Fin m → ℕ) (j : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => j < x i

/-- Left and right index sets at a split `j` are disjoint. -/
theorem leftIdx_disjoint_rightIdx {m : ℕ} (x : Fin m → ℕ) (j : ℕ) :
    Disjoint (leftIdx x j) (rightIdx x j) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  simp only [leftIdx, rightIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
  omega

/-- Left and right index sets at a split `j` cover `Fin m`. -/
theorem leftIdx_union_rightIdx {m : ℕ} (x : Fin m → ℕ) (j : ℕ) :
    leftIdx x j ∪ rightIdx x j = Finset.univ := by
  ext i
  simp only [leftIdx, rightIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    iff_true]
  exact le_or_gt (x i) j

/-- Left index sets grow monotonically with the split `j`. -/
theorem leftIdx_mono {m : ℕ} (x : Fin m → ℕ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    leftIdx x j₁ ⊆ leftIdx x j₂ := by
  intro i hi
  simp only [leftIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans h

/-- Right index sets shrink monotonically with the split `j`. -/
theorem rightIdx_anti {m : ℕ} (x : Fin m → ℕ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    rightIdx x j₂ ⊆ rightIdx x j₁ := by
  intro i hi
  simp only [rightIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact lt_of_le_of_lt h hi

/-- Mean of labels on the left side `{i | x_i ≤ j}` (`μ(j)`, `main.tex:97`). -/
noncomputable def regMeanLeft {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) (j : ℕ) : ℝ :=
  setMean (leftIdx x j) y

/-- Mean of labels on the right side `{i | x_i > j}` (`γ(j)`, `main.tex:97`). -/
noncomputable def regMeanRight {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) (j : ℕ) : ℝ :=
  setMean (rightIdx x j) y

/-- Total squared error on the left side `{i | x_i ≤ j}` (`Error_left(j)`, `main.tex:594`). -/
noncomputable def regErrLeft {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) (j : ℕ) : ℝ :=
  sumSqDev (leftIdx x j) y

/-- Total squared error on the right side `{i | x_i > j}` (`Error_right(j)`, `main.tex:595`). -/
noncomputable def regErrRight {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) (j : ℕ) : ℝ :=
  sumSqDev (rightIdx x j) y

/-- Mean squared error loss at split `j` (`L(j)`, `main.tex:103`). -/
noncomputable def regLoss {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) (j : ℕ) : ℝ :=
  (regErrLeft x y j + regErrRight x y j) / (m : ℝ)

/-- Membership characterization for `leftIdx`. -/
theorem mem_leftIdx {m : ℕ} {x : Fin m → ℕ} {j : ℕ} {i : Fin m} :
    i ∈ leftIdx x j ↔ x i ≤ j := by
  simp [leftIdx]

/-- Membership characterization for `rightIdx`. -/
theorem mem_rightIdx {m : ℕ} {x : Fin m → ℕ} {j : ℕ} {i : Fin m} :
    i ∈ rightIdx x j ↔ j < x i := by
  simp [rightIdx]

/-- Expression for `regMeanLeft` as `setMean` on `leftIdx`. -/
theorem regMeanLeft_eq_setMean {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) (j : ℕ) :
    regMeanLeft x y j = setMean (leftIdx x j) y := by rfl

/-- Expression for `regMeanRight` as `setMean` on `rightIdx`. -/
theorem regMeanRight_eq_setMean {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) (j : ℕ) :
    regMeanRight x y j = setMean (rightIdx x j) y := by rfl

/-- Expression for `regErrLeft` as `sumSqDev` on `leftIdx`. -/
theorem regErrLeft_eq_sumSqDev {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) (j : ℕ) :
    regErrLeft x y j = sumSqDev (leftIdx x j) y := by rfl

/-- Expression for `regErrRight` as `sumSqDev` on `rightIdx`. -/
theorem regErrRight_eq_sumSqDev {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) (j : ℕ) :
    regErrRight x y j = sumSqDev (rightIdx x j) y := by rfl

/-- Expression for `regLoss` as the average of left and right squared errors. -/
theorem regLoss_eq_div {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) (j : ℕ) :
    regLoss x y j = (regErrLeft x y j + regErrRight x y j) / (m : ℝ) := by rfl

/-- Optimal regression MSE over all split points `j ∈ [N] = {1, ..., N}`
(`OPT = min_{j ∈ [N]} L(j)`, `main.tex:108`). Evaluates to `0` when `N = 0`. -/
noncomputable def regOpt (N : ℕ) {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) : ℝ :=
  if hN : (Finset.Icc 1 N).Nonempty then
    (Finset.Icc 1 N).inf' hN (regLoss x y)
  else 0

/-- Left regression squared error is nonnegative. -/
theorem regErrLeft_nonneg {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) (j : ℕ) :
    0 ≤ regErrLeft x y j :=
  sumSqDev_nonneg _ _

/-- Right regression squared error is nonnegative. -/
theorem regErrRight_nonneg {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) (j : ℕ) :
    0 ≤ regErrRight x y j :=
  sumSqDev_nonneg _ _

/-- Regression MSE loss is nonnegative. -/
theorem regLoss_nonneg {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) (j : ℕ) :
    0 ≤ regLoss x y j :=
  div_nonneg (add_nonneg (regErrLeft_nonneg x y j) (regErrRight_nonneg x y j)) (Nat.cast_nonneg m)

/-- For labels in `[0, M]`, left regression squared error is at most `m * M ^ 2`. -/
theorem regErrLeft_le_mul_sq {m : ℕ} (x : Fin m → ℕ) {y : Fin m → ℝ} {M : ℝ}
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ M) (j : ℕ) :
    regErrLeft x y j ≤ (m : ℝ) * M ^ 2 := by
  refine (sumSqDev_le_card_mul_sq (leftIdx x j) (fun i _ => hy i)).trans ?_
  have hcard : ((leftIdx x j).card : ℝ) ≤ m := by
    exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin m)) _).trans (by simp)
  exact mul_le_mul_of_nonneg_right hcard (sq_nonneg M)

/-- For labels in `[0, M]`, right regression squared error is at most `m * M ^ 2`. -/
theorem regErrRight_le_mul_sq {m : ℕ} (x : Fin m → ℕ) {y : Fin m → ℝ} {M : ℝ}
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ M) (j : ℕ) :
    regErrRight x y j ≤ (m : ℝ) * M ^ 2 := by
  refine (sumSqDev_le_card_mul_sq (rightIdx x j) (fun i _ => hy i)).trans ?_
  have hcard : ((rightIdx x j).card : ℝ) ≤ m := by
    exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin m)) _).trans (by simp)
  exact mul_le_mul_of_nonneg_right hcard (sq_nonneg M)

/-- `regOpt N x y` is a lower bound on `regLoss x y j` for all `j ∈ [1, N]`. -/
theorem regOpt_le {N m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) {j : ℕ}
    (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    regOpt N x y ≤ regLoss x y j := by
  have hN : (Finset.Icc 1 N).Nonempty := ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjN⟩⟩
  rw [regOpt, dite_eq_left hN]
  exact Finset.inf'_le (regLoss x y) (Finset.mem_Icc.mpr ⟨hj1, hjN⟩)

/-- For `N > 0`, the optimal regression MSE `regOpt N x y` is attained at some `j ∈ [1, N]`. -/
theorem exists_regLoss_eq_regOpt {N m : ℕ} (hN : 0 < N) (x : Fin m → ℕ) (y : Fin m → ℝ) :
    ∃ j, 1 ≤ j ∧ j ≤ N ∧ regLoss x y j = regOpt N x y := by
  have hne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_mem_eq_inf' hne (regLoss x y)
  have hj' := Finset.mem_Icc.mp hj
  exact ⟨j, hj'.1, hj'.2, by rw [regOpt, dite_eq_left hne, ← hmin]⟩

/-- Optimal regression MSE is nonnegative. -/
theorem regOpt_nonneg {N m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) :
    0 ≤ regOpt N x y := by
  by_cases hN : 0 < N
  · obtain ⟨j, -, -, hj⟩ := exists_regLoss_eq_regOpt hN x y
    rw [← hj]
    exact regLoss_nonneg x y j
  · have hN0 : N = 0 := by omega
    subst hN0
    simp [regOpt]

/-- Clearing the denominator `m > 0` in `regLoss`. -/
theorem mul_regLoss_eq {m : ℕ} (hm : 0 < m) (x : Fin m → ℕ) (y : Fin m → ℝ) (j : ℕ) :
    (m : ℝ) * regLoss x y j = regErrLeft x y j + regErrRight x y j := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [regLoss, mul_div_cancel₀ _ hm0]

/-! ### Classification split objectives (`main.tex:192–225`) -/

/-- Count of observations in subset `R ⊆ ℕ` carrying binary label `u : Bool`
(`true` represents `+1`, `false` represents `-1`; `f_{u, R}` in `main.tex:194`). -/
def classCount {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (u : Bool) (R : Finset ℕ) : ℕ :=
  #{i : Fin m | x i ∈ R ∧ y i = u}

/-- Count of observations with `x_i ≤ j` and label `u` (`f_{u, [1, j]}`). -/
def classCountLeft {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (u : Bool) (j : ℕ) : ℕ :=
  #{i : Fin m | x i ≤ j ∧ y i = u}

/-- Count of observations with `x_i > j` and label `u` (`f_{u, (j, N]}`). -/
def classCountRight {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (u : Bool) (j : ℕ) : ℕ :=
  #{i : Fin m | j < x i ∧ y i = u}

/-- Misclassified count on the left side `{i | x_i ≤ j}`:
`min {f_{-1, [1, j]}, f_{+1, [1, j]}}` (`main.tex:199`). -/
def classErrLeft {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (j : ℕ) : ℕ :=
  min (classCountLeft x y false j) (classCountLeft x y true j)

/-- Misclassified count on the right side `{i | x_i > j}`:
`min {f_{-1, (j, N]}, f_{+1, (j, N]}}` (`main.tex:199`). -/
def classErrRight {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (j : ℕ) : ℕ :=
  min (classCountRight x y false j) (classCountRight x y true j)

/-- Misclassification rate at numerical split `j` (`L(j)`, `main.tex:199`). -/
noncomputable def classLoss {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (j : ℕ) : ℝ :=
  ((classErrLeft x y j : ℝ) + (classErrRight x y j : ℝ)) / (m : ℝ)

/-- Filtered cardinality formula for `classCountLeft`. -/
theorem classCountLeft_eq_card {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (u : Bool) (j : ℕ) :
    classCountLeft x y u j = #{i : Fin m | x i ≤ j ∧ y i = u} := by rfl

/-- Filtered cardinality formula for `classCountRight`. -/
theorem classCountRight_eq_card {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (u : Bool) (j : ℕ) :
    classCountRight x y u j = #{i : Fin m | j < x i ∧ y i = u} := by rfl

/-- Minimum formula for `classErrLeft`. -/
theorem classErrLeft_eq_min {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (j : ℕ) :
    classErrLeft x y j = min (classCountLeft x y false j) (classCountLeft x y true j) := by rfl

/-- Minimum formula for `classErrRight`. -/
theorem classErrRight_eq_min {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (j : ℕ) :
    classErrRight x y j = min (classCountRight x y false j) (classCountRight x y true j) := by rfl

/-- Quotient formula for `classLoss`. -/
theorem classLoss_eq_div {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (j : ℕ) :
    classLoss x y j = ((classErrLeft x y j : ℝ) + (classErrRight x y j : ℝ)) / (m : ℝ) := by rfl

/-- Optimal misclassification rate over numerical splits `j ∈ [N]` (`main.tex:202`). -/
noncomputable def classOpt (N : ℕ) {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) : ℝ :=
  if hN : (Finset.Icc 1 N).Nonempty then
    (Finset.Icc 1 N).inf' hN (classLoss x y)
  else 0

/-- Left label count is monotone in the split `j`. -/
theorem classCountLeft_mono {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (u : Bool)
    {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    classCountLeft x y u j₁ ≤ classCountLeft x y u j₂ := by
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨hi.1.trans h, hi.2⟩

/-- Right label count is antitone in the split `j`. -/
theorem classCountRight_anti {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (u : Bool)
    {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    classCountRight x y u j₂ ≤ classCountRight x y u j₁ := by
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨lt_of_le_of_lt h hi.1, hi.2⟩

/-- Left and right counts of label `u` partition the total count of label `u`. -/
theorem classCountLeft_add_right {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (u : Bool) (j : ℕ) :
    classCountLeft x y u j + classCountRight x y u j = #{i : Fin m | y i = u} := by
  unfold classCountLeft classCountRight
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h) <;> exact h.2
    · intro hy
      rcases le_or_gt (x i) j with h | h
      · exact Or.inl ⟨h, hy⟩
      · exact Or.inr ⟨h, hy⟩
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega

/-- Left label count never exceeds `m`. -/
theorem classCountLeft_le {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (u : Bool) (j : ℕ) :
    classCountLeft x y u j ≤ m := by
  simpa only [classCountLeft, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun i => x i ≤ j ∧ y i = u)

/-- Right label count never exceeds `m`. -/
theorem classCountRight_le {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (u : Bool) (j : ℕ) :
    classCountRight x y u j ≤ m := by
  simpa only [classCountRight, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun i => j < x i ∧ y i = u)

/-- Left classification error count is monotone in `j`. -/
theorem classErrLeft_mono {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    classErrLeft x y j₁ ≤ classErrLeft x y j₂ :=
  min_le_min (classCountLeft_mono x y false h) (classCountLeft_mono x y true h)

/-- Right classification error count is antitone in `j`. -/
theorem classErrRight_anti {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    classErrRight x y j₂ ≤ classErrRight x y j₁ :=
  min_le_min (classCountRight_anti x y false h) (classCountRight_anti x y true h)

/-- Left classification error count never exceeds `m`. -/
theorem classErrLeft_le {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (j : ℕ) :
    classErrLeft x y j ≤ m :=
  (min_le_left _ _).trans (classCountLeft_le x y false j)

/-- Right classification error count never exceeds `m`. -/
theorem classErrRight_le {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (j : ℕ) :
    classErrRight x y j ≤ m :=
  (min_le_left _ _).trans (classCountRight_le x y false j)

/-- Numerical classification loss is nonnegative. -/
theorem classLoss_nonneg {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (j : ℕ) :
    0 ≤ classLoss x y j := by
  unfold classLoss
  positivity

/-- `classOpt N x y` is a lower bound on `classLoss x y j` for all `j ∈ [1, N]`. -/
theorem classOpt_le {N m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) {j : ℕ}
    (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    classOpt N x y ≤ classLoss x y j := by
  have hN : (Finset.Icc 1 N).Nonempty := ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjN⟩⟩
  rw [classOpt, dite_eq_left hN]
  exact Finset.inf'_le (classLoss x y) (Finset.mem_Icc.mpr ⟨hj1, hjN⟩)

/-- For `N > 0`, the optimal classification loss `classOpt N x y` is attained at some
`j ∈ [1, N]`. -/
theorem exists_classLoss_eq_classOpt {N m : ℕ} (hN : 0 < N) (x : Fin m → ℕ) (y : Fin m → Bool) :
    ∃ j, 1 ≤ j ∧ j ≤ N ∧ classLoss x y j = classOpt N x y := by
  have hne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_mem_eq_inf' hne (classLoss x y)
  have hj' := Finset.mem_Icc.mp hj
  exact ⟨j, hj'.1, hj'.2, by rw [classOpt, dite_eq_left hne, ← hmin]⟩

/-- Stability of numerical classification loss under moving a split rightward from `j` to `j'`:
`L(j') ≤ L(j) + f_{(j, j']} / m`. -/
theorem classLoss_le_add_of_lt {m : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool)
    {j j' : ℕ} (hjj' : j ≤ j') :
    classLoss x y j' ≤ classLoss x y j + (iocCount x j j' : ℝ) / (m : ℝ) := by
  have hleft (u : Bool) : classCountLeft x y u j' ≤ classCountLeft x y u j + iocCount x j j' := by
    have hsub : Finset.univ.filter (fun i : Fin m => x i ≤ j' ∧ y i = u) ⊆
        Finset.univ.filter (fun i : Fin m => x i ≤ j ∧ y i = u) ∪
          Finset.univ.filter (fun i : Fin m => j < x i ∧ x i ≤ j') := by
      intro i hi
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases le_or_gt (x i) j with h | h
      · exact Or.inl ⟨h, hi.2⟩
      · exact Or.inr ⟨h, hi.1⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have herrL : classErrLeft x y j' ≤ classErrLeft x y j + iocCount x j j' := by
    unfold classErrLeft
    exact (min_le_min (hleft false) (hleft true)).trans (by rw [min_add_add_right])
  have herrR : classErrRight x y j' ≤ classErrRight x y j := classErrRight_anti x y hjj'
  have hnum : (classErrLeft x y j' : ℝ) + (classErrRight x y j' : ℝ) ≤
      (classErrLeft x y j : ℝ) + (classErrRight x y j : ℝ) + (iocCount x j j' : ℝ) := by
    exact_mod_cast (Nat.add_le_add herrL herrR).trans_eq (by omega)
  unfold classLoss
  rw [← add_div]
  exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg m)

/-! ### Categorical classification objective (`main.tex:216–225`) -/

/-- Count of categorical observations in `S ⊆ Fin N` carrying label `u : Bool`
(`f_{u, S}`, `main.tex:220`). -/
def catClassCount {N m : ℕ} (x : Fin m → Fin N) (y : Fin m → Bool) (u : Bool)
    (S : Finset (Fin N)) : ℕ :=
  #{i : Fin m | x i ∈ S ∧ y i = u}

/-- Misclassification rate for a partition `(A, B)` of `Fin N` (`L(A, B)`, `main.tex:220`). -/
noncomputable def catClassLoss {N m : ℕ} (x : Fin m → Fin N) (y : Fin m → Bool)
    (A B : Finset (Fin N)) : ℝ :=
  ((min (catClassCount x y false A) (catClassCount x y true A) : ℝ) +
    (min (catClassCount x y false B) (catClassCount x y true B) : ℝ)) / (m : ℝ)

/-- Filtered cardinality formula for `catClassCount`. -/
theorem catClassCount_eq_card {N m : ℕ} (x : Fin m → Fin N) (y : Fin m → Bool) (u : Bool)
    (S : Finset (Fin N)) :
    catClassCount x y u S = #{i : Fin m | x i ∈ S ∧ y i = u} := by rfl

/-- Quotient formula for `catClassLoss`. -/
theorem catClassLoss_eq_div {N m : ℕ} (x : Fin m → Fin N) (y : Fin m → Bool)
    (A B : Finset (Fin N)) :
    catClassLoss x y A B =
      ((min (catClassCount x y false A) (catClassCount x y true A) : ℝ) +
        (min (catClassCount x y false B) (catClassCount x y true B) : ℝ)) / (m : ℝ) := by rfl

/-- Optimal misclassification rate over all partitions `Fin N = A ⊔ Aᶜ` (`main.tex:224`). -/
noncomputable def catClassOpt {N m : ℕ} (x : Fin m → Fin N) (y : Fin m → Bool) : ℝ :=
  (Finset.univ : Finset (Finset (Fin N))).inf' Finset.univ_nonempty
    (fun A => catClassLoss x y A Aᶜ)

/-- `catClassOpt x y` is a lower bound on `catClassLoss x y A B` for every disjoint partition
`A ⊔ B = Finset.univ`. -/
theorem catClassOpt_le {N m : ℕ} (x : Fin m → Fin N) (y : Fin m → Bool)
    {A B : Finset (Fin N)} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ) :
    catClassOpt x y ≤ catClassLoss x y A B := by
  have hB : B = Aᶜ := by
    ext v
    simp only [Finset.mem_compl]
    constructor
    · intro hv hvA
      exact Finset.disjoint_left.mp hdisj hvA hv
    · intro hvA
      have hmem : v ∈ A ∪ B := hunion.symm ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp hmem with h | h
      · exact absurd h hvA
      · exact h
  rw [hB, catClassOpt]
  exact Finset.inf'_le (fun S => catClassLoss x y S Sᶜ) (Finset.mem_univ A)

/-- Optimal categorical misclassification rate is attained at some subset `A ⊆ Fin N`. -/
theorem exists_catClassLoss_eq_catClassOpt {N m : ℕ} (x : Fin m → Fin N) (y : Fin m → Bool) :
    ∃ A : Finset (Fin N), catClassLoss x y A Aᶜ = catClassOpt x y := by
  obtain ⟨A, -, hA⟩ := Finset.exists_mem_eq_inf'
    (s := (Finset.univ : Finset (Finset (Fin N)))) Finset.univ_nonempty
    (fun S => catClassLoss x y S Sᶜ)
  exact ⟨A, hA.symm⟩

/-- Categorical misclassification rate is nonnegative. -/
theorem catClassLoss_nonneg {N m : ℕ} (x : Fin m → Fin N) (y : Fin m → Bool)
    (A B : Finset (Fin N)) : 0 ≤ catClassLoss x y A B := by
  unfold catClassLoss
  positivity

/-- Optimal categorical misclassification rate is nonnegative. -/
theorem catClassOpt_nonneg {N m : ℕ} (x : Fin m → Fin N) (y : Fin m → Bool) :
    0 ≤ catClassOpt x y := by
  obtain ⟨A, hA⟩ := exists_catClassLoss_eq_catClassOpt x y
  rw [← hA]
  exact catClassLoss_nonneg x y A Aᶜ

/-! ### Multi-attribute extension (`main.tex:257–264`) -/

/-- Best split across `d` attributes given per-attribute loss functions `L : Fin d → ℕ → ℝ` and
per-attribute candidate splits `split : Fin d → ℕ` (`main.tex:260–264`). -/
noncomputable def multiAttrBestSplit {d : ℕ} (hd : 0 < d) (L : Fin d → ℕ → ℝ)
    (split : Fin d → ℕ) : Fin d × ℕ :=
  let q := Classical.choose (Finset.exists_min_image Finset.univ
    (fun q : Fin d => L q (split q)) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩))
  (q, split q)

/-- Multi-attribute additive approximation: running an `ε`-additive single-attribute split finder
in parallel over `d` attributes and selecting the minimum loss achieves additive error `ε` over
all `(q, j) ∈ [d] × [N]` (`main.tex:257–264`). -/
theorem multiAttrBestSplit_additive {d N : ℕ} (hd : 0 < d) (L : Fin d → ℕ → ℝ)
    (split : Fin d → ℕ) {ε : ℝ}
    (happrox : ∀ q : Fin d, ∀ j, 1 ≤ j → j ≤ N → L q (split q) ≤ L q j + ε) :
    let res := multiAttrBestSplit hd L split
    ∀ q : Fin d, ∀ j, 1 ≤ j → j ≤ N → L res.1 res.2 ≤ L q j + ε := by
  intro res q j hj1 hjN
  have hspec := Classical.choose_spec (Finset.exists_min_image Finset.univ
    (fun r : Fin d => L r (split r)) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩))
  exact (hspec.2 q (Finset.mem_univ q)).trans (happrox q j hj1 hjN)

/-- Multi-attribute multiplicative approximation: running a `(1 + ε)`-multiplicative
single-attribute split finder over `d` attributes achieves factor `(1 + ε)` over all
`(q, j) ∈ [d] × [N]` (`main.tex:257–264`). -/
theorem multiAttrBestSplit_multiplicative {d N : ℕ} (hd : 0 < d) (L : Fin d → ℕ → ℝ)
    (split : Fin d → ℕ) {ε : ℝ}
    (happrox : ∀ q : Fin d, ∀ j, 1 ≤ j → j ≤ N → L q (split q) ≤ (1 + ε) * L q j) :
    let res := multiAttrBestSplit hd L split
    ∀ q : Fin d, ∀ j, 1 ≤ j → j ≤ N → L res.1 res.2 ≤ (1 + ε) * L q j := by
  intro res q j hj1 hjN
  have hspec := Classical.choose_spec (Finset.exists_min_image Finset.univ
    (fun r : Fin d => L r (split r)) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩))
  exact (hspec.2 q (Finset.mem_univ q)).trans (happrox q j hj1 hjN)

end Papers.arxiv_2403_19867
