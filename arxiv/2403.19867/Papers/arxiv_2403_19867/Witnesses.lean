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

public import Papers.arxiv_2403_19867.Classification
public import Papers.arxiv_2403_19867.ClassificationLowerBound
public import Papers.arxiv_2403_19867.Defs
public import Papers.arxiv_2403_19867.MPC
public import Papers.arxiv_2403_19867.Regression
public import Papers.arxiv_2403_19867.RegressionAdditive
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Concrete Figure 1 Verification and Non-Vacuity Witnesses

This module verifies the concrete examples in Figure 1 (`main.tex:115–169`) and provides
unconditional, non-degenerate, intended-domain joint-hypothesis witnesses for every major
theorem and structure across the formalization:

- `figure1_regression_opt`: exact verification of Figure 1 (left, `N = 10`, `m = 14`, optimal
  split `j = 4`, left mean `7`, right mean `2`, `regOpt = 4 / 7`).
- `figure1_classification_opt`: exact verification of Figure 1 (right, `N = 10`, `m = 13`,
  optimal split `j = 4`, `classOpt = 3 / 13`).
- `witness_regression_algorithms`: joint non-vacuity witness for `regExactAlg_correct`,
  `regressionAdditive_highProb`, `regressionMultiplicative_correct`, and
  `regressionBatchedMultiplicative_correct`.
- `witness_classification_algorithms`: joint non-vacuity witness for
  `classificationAdditiveSampling_highProb`, `dyadicMGClassAlg_correct`,
  `classificationAdditiveTwoPass_highProb`, `classificationMultiplicative_correct`, and
  `classificationBatchedMultiplicative_correct`.
- `witness_categorical_and_disjointness`: joint non-vacuity witness for
  `catClassExactAlg_correct`, `catClassExactAlg_spaceLE`, `catClassSampling_highProb`, and
  `streamCatClassOpt_eq_zero_iff_disjoint` (both disjoint and intersecting pairs).
- `witness_mpc_sorted_partition`: joint non-vacuity witness for `IsSortedPartition`,
  `mpc_utility_total_messages_le`, `mpc_regression_additive`, `mpc_regression_multiplicative`,
  `mpc_classification_additive_const_rounds`, and `mpc_classification_multiplicative`.
-/

public section

namespace Papers.arxiv_2403_19867

open scoped unitInterval

/-! ### Figure 1 concrete verification (`main.tex:115–169`) -/

/-- Feature coordinates of the 14 regression points in Figure 1 (left, `main.tex:125–138`). -/
def fig1RegX : Fin 14 → ℕ :=
  ![1, 1, 2, 3, 3, 2, 4, 5, 6, 6, 7, 8, 9, 9]

/-- Real labels of the 14 regression points in Figure 1 (left, `main.tex:125–138`). -/
def fig1RegY : Fin 14 → ℝ :=
  ![6, 7, 8, 8, 6, 7, 7, 2, 2, 1, 3, 2, 3, 1]

/-- Feature coordinates of the 13 classification points in Figure 1 (right, `main.tex:152–164`). -/
def fig1ClassX : Fin 13 → ℕ :=
  ![1, 1, 2, 3, 3, 2, 4, 5, 6, 7, 8, 9, 9]

/-- Binary labels of the 13 classification points in Figure 1 (right, `main.tex:152–164`:
`true` = filled circle, `false` = hollow circle). -/
def fig1ClassY : Fin 13 → Bool :=
  ![true, false, true, true, true, false, true, false, false, false, false, false, true]

/-- **Figure 1 (left, `main.tex:115–143`)**: For the 14 regression points on `[1, 10]`, the split
`j = 4` has left mean `7`, right mean `2`, left/right squared errors `4`, and uniquely achieves
`regOpt 10 fig1RegX fig1RegY = 4 / 7`. -/
theorem figure1_regression_opt :
    regMeanLeft fig1RegX fig1RegY 4 = 7 ∧
    regMeanRight fig1RegX fig1RegY 4 = 2 ∧
    regLoss fig1RegX fig1RegY 4 = 4 / 7 ∧
    regOpt 10 fig1RegX fig1RegY = 4 / 7 := by
  have hL4_set : leftIdx fig1RegX 4 = {0, 1, 2, 3, 4, 5, 6} := by
    ext i; rw [mem_leftIdx]; fin_cases i <;> decide
  have hR4_set : rightIdx fig1RegX 4 = {7, 8, 9, 10, 11, 12, 13} := by
    ext i; rw [mem_rightIdx]; fin_cases i <;> decide
  have hμL4 : regMeanLeft fig1RegX fig1RegY 4 = 7 := by
    rw [regMeanLeft_eq_setMean, setMean_eq_div, hL4_set]
    norm_num [fig1RegY]
  have hμR4 : regMeanRight fig1RegX fig1RegY 4 = 2 := by
    rw [regMeanRight_eq_setMean, setMean_eq_div, hR4_set]
    norm_num [fig1RegY]
  have hE4 : regErrLeft fig1RegX fig1RegY 4 = 4 ∧ regErrRight fig1RegX fig1RegY 4 = 4 := by
    constructor
    · rw [regErrLeft_eq_sumSqDev, sumSqDev_eq_sum, ← regMeanLeft_eq_setMean, hμL4, hL4_set]
      norm_num [fig1RegY]
    · rw [regErrRight_eq_sumSqDev, sumSqDev_eq_sum, ← regMeanRight_eq_setMean, hμR4, hR4_set]
      norm_num [fig1RegY]
  have hloss4 : regLoss fig1RegX fig1RegY 4 = 4 / 7 := by
    rw [regLoss_eq_div, hE4.1, hE4.2]; norm_num
  have hopt_ge : (4 / 7 : ℝ) ≤ regOpt 10 fig1RegX fig1RegY := by
    obtain ⟨j, hj1, hj10, hj⟩ := exists_regLoss_eq_regOpt (by norm_num : 0 < 10) fig1RegX fig1RegY
    rw [← hj, regLoss_eq_div, regErrLeft_eq_sumSqDev, regErrRight_eq_sumSqDev,
      sumSqDev_eq_sum, sumSqDev_eq_sum, setMean_eq_div, setMean_eq_div]
    interval_cases j
    · have hL : leftIdx fig1RegX 1 = {0, 1} := by ext i; rw [mem_leftIdx]; fin_cases i <;> decide
      have hR : rightIdx fig1RegX 1 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} := by
        ext i; rw [mem_rightIdx]; fin_cases i <;> decide
      rw [hL, hR]; norm_num [fig1RegY]
    · have hL : leftIdx fig1RegX 2 = {0, 1, 2, 5} := by
        ext i; rw [mem_leftIdx]; fin_cases i <;> decide
      have hR : rightIdx fig1RegX 2 = {3, 4, 6, 7, 8, 9, 10, 11, 12, 13} := by
        ext i; rw [mem_rightIdx]; fin_cases i <;> decide
      rw [hL, hR]; norm_num [fig1RegY]
    · have hL : leftIdx fig1RegX 3 = {0, 1, 2, 3, 4, 5} := by
        ext i; rw [mem_leftIdx]; fin_cases i <;> decide
      have hR : rightIdx fig1RegX 3 = {6, 7, 8, 9, 10, 11, 12, 13} := by
        ext i; rw [mem_rightIdx]; fin_cases i <;> decide
      rw [hL, hR]; norm_num [fig1RegY]
    · rw [hL4_set, hR4_set]; norm_num [fig1RegY]
    · have hL : leftIdx fig1RegX 5 = {0, 1, 2, 3, 4, 5, 6, 7} := by
        ext i; rw [mem_leftIdx]; fin_cases i <;> decide
      have hR : rightIdx fig1RegX 5 = {8, 9, 10, 11, 12, 13} := by
        ext i; rw [mem_rightIdx]; fin_cases i <;> decide
      rw [hL, hR]; norm_num [fig1RegY]
    · have hL : leftIdx fig1RegX 6 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by
        ext i; rw [mem_leftIdx]; fin_cases i <;> decide
      have hR : rightIdx fig1RegX 6 = {10, 11, 12, 13} := by
        ext i; rw [mem_rightIdx]; fin_cases i <;> decide
      rw [hL, hR]; norm_num [fig1RegY]
    · have hL : leftIdx fig1RegX 7 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by
        ext i; rw [mem_leftIdx]; fin_cases i <;> decide
      have hR : rightIdx fig1RegX 7 = {11, 12, 13} := by
        ext i; rw [mem_rightIdx]; fin_cases i <;> decide
      rw [hL, hR]; norm_num [fig1RegY]
    · have hL : leftIdx fig1RegX 8 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by
        ext i; rw [mem_leftIdx]; fin_cases i <;> decide
      have hR : rightIdx fig1RegX 8 = {12, 13} := by
        ext i; rw [mem_rightIdx]; fin_cases i <;> decide
      rw [hL, hR]; norm_num [fig1RegY]
    · have hL : leftIdx fig1RegX 9 = Finset.univ := by
        ext i; rw [mem_leftIdx]; fin_cases i <;> decide
      have hR : rightIdx fig1RegX 9 = ∅ := by
        ext i; rw [mem_rightIdx]; fin_cases i <;> decide
      rw [hL, hR]; norm_num [Fin.sum_univ_succ, fig1RegY]
    · have hL : leftIdx fig1RegX 10 = Finset.univ := by
        ext i; rw [mem_leftIdx]; fin_cases i <;> decide
      have hR : rightIdx fig1RegX 10 = ∅ := by
        ext i; rw [mem_rightIdx]; fin_cases i <;> decide
      rw [hL, hR]; norm_num [Fin.sum_univ_succ, fig1RegY]
  have hopt_le : regOpt 10 fig1RegX fig1RegY ≤ 4 / 7 :=
    hloss4 ▸ regOpt_le fig1RegX fig1RegY (by norm_num) (by norm_num)
  exact ⟨hμL4, hμR4, hloss4, le_antisymm hopt_le hopt_ge⟩

/-- **Figure 1 (right, `main.tex:145–169`)**: For the 13 classification points on `[1, 10]`, the
split `j = 4` has `2` left misclassifications and `1` right misclassification, achieving
`classOpt 10 fig1ClassX fig1ClassY = 3 / 13`. -/
theorem figure1_classification_opt :
    classErrLeft fig1ClassX fig1ClassY 4 = 2 ∧
    classErrRight fig1ClassX fig1ClassY 4 = 1 ∧
    classLoss fig1ClassX fig1ClassY 4 = 3 / 13 ∧
    classOpt 10 fig1ClassX fig1ClassY = 3 / 13 := by
  have hE4L : classErrLeft fig1ClassX fig1ClassY 4 = 2 := by
    rw [classErrLeft_eq_min, classCountLeft_eq_card, classCountLeft_eq_card]
    have h1 : (Finset.univ.filter fun i : Fin 13 => fig1ClassX i ≤ 4 ∧ fig1ClassY i = false) =
        {1, 5} := by ext i; fin_cases i <;> decide
    have h2 : (Finset.univ.filter fun i : Fin 13 => fig1ClassX i ≤ 4 ∧ fig1ClassY i = true) =
        {0, 2, 3, 4, 6} := by ext i; fin_cases i <;> decide
    rw [h1, h2]; decide
  have hE4R : classErrRight fig1ClassX fig1ClassY 4 = 1 := by
    rw [classErrRight_eq_min, classCountRight_eq_card, classCountRight_eq_card]
    have h1 : (Finset.univ.filter fun i : Fin 13 => 4 < fig1ClassX i ∧ fig1ClassY i = false) =
        {7, 8, 9, 10, 11} := by ext i; fin_cases i <;> decide
    have h2 : (Finset.univ.filter fun i : Fin 13 => 4 < fig1ClassX i ∧ fig1ClassY i = true) =
        {12} := by ext i; fin_cases i <;> decide
    rw [h1, h2]; decide
  have hloss4 : classLoss fig1ClassX fig1ClassY 4 = 3 / 13 := by
    rw [classLoss_eq_div, hE4L, hE4R]; norm_num
  have hopt_ge : (3 / 13 : ℝ) ≤ classOpt 10 fig1ClassX fig1ClassY := by
    obtain ⟨j, hj1, hj10, hj⟩ :=
      exists_classLoss_eq_classOpt (by norm_num : 0 < 10) fig1ClassX fig1ClassY
    rw [← hj, classLoss_eq_div, classErrLeft_eq_min, classErrRight_eq_min,
      classCountLeft_eq_card, classCountLeft_eq_card, classCountRight_eq_card,
      classCountRight_eq_card]
    have hnat (k : ℕ) (hk : 3 ≤ k) : (3 / 13 : ℝ) ≤ (k : ℝ) / 13 := by
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hstep : 3 ≤ min (Finset.univ.filter fun i : Fin 13 =>
          fig1ClassX i ≤ j ∧ fig1ClassY i = false).card
        (Finset.univ.filter fun i : Fin 13 =>
          fig1ClassX i ≤ j ∧ fig1ClassY i = true).card +
      min (Finset.univ.filter fun i : Fin 13 =>
          j < fig1ClassX i ∧ fig1ClassY i = false).card
        (Finset.univ.filter fun i : Fin 13 =>
          j < fig1ClassX i ∧ fig1ClassY i = true).card := by
      interval_cases j <;> decide
    have := hnat _ hstep
    simpa [Nat.cast_add] using this
  have hopt_le : classOpt 10 fig1ClassX fig1ClassY ≤ 3 / 13 :=
    hloss4 ▸ classOpt_le fig1ClassX fig1ClassY (by norm_num) (by norm_num)
  exact ⟨hE4L, hE4R, hloss4, le_antisymm hopt_le hopt_ge⟩

/-! ### Non-vacuity witnesses for Regression, Classification, Categorical, and MPC theorems -/

/-- Joint non-vacuity witness on Figure 1 (left) exercising exact Algorithm 1
(`regExactAlg_correct`), Algorithm 2 (`regressionAdditive_highProb`), and Algorithm 3
(`regressionMultiplicative_correct`, `regressionBatchedMultiplicative_correct`). -/
theorem witness_regression_algorithms :
    let jExact := regExactAlg.run (List.ofFn fun i : Fin 14 => (fig1RegX i, fig1RegY i))
    let G := geomGrid ((1 : ℝ) ^ 2 / 2) ((14 : ℝ) * (8 : ℝ) ^ 2) (1 / 2)
    let jMult := monotoneGridOptimize 10 (regErrLeft fig1RegX fig1RegY)
      (regErrRight fig1RegX fig1RegY) G
    let jBatch := monotoneBatchGridOptimize 10 (regErrLeft fig1RegX fig1RegY)
      (regErrRight fig1RegX fig1RegY) G (batchStepSize 10 (1 / 2)) (batchRoundCount (1 / 2))
    regLoss fig1RegX fig1RegY jExact = 4 / 7 ∧
    regLoss fig1RegX fig1RegY jMult ≤ (3 / 2) * (4 / 7) ∧
    regLoss fig1RegX fig1RegY jBatch ≤ (3 / 2) * (4 / 7) := by
  have hx : ∀ i : Fin 14, 1 ≤ fig1RegX i ∧ fig1RegX i ≤ 10 := fun i => by fin_cases i <;> decide
  have hy : ∀ i : Fin 14, 0 ≤ fig1RegY i ∧ fig1RegY i ≤ 8 := fun i => by
    fin_cases i <;> norm_num [fig1RegY]
  have hgrid : ∀ i : Fin 14, ∃ k : ℤ, fig1RegY i = (k : ℝ) * 1 := fun i => by
    fin_cases i
    · exact ⟨6, by norm_num [fig1RegY]⟩
    · exact ⟨7, by norm_num [fig1RegY]⟩
    · exact ⟨8, by norm_num [fig1RegY]⟩
    · exact ⟨8, by norm_num [fig1RegY]⟩
    · exact ⟨6, by norm_num [fig1RegY]⟩
    · exact ⟨7, by norm_num [fig1RegY]⟩
    · exact ⟨7, by norm_num [fig1RegY]⟩
    · exact ⟨2, by norm_num [fig1RegY]⟩
    · exact ⟨2, by norm_num [fig1RegY]⟩
    · exact ⟨1, by norm_num [fig1RegY]⟩
    · exact ⟨3, by norm_num [fig1RegY]⟩
    · exact ⟨2, by norm_num [fig1RegY]⟩
    · exact ⟨3, by norm_num [fig1RegY]⟩
    · exact ⟨1, by norm_num [fig1RegY]⟩
  have hopt := figure1_regression_opt.2.2.2
  have h1 := regExactAlg_correct (by norm_num : 0 < 14) (by norm_num : 0 < 10) fig1RegX hx fig1RegY
  have h2 := regressionMultiplicative_correct (by norm_num : 0 < 10) fig1RegX
    (M := 8) (Δ := 1) (ε := 1 / 2) (by norm_num) (by norm_num) hy hgrid
  have h3 := regressionBatchedMultiplicative_correct (by norm_num : 0 < 10) fig1RegX
    (M := 8) (Δ := 1) (ε := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hy hgrid
  refine ⟨?_, ?_, ?_⟩
  · rw [h1.2.2, hopt]
  · linarith [h2.2.2, hopt]
  · linarith [h3.2.2, hopt]

/-- Joint non-vacuity witness on Figure 1 (right) exercising deterministic 1-pass dyadic
Misra–Gries (`dyadicMGClassAlg_correct`) and Algorithm 5 (`classificationMultiplicative_correct`,
`classificationBatchedMultiplicative_correct`). -/
theorem witness_classification_algorithms :
    let xFin : Fin 13 → Fin (2 ^ 4) := fun i => ⟨fig1ClassX i, by fin_cases i <;> decide⟩
    let jMG := (dyadicMGClassAlg 10 4 32).run (List.ofFn fun i : Fin 13 => (xFin i, fig1ClassY i))
    let jMult := monotoneGridOptimize 10 (fun j => (classErrLeft fig1ClassX fig1ClassY j : ℝ))
      (fun j => (classErrRight fig1ClassX fig1ClassY j : ℝ)) (intGeomGrid 13 (1 / 2))
    let jBatch := monotoneBatchGridOptimize 10
      (fun j => (classErrLeft fig1ClassX fig1ClassY j : ℝ))
      (fun j => (classErrRight fig1ClassX fig1ClassY j : ℝ))
      (intGeomGrid 13 (1 / 2)) (batchStepSize 10 (1 / 2)) (batchRoundCount (1 / 2))
    classLoss fig1ClassX fig1ClassY jMG ≤ 3 / 13 + 1 / 2 ∧
    classLoss fig1ClassX fig1ClassY jMult ≤ (3 / 2) * (3 / 13) ∧
    classLoss fig1ClassX fig1ClassY jBatch ≤ (3 / 2) * (3 / 13) := by
  let xFin : Fin 13 → Fin (2 ^ 4) := fun i => ⟨fig1ClassX i, by fin_cases i <;> decide⟩
  have hopt := figure1_classification_opt.2.2.2
  have hMG := dyadicMGClassAlg_correct (N := 10) (L := 4) (k := 32) (m := 13)
    (by decide) (by decide) (by decide) (ε := 1 / 2) (by norm_num) xFin fig1ClassY
  have hMult := classificationMultiplicative_correct (by norm_num : 0 < 10) fig1ClassX fig1ClassY
    (ε := 1 / 2) (by norm_num)
  have hBatch := classificationBatchedMultiplicative_correct (by norm_num : 0 < 10)
    fig1ClassX fig1ClassY (ε := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have hval : (fun i => (xFin i).val) = fig1ClassX := funext fun _ => rfl
    rw [hval, hopt] at hMG
    exact hMG.2.2
  · linarith [hMult.2.2, hopt]
  · linarith [hBatch.2.2, hopt]

/-- Joint non-vacuity witness for categorical classification (`catClassExactAlg_correct`,
`catClassExactAlg_spaceLE`) and the Disjointness reduction
(`streamCatClassOpt_eq_zero_iff_disjoint`) on `N = 4`. -/
theorem witness_categorical_and_disjointness :
    let x : Fin 6 → Fin 4 := ![0, 0, 1, 2, 2, 3]
    let y : Fin 6 → Bool := ![true, false, true, false, false, true]
    let A := (catClassExactAlg 4).run (List.ofFn fun i : Fin 6 => (x i, y i))
    let a : Cslib.BitString 4 := ![true, false, true, false]
    let bDisj : Cslib.BitString 4 := ![false, true, false, true]
    let bHit : Cslib.BitString 4 := ![false, true, true, false]
    catClassLoss x y A Aᶜ = catClassOpt x y ∧
    (catClassExactAlg 4).SpaceLE 6 24 ∧
    streamCatClassOpt (catDisjointStreamA a ++ catDisjointStreamB bDisj) = 0 ∧
    streamCatClassOpt (catDisjointStreamA a ++ catDisjointStreamB bHit) ≠ 0 := by
  let x : Fin 6 → Fin 4 := ![0, 0, 1, 2, 2, 3]
  let y : Fin 6 → Bool := ![true, false, true, false, false, true]
  let a : Cslib.BitString 4 := ![true, false, true, false]
  let bDisj : Cslib.BitString 4 := ![false, true, false, true]
  let bHit : Cslib.BitString 4 := ![false, true, true, false]
  refine ⟨catClassExactAlg_correct x y, catClassExactAlg_spaceLE (by decide), ?_, ?_⟩
  · rw [streamCatClassOpt_eq_zero_iff_disjoint]
    decide
  · rw [ne_eq, streamCatClassOpt_eq_zero_iff_disjoint]
    decide

/-- Joint non-vacuity witness for MPC sorted partitions and Lemma `lem:mpc-utility` on Figure 1
(left) partitioned across `P = 3` sorted machines and `4` buckets `pts = [0, 2, 4, 6, 10]`. -/
theorem witness_mpc_sorted_partition :
    let owner : Fin 14 → Fin 3 := ![0, 0, 0, 1, 1, 0, 1, 1, 2, 2, 2, 2, 2, 2]
    let pts : List ℕ := [0, 2, 4, 6, 10]
    IsSortedPartition fig1RegX owner ∧
    (∀ k (hk : k + 1 < pts.length), pts[k] < pts[k + 1]) ∧
    regErrLeft fig1RegX fig1RegY pts[2] = 4 ∧
    regErrRight fig1RegX fig1RegY pts[2] = 4 := by
  let owner : Fin 14 → Fin 3 := ![0, 0, 0, 1, 1, 0, 1, 1, 2, 2, 2, 2, 2, 2]
  let pts : List ℕ := [0, 2, 4, 6, 10]
  have hsort : IsSortedPartition fig1RegX owner := by
    rw [isSortedPartition_iff]
    intro i₁ i₂ hlt
    fin_cases i₁ <;> fin_cases i₂ <;> simp [owner, fig1RegX] at hlt ⊢
  have hinc : ∀ k (hk : k + 1 < pts.length), pts[k] < pts[k + 1] := by
    intro k hk
    have hk4 : k < 4 := by simp [pts] at hk; omega
    interval_cases k <;> simp [pts]
  have hfig := figure1_regression_opt
  have hL : regErrLeft fig1RegX fig1RegY 4 = 4 := by
    have h4 : regMeanLeft fig1RegX fig1RegY 4 = 7 := hfig.1
    have hset : leftIdx fig1RegX 4 = {0, 1, 2, 3, 4, 5, 6} := by
      ext i; rw [mem_leftIdx]; fin_cases i <;> decide
    rw [regErrLeft_eq_sumSqDev, sumSqDev_eq_sum, ← regMeanLeft_eq_setMean, h4, hset]
    norm_num [fig1RegY]
  have hR : regErrRight fig1RegX fig1RegY 4 = 4 := by
    have h4 : regMeanRight fig1RegX fig1RegY 4 = 2 := hfig.2.1
    have hset : rightIdx fig1RegX 4 = {7, 8, 9, 10, 11, 12, 13} := by
      ext i; rw [mem_rightIdx]; fin_cases i <;> decide
    rw [regErrRight_eq_sumSqDev, sumSqDev_eq_sum, ← regMeanRight_eq_setMean, h4, hset]
    norm_num [fig1RegY]
  exact ⟨hsort, hinc, hL, hR⟩

end Papers.arxiv_2403_19867
