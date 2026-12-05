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

public import CslibFrontier.Computability.Streaming.Basic
public import Papers.arxiv_2403_19867.Defs
public import Papers.arxiv_2403_19867.MonotoneSearch
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regression Decision-Tree Split Algorithms in Data Streams

This module formalizes the core structural lemmas, Algorithm 1, and Algorithm 3 from Section 2 of
"Constructing Decision Trees from Data Streams" (`arXiv:2403.19867`, `main.tex` lines 176–188,
320–463, 582–658). Algorithm 2 (2-pass additive approximation) is formalized in
`Papers.arxiv_2403_19867.RegressionAdditive`.

- **Lemma `lem:monotonicity`** (`main.tex:372–398`): Monotonicity of sum of squared deviations
  (`sumSqDev_mono`, `sumSqDev_finset_mono`, `regErrLeft_mono`, `regErrRight_anti`).
- **Lemma `lem:split-point`** (`main.tex:405–463`): Split-point stability bound
  `L(j') ≤ L(j) + 5 b M² / (4 m)` (`regLoss_le_add_of_lt`).
- **Algorithm 1 & Theorem `thm:main-regression` (1)** (`main.tex:179`, `326–366`):
  Exact 1-pass streaming algorithm (`regExactAlg`), algebraic moment-expansion identity
  (`regErrLeft_eq_moments`, `regErrRight_eq_moments`, `regLoss_eq_moments`), optimality
  (`regExactAlg_correct`), `O(D)` active-key bound (`regExactAlg_keys_card`), and bit-level
  `Cslib.Streaming.Algorithm.SpaceLE` bound on finite-word labels (`regExactWordAlg_spaceLE`).
- **Algorithm 3 & Theorem `thm:main-regression` (3)–(4)** (`main.tex:184–187`, `582–657`):
  Compiling counterexample (`alg3_literal_grid_counterexample`) demonstrating that starting
  Algorithm 3's geometric grid at `1 + ε` misses nonzero errors in `(0, 1)` (even on `{0, 1}`
  labels), the discretization error floor (`sumSqDev_ge_of_grid`), the repaired `O(log N)`-pass
  `(1 + ε)`-approximation (`regressionMultiplicative_correct`), and the `O(1/β)`-pass
  `Õ(N^β / ε²)`-space batched algorithm (`regressionBatchedMultiplicative_correct`).
-/

public section

namespace Papers.arxiv_2403_19867

open Finset Cslib.Probability.PMF
open scoped unitInterval BigOperators

/-! ### Lemma `lem:monotonicity` (`main.tex:372–398`) -/

/-- **Lemma `lem:monotonicity` (indexed form, `main.tex:372–398`)**: For any subset `s' ⊆ s` of
indices and real values `z`, the sum of squared deviations about the mean satisfies
`g(s') ≤ g(s)`. -/
theorem sumSqDev_mono {ι : Type*} {s' s : Finset ι} (hsub : s' ⊆ s)
    (z : ι → ℝ) :
    sumSqDev s' z ≤ sumSqDev s z := by
  classical
  have hpart : sumSqDev s z =
      (∑ i ∈ s', (z i - setMean s z) ^ 2) + ∑ i ∈ s \ s', (z i - setMean s z) ^ 2 := by
    rw [sumSqDev_eq_sum, ← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hsub]
  have hrest : 0 ≤ ∑ i ∈ s \ s', (z i - setMean s z) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbias := sum_sq_sub_eq_sumSqDev_add s' z (setMean s z)
  have hsq : 0 ≤ (s'.card : ℝ) * (setMean s' z - setMean s z) ^ 2 := by positivity
  linarith

/-- **Lemma `lem:monotonicity` (Finset form, `main.tex:372–378`)**: For finite sets of reals
`S' ⊆ S`, `g(S') ≤ g(S)`. -/
theorem sumSqDev_finset_mono {S' S : Finset ℝ} (hsub : S' ⊆ S) :
    sumSqDev S' id ≤ sumSqDev S id :=
  sumSqDev_mono hsub id

/-- Left regression squared error `Error_left(j)` is monotonically non-decreasing in `j`. -/
theorem regErrLeft_mono {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    regErrLeft x y j₁ ≤ regErrLeft x y j₂ := by
  rw [regErrLeft_eq_sumSqDev, regErrLeft_eq_sumSqDev]
  exact sumSqDev_mono (leftIdx_mono x h) y

/-- Right regression squared error `Error_right(j)` is monotonically non-increasing in `j`. -/
theorem regErrRight_anti {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    regErrRight x y j₂ ≤ regErrRight x y j₁ := by
  rw [regErrRight_eq_sumSqDev, regErrRight_eq_sumSqDev]
  exact sumSqDev_mono (rightIdx_anti x h) y

/-! ### Lemma `lem:split-point` (`main.tex:405–463`) -/

/-- **Lemma `lem:split-point` (`main.tex:405–463`)**: For any `j ≤ j'` and labels `y_i ∈ [0, M]`,
letting `b = ∑ [j < x_i ≤ j']`, we have `L(j') ≤ L(j) + 5 b M² / (4 m)`. -/
theorem regLoss_le_add_of_lt {m : ℕ} (hm : 0 < m) (x : Fin m → ℕ) {y : Fin m → ℝ} {M : ℝ}
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ M) {j j' : ℕ} (hjj' : j ≤ j') :
    regLoss x y j' ≤ regLoss x y j + (5 * (iocCount x j j' : ℝ) * M ^ 2) / (4 * (m : ℝ)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set L1 := leftIdx x j
  set L2 := leftIdx x j'
  set mid := Finset.univ.filter fun i : Fin m => j < x i ∧ x i ≤ j'
  have hmid_card : mid.card = iocCount x j j' := (iocCount_eq_card x j j').symm
  have hdisj : Disjoint L1 mid := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [mem_leftIdx] at hi1
    simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at hi2
    omega
  have hunion : L1 ∪ mid = L2 := by
    ext i
    simp only [Finset.mem_union, L1, L2, mid, mem_leftIdx, Finset.mem_filter, Finset.mem_univ,
      true_and]
    omega
  have hcard_union : L2.card = L1.card + mid.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  -- Decompose regErrLeft at j' into L1 and mid
  have hL2_decomp : regErrLeft x y j' =
      regErrLeft x y j + (L1.card : ℝ) * (regMeanLeft x y j - regMeanLeft x y j') ^ 2 +
        ∑ i ∈ mid, (y i - regMeanLeft x y j') ^ 2 := by
    rw [regErrLeft_eq_sumSqDev, sumSqDev_eq_sum]
    change ∑ i ∈ L2, (y i - setMean L2 y) ^ 2 = _
    rw [← hunion, Finset.sum_union hdisj, hunion]
    have hL1_bias := sum_sq_sub_eq_sumSqDev_add L1 y (setMean L2 y)
    rw [hL1_bias, ← regErrLeft_eq_sumSqDev, ← regMeanLeft_eq_setMean, ← regMeanLeft_eq_setMean]
  -- Bound the middle term ∑_{i ∈ mid} (y_i - μ(j'))² ≤ b M²
  have hmid_bound : ∑ i ∈ mid, (y i - regMeanLeft x y j') ^ 2 ≤ (mid.card : ℝ) * M ^ 2 := by
    rcases mid.eq_empty_or_nonempty with hme | hmne
    · simp [hme]
    · have hL2ne : L2.Nonempty := by
        obtain ⟨i0, hi0⟩ := hmne
        exact ⟨i0, hunion ▸ Finset.mem_union_right L1 hi0⟩
      have hμ2 : regMeanLeft x y j' ∈ Set.Icc 0 M := by
        rw [regMeanLeft_eq_setMean]
        exact setMean_mem_Icc hL2ne fun i _ => hy i
      calc ∑ i ∈ mid, (y i - regMeanLeft x y j') ^ 2
          ≤ ∑ _i ∈ mid, M ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have habs : |y i - regMeanLeft x y j'| ≤ M := by
              rw [abs_le]
              exact ⟨by linarith [(hy i).1, hμ2.2], by linarith [(hy i).2, hμ2.1]⟩
            rw [← sq_abs (y i - regMeanLeft x y j')]
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (mid.card : ℝ) * M ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Bound a * (μ(j) - μ(j'))² ≤ b M² / 4
  have hshift_bound :
      (L1.card : ℝ) * (regMeanLeft x y j - regMeanLeft x y j') ^ 2 ≤
        (mid.card : ℝ) * M ^ 2 / 4 := by
    rcases Nat.eq_zero_or_pos L1.card with ha0 | ha_pos
    · rw [ha0, Nat.cast_zero, zero_mul]
      positivity
    · rcases Nat.eq_zero_or_pos mid.card with hb0 | hb_pos
      · have hme : mid = ∅ := Finset.card_eq_zero.mp hb0
        have hEq : L1 = L2 := by rw [← hunion, hme, Finset.union_empty]
        rw [regMeanLeft_eq_setMean, regMeanLeft_eq_setMean]
        change (L1.card : ℝ) * (setMean L1 y - setMean L2 y) ^ 2 ≤ _
        rw [hEq, sub_self, sq, mul_zero, mul_zero, hb0, Nat.cast_zero, zero_mul, zero_div]
      · set a : ℝ := (L1.card : ℝ)
        set b : ℝ := (mid.card : ℝ)
        have haR : 0 < a := Nat.cast_pos.mpr ha_pos
        have hbR : 0 < b := Nat.cast_pos.mpr hb_pos
        have habR : 0 < a + b := by linarith
        set SL : ℝ := ∑ i ∈ L1, y i
        set SM : ℝ := ∑ i ∈ mid, y i
        have hSL0 : 0 ≤ SL := Finset.sum_nonneg fun i _ => (hy i).1
        have hSLM : SL ≤ a * M := by
          calc SL ≤ ∑ _i ∈ L1, M := Finset.sum_le_sum fun i _ => (hy i).2
            _ = a * M := by rw [Finset.sum_const, nsmul_eq_mul]
        have hSM0 : 0 ≤ SM := Finset.sum_nonneg fun i _ => (hy i).1
        have hSMM : SM ≤ b * M := by
          calc SM ≤ ∑ _i ∈ mid, M := Finset.sum_le_sum fun i _ => (hy i).2
            _ = b * M := by rw [Finset.sum_const, nsmul_eq_mul]
        have hsum_L2 : ∑ i ∈ L2, y i = SL + SM := by
          rw [← hunion, Finset.sum_union hdisj]
        have hcard_L2R : (L2.card : ℝ) = a + b := by
          rw [hcard_union, Nat.cast_add]
        have hdiff : regMeanLeft x y j - regMeanLeft x y j' =
            (b * SL - a * SM) / (a * (a + b)) := by
          rw [regMeanLeft_eq_setMean, regMeanLeft_eq_setMean, setMean_eq_div, setMean_eq_div]
          change SL / a - (∑ i ∈ L2, y i) / (L2.card : ℝ) = _
          rw [hsum_L2, hcard_L2R]
          field_simp
          ring
        have hnum_abs : |b * SL - a * SM| ≤ a * b * M := by
          rw [abs_le]
          constructor <;> nlinarith
        have habs_diff : |regMeanLeft x y j - regMeanLeft x y j'| ≤ b * M / (a + b) := by
          rw [hdiff, abs_div, abs_of_pos (mul_pos haR habR)]
          calc |b * SL - a * SM| / (a * (a + b))
              ≤ (a * b * M) / (a * (a + b)) :=
                div_le_div_of_nonneg_right hnum_abs (mul_pos haR habR).le
            _ = b * M / (a + b) := by field_simp
        have hsq_diff : (regMeanLeft x y j - regMeanLeft x y j') ^ 2 ≤ (b * M / (a + b)) ^ 2 := by
          rw [← sq_abs (regMeanLeft x y j - regMeanLeft x y j')]
          exact pow_le_pow_left₀ (abs_nonneg _) habs_diff 2
        have hamgm : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
        have hfrac : a * (b * M / (a + b)) ^ 2 ≤ b * M ^ 2 / 4 := by
          rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (pow_pos habR 2) (by norm_num)]
          nlinarith [sq_nonneg M]
        exact (mul_le_mul_of_nonneg_left hsq_diff haR.le).trans hfrac
  have hR_mono : regErrRight x y j' ≤ regErrRight x y j := regErrRight_anti x y hjj'
  have hmL : (m : ℝ) * regLoss x y j' ≤
      (m : ℝ) * regLoss x y j + (5 * (iocCount x j j' : ℝ) * M ^ 2) / 4 := by
    rw [mul_regLoss_eq hm, mul_regLoss_eq hm, hL2_decomp, ← hmid_card]
    linarith
  rw [← le_div_iff₀' hmR] at hmL
  refine hmL.trans_eq ?_
  field_simp

/-! ### Exact Moment Expansion & Algorithm 1 (`thm:main-regression` (1), `main.tex:326–366`) -/

/-- Exact moment expansion of `sumSqDev s y` in terms of count `A = |s|`, linear sum `B = ∑ y_i`,
and quadratic sum `C = ∑ y_i²`. -/
theorem sumSqDev_eq_moments {ι : Type*} (s : Finset ι) (y : ι → ℝ) :
    sumSqDev s y =
      (∑ i ∈ s, y i ^ 2) + (setMean s y) ^ 2 * (s.card : ℝ) -
        2 * setMean s y * (∑ i ∈ s, y i) := by
  have hexp : ∀ i ∈ s,
      (y i - setMean s y) ^ 2 = y i ^ 2 + (setMean s y) ^ 2 - 2 * setMean s y * y i := by
    intro i _
    ring
  rw [sumSqDev_eq_sum, Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- Value-level count accumulator `A_t = ∑ [x_i = t]` (`main.tex:331`). -/
def valCount {m : ℕ} (x : Fin m → ℕ) (t : ℕ) : ℕ :=
  #{i : Fin m | x i = t}

/-- Value-level linear sum accumulator `B_t = ∑ [x_i = t] y_i` (`main.tex:331`). -/
def valSum {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) (t : ℕ) : ℝ :=
  ∑ i : Fin m, if x i = t then y i else 0

/-- Value-level quadratic sum accumulator `C_t = ∑ [x_i = t] y_i²` (`main.tex:331`). -/
def valSqSum {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) (t : ℕ) : ℝ :=
  ∑ i : Fin m, if x i = t then y i ^ 2 else 0

/-- Partitioning a finite sum over `leftIdx x j` by distinct observation values `t ∈ image x`
with `t ≤ j`. -/
private theorem sum_leftIdx_eq_sum_vals {m : ℕ} (x : Fin m → ℕ) (f : Fin m → ℝ) (j : ℕ) :
    ∑ i ∈ leftIdx x j, f i =
      ∑ t ∈ (Finset.univ.image x).filter (· ≤ j), ∑ i : Fin m, if x i = t then f i else 0 := by
  have h1 : ∀ t ∈ (Finset.univ.image x).filter (· ≤ j),
      (∑ i : Fin m, if x i = t then f i else 0) =
        ∑ i ∈ (Finset.univ.filter fun i => x i = t), f i := by
    intro t _
    rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion]
  · congr 1
    ext i
    simp only [mem_leftIdx, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · intro hle
      exact ⟨x i, ⟨⟨i, rfl⟩, hle⟩, rfl⟩
    · rintro ⟨t, ⟨-, htle⟩, rfl⟩
      exact htle
  · intro t₁ _ t₂ _ hne
    exact Finset.disjoint_left.mpr fun i hi1 hi2 => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      exact hne (hi1.symm.trans hi2)

/-- Partitioning a finite sum over `rightIdx x j` by distinct observation values `t ∈ image x`
with `t > j`. -/
private theorem sum_rightIdx_eq_sum_vals {m : ℕ} (x : Fin m → ℕ) (f : Fin m → ℝ) (j : ℕ) :
    ∑ i ∈ rightIdx x j, f i =
      ∑ t ∈ (Finset.univ.image x).filter (j < ·), ∑ i : Fin m, if x i = t then f i else 0 := by
  have h1 : ∀ t ∈ (Finset.univ.image x).filter (j < ·),
      (∑ i : Fin m, if x i = t then f i else 0) =
        ∑ i ∈ (Finset.univ.filter fun i => x i = t), f i := by
    intro t _
    rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion]
  · congr 1
    ext i
    simp only [mem_rightIdx, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · intro hlt
      exact ⟨x i, ⟨⟨i, rfl⟩, hlt⟩, rfl⟩
    · rintro ⟨t, ⟨-, htlt⟩, rfl⟩
      exact htlt
  · intro t₁ _ t₂ _ hne
    exact Finset.disjoint_left.mpr fun i hi1 hi2 => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      exact hne (hi1.symm.trans hi2)

/-- Algebraic identity for left regression error from `(A_t, B_t, C_t)` (`main.tex:342`, `364`). -/
theorem regErrLeft_eq_moments {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) (j : ℕ) :
    let K := (Finset.univ.image x).filter (· ≤ j)
    regErrLeft x y j =
      (∑ t ∈ K, valSqSum x y t) +
        (regMeanLeft x y j) ^ 2 * (∑ t ∈ K, (valCount x t : ℝ)) -
        2 * regMeanLeft x y j * (∑ t ∈ K, valSum x y t) := by
  intro K
  rw [regErrLeft_eq_sumSqDev, sumSqDev_eq_moments, ← regMeanLeft_eq_setMean]
  have hA : ((leftIdx x j).card : ℝ) = ∑ t ∈ K, (valCount x t : ℝ) := by
    have h1 := sum_leftIdx_eq_sum_vals x (fun _ => (1 : ℝ)) j
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [valCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
  have hB : ∑ i ∈ leftIdx x j, y i = ∑ t ∈ K, valSum x y t := sum_leftIdx_eq_sum_vals x y j
  have hC : ∑ i ∈ leftIdx x j, y i ^ 2 = ∑ t ∈ K, valSqSum x y t :=
    sum_leftIdx_eq_sum_vals x (fun i => y i ^ 2) j
  rw [hA, hB, hC]

/-- Algebraic identity for right regression error from `(A_t, B_t, C_t)` (`main.tex:342`, `364`). -/
theorem regErrRight_eq_moments {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) (j : ℕ) :
    let K := (Finset.univ.image x).filter (j < ·)
    regErrRight x y j =
      (∑ t ∈ K, valSqSum x y t) +
        (regMeanRight x y j) ^ 2 * (∑ t ∈ K, (valCount x t : ℝ)) -
        2 * regMeanRight x y j * (∑ t ∈ K, valSum x y t) := by
  intro K
  rw [regErrRight_eq_sumSqDev, sumSqDev_eq_moments, ← regMeanRight_eq_setMean]
  have hA : ((rightIdx x j).card : ℝ) = ∑ t ∈ K, (valCount x t : ℝ) := by
    have h1 := sum_rightIdx_eq_sum_vals x (fun _ => (1 : ℝ)) j
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [valCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
  have hB : ∑ i ∈ rightIdx x j, y i = ∑ t ∈ K, valSum x y t := sum_rightIdx_eq_sum_vals x y j
  have hC : ∑ i ∈ rightIdx x j, y i ^ 2 = ∑ t ∈ K, valSqSum x y t :=
    sum_rightIdx_eq_sum_vals x (fun i => y i ^ 2) j
  rw [hA, hB, hC]

/-- Exact loss formula computed in Algorithm 1 (`main.tex:342`, `358–365`). -/
theorem regLoss_eq_moments {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) (j : ℕ) :
    let KL := (Finset.univ.image x).filter (· ≤ j)
    let KR := (Finset.univ.image x).filter (j < ·)
    regLoss x y j =
      (((∑ t ∈ KL, valSqSum x y t) + (regMeanLeft x y j) ^ 2 * (∑ t ∈ KL, (valCount x t : ℝ)) -
          2 * regMeanLeft x y j * (∑ t ∈ KL, valSum x y t)) +
        ((∑ t ∈ KR, valSqSum x y t) + (regMeanRight x y j) ^ 2 * (∑ t ∈ KR, (valCount x t : ℝ)) -
          2 * regMeanRight x y j * (∑ t ∈ KR, valSum x y t))) / (m : ℝ) := by
  rw [regLoss_eq_div, regErrLeft_eq_moments, regErrRight_eq_moments]

/-- Evaluating `L(j)` only at the `D` distinct observed values `{x_1, ..., x_m}` attains `regOpt`
over all `[1, N]` (for `m > 0`). -/
theorem exists_mem_image_regLoss_eq_regOpt {N m : ℕ} (hm : 0 < m) (hN : 0 < N)
    (x : Fin m → ℕ) (y : Fin m → ℝ) :
    ∃ j ∈ Finset.univ.image x, regLoss x y j = regOpt N x y := by
  obtain ⟨jStar, hj1, hjN, hopt⟩ := exists_regLoss_eq_regOpt hN x y
  set S := Finset.univ.image x
  have hSne : S.Nonempty := ⟨x ⟨0, hm⟩, Finset.mem_image.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩⟩
  set Sle := S.filter (· ≤ jStar)
  by_cases hle : Sle.Nonempty
  · set j := Sle.max' hle
    have hj_mem : j ∈ S := (Finset.mem_filter.mp (Finset.max'_mem Sle hle)).1
    have hj_le : j ≤ jStar := (Finset.mem_filter.mp (Finset.max'_mem Sle hle)).2
    have hL_eq : leftIdx x j = leftIdx x jStar := by
      ext i
      simp only [mem_leftIdx]
      constructor
      · intro h
        exact h.trans hj_le
      · intro h
        have hi_mem : x i ∈ Sle :=
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, h⟩
        exact Finset.le_max' Sle (x i) hi_mem
    have hR_eq : rightIdx x j = rightIdx x jStar := by
      ext i
      simp only [mem_rightIdx]
      constructor
      · intro h
        by_contra hle'
        push Not at hle'
        have hi_mem : x i ∈ Sle :=
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hle'⟩
        have hle_max := Finset.le_max' Sle (x i) hi_mem
        omega
      · intro h
        omega
    have hloss : regLoss x y j = regLoss x y jStar := by
      rw [regLoss_eq_div, regLoss_eq_div, regErrLeft_eq_sumSqDev, regErrLeft_eq_sumSqDev,
        regErrRight_eq_sumSqDev, regErrRight_eq_sumSqDev, hL_eq, hR_eq]
    exact ⟨j, hj_mem, hloss.trans hopt⟩
  · -- No x_i ≤ jStar, so all x_i > jStar; taking j = max(S) puts all x_i ≤ j with identical loss
    set j := S.max' hSne
    have hj_mem : j ∈ S := Finset.max'_mem S hSne
    have hL_star : leftIdx x jStar = ∅ := by
      ext i
      simp only [mem_leftIdx, Finset.notMem_empty, iff_false, not_le]
      by_contra hle'
      push Not at hle'
      exact hle ⟨x i, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hle'⟩⟩
    have hR_star : rightIdx x jStar = Finset.univ := by
      rw [← leftIdx_union_rightIdx x jStar, hL_star, Finset.empty_union]
    have hL_j : leftIdx x j = Finset.univ := by
      ext i
      simp only [mem_leftIdx, Finset.mem_univ, iff_true]
      exact Finset.le_max' S (x i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    have hR_j : rightIdx x j = ∅ := by
      ext i
      simp only [mem_rightIdx, Finset.notMem_empty, iff_false, not_lt]
      exact Finset.le_max' S (x i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    have hloss : regLoss x y j = regLoss x y jStar := by
      rw [regLoss_eq_div, regLoss_eq_div, regErrLeft_eq_sumSqDev, regErrLeft_eq_sumSqDev,
        regErrRight_eq_sumSqDev, regErrRight_eq_sumSqDev, hL_star, hR_star, hL_j, hR_j,
        sumSqDev_empty, add_zero, zero_add]
    exact ⟨j, hj_mem, hloss.trans hopt⟩

/-- State of Algorithm 1 (`alg:regression-exact`): set of observed distinct keys `keys` together
with per-key accumulators `(A_t, B_t, C_t)` and total stream length `count`. -/
@[ext] structure RegExactState where
  /-- Set of distinct observed `x`-values seen so far (`|keys| = D`). -/
  keys : Finset ℕ
  /-- Total count of items processed so far. -/
  total : ℕ
  /-- Per-key count `A_t`. -/
  accA : ℕ → ℕ
  /-- Per-key sum `B_t`. -/
  accB : ℕ → ℝ
  /-- Per-key squared sum `C_t`. -/
  accC : ℕ → ℝ

/-- Evaluate regression MSE at split `j` directly from a `RegExactState` via prefix/suffix sums
over `st.keys` (`main.tex:336–343`). -/
noncomputable def RegExactState.evalLoss (st : RegExactState) (j : ℕ) : ℝ :=
  let KL := st.keys.filter (· ≤ j)
  let KR := st.keys.filter (j < ·)
  let sumAL : ℝ := ∑ t ∈ KL, (st.accA t : ℝ)
  let sumBL : ℝ := ∑ t ∈ KL, st.accB t
  let sumCL : ℝ := ∑ t ∈ KL, st.accC t
  let sumAR : ℝ := ∑ t ∈ KR, (st.accA t : ℝ)
  let sumBR : ℝ := ∑ t ∈ KR, st.accB t
  let sumCR : ℝ := ∑ t ∈ KR, st.accC t
  let μ := sumBL / sumAL
  let γ := sumBR / sumAR
  ((sumCL + μ ^ 2 * sumAL - 2 * μ * sumBL) + (sumCR + γ ^ 2 * sumAR - 2 * γ * sumBR)) /
    (st.total : ℝ)

/-- **Algorithm 1 (`alg:regression-exact`, `main.tex:326–348`)** as a 1-pass
`Cslib.Streaming.Algorithm`. -/
noncomputable def regExactAlg : Cslib.Streaming.Algorithm RegExactState (ℕ × ℝ) ℕ where
  init := ⟨∅, 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
  update st item :=
    ⟨insert item.1 st.keys,
      st.total + 1,
      fun t => if t = item.1 then st.accA t + 1 else st.accA t,
      fun t => if t = item.1 then st.accB t + item.2 else st.accB t,
      fun t => if t = item.1 then st.accC t + item.2 ^ 2 else st.accC t⟩
  output st :=
    if hne : st.keys.Nonempty then
      Classical.choose (Finset.exists_min_image st.keys st.evalLoss hne)
    else 1

private theorem regExactAlg_state_spec (s : List (ℕ × ℝ)) :
    let st := regExactAlg.state s
    st.keys = (Finset.univ.image fun i : Fin s.length => (s[i]).1) ∧
    st.total = s.length ∧
    (∀ t, st.accA t = valCount (fun i : Fin s.length => (s[i]).1) t) ∧
    (∀ t, st.accB t = valSum (fun i : Fin s.length => (s[i]).1) (fun i => (s[i]).2) t) ∧
    (∀ t, st.accC t = valSqSum (fun i : Fin s.length => (s[i]).1) (fun i => (s[i]).2) t) := by
  induction s using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [Cslib.Streaming.Algorithm.state, Cslib.Streaming.Algorithm.stateFrom_nil,
        regExactAlg],
      by simp [Cslib.Streaming.Algorithm.state, Cslib.Streaming.Algorithm.stateFrom_nil,
        regExactAlg], ?_, ?_, ?_⟩ <;>
      intro t <;> simp [Cslib.Streaming.Algorithm.state, Cslib.Streaming.Algorithm.stateFrom_nil,
        regExactAlg, valCount, valSum, valSqSum]
  | append_singleton s a ih =>
    obtain ⟨hk, htot, hA, hB, hC⟩ := ih
    rw [Cslib.Streaming.Algorithm.state_append, Cslib.Streaming.Algorithm.stateFrom_cons,
      Cslib.Streaming.Algorithm.stateFrom_nil]
    set n := s.length
    have hlen : (s ++ [a]).length = n + 1 := by simp [n]
    have hget_cast : ∀ i : Fin n, (s ++ [a])[Fin.cast hlen.symm i.castSucc] = s[i] := fun i => by
      simp [List.getElem_append_left i.2]
    have hget_last : (s ++ [a])[Fin.cast hlen.symm (Fin.last n)] = a := by
      simp [n]
    have hsum_split : ∀ (F : ℕ × ℝ → ℝ),
        (∑ i : Fin (s ++ [a]).length, F (s ++ [a])[i]) =
          (∑ i : Fin n, F s[i]) + F a := by
      intro F
      rw [← Equiv.sum_comp (finCongr hlen).symm, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [finCongr, List.getElem_append_left i.2]
      · simp [finCongr, n]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change insert a.1 (regExactAlg.state s).keys = _
      rw [hk]
      ext t
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨i, rfl⟩)
        · exact ⟨Fin.cast hlen.symm (Fin.last n), by simp [hget_last]⟩
        · exact ⟨Fin.cast hlen.symm i.castSucc, by simp [hget_cast]⟩
      · rintro ⟨i, rfl⟩
        by_cases hi : i.val < n
        · exact Or.inr ⟨⟨i.val, hi⟩, by simp [List.getElem_append_left hi]⟩
        · have heq : i.val = n := by omega
          exact Or.inl (by simp [heq, n])
    · change (regExactAlg.state s).total + 1 = (s ++ [a]).length
      rw [htot, hlen]
    · intro t
      change (if t = a.1 then (regExactAlg.state s).accA t + 1 else (regExactAlg.state s).accA t) =
        valCount (fun i : Fin (s ++ [a]).length => (s ++ [a])[i].1) t
      rw [hA t]
      unfold valCount
      have hcast : ∀ (k : ℕ), (k : ℝ) = (k : ℝ) := fun _ => rfl
      suffices hR : ((if t = a.1 then #{i : Fin n | s[i].1 = t} + 1
            else #{i : Fin n | s[i].1 = t} : ℕ) : ℝ) =
          (#{i : Fin (s ++ [a]).length | (s ++ [a])[i].1 = t} : ℝ) by
        exact_mod_cast hR
      have hc1 : (#{i : Fin (s ++ [a]).length | (s ++ [a])[i].1 = t} : ℝ) =
          ∑ i : Fin (s ++ [a]).length, if (s ++ [a])[i].1 = t then (1 : ℝ) else 0 := by
        simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      have hc2 : (#{i : Fin n | s[i].1 = t} : ℝ) =
          ∑ i : Fin n, if s[i].1 = t then (1 : ℝ) else 0 := by
        simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [hc1, hsum_split (fun p => if p.1 = t then (1 : ℝ) else 0), ← hc2]
      by_cases ht : t = a.1
      · simp [ht]
      · have ht' : a.1 ≠ t := Ne.symm ht
        simp [ht, ht']
    · intro t
      change (if t = a.1 then (regExactAlg.state s).accB t + a.2
          else (regExactAlg.state s).accB t) =
        valSum (fun i : Fin (s ++ [a]).length => (s ++ [a])[i].1) (fun i => (s ++ [a])[i].2) t
      rw [hB t]
      unfold valSum
      rw [hsum_split (fun p => if p.1 = t then p.2 else 0)]
      by_cases ht : t = a.1
      · simp [ht]; rfl
      · have ht' : a.1 ≠ t := Ne.symm ht
        simp [ht, ht']; rfl
    · intro t
      change (if t = a.1 then (regExactAlg.state s).accC t + a.2 ^ 2
          else (regExactAlg.state s).accC t) =
        valSqSum (fun i : Fin (s ++ [a]).length => (s ++ [a])[i].1) (fun i => (s ++ [a])[i].2) t
      rw [hC t]
      unfold valSqSum
      rw [hsum_split (fun p => if p.1 = t then p.2 ^ 2 else 0)]
      by_cases ht : t = a.1
      · simp [ht]; rfl
      · have ht' : a.1 ≠ t := Ne.symm ht
        simp [ht, ht']; rfl

/-- **Theorem `thm:main-regression` (1) (space: `D` distinct entries, `main.tex:179`, `354`)**:
After processing a stream of `(x_i, y_i)` pairs, Algorithm 1 stores accumulators for exactly
`D = distinctCount x` distinct keys. -/
theorem regExactAlg_keys_card {m : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) :
    (regExactAlg.state (List.ofFn fun i : Fin m => (x i, y i))).keys.card = distinctCount x := by
  set s := List.ofFn fun i : Fin m => (x i, y i)
  have hlen : s.length = m := by simp [s]
  have hspec := regExactAlg_state_spec s
  rw [hspec.1, distinctCount_eq_card_image]
  congr 1
  ext t
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨Fin.cast hlen i, ?_⟩
    simp [s]; rfl
  · rintro ⟨i, rfl⟩
    refine ⟨Fin.cast hlen.symm i, ?_⟩
    simp [s]

/-- **Theorem `thm:main-regression` (1) (exactness, `main.tex:179`, `353–366`)**:
Algorithm 1 runs in 1 pass and outputs an optimal split `jOut ∈ [1, N]` with
`regLoss x y jOut = regOpt N x y`. -/
theorem regExactAlg_correct {N m : ℕ} (hm : 0 < m) (hN : 0 < N)
    (x : Fin m → ℕ) (hx : ∀ i, 1 ≤ x i ∧ x i ≤ N) (y : Fin m → ℝ) :
    let jOut := regExactAlg.run (List.ofFn fun i : Fin m => (x i, y i))
    1 ≤ jOut ∧ jOut ≤ N ∧ regLoss x y jOut = regOpt N x y := by
  set s := List.ofFn fun i : Fin m => (x i, y i)
  have hlen : s.length = m := by simp [s]
  have hspec := regExactAlg_state_spec s
  set st := regExactAlg.state s
  have hkeys : st.keys = Finset.univ.image x := by
    rw [hspec.1]
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨Fin.cast hlen i, ?_⟩
      simp [s]; rfl
    · rintro ⟨i, rfl⟩
      refine ⟨Fin.cast hlen.symm i, ?_⟩
      simp [s]
  have heval : ∀ j, st.evalLoss j = regLoss x y j := by
    intro j
    have hx' : (fun i : Fin s.length => s[i].1) = x ∘ Fin.cast hlen := by
      funext i; simp [s]; rfl
    have hy' : (fun i : Fin s.length => s[i].2) = y ∘ Fin.cast hlen := by
      funext i; simp [s]; rfl
    have hA : ∀ t, st.accA t = valCount x t := fun t => by
      rw [hspec.2.2.1 t, hx']
      simp only [valCount]
      refine Finset.card_bij (fun i _ => Fin.cast hlen i) ?_ ?_ ?_
      · intro i hi; simpa using hi
      · intro i₁ _ i₂ _ h; exact Fin.cast_injective hlen h
      · intro i hi; exact ⟨Fin.cast hlen.symm i, by simpa using hi, by simp⟩
    have hB : ∀ t, st.accB t = valSum x y t := fun t => by
      rw [hspec.2.2.2.1 t, hx', hy']
      unfold valSum
      exact Equiv.sum_comp (finCongr hlen) (fun i => if x i = t then y i else 0)
    have hC : ∀ t, st.accC t = valSqSum x y t := fun t => by
      rw [hspec.2.2.2.2 t, hx', hy']
      unfold valSqSum
      exact Equiv.sum_comp (finCongr hlen) (fun i => if x i = t then y i ^ 2 else 0)
    have hmuL : (∑ t ∈ st.keys.filter (· ≤ j), st.accB t) /
        (∑ t ∈ st.keys.filter (· ≤ j), (st.accA t : ℝ)) = regMeanLeft x y j := by
      rw [hkeys, Finset.sum_congr rfl fun t _ => hB t,
        Finset.sum_congr rfl fun t _ => congrArg Nat.cast (hA t)]
      rw [regMeanLeft_eq_setMean, setMean_eq_div, sum_leftIdx_eq_sum_vals x y j]
      congr 1
      have h1 := sum_leftIdx_eq_sum_vals x (fun _ => (1 : ℝ)) j
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [valCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
    have hmuR : (∑ t ∈ st.keys.filter (j < ·), st.accB t) /
        (∑ t ∈ st.keys.filter (j < ·), (st.accA t : ℝ)) = regMeanRight x y j := by
      rw [hkeys, Finset.sum_congr rfl fun t _ => hB t,
        Finset.sum_congr rfl fun t _ => congrArg Nat.cast (hA t)]
      rw [regMeanRight_eq_setMean, setMean_eq_div, sum_rightIdx_eq_sum_vals x y j]
      congr 1
      have h1 := sum_rightIdx_eq_sum_vals x (fun _ => (1 : ℝ)) j
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [valCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
    unfold RegExactState.evalLoss
    dsimp only
    rw [hmuL, hmuR, hspec.2.1, hlen, hkeys]
    rw [Finset.sum_congr rfl fun t _ => hC t,
      Finset.sum_congr rfl fun t _ => hB t,
      Finset.sum_congr rfl fun t _ => congrArg Nat.cast (hA t),
      Finset.sum_congr rfl fun t _ => hC t,
      Finset.sum_congr rfl fun t _ => hB t,
      Finset.sum_congr rfl fun t _ => congrArg Nat.cast (hA t)]
    exact (regLoss_eq_moments x y j).symm
  have hne : st.keys.Nonempty := by
    rw [hkeys]
    exact ⟨x ⟨0, hm⟩, Finset.mem_image.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩⟩
  have hout : regExactAlg.run s =
      Classical.choose (Finset.exists_min_image st.keys st.evalLoss hne) := by
    change (if hne' : st.keys.Nonempty then
      Classical.choose (Finset.exists_min_image st.keys st.evalLoss hne') else 1) = _
    rw [dite_eq_left hne]
  have hmin := Classical.choose_spec (Finset.exists_min_image st.keys st.evalLoss hne)
  obtain ⟨jOpt, hjOpt_mem, hjOpt_eq⟩ := exists_mem_image_regLoss_eq_regOpt hm hN x y
  set jOut := regExactAlg.run s
  have hjOut_mem : jOut ∈ Finset.univ.image x := by
    rw [hout, ← hkeys]
    exact hmin.1
  rcases Finset.mem_image.mp hjOut_mem with ⟨i0, -, hi0⟩
  have hbounds : 1 ≤ jOut ∧ jOut ≤ N := hi0 ▸ hx i0
  refine ⟨hbounds.1, hbounds.2, le_antisymm ?_ (regOpt_le x y hbounds.1 hbounds.2)⟩
  rw [← heval jOut, hout]
  calc st.evalLoss (Classical.choose (Finset.exists_min_image st.keys st.evalLoss hne))
      ≤ st.evalLoss jOpt := hmin.2 jOpt (hkeys ▸ hjOpt_mem)
    _ = regOpt N x y := by rw [heval jOpt, hjOpt_eq]

/-- Finite-word variant of Algorithm 1 (`main.tex:73, 179`) storing exact integer accumulators
`(A_t, B_t, C_t)` for at most `D` distinct values on universe `Fin N` and discrete labels in
`Fin W`, certifying formal bit-space `Cslib.Streaming.Algorithm.SpaceLE`. -/
def regExactWordAlg (N W : ℕ) :
    Cslib.Streaming.Algorithm (Fin N → ℕ × ℕ × ℕ) (Fin N × Fin W) (Fin N → ℕ × ℕ × ℕ) where
  init := fun _ => (0, 0, 0)
  update st item := fun t =>
    if t = item.1 then
      ((st t).1 + 1, (st t).2.1 + item.2.val, (st t).2.2 + item.2.val ^ 2)
    else st t
  output := id

/-- Bit-level space bound for Algorithm 1 on streams of length `≤ m` with at most `N` distinct
observation values and integer labels in `Fin W`: `SpaceLE m b` holds whenever
`((m + 1) * (m * W + 1) * (m * W ^ 2 + 1)) ^ N ≤ 2 ^ b`. -/
theorem regExactWordAlg_spaceLE {N W m b : ℕ}
    (hb : ((m + 1) * (m * W + 1) * (m * W ^ 2 + 1)) ^ N ≤ 2 ^ b) :
    (regExactWordAlg N W).SpaceLE m b := by
  let encTuple :
      (Fin N → Fin (m + 1) × Fin (m * W + 1) × Fin (m * W ^ 2 + 1)) →
        (Fin N → ℕ × ℕ × ℕ) :=
    fun f t => ((f t).1.val, (f t).2.1.val, (f t).2.2.val)
  refine Cslib.Streaming.Algorithm.spaceLE_of_subset_finset
    (T := Finset.univ.image encTuple) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    have hbound : ∀ (l : List (Fin N × Fin W)) (t : Fin N),
        ((regExactWordAlg N W).state l t).1 ≤ l.length ∧
        ((regExactWordAlg N W).state l t).2.1 ≤ l.length * W ∧
        ((regExactWordAlg N W).state l t).2.2 ≤ l.length * W ^ 2 := by
      intro l
      induction l using List.reverseRecOn with
      | nil =>
        intro t
        simp [Cslib.Streaming.Algorithm.state, Cslib.Streaming.Algorithm.stateFrom_nil,
          regExactWordAlg]
      | append_singleton l item ih =>
        intro t
        rw [Cslib.Streaming.Algorithm.state_append, Cslib.Streaming.Algorithm.stateFrom_cons,
          Cslib.Streaming.Algorithm.stateFrom_nil]
        set st := (regExactWordAlg N W).state l
        obtain ⟨h1, h2, h3⟩ := ih t
        have hlen : (l ++ [item]).length = l.length + 1 := by simp
        rw [hlen]
        by_cases ht : t = item.1
        · have hupd : (regExactWordAlg N W).update st item t =
              ((st t).1 + 1, (st t).2.1 + item.2.val, (st t).2.2 + item.2.val ^ 2) := by
            simp [regExactWordAlg, ht]
          rw [hupd]
          dsimp only
          have hitem : item.2.val ≤ W := Nat.le_of_lt item.2.isLt
          have hitem2 : item.2.val ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hitem 2
          refine ⟨by omega, ?_, ?_⟩
          · rw [Nat.add_mul, one_mul]; omega
          · rw [Nat.add_mul, one_mul]; omega
        · have hupd : (regExactWordAlg N W).update st item t = st t := by
            simp [regExactWordAlg, ht]
          rw [hupd]
          refine ⟨by omega, ?_, ?_⟩
          · rw [Nat.add_mul, one_mul]; omega
          · rw [Nat.add_mul, one_mul]; omega
    let g : Fin N → Fin (m + 1) × Fin (m * W + 1) × Fin (m * W ^ 2 + 1) := fun t =>
      (⟨((regExactWordAlg N W).state s t).1,
          Nat.lt_succ_of_le ((hbound s t).1.trans hs)⟩,
       ⟨((regExactWordAlg N W).state s t).2.1,
          Nat.lt_succ_of_le ((hbound s t).2.1.trans (Nat.mul_le_mul_right W hs))⟩,
       ⟨((regExactWordAlg N W).state s t).2.2,
          Nat.lt_succ_of_le ((hbound s t).2.2.trans (Nat.mul_le_mul_right (W ^ 2) hs))⟩)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩)
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← mul_assoc]
    exact hb

/-! ### Algorithm 3 & Theorem `thm:main-regression` (3)–(4) (`main.tex:582–657`) -/

/-- **Counterexample to the literal guess grid in Algorithm 3 (`main.tex:586`)**:
On `N = 3`, `m = 4`, `x = ![1, 1, 2, 3]`, `y = ![0, 1, 0, 0]`, `ε = 1/10`, we have
`regOpt 3 x y = regLoss x y 1 = 1/8` (with left squared error `1/2 < 1` and right squared error
`0`). Running Algorithm 3 with its literal guess grid `{0, 1 + ε, (1 + ε)², ...}` (`intGeomGrid`)
returns `j = 2`, whose loss `regLoss x y 2 = 1/6` strictly exceeds `(1 + 1/10) * regOpt 3 x y`. -/
theorem alg3_literal_grid_counterexample :
    let x : Fin 4 → ℕ := ![1, 1, 2, 3]
    let y : Fin 4 → ℝ := ![0, 1, 0, 0]
    let ε : ℝ := 1 / 10
    let jOut := monotoneGridOptimize 3 (regErrLeft x y) (regErrRight x y) (intGeomGrid 4 ε)
    regOpt 3 x y = 1 / 8 ∧
    jOut = 2 ∧
    (1 + ε) * regOpt 3 x y < regLoss x y jOut := by
  let x : Fin 4 → ℕ := ![1, 1, 2, 3]
  let y : Fin 4 → ℝ := ![0, 1, 0, 0]
  let ε : ℝ := 1 / 10
  have hL1 : regErrLeft x y 1 = 1 / 2 := by
    rw [regErrLeft_eq_sumSqDev, sumSqDev_eq_sum, setMean_eq_div]
    have hset : leftIdx x 1 = {0, 1} := by
      ext i; rw [mem_leftIdx]; fin_cases i <;> decide
    rw [hset]
    norm_num [x, y]
  have hR1 : regErrRight x y 1 = 0 := by
    rw [regErrRight_eq_sumSqDev, sumSqDev_eq_sum, setMean_eq_div]
    have hset : rightIdx x 1 = {2, 3} := by
      ext i; rw [mem_rightIdx]; fin_cases i <;> decide
    rw [hset]
    norm_num [x, y]
  have hL2 : regErrLeft x y 2 = 2 / 3 := by
    rw [regErrLeft_eq_sumSqDev, sumSqDev_eq_sum, setMean_eq_div]
    have hset : leftIdx x 2 = {0, 1, 2} := by
      ext i; rw [mem_leftIdx]; fin_cases i <;> decide
    rw [hset]
    norm_num [x, y]
  have hR2 : regErrRight x y 2 = 0 := by
    rw [regErrRight_eq_sumSqDev, sumSqDev_eq_sum, setMean_eq_div]
    have hset : rightIdx x 2 = {3} := by
      ext i; rw [mem_rightIdx]; fin_cases i <;> decide
    rw [hset]
    norm_num [x, y]
  have hL3 : regErrLeft x y 3 = 3 / 4 := by
    rw [regErrLeft_eq_sumSqDev, sumSqDev_eq_sum, setMean_eq_div]
    have hset : leftIdx x 3 = {0, 1, 2, 3} := by
      ext i; rw [mem_leftIdx]; fin_cases i <;> decide
    rw [hset]
    norm_num [x, y]
  have hR3 : regErrRight x y 3 = 0 := by
    rw [regErrRight_eq_sumSqDev, sumSqDev_eq_sum, setMean_eq_div]
    have hset : rightIdx x 3 = ∅ := by
      ext i; rw [mem_rightIdx]; fin_cases i <;> decide
    rw [hset]
    norm_num
  have hloss1 : regLoss x y 1 = 1 / 8 := by rw [regLoss_eq_div, hL1, hR1]; norm_num
  have hloss2 : regLoss x y 2 = 1 / 6 := by rw [regLoss_eq_div, hL2, hR2]; norm_num
  have hloss3 : regLoss x y 3 = 3 / 16 := by rw [regLoss_eq_div, hL3, hR3]; norm_num
  have hopt : regOpt 3 x y = 1 / 8 := by
    refine le_antisymm (hloss1 ▸ regOpt_le x y le_rfl (by norm_num)) ?_
    obtain ⟨j, hj1, hj3, hj⟩ := exists_regLoss_eq_regOpt (by norm_num : 0 < 3) x y
    rw [← hj]
    interval_cases j <;> linarith [hloss1, hloss2, hloss3]
  have hgrid_pos : ∀ g ∈ intGeomGrid 4 ε, g = 0 ∨ (11 / 10 : ℝ) ≤ g := by
    intro g hg
    rw [mem_intGeomGrid_iff] at hg
    rcases hg with rfl | ⟨k, -, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ?_
      have h1 : (11 / 10 : ℝ) = (1 + ε) ^ 1 := by norm_num [ε]
      rw [h1]
      exact pow_le_pow_right₀ (by norm_num [ε]) (by omega)
  have hsearch_zero : ∀ zR,
      monotoneBinarySearch 3 (regErrLeft x y) (regErrRight x y) 0 zR = none := by
    intro zR
    refine monotoneBinarySearch_eq_none_of_infeasible fun j hj1 hj3 hfeas => ?_
    interval_cases j <;> linarith [hL1, hL2, hL3, hfeas.1]
  have hsearch_pos : ∀ zL zR, (11 / 10 : ℝ) ≤ zL → 0 ≤ zR →
      monotoneBinarySearch 3 (regErrLeft x y) (regErrRight x y) zL zR = some 2 := by
    intro zL zR hzL hzR
    exact monotoneBinarySearch_eq_some_mid (N := 3) (by decide) (by rw [hL2]; linarith)
      (by rw [hR2]; exact hzR)
  have hgrid_nonneg : ∀ g ∈ intGeomGrid 4 ε, 0 ≤ g := by
    intro g hg
    rcases hgrid_pos g hg with rfl | h
    · exact le_rfl
    · linarith
  have hmem_11 : (11 / 10 : ℝ) ∈ intGeomGrid 4 ε := by
    rw [mem_intGeomGrid_iff]
    exact Or.inr ⟨0, Nat.succ_pos _, by norm_num [ε]⟩
  have hmem_0 : (0 : ℝ) ∈ intGeomGrid 4 ε := by
    rw [mem_intGeomGrid_iff]
    exact Or.inl rfl
  have hall_two : ∀ zL ∈ intGeomGrid 4 ε, ∀ zR ∈ intGeomGrid 4 ε, ∀ j,
      monotoneBinarySearch 3 (regErrLeft x y) (regErrRight x y) zL zR = some j → j = 2 := by
    intro zL hzL zR hzR j hj
    rcases hgrid_pos zL hzL with rfl | hge
    · rw [hsearch_zero zR] at hj; cases hj
    · rw [hsearch_pos zL zR hge (hgrid_nonneg zR hzR)] at hj
      injection hj with hEq
      exact hEq.symm
  have hjOut_eq :
      monotoneGridOptimize 3 (regErrLeft x y) (regErrRight x y) (intGeomGrid 4 ε) = 2 :=
    monotoneGridOptimize_eq_of_unique_hit
      ⟨11 / 10, hmem_11, 0, hmem_0, hsearch_pos (11 / 10) 0 le_rfl le_rfl⟩ hall_two
  refine ⟨hopt, hjOut_eq, ?_⟩
  rw [hjOut_eq, hloss2, hopt]
  norm_num [ε]

/-- Discretization floor for squared deviations (`main.tex:73, 84`): if every `y_i` lies on a
fixed-point grid `Δ ℤ` (`Δ > 0`), then every nonzero sum of squared deviations is at least
`Δ² / 2`. -/
theorem sumSqDev_ge_of_grid {ι : Type*} (s : Finset ι) {y : ι → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hgrid : ∀ i ∈ s, ∃ k : ℤ, y i = (k : ℝ) * Δ) :
    sumSqDev s y = 0 ∨ Δ ^ 2 / 2 ≤ sumSqDev s y := by
  classical
  by_cases hall : ∀ a ∈ s, ∀ b ∈ s, y a = y b
  · left
    rcases s.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
    · exact sumSqDev_empty y
    · have hconst : ∀ i ∈ s, y i = y i0 := fun i hi => hall i hi i0 hi0
      have hμ : setMean s y = y i0 := by
        rw [setMean_eq_div, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
          mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i0, hi0⟩).ne')]
      rw [sumSqDev_eq_sum]
      exact Finset.sum_eq_zero fun i hi => by rw [hconst i hi, hμ, sub_self, sq, mul_zero]
  · right
    push Not at hall
    obtain ⟨a, ha, b, hb, hne⟩ := hall
    have hab : a ≠ b := fun h => hne (congrArg y h)
    obtain ⟨ka, hka⟩ := hgrid a ha
    obtain ⟨kb, hkb⟩ := hgrid b hb
    have hkne : ka ≠ kb := fun h => hne (by rw [hka, hkb, h])
    have hdiff_int : (1 : ℝ) ≤ |(ka : ℝ) - (kb : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |ka - kb| := Int.one_le_abs (sub_ne_zero.mpr hkne)
      exact_mod_cast h1
    have hdiff : Δ ≤ |y a - y b| := by
      rw [hka, hkb, ← sub_mul, abs_mul, abs_of_pos hΔ]
      nlinarith
    have hsub : ({a, b} : Finset ι) ⊆ s := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact ha
      · rw [Finset.mem_singleton.mp hi']; exact hb
    have hsum_ge : (y a - setMean s y) ^ 2 + (y b - setMean s y) ^ 2 ≤ sumSqDev s y := by
      rw [sumSqDev_eq_sum]
      calc (y a - setMean s y) ^ 2 + (y b - setMean s y) ^ 2
          = ∑ i ∈ ({a, b} : Finset ι), (y i - setMean s y) ^ 2 := by
            rw [Finset.sum_pair hab]
        _ ≤ ∑ i ∈ s, (y i - setMean s y) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hquad : (y a - y b) ^ 2 / 2 ≤ (y a - setMean s y) ^ 2 + (y b - setMean s y) ^ 2 := by
      nlinarith [sq_nonneg ((y a - setMean s y) + (y b - setMean s y))]
    have hsqΔ : Δ ^ 2 ≤ (y a - y b) ^ 2 := by
      rw [← sq_abs (y a - y b)]
      exact pow_le_pow_left₀ hΔ.le hdiff 2
    linarith

/-- **Theorem `thm:main-regression` (3) (`main.tex:184`, `582–645`)**:
Under the standing machine-word discretization `y_i ∈ Δ ℤ ∩ [0, M]` (`Δ > 0`), running
`monotoneGridOptimize` over `geomGrid (Δ² / 2) (m M²) ε` uses at most `2 * (Nat.log 2 N + 1)`
passes and `(⌈log_{1+ε}(2 m M² / Δ²)⌉₊ + 2)²` parallel guesses, and outputs `jOut ∈ [1, N]`
satisfying `regLoss x y jOut ≤ (1 + ε) * regOpt N x y`. -/
theorem regressionMultiplicative_correct {N m : ℕ} (hN : 0 < N)
    (x : Fin m → ℕ) {y : Fin m → ℝ} {M Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ M) (hgrid : ∀ i, ∃ k : ℤ, y i = (k : ℝ) * Δ) :
    let G := geomGrid (Δ ^ 2 / 2) ((m : ℝ) * M ^ 2) ε
    let jOut := monotoneGridOptimize N (regErrLeft x y) (regErrRight x y) G
    1 ≤ jOut ∧ jOut ≤ N ∧ regLoss x y jOut ≤ (1 + ε) * regOpt N x y := by
  intro G jOut
  obtain ⟨jStar, hj1, hjN, hopt⟩ := exists_regLoss_eq_regOpt hN x y
  have hcovL := exists_mem_geomGrid_approx (δmin := Δ ^ 2 / 2) (U := (m : ℝ) * M ^ 2) (ε := ε)
    (by positivity) hε (regErrLeft_nonneg x y jStar) (regErrLeft_le_mul_sq x hy jStar)
    (by
      rw [regErrLeft_eq_sumSqDev]
      exact sumSqDev_ge_of_grid (leftIdx x jStar) hΔ fun i _ => hgrid i)
  have hcovR := exists_mem_geomGrid_approx (δmin := Δ ^ 2 / 2) (U := (m : ℝ) * M ^ 2) (ε := ε)
    (by positivity) hε (regErrRight_nonneg x y jStar) (regErrRight_le_mul_sq x hy jStar)
    (by
      rw [regErrRight_eq_sumSqDev]
      exact sumSqDev_ge_of_grid (rightIdx x jStar) hΔ fun i _ => hgrid i)
  have hres := monotoneGridOptimize_approx hN
    (fun a b _ hab _ => regErrLeft_mono x y hab)
    (fun a b _ hab _ => regErrRight_anti x y hab)
    hj1 hjN hcovL hcovR
  refine ⟨hres.1, hres.2.1, ?_⟩
  rw [← hopt, regLoss_eq_div, regLoss_eq_div, mul_div_assoc']
  exact div_le_div_of_nonneg_right hres.2.2 (Nat.cast_nonneg m)

/-- **Theorem `thm:main-regression` (4) (`main.tex:186`, `649–657`)**:
For any `β ∈ (0, 1)`, running `monotoneBatchGridOptimize` with `r = batchStepSize N β` and
`rounds = batchRoundCount β = ⌊2 / β⌋₊ + 1` simulates `r` binary-search steps per round using at
most `N ^ β` split queries per guess per round (`Õ(N^β / ε²)` space), in `O(1 / β)` passes, and
outputs `jOut ∈ [1, N]` satisfying `regLoss x y jOut ≤ (1 + ε) * regOpt N x y`. -/
theorem regressionBatchedMultiplicative_correct {N m : ℕ} (hN : 0 < N)
    (x : Fin m → ℕ) {y : Fin m → ℝ} {M Δ ε β : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (hβ0 : 0 < β)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ M) (hgrid : ∀ i, ∃ k : ℤ, y i = (k : ℝ) * Δ) :
    let G := geomGrid (Δ ^ 2 / 2) ((m : ℝ) * M ^ 2) ε
    let jOut := monotoneBatchGridOptimize N (regErrLeft x y) (regErrRight x y) G
      (batchStepSize N β) (batchRoundCount β)
    1 ≤ jOut ∧ jOut ≤ N ∧ regLoss x y jOut ≤ (1 + ε) * regOpt N x y := by
  intro G jOut
  obtain ⟨jStar, hj1, hjN, hopt⟩ := exists_regLoss_eq_regOpt hN x y
  have hcovL := exists_mem_geomGrid_approx (δmin := Δ ^ 2 / 2) (U := (m : ℝ) * M ^ 2) (ε := ε)
    (by positivity) hε (regErrLeft_nonneg x y jStar) (regErrLeft_le_mul_sq x hy jStar)
    (by
      rw [regErrLeft_eq_sumSqDev]
      exact sumSqDev_ge_of_grid (leftIdx x jStar) hΔ fun i _ => hgrid i)
  have hcovR := exists_mem_geomGrid_approx (δmin := Δ ^ 2 / 2) (U := (m : ℝ) * M ^ 2) (ε := ε)
    (by positivity) hε (regErrRight_nonneg x y jStar) (regErrRight_le_mul_sq x hy jStar)
    (by
      rw [regErrRight_eq_sumSqDev]
      exact sumSqDev_ge_of_grid (rightIdx x jStar) hΔ fun i _ => hgrid i)
  have hres := monotoneBatchGridOptimize_approx hN
    (fun a b _ hab _ => regErrLeft_mono x y hab)
    (fun a b _ hab _ => regErrRight_anti x y hab)
    (lt_two_pow_batchRoundCount_mul hN hβ0) hj1 hjN hcovL hcovR
  refine ⟨hres.1, hres.2.1, ?_⟩
  rw [← hopt, regLoss_eq_div, regLoss_eq_div, mul_div_assoc']
  exact div_le_div_of_nonneg_right hres.2.2 (Nat.cast_nonneg m)

end Papers.arxiv_2403_19867
