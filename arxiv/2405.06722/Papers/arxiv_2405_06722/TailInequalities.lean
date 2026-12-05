module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne-Marie George, "Hypergeometric
   Distribution Revisited: Tail Inequalities, Confidence Bounds and Sample Sizes",
   arXiv:2405.06722, https://arxiv.org/abs/2405.06722. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Hypergeometric.Hoeffding
public import PaperLib.Probability.Concentration.Serfling
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import TauCeti.Probability.Distributions.Hypergeometric.Complement
import TauCeti.Probability.Distributions.Hypergeometric.Symmetry

/-!
# Hypergeometric Tail Inequalities, Symmetries, Concentration Bounds, and Comparisons

Formalization of Sections 2 and 3 of Anne-Marie George, *Hypergeometric Distribution Revisited:
Tail Inequalities, Confidence Bounds and Sample Sizes* (`arXiv:2405.06722`, 2024).

## Main declarations

- `Papers.arxiv_2405_06722.hypergeomPMF`: hypergeometric probability mass function
  `h(N, M, n, i) = (hypergeometricMeasure N M n).real {i}`, with explicit binomial ratio formula
  `hypergeomPMF_eq_choose` and worked values `ex1_h_zero` through `ex1_h_five`.
- `Papers.arxiv_2405_06722.prob_abs_dev_ge_eq_lower_add_upper`,
  `Papers.arxiv_2405_06722.ex2_expected_value`,
  `Papers.arxiv_2405_06722.ex2_two_sided_tail`: two-sided deviation decomposition and worked
  Example 2.
- `Papers.arxiv_2405_06722.chvatal_hoeffding_upper_tail_kl`,
  `Papers.arxiv_2405_06722.chvatal_hoeffding_upper_tail`: Chvátal–Hoeffding upper-tail
  inequalities.
- `Papers.arxiv_2405_06722.serfling_upper_tail`: Serfling's finite-population upper-tail
  inequality.
- `Papers.arxiv_2405_06722.upper_lower_tail_complement_nat`,
  `Papers.arxiv_2405_06722.upper_lower_tail_complement_real`: Skala's population-complement
  symmetry.
- `Papers.arxiv_2405_06722.lower_tail_bound_of_upper_tail_bound`,
  `Papers.arxiv_2405_06722.upper_tail_bound_of_lower_tail_bound`: upper/lower tail transfer
  principle for `M`-independent bounds.
- `Papers.arxiv_2405_06722.skala_hoeffding_lower_tail`,
  `Papers.arxiv_2405_06722.serfling_lower_tail`: lower-tail bounds via complement symmetry.
- `Papers.arxiv_2405_06722.upper_lower_tail_unsampled_nat`,
  `Papers.arxiv_2405_06722.upper_lower_tail_unsampled_real`: Dybdahl Ahle's unsampled-set
  symmetry.
- `Papers.arxiv_2405_06722.ahle_hoeffding_lower_tail`,
  `Papers.arxiv_2405_06722.ahle_hoeffding_upper_tail`: refined Hoeffding tail bounds for
  large samples.
- `Papers.arxiv_2405_06722.ahle_serfling_lower_tail`,
  `Papers.arxiv_2405_06722.ahle_serfling_upper_tail`: refined Serfling tail bounds for
  large samples.
- `Papers.arxiv_2405_06722.concentrationBoundB1`, `concentrationBoundB2`,
  `concentrationBoundB3`, `concentrationBoundB4`, and `concentration_bound_B1` through
  `concentration_bound_B4`: two-sided concentration inequalities.
- `Papers.arxiv_2405_06722.bound_B2_lt_B1`, `bound_B4_le_B3`, `bound_B4_lt_B3`,
  `bound_B3_lt_B1_iff`, `bound_B4_lt_B2_iff`: tightness comparisons.

## Source correspondence

- `main.tex` (`arXiv:2405.06722`):
  - Section 2, Example 1.
  - Section 3, Example 2,
    Lemma 1, Lemma 2,
    Lemma 3, Remark 1,
    Corollary 1, Corollary 2,
    Lemma 4, Lemma 5,
    Lemma 6,
    Corollary 3,
    Corollary 4.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_06722

private lemma hypergeometricMeasure_real_eq_inter_le_sample {N M n : ℕ} (hM : M ≤ N) (S : Set ℕ) :
    (TauCeti.Probability.hypergeometricMeasure N M n).real S =
      (TauCeti.Probability.hypergeometricMeasure N M n).real (S ∩ {i : ℕ | i ≤ n}) := by
  rw [Measure.real, Measure.real,
    TauCeti.Probability.hypergeometricMeasure_eq_sum_dirac hM]
  simp only [sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.of_discrete]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases hkS : k ∈ S <;> simp [hkS, hkn]

private lemma hypergeometricMeasure_real_eq_inter_le_marked {N M n : ℕ} (hn : n ≤ N) (S : Set ℕ) :
    (TauCeti.Probability.hypergeometricMeasure N M n).real S =
      (TauCeti.Probability.hypergeometricMeasure N M n).real (S ∩ {i : ℕ | i ≤ M}) := by
  rw [TauCeti.Probability.hypergeometricMeasure_comm]
  exact hypergeometricMeasure_real_eq_inter_le_sample hn S

private lemma hypergeometricMeasure_real_map_sub_sample {N M n : ℕ} (hM : M ≤ N) (P : ℕ → Prop) :
    (TauCeti.Probability.hypergeometricMeasure N (N - M) n).real {j : ℕ | P j} =
      (TauCeti.Probability.hypergeometricMeasure N M n).real {i : ℕ | i ≤ n ∧ P (n - i)} := by
  rw [← TauCeti.Probability.map_sub_hypergeometricMeasure hM]
  have hmap_apply : ((TauCeti.Probability.hypergeometricMeasure N M n).map (fun k ↦ n - k)).real
      {j : ℕ | P j} =
      (TauCeti.Probability.hypergeometricMeasure N M n).real
        ((fun k ↦ n - k) ⁻¹' {j : ℕ | P j}) := by
    rw [Measure.real, Measure.real,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  rw [hmap_apply, hypergeometricMeasure_real_eq_inter_le_sample hM]
  congr 1
  ext i
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

private lemma hypergeometricMeasure_real_map_sub_marked {N M n : ℕ} (hn : n ≤ N)
    (P : ℕ → Prop) :
    (TauCeti.Probability.hypergeometricMeasure N M (N - n)).real {j : ℕ | P j} =
      (TauCeti.Probability.hypergeometricMeasure N M n).real {i : ℕ | i ≤ M ∧ P (M - i)} := by
  rw [TauCeti.Probability.hypergeometricMeasure_comm N M (N - n),
    hypergeometricMeasure_real_map_sub_sample hn P,
    TauCeti.Probability.hypergeometricMeasure_comm N M n]

/-! ### Section 2: Hypergeometric PMF and Example 1 -/

/-- The hypergeometric probability mass function `h(N, M, n, i)`, giving the probability of
drawing `i` positive individuals in a sample of size `n` without replacement from a population of
size `N` containing `M` positive individuals. -/
noncomputable def hypergeomPMF (N M n i : ℕ) : ℝ :=
  (TauCeti.Probability.hypergeometricMeasure N M n).real {i}

/-- Definitional formula for `hypergeomPMF`. -/
theorem hypergeomPMF_def (N M n i : ℕ) :
    hypergeomPMF N M n i = (TauCeti.Probability.hypergeometricMeasure N M n).real {i} := by
  unfold hypergeomPMF
  rfl

/-- Explicit binomial coefficient formula for `hypergeomPMF` when `M ≤ N`. -/
theorem hypergeomPMF_eq_choose {N M n i : ℕ} (hM : M ≤ N) :
    hypergeomPMF N M n i =
      if i ≤ n then
        (M.choose i : ℝ) * ((N - M).choose (n - i) : ℝ) / (N.choose n : ℝ)
      else 0 := by
  unfold hypergeomPMF
  exact TauCeti.Probability.hypergeometricMeasure_real_singleton hM i

/-- Example 1: for `(N, M, n) = (10, 7, 5)`, `h(10, 7, 5, 0) = 0`. -/
theorem ex1_h_zero : hypergeomPMF 10 7 5 0 = 0 := by
  rw [hypergeomPMF_eq_choose (by omega)]
  norm_num [Nat.choose]

/-- Example 1: for `(N, M, n) = (10, 7, 5)`, `h(10, 7, 5, 1) = 0`. -/
theorem ex1_h_one : hypergeomPMF 10 7 5 1 = 0 := by
  rw [hypergeomPMF_eq_choose (by omega)]
  norm_num [Nat.choose]

/-- Example 1: for `(N, M, n) = (10, 7, 5)`, `h(10, 7, 5, 2) = 21 / 252`. -/
theorem ex1_h_two : hypergeomPMF 10 7 5 2 = 21 / 252 := by
  rw [hypergeomPMF_eq_choose (by omega)]
  norm_num [Nat.choose]

/-- Example 1: for `(N, M, n) = (10, 7, 5)`, `h(10, 7, 5, 3) = 105 / 252`. -/
theorem ex1_h_three : hypergeomPMF 10 7 5 3 = 105 / 252 := by
  rw [hypergeomPMF_eq_choose (by omega)]
  norm_num [Nat.choose]

/-- Example 1: for `(N, M, n) = (10, 7, 5)`, `h(10, 7, 5, 4) = 105 / 252`. -/
theorem ex1_h_four : hypergeomPMF 10 7 5 4 = 105 / 252 := by
  rw [hypergeomPMF_eq_choose (by omega)]
  norm_num [Nat.choose]

/-- Example 1: for `(N, M, n) = (10, 7, 5)`, `h(10, 7, 5, 5) = 21 / 252`. -/
theorem ex1_h_five : hypergeomPMF 10 7 5 5 = 21 / 252 := by
  rw [hypergeomPMF_eq_choose (by omega)]
  norm_num [Nat.choose]

/-! ### Section 3: Two-Sided Deviation Split and Example 2 -/

/-- Two-sided deviation decomposition: for `t > 0` and `0 < n` (with `M ≤ N`, `n ≤ N`),
`ℙ[|i - n * (M / N)| ≥ t * n] = ℙ[i ≤ (M / N - t) * n] + ℙ[i ≥ (M / N + t) * n]`. -/
theorem prob_abs_dev_ge_eq_lower_add_upper {N M n : ℕ} (hM : M ≤ N) (hn0 : 0 < n) (hn : n ≤ N)
    {t : ℝ} (ht : 0 < t) :
    (TauCeti.Probability.hypergeometricMeasure N M n).real
        {i : ℕ | t * (n : ℝ) ≤ |(i : ℝ) - (n : ℝ) * ((M : ℝ) / (N : ℝ))|} =
      (TauCeti.Probability.hypergeometricMeasure N M n).real
          {i : ℕ | (i : ℝ) ≤ ((M : ℝ) / (N : ℝ) - t) * (n : ℝ)} +
        (TauCeti.Probability.hypergeometricMeasure N M n).real
          {i : ℕ | ((M : ℝ) / (N : ℝ) + t) * (n : ℝ) ≤ (i : ℝ)} := by
  have _ := TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hM hn
  have htn_pos : 0 < t * (n : ℝ) := mul_pos ht (Nat.cast_pos.mpr hn0)
  let sLo : Set ℕ := {i : ℕ | (i : ℝ) ≤ ((M : ℝ) / (N : ℝ) - t) * (n : ℝ)}
  let sHi : Set ℕ := {i : ℕ | ((M : ℝ) / (N : ℝ) + t) * (n : ℝ) ≤ (i : ℝ)}
  have hunion : {i : ℕ | t * (n : ℝ) ≤ |(i : ℝ) - (n : ℝ) * ((M : ℝ) / (N : ℝ))|} = sLo ∪ sHi := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_union, sLo, sHi, le_abs]
    constructor
    · rintro (h | h)
      · right; linarith
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; linarith
  have hdisj : Disjoint sLo sHi := by
    rw [Set.disjoint_left]
    intro i hiLo hiHi
    simp only [Set.mem_ofPred_eq, sLo, sHi] at hiLo hiHi
    linarith
  rw [hunion, measureReal_union hdisj MeasurableSet.of_discrete]

/-- Example 2: expected number of satisfied customers for `(N, M, n) = (10, 7, 5)`
is `3.5`. -/
theorem ex2_expected_value :
    ∫ x, x ∂((TauCeti.Probability.hypergeometricMeasure 10 7 5).map (Nat.cast : ℕ → ℝ)) =
      (3.5 : ℝ) := by
  rw [TauCeti.Probability.integral_id_map_cast_hypergeometricMeasure (by omega) (by omega)]
  norm_num

/-- Example 2: for `(N, M, n) = (10, 7, 5)`,
`ℙ[|i - 3.5| ≥ 1.5] = 42 / 252`. -/
theorem ex2_two_sided_tail :
    (TauCeti.Probability.hypergeometricMeasure 10 7 5).real
        {i : ℕ | (1.5 : ℝ) ≤ |(i : ℝ) - (3.5 : ℝ)|} = 42 / 252 := by
  have hsplit := prob_abs_dev_ge_eq_lower_add_upper (N := 10) (M := 7) (n := 5)
    (by omega) (by omega) (by omega) (t := 0.3) (by norm_num)
  have hset : {i : ℕ | (1.5 : ℝ) ≤ |(i : ℝ) - (3.5 : ℝ)|} =
      {i : ℕ | (0.3 : ℝ) * (5 : ℕ) ≤ |(i : ℝ) - (5 : ℕ) * ((7 : ℕ) / (10 : ℕ))|} := by
    ext i
    simp only [Set.mem_ofPred_eq]
    norm_num
  have hlo_set : {i : ℕ | (i : ℝ) ≤ ((7 : ℕ) / (10 : ℕ) - (0.3 : ℝ)) * (5 : ℕ)} =
      {i : ℕ | i ≤ 2} := by
    ext i
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hi
      have hcast : (i : ℝ) ≤ ((2 : ℕ) : ℝ) := by norm_num at hi ⊢; linarith
      exact Nat.cast_le.mp hcast
    · intro hi
      have : (i : ℝ) ≤ 2 := Nat.cast_le.mpr hi
      norm_num
      linarith
  have hhi_set : {i : ℕ | ((7 : ℕ) / (10 : ℕ) + (0.3 : ℝ)) * (5 : ℕ) ≤ (i : ℝ)} =
      {i : ℕ | 5 ≤ i} := by
    ext i
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hi
      have hcast : ((5 : ℕ) : ℝ) ≤ (i : ℝ) := by norm_num at hi ⊢; linarith
      exact Nat.cast_le.mp hcast
    · intro hi
      have : (5 : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hi
      norm_num
      linarith
  rw [hset, hsplit, hlo_set, hhi_set]
  have hlo_val : (TauCeti.Probability.hypergeometricMeasure 10 7 5).real {i : ℕ | i ≤ 2} =
      21 / 252 := by
    rw [TauCeti.Probability.hypergeometricMeasure_real_Iic 2]
    have hIic2 : Finset.Iic (2 : ℕ) = {0, 1, 2} := by decide
    rw [hIic2, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      ← hypergeomPMF_def, ← hypergeomPMF_def, ← hypergeomPMF_def,
      ex1_h_zero, ex1_h_one, ex1_h_two]
    ring
  have hhi_val : (TauCeti.Probability.hypergeometricMeasure 10 7 5).real {i : ℕ | 5 ≤ i} =
      21 / 252 := by
    rw [Measure.real, TauCeti.Probability.hypergeometricMeasure_eq_sum_dirac (by omega : 7 ≤ 10)]
    simp only [sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply, Pi.one_apply]
    rw [Finset.sum_range_succ]
    have hprev : ∑ x ∈ Finset.range 5,
        TauCeti.Probability.hypergeometricWeight 10 7 5 x *
          (if x ∈ {i : ℕ | 5 ≤ i} then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx5 : x ∉ {i : ℕ | 5 ≤ i} := by
        simp only [Set.mem_ofPred_eq, not_le]
        exact Finset.mem_range.mp hx
      simp [hx5]
    rw [hprev, zero_add]
    have hmem5 : (5 : ℕ) ∈ {i : ℕ | 5 ≤ i} := by simp
    simp only [hmem5, ↓reduceIte, mul_one,
      TauCeti.Probability.hypergeometricWeight_of_le (le_refl 5)]
    norm_num [Nat.choose]
  rw [hlo_val, hhi_val]
  ring

/-! ### Section 3.1: Bounds on the Upper Tail -/

/-- Lemma 1 (`\label{le:upper-tail-bound1}`, Chvátal 1979 / Hoeffding 1963): KL product and
exponential upper-tail inequality for `0 < M < N`, `n ≤ N`, `0 < t`, and `M / N + t < 1`. -/
theorem chvatal_hoeffding_upper_tail_kl {N M n : ℕ} (hM0 : 0 < M) (hMN : M < N) (hn : n ≤ N)
    {t : ℝ} (ht0 : 0 < t) (ht1 : (M : ℝ) / (N : ℝ) + t < 1) :
    let p : ℝ := (M : ℝ) / (N : ℝ)
    (TauCeti.Probability.hypergeometricMeasure N M n).real
        {i : ℕ | (p + t) * (n : ℝ) ≤ (i : ℝ)} ≤
      ((p / (p + t)) ^ (p + t) * ((1 - p) / (1 - p - t)) ^ (1 - p - t)) ^ n ∧
    ((p / (p + t)) ^ (p + t) * ((1 - p) / (1 - p - t)) ^ (1 - p - t)) ^ n ≤
      Real.exp (-2 * t ^ 2 * (n : ℝ)) := by
  intro p
  obtain ⟨h1, h2⟩ := TauCeti.Probability.hypergeometricMeasure_real_ge_le_exp_neg_mul_binaryKLDiv
    hM0 hMN hn ht0 ht1
  refine ⟨h1, ?_⟩
  rw [h2]
  refine Real.exp_le_exp.mpr ?_
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hM0.trans hMN)
  have hp_mem : p ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (Nat.cast_pos.mpr hM0) hN_pos, (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr hMN)⟩
  have hq_mem : p + t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp_mem.1], ht1.le⟩
  have hpinsker := InformationTheory.two_mul_sq_le_binaryKLDiv hq_mem hp_mem
  have hdiff : p + t - p = t := add_sub_cancel_left p t
  rw [hdiff] at hpinsker
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Lemma 1 (`\label{le:upper-tail-bound1}`, Hoeffding form): for all `M ≤ N`, `n ≤ N`, and
`0 ≤ t`, `ℙ[i ≥ (M / N + t) * n] ≤ exp (-2 * t ^ 2 * n)`. -/
theorem chvatal_hoeffding_upper_tail {N M n : ℕ} (hM : M ≤ N) (hn : n ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.hypergeometricMeasure N M n).real
        {i : ℕ | ((M : ℝ) / (N : ℝ) + t) * (n : ℝ) ≤ (i : ℝ)} ≤
      Real.exp (-2 * t ^ 2 * (n : ℝ)) :=
  TauCeti.Probability.hypergeometricMeasure_hoeffding_upper_tail hM hn ht

/-- Lemma 2 (`\label{le:upper-tail-bound2}`, Serfling 1974): for `M ≤ N`, `1 ≤ n ≤ N`, and
`0 ≤ t`, `ℙ[i ≥ (M / N + t) * n] ≤ exp (-2 * t ^ 2 * n * N / (N - n + 1))`. -/
theorem serfling_upper_tail {N M n : ℕ} (hM : M ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N)
    {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.hypergeometricMeasure N M n).real
        {i : ℕ | ((M : ℝ) / (N : ℝ) + t) * (n : ℝ) ≤ (i : ℝ)} ≤
      Real.exp (-2 * t ^ 2 * (n : ℝ) * ((N : ℝ) / ((N : ℝ) - (n : ℝ) + 1))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le hn1 hnN)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htn_nonneg : 0 ≤ t * (n : ℝ) := mul_nonneg ht (Nat.cast_nonneg n)
  have hserf := ProbabilityTheory.hypergeometricMeasure_serfling_upper_tail
    hM hn1 hnN (r := t * (n : ℝ)) htn_nonneg
  have hset : {k : ℕ | t * (n : ℝ) ≤ (k : ℝ) - (n : ℝ) * ((M : ℝ) / (N : ℝ))} =
      {i : ℕ | ((M : ℝ) / (N : ℝ) + t) * (n : ℝ) ≤ (i : ℝ)} := by
    ext i
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro hi <;> linarith
  rw [← hset]
  refine hserf.trans_eq ?_
  congr 1
  have hden : (N : ℝ) - (n : ℝ) + 1 ≠ 0 := by
    have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hnN
    linarith
  have hfac : 1 - ((n : ℝ) - 1) / (N : ℝ) = ((N : ℝ) - (n : ℝ) + 1) / (N : ℝ) := by
    field_simp [hN_pos.ne']
    ring
  rw [hfac]
  field_simp [hN_pos.ne', hn_ne, hden]

/-! ### Section 3.2: Exploiting Symmetry to Bound the Lower Tail -/

/-- Lemma 3 (`\label{le:upper-lower-tail}`, Skala 2013, integer threshold form):
for `M ≤ N`, `n ≤ N`, and `k ≤ n`,
`ℙ[i ≤ k | N, M, n] = ℙ[i ≥ n - k | N, N - M, n]`. -/
theorem upper_lower_tail_complement_nat {N M n k : ℕ} (hM : M ≤ N) (_hn : n ≤ N) (hk : k ≤ n) :
    (TauCeti.Probability.hypergeometricMeasure N M n).real {i : ℕ | i ≤ k} =
      (TauCeti.Probability.hypergeometricMeasure N (N - M) n).real {i : ℕ | n - k ≤ i} := by
  rw [hypergeometricMeasure_real_eq_inter_le_sample hM,
    hypergeometricMeasure_real_map_sub_sample hM]
  congr 1
  ext i
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  omega

/-- Lemma 3 (`\label{le:upper-lower-tail}`, Skala 2013, real deviation form):
for `M ≤ N`, `n ≤ N`, and `t : ℝ`,
`ℙ[i ≤ (M / N - t) * n | N, M, n] = ℙ[i ≥ ((N - M) / N + t) * n | N, N - M, n]`. -/
theorem upper_lower_tail_complement_real {N M n : ℕ} (hM : M ≤ N) (hn : n ≤ N) (t : ℝ) :
    (TauCeti.Probability.hypergeometricMeasure N M n).real
        {i : ℕ | (i : ℝ) ≤ ((M : ℝ) / (N : ℝ) - t) * (n : ℝ)} =
      (TauCeti.Probability.hypergeometricMeasure N (N - M) n).real
        {i : ℕ | (((N - M : ℕ) : ℝ) / (N : ℝ) + t) * (n : ℝ) ≤ (i : ℝ)} := by
  by_cases hN0 : N = 0
  · subst hN0
    have hM0 : M = 0 := Nat.le_zero.mp hM
    have hn0 : n = 0 := Nat.le_zero.mp hn
    subst hM0; subst hn0
    simp
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  rw [hypergeometricMeasure_real_eq_inter_le_sample hM,
    hypergeometricMeasure_real_map_sub_sample hM]
  congr 1
  ext i
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.cast_sub hM]
  constructor
  · rintro ⟨hi_le, hin⟩
    refine ⟨hin, ?_⟩
    rw [Nat.cast_sub hin]
    have hrel : (((N : ℝ) - (M : ℝ)) / (N : ℝ) + t) * (n : ℝ) =
        (n : ℝ) - ((M : ℝ) / (N : ℝ) - t) * (n : ℝ) := by
      field_simp [hN_pos.ne']
      ring
    linarith
  · rintro ⟨hin, hi_sub⟩
    refine ⟨?_, hin⟩
    rw [Nat.cast_sub hin] at hi_sub
    have hrel : (((N : ℝ) - (M : ℝ)) / (N : ℝ) + t) * (n : ℝ) =
        (n : ℝ) - ((M : ℝ) / (N : ℝ) - t) * (n : ℝ) := by
      field_simp [hN_pos.ne']
      ring
    linarith

/-- Remark 1 (`\label{remark1}`, upper-to-lower transfer): any upper bound `B` on the upper tail
that holds uniformly over `M ≤ N` also bounds the lower tail. -/
theorem lower_tail_bound_of_upper_tail_bound {N M n : ℕ} {t B : ℝ} (hM : M ≤ N) (hn : n ≤ N)
    (hupper : ∀ M' ≤ N,
      (TauCeti.Probability.hypergeometricMeasure N M' n).real
        {i : ℕ | (((M' : ℝ) / (N : ℝ)) + t) * (n : ℝ) ≤ (i : ℝ)} ≤ B) :
    (TauCeti.Probability.hypergeometricMeasure N M n).real
        {i : ℕ | (i : ℝ) ≤ ((M : ℝ) / (N : ℝ) - t) * (n : ℝ)} ≤ B := by
  rw [upper_lower_tail_complement_real hM hn t]
  exact hupper (N - M) (Nat.sub_le N M)

/-- Remark 1 (`\label{remark1}`, lower-to-upper transfer): any upper bound `B` on the lower tail
that holds uniformly over `M ≤ N` also bounds the upper tail. -/
theorem upper_tail_bound_of_lower_tail_bound {N M n : ℕ} {t B : ℝ} (hM : M ≤ N) (hn : n ≤ N)
    (hlower : ∀ M' ≤ N,
      (TauCeti.Probability.hypergeometricMeasure N M' n).real
        {i : ℕ | (i : ℝ) ≤ (((M' : ℝ) / (N : ℝ)) - t) * (n : ℝ)} ≤ B) :
    (TauCeti.Probability.hypergeometricMeasure N M n).real
        {i : ℕ | ((M : ℝ) / (N : ℝ) + t) * (n : ℝ) ≤ (i : ℝ)} ≤ B := by
  have hsub := hlower (N - M) (Nat.sub_le N M)
  rw [upper_lower_tail_complement_real (Nat.sub_le N M) hn t, Nat.sub_sub_self hM] at hsub
  exact hsub

/-- Corollary 1 (`\label{le:lower-tail-bound1}`, Skala 2013): for `M ≤ N`, `n ≤ N`, and `0 ≤ t`,
`ℙ[i ≤ (M / N - t) * n] ≤ exp (-2 * t ^ 2 * n)`. -/
theorem skala_hoeffding_lower_tail {N M n : ℕ} (hM : M ≤ N) (hn : n ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.hypergeometricMeasure N M n).real
        {i : ℕ | (i : ℝ) ≤ ((M : ℝ) / (N : ℝ) - t) * (n : ℝ)} ≤
      Real.exp (-2 * t ^ 2 * (n : ℝ)) :=
  lower_tail_bound_of_upper_tail_bound hM hn fun _ hM' ↦ chvatal_hoeffding_upper_tail hM' hn ht

/-- Corollary 2: for `M ≤ N`, `1 ≤ n ≤ N`, and `0 ≤ t`,
`ℙ[i ≤ (M / N - t) * n] ≤ exp (-2 * t ^ 2 * n * N / (N - n + 1))`. -/
theorem serfling_lower_tail {N M n : ℕ} (hM : M ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N)
    {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.hypergeometricMeasure N M n).real
        {i : ℕ | (i : ℝ) ≤ ((M : ℝ) / (N : ℝ) - t) * (n : ℝ)} ≤
      Real.exp (-2 * t ^ 2 * (n : ℝ) * ((N : ℝ) / ((N : ℝ) - (n : ℝ) + 1))) :=
  lower_tail_bound_of_upper_tail_bound hM hnN fun _ hM' ↦ serfling_upper_tail hM' hn1 hnN ht

/-! ### Section 3.3: Exploiting Symmetry to Refine Tail Bounds -/

/-- Lemma 4 (`\label{le:upper-lower-tail2}`, Dybdahl Ahle 2015, integer threshold form):
for `M ≤ N`, `n ≤ N`, and `k ≤ M`,
`ℙ[i ≤ k | N, M, n] = ℙ[i ≥ M - k | N, M, N - n]`. -/
theorem upper_lower_tail_unsampled_nat {N M n k : ℕ} (hM : M ≤ N) (hn : n ≤ N) (hk : k ≤ M) :
    (TauCeti.Probability.hypergeometricMeasure N M n).real {i : ℕ | i ≤ k} =
      (TauCeti.Probability.hypergeometricMeasure N M (N - n)).real {i : ℕ | M - k ≤ i} := by
  rw [TauCeti.Probability.hypergeometricMeasure_comm N M n,
    TauCeti.Probability.hypergeometricMeasure_comm N M (N - n)]
  exact upper_lower_tail_complement_nat hn hM hk

/-- Lemma 4 (`\label{le:upper-lower-tail2}`, Dybdahl Ahle 2015, real deviation form):
for `M ≤ N`, `n < N`, and `t : ℝ`, setting `n' = N - n` and `t' = t * n / n'`,
`ℙ[i ≤ (M / N - t) * n | N, M, n] = ℙ[i ≥ (M / N + t') * n' | N, M, N - n]`. -/
theorem upper_lower_tail_unsampled_real {N M n : ℕ} (hn : n < N) (t : ℝ) :
    let n' : ℕ := N - n
    let t' : ℝ := t * (n : ℝ) / (n' : ℝ)
    (TauCeti.Probability.hypergeometricMeasure N M n).real
        {i : ℕ | (i : ℝ) ≤ ((M : ℝ) / (N : ℝ) - t) * (n : ℝ)} =
      (TauCeti.Probability.hypergeometricMeasure N M n').real
        {i : ℕ | ((M : ℝ) / (N : ℝ) + t') * (n' : ℝ) ≤ (i : ℝ)} := by
  intro n' t'
  have hn_le : n ≤ N := hn.le
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  rw [hypergeometricMeasure_real_eq_inter_le_marked hn_le,
    hypergeometricMeasure_real_map_sub_marked hn_le]
  congr 1
  ext i
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  have hrel : ((M : ℝ) / (N : ℝ) + t') * (n' : ℝ) =
      (M : ℝ) - ((M : ℝ) / (N : ℝ) - t) * (n : ℝ) := by
    have hn'_cast : (n' : ℝ) = (N : ℝ) - (n : ℝ) := Nat.cast_sub hn_le
    have ht'_mul : t' * (n' : ℝ) = t * (n : ℝ) := div_mul_cancel₀ _ hn'_pos.ne'
    calc
      ((M : ℝ) / (N : ℝ) + t') * (n' : ℝ)
        = ((M : ℝ) / (N : ℝ)) * ((N : ℝ) - (n : ℝ)) + t' * (n' : ℝ) := by
            rw [add_mul, hn'_cast]
      _ = (M : ℝ) - ((M : ℝ) / (N : ℝ)) * (n : ℝ) + t * (n : ℝ) := by
            rw [ht'_mul, mul_sub, div_mul_cancel₀ _ hN_pos.ne']
      _ = (M : ℝ) - ((M : ℝ) / (N : ℝ) - t) * (n : ℝ) := by ring
  constructor
  · rintro ⟨hi_le, hiM⟩
    refine ⟨hiM, ?_⟩
    rw [Nat.cast_sub hiM, hrel]
    linarith
  · rintro ⟨hiM, hi_sub⟩
    refine ⟨?_, hiM⟩
    rw [Nat.cast_sub hiM, hrel] at hi_sub
    linarith

/-- Lemma 5 (`\label{le:lower-tail-bound3}`, Dybdahl Ahle 2015, lower tail):
for `M ≤ N`, `n < N`, and `0 ≤ t`,
`ℙ[i ≤ (M / N - t) * n] ≤ exp (-2 * t ^ 2 * n * (n / (N - n)))`. -/
theorem ahle_hoeffding_lower_tail {N M n : ℕ} (hM : M ≤ N) (hn : n < N) {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.hypergeometricMeasure N M n).real
        {i : ℕ | (i : ℝ) ≤ ((M : ℝ) / (N : ℝ) - t) * (n : ℝ)} ≤
      Real.exp (-2 * t ^ 2 * (n : ℝ) * ((n : ℝ) / ((N : ℝ) - (n : ℝ)))) := by
  have hn'_pos : (0 : ℝ) < ((N - n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn)
  have ht'_nonneg : 0 ≤ t * (n : ℝ) / ((N - n : ℕ) : ℝ) := by positivity
  rw [upper_lower_tail_unsampled_real hn t]
  refine (chvatal_hoeffding_upper_tail hM (Nat.sub_le N n) ht'_nonneg).trans_eq ?_
  congr 1
  rw [Nat.cast_sub hn.le]
  field_simp [hn'_pos.ne']

/-- Lemma 5 (`\label{le:lower-tail-bound3}`, Dybdahl Ahle 2015, upper tail):
for `M ≤ N`, `n < N`, and `0 ≤ t`,
`ℙ[i ≥ (M / N + t) * n] ≤ exp (-2 * t ^ 2 * n * (n / (N - n)))`. -/
theorem ahle_hoeffding_upper_tail {N M n : ℕ} (hM : M ≤ N) (hn : n < N) {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.hypergeometricMeasure N M n).real
        {i : ℕ | ((M : ℝ) / (N : ℝ) + t) * (n : ℝ) ≤ (i : ℝ)} ≤
      Real.exp (-2 * t ^ 2 * (n : ℝ) * ((n : ℝ) / ((N : ℝ) - (n : ℝ)))) :=
  upper_tail_bound_of_lower_tail_bound hM hn.le fun _ hM' ↦ ahle_hoeffding_lower_tail hM' hn ht

/-- Lemma 6 (`\label{le:lower-tail-bound4}`, lower tail):
for `M ≤ N`, `n < N`, and `0 ≤ t`,
`ℙ[i ≤ (M / N - t) * n] ≤ exp (-2 * t ^ 2 * n * (n * N / ((N - n) * (n + 1))))`. -/
theorem ahle_serfling_lower_tail {N M n : ℕ} (hM : M ≤ N) (hn : n < N) {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.hypergeometricMeasure N M n).real
        {i : ℕ | (i : ℝ) ≤ ((M : ℝ) / (N : ℝ) - t) * (n : ℝ)} ≤
      Real.exp (-2 * t ^ 2 * (n : ℝ) *
        (((n : ℝ) * (N : ℝ)) / (((N : ℝ) - (n : ℝ)) * ((n : ℝ) + 1)))) := by
  have hn'1 : 1 ≤ N - n := Nat.sub_pos_of_lt hn
  have ht'_nonneg : 0 ≤ t * (n : ℝ) / ((N - n : ℕ) : ℝ) := by positivity
  rw [upper_lower_tail_unsampled_real hn t]
  refine (serfling_upper_tail hM hn'1 (Nat.sub_le N n) ht'_nonneg).trans_eq ?_
  congr 1
  have hden1 : (N : ℝ) - (n : ℝ) ≠ 0 := by
    have : (n : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hn
    linarith
  have hden2 : (N : ℝ) - ((N - n : ℕ) : ℝ) + 1 ≠ 0 := by
    rw [Nat.cast_sub hn.le]
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  rw [Nat.cast_sub hn.le]
  field_simp [hden1, hden2]
  ring

/-- Lemma 6 (`\label{le:lower-tail-bound4}`, upper tail):
for `M ≤ N`, `n < N`, and `0 ≤ t`,
`ℙ[i ≥ (M / N + t) * n] ≤ exp (-2 * t ^ 2 * n * (n * N / ((N - n) * (n + 1))))`. -/
theorem ahle_serfling_upper_tail {N M n : ℕ} (hM : M ≤ N) (hn : n < N) {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.hypergeometricMeasure N M n).real
        {i : ℕ | ((M : ℝ) / (N : ℝ) + t) * (n : ℝ) ≤ (i : ℝ)} ≤
      Real.exp (-2 * t ^ 2 * (n : ℝ) *
        (((n : ℝ) * (N : ℝ)) / (((N : ℝ) - (n : ℝ)) * ((n : ℝ) + 1)))) :=
  upper_tail_bound_of_lower_tail_bound hM hn.le fun _ hM' ↦ ahle_serfling_lower_tail hM' hn ht

/-! ### Section 3.4: Concentration Inequalities (Corollary 3) -/

/-- Concentration upper bound `(B1)` from Corollary 3:
`2 * exp (-2 * t ^ 2 * n)`. -/
noncomputable def concentrationBoundB1 (n : ℕ) (t : ℝ) : ℝ :=
  2 * Real.exp (-2 * t ^ 2 * (n : ℝ))

/-- Concentration upper bound `(B2)` from Corollary 3:
`2 * exp (-2 * t ^ 2 * n * N / (N - n + 1))`. -/
noncomputable def concentrationBoundB2 (N n : ℕ) (t : ℝ) : ℝ :=
  2 * Real.exp (-2 * t ^ 2 * (n : ℝ) * ((N : ℝ) / ((N : ℝ) - (n : ℝ) + 1)))

/-- Concentration upper bound `(B3)` from Corollary 3:
`2 * exp (-2 * t ^ 2 * n * n / (N - n))`. -/
noncomputable def concentrationBoundB3 (N n : ℕ) (t : ℝ) : ℝ :=
  2 * Real.exp (-2 * t ^ 2 * (n : ℝ) * ((n : ℝ) / ((N : ℝ) - (n : ℝ))))

/-- Concentration upper bound `(B4)` from Corollary 3:
`2 * exp (-2 * t ^ 2 * n * n * N / ((N - n) * (n + 1)))`. -/
noncomputable def concentrationBoundB4 (N n : ℕ) (t : ℝ) : ℝ :=
  2 * Real.exp (-2 * t ^ 2 * (n : ℝ) *
    (((n : ℝ) * (N : ℝ)) / (((N : ℝ) - (n : ℝ)) * ((n : ℝ) + 1))))

/-- Definitional formula for `concentrationBoundB1`. -/
theorem concentrationBoundB1_def (n : ℕ) (t : ℝ) :
    concentrationBoundB1 n t = 2 * Real.exp (-2 * t ^ 2 * (n : ℝ)) := by
  unfold concentrationBoundB1
  rfl

/-- Definitional formula for `concentrationBoundB2`. -/
theorem concentrationBoundB2_def (N n : ℕ) (t : ℝ) :
    concentrationBoundB2 N n t =
      2 * Real.exp (-2 * t ^ 2 * (n : ℝ) * ((N : ℝ) / ((N : ℝ) - (n : ℝ) + 1))) := by
  unfold concentrationBoundB2
  rfl

/-- Definitional formula for `concentrationBoundB3`. -/
theorem concentrationBoundB3_def (N n : ℕ) (t : ℝ) :
    concentrationBoundB3 N n t =
      2 * Real.exp (-2 * t ^ 2 * (n : ℝ) * ((n : ℝ) / ((N : ℝ) - (n : ℝ)))) := by
  unfold concentrationBoundB3
  rfl

/-- Definitional formula for `concentrationBoundB4`. -/
theorem concentrationBoundB4_def (N n : ℕ) (t : ℝ) :
    concentrationBoundB4 N n t =
      2 * Real.exp (-2 * t ^ 2 * (n : ℝ) *
        (((n : ℝ) * (N : ℝ)) / (((N : ℝ) - (n : ℝ)) * ((n : ℝ) + 1)))) := by
  unfold concentrationBoundB4
  rfl

/-- Corollary 3 `(B1)`: for `M ≤ N`, `0 < n ≤ N`, and
`0 < t`, `ℙ[|i - n * (M / N)| ≥ t * n] ≤ concentrationBoundB1 n t`. -/
theorem concentration_bound_B1 {N M n : ℕ} (hM : M ≤ N) (hn0 : 0 < n) (hn : n ≤ N)
    {t : ℝ} (ht : 0 < t) :
    (TauCeti.Probability.hypergeometricMeasure N M n).real
        {i : ℕ | t * (n : ℝ) ≤ |(i : ℝ) - (n : ℝ) * ((M : ℝ) / (N : ℝ))|} ≤
      concentrationBoundB1 n t := by
  rw [prob_abs_dev_ge_eq_lower_add_upper hM hn0 hn ht, concentrationBoundB1]
  linarith [skala_hoeffding_lower_tail hM hn ht.le, chvatal_hoeffding_upper_tail hM hn ht.le]

/-- Corollary 3 `(B2)`: for `M ≤ N`, `1 ≤ n ≤ N`, and
`0 < t`, `ℙ[|i - n * (M / N)| ≥ t * n] ≤ concentrationBoundB2 N n t`. -/
theorem concentration_bound_B2 {N M n : ℕ} (hM : M ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N)
    {t : ℝ} (ht : 0 < t) :
    (TauCeti.Probability.hypergeometricMeasure N M n).real
        {i : ℕ | t * (n : ℝ) ≤ |(i : ℝ) - (n : ℝ) * ((M : ℝ) / (N : ℝ))|} ≤
      concentrationBoundB2 N n t := by
  rw [prob_abs_dev_ge_eq_lower_add_upper hM hn1 hnN ht, concentrationBoundB2]
  linarith [serfling_lower_tail hM hn1 hnN ht.le, serfling_upper_tail hM hn1 hnN ht.le]

/-- Corollary 3 `(B3)`: for `M ≤ N`, `0 < n < N`, and
`0 < t`, `ℙ[|i - n * (M / N)| ≥ t * n] ≤ concentrationBoundB3 N n t`. -/
theorem concentration_bound_B3 {N M n : ℕ} (hM : M ≤ N) (hn0 : 0 < n) (hn : n < N)
    {t : ℝ} (ht : 0 < t) :
    (TauCeti.Probability.hypergeometricMeasure N M n).real
        {i : ℕ | t * (n : ℝ) ≤ |(i : ℝ) - (n : ℝ) * ((M : ℝ) / (N : ℝ))|} ≤
      concentrationBoundB3 N n t := by
  rw [prob_abs_dev_ge_eq_lower_add_upper hM hn0 hn.le ht, concentrationBoundB3]
  linarith [ahle_hoeffding_lower_tail hM hn ht.le, ahle_hoeffding_upper_tail hM hn ht.le]

/-- Corollary 3 `(B4)`: for `M ≤ N`, `0 < n < N`, and
`0 < t`, `ℙ[|i - n * (M / N)| ≥ t * n] ≤ concentrationBoundB4 N n t`. -/
theorem concentration_bound_B4 {N M n : ℕ} (hM : M ≤ N) (hn0 : 0 < n) (hn : n < N)
    {t : ℝ} (ht : 0 < t) :
    (TauCeti.Probability.hypergeometricMeasure N M n).real
        {i : ℕ | t * (n : ℝ) ≤ |(i : ℝ) - (n : ℝ) * ((M : ℝ) / (N : ℝ))|} ≤
      concentrationBoundB4 N n t := by
  rw [prob_abs_dev_ge_eq_lower_add_upper hM hn0 hn.le ht, concentrationBoundB4]
  linarith [ahle_serfling_lower_tail hM hn ht.le, ahle_serfling_upper_tail hM hn ht.le]

/-! ### Section 3.5: Comparison of Bounds (Corollary 4) -/

/-- Corollary 4 item 1: for `N > n > 1` and `t > 0`, `(B2)` is
strictly tighter than `(B1)`. -/
theorem bound_B2_lt_B1 {N n : ℕ} (hn1 : 1 < n) (hnN : n < N) {t : ℝ} (ht : 0 < t) :
    concentrationBoundB2 N n t < concentrationBoundB1 n t := by
  dsimp [concentrationBoundB2, concentrationBoundB1]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by norm_num)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn1
  have hnN_lt : (n : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hnN
  have hden_pos : 0 < (N : ℝ) - (n : ℝ) + 1 := by linarith
  have hfac_gt : 1 < (N : ℝ) / ((N : ℝ) - (n : ℝ) + 1) := by
    rw [one_lt_div hden_pos]
    linarith
  have hbase_pos : 0 < 2 * t ^ 2 * (n : ℝ) := by positivity
  nlinarith

/-- Corollary 4 item 2 (`\label{cor:comparison}`, weak form): for `N > n > 1` and `t > 0`,
`(B4)` is at least as tight as `(B3)` (with equality at `N = n + 1`). -/
theorem bound_B4_le_B3 {N n : ℕ} (hn1 : 1 < n) (hnN : n < N) {t : ℝ} (ht : 0 < t) :
    concentrationBoundB4 N n t ≤ concentrationBoundB3 N n t := by
  dsimp [concentrationBoundB4, concentrationBoundB3]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn1
  have hN_ge : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hnN
  have hden1 : 0 < (N : ℝ) - (n : ℝ) := by linarith
  have hden2 : 0 < (n : ℝ) + 1 := by linarith
  have hfac_le : (n : ℝ) / ((N : ℝ) - (n : ℝ)) ≤
      ((n : ℝ) * (N : ℝ)) / (((N : ℝ) - (n : ℝ)) * ((n : ℝ) + 1)) := by
    rw [div_le_div_iff₀ hden1 (mul_pos hden1 hden2)]
    have hprod_pos : 0 < (n : ℝ) * ((N : ℝ) - (n : ℝ)) := mul_pos (by linarith) hden1
    nlinarith
  have hbase_pos : 0 < 2 * t ^ 2 * (n : ℝ) := by positivity
  nlinarith

/-- Corollary 4 item 2 (`\label{cor:comparison}`, strict form): for `N > n + 1` with `n > 1`
and `t > 0`, `(B4)` is strictly tighter than `(B3)`. -/
theorem bound_B4_lt_B3 {N n : ℕ} (hn1 : 1 < n) (hnN : n + 1 < N) {t : ℝ} (ht : 0 < t) :
    concentrationBoundB4 N n t < concentrationBoundB3 N n t := by
  dsimp [concentrationBoundB4, concentrationBoundB3]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by norm_num)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn1
  have hN_gt : (n : ℝ) + 1 < (N : ℝ) := by exact_mod_cast hnN
  have hden1 : 0 < (N : ℝ) - (n : ℝ) := by linarith
  have hden2 : 0 < (n : ℝ) + 1 := by linarith
  have hfac_lt : (n : ℝ) / ((N : ℝ) - (n : ℝ)) <
      ((n : ℝ) * (N : ℝ)) / (((N : ℝ) - (n : ℝ)) * ((n : ℝ) + 1)) := by
    rw [div_lt_div_iff₀ hden1 (mul_pos hden1 hden2)]
    have hprod_pos : 0 < (n : ℝ) * ((N : ℝ) - (n : ℝ)) := mul_pos (by linarith) hden1
    nlinarith
  have hbase_pos : 0 < 2 * t ^ 2 * (n : ℝ) := by positivity
  nlinarith

/-- Corollary 4 item 3: for `N > n > 1` and `t > 0`, `(B3)` is
strictly tighter than `(B1)` if and only if `(n : ℝ) > (N : ℝ) / 2`. -/
theorem bound_B3_lt_B1_iff {N n : ℕ} (hn1 : 1 < n) (hnN : n < N) {t : ℝ} (ht : 0 < t) :
    concentrationBoundB3 N n t < concentrationBoundB1 n t ↔ (N : ℝ) / 2 < (n : ℝ) := by
  dsimp [concentrationBoundB3, concentrationBoundB1]
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn1
  have hnN_lt : (n : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hnN
  have hden : 0 < (N : ℝ) - (n : ℝ) := by linarith
  have hbase : 0 < 2 * t ^ 2 * (n : ℝ) := by positivity
  rw [mul_lt_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 2), Real.exp_lt_exp]
  constructor
  · intro hlt
    have hfac : 1 < (n : ℝ) / ((N : ℝ) - (n : ℝ)) := by nlinarith
    rw [one_lt_div hden] at hfac
    linarith
  · intro hhalf
    have hfac : 1 < (n : ℝ) / ((N : ℝ) - (n : ℝ)) := by
      rw [one_lt_div hden]
      linarith
    nlinarith

/-- Corollary 4 item 4: for `N > n > 1` and `t > 0`, `(B4)` is
strictly tighter than `(B2)` if and only if `(n : ℝ) > (N : ℝ) / 2`. -/
theorem bound_B4_lt_B2_iff {N n : ℕ} (hn1 : 1 < n) (hnN : n < N) {t : ℝ} (ht : 0 < t) :
    concentrationBoundB4 N n t < concentrationBoundB2 N n t ↔ (N : ℝ) / 2 < (n : ℝ) := by
  dsimp [concentrationBoundB4, concentrationBoundB2]
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn1
  have hnN_lt : (n : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hnN
  have hden1 : 0 < (N : ℝ) - (n : ℝ) := by linarith
  have hden2 : 0 < (n : ℝ) + 1 := by linarith
  have hden3 : 0 < (N : ℝ) - (n : ℝ) + 1 := by linarith
  have hN_pos : 0 < (N : ℝ) := by linarith
  have hbase : 0 < 2 * t ^ 2 * (n : ℝ) := by positivity
  rw [mul_lt_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 2), Real.exp_lt_exp]
  have hiff_fac : (N : ℝ) / ((N : ℝ) - (n : ℝ) + 1) <
      ((n : ℝ) * (N : ℝ)) / (((N : ℝ) - (n : ℝ)) * ((n : ℝ) + 1)) ↔
      (N : ℝ) / 2 < (n : ℝ) := by
    rw [div_lt_div_iff₀ hden3 (mul_pos hden1 hden2)]
    constructor <;> intro h <;> nlinarith
  constructor
  · intro hlt
    exact hiff_fac.mp (by nlinarith)
  · intro hhalf
    have hfac := hiff_fac.mpr hhalf
    nlinarith

end Papers.arxiv_2405_06722
