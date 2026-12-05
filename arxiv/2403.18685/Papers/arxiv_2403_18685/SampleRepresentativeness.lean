module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Sosa-Cabrera, "Representatividad
   Muestral en la Incertidumbre Sim\'etrica Multivariada para la Selecci\'on de Atributos",
   arXiv:2403.18685 (v1), https://arxiv.org/abs/2403.18685v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.SalicruTest
public import PaperLib.Statistics.Resampling.Bootstrap
public import TauCeti.Probability.Distributions.Multinomial.Basic

import TauCeti.Probability.Distributions.Multinomial.Moments
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Sample Representativeness and Pearson Chi-Squared Goodness-of-Fit Thresholds

This module formalizes the sample-representativeness and Pearson $\chi^2$ goodness-of-fit analysis
for discrete multinomial outcome spaces:

1. **Total representativeness and extreme samples**: `IsTotallyRepresentative`, `IsExtremeSample`,
   pigeonhole necessity `isExtremeSample_of_sum_lt_card`, sufficiency
   `exists_isTotallyRepresentative_of_card_le`, and non-vacuity
   `exists_isExtremeSample_of_card_ge_two`.
2. **Pearson $\chi^2$ statistic, critical value, and equiprobable simplex**: `pearsonChiSquared`,
   `chiSquaredCriticalValue`, quantile positivity and CDF calibration, reuse of
   `ProbabilityTheory.uniformStdSimplex` (`PaperLib.Statistics.Resampling.Bootstrap`), and
   bridges to `ProbabilityTheory.chiSquaredRejectSet` / `chiSquaredAcceptSet`.
3. **Sharp extreme-sample lower bound and uniform attainment**: Cauchy--Schwarz bound
   `pearsonChiSquared_ge_of_apply_eq_zero`, uniform specialization
   `pearsonChiSquared_uniform_ge_div_card_sub_one`, and divisibility attainment
   `exists_isExtremeSample_pearsonChiSquared_uniform_eq`.
4. **Extreme-sample rejection threshold**:
   `exists_threshold_chiSquared_gt_critical_of_isExtremeSample` and
   `exists_threshold_mem_chiSquaredRejectSet_of_isExtremeSample`.
5. **Multinomial moments, zero-cell monotonicity, and representativeness guarantees**:
   `expected_count_multinomialMeasure`, `multinomialMeasure_real_count_eq_zero`,
   `strictAnti_multinomialMeasure_count_eq_zero`, `tendsto_multinomialMeasure_count_eq_zero`,
   `antitone_multinomialMeasure_isExtremeSample`, and
   `exists_sample_size_prob_totallyRepresentative_ge`.
6. **Eight-cell equiprobable benchmark and non-uniform comparison**: `table32Observed`,
   `pearsonChiSquared_table32Observed`, `pearsonChiSquared_fin8_gt_table32Critical_of_ge_99`,
   `exists_isExtremeSample_fin8_98_pearsonChiSquared_lt_table32Critical`,
   `exists_smaller_extreme_slope_of_ne_uniform`, `exists_higher_zero_prob_of_ne_uniform`, and
   `exists_lower_zero_prob_of_ne_uniform`.

## Main declarations

* `Papers.arxiv_2403_18685.IsTotallyRepresentative`, `Papers.arxiv_2403_18685.IsExtremeSample`
* `Papers.arxiv_2403_18685.pearsonChiSquared`,
  `Papers.arxiv_2403_18685.chiSquaredCriticalValue`
* `Papers.arxiv_2403_18685.pearsonChiSquared_ge_of_apply_eq_zero`,
  `Papers.arxiv_2403_18685.pearsonChiSquared_uniform_ge_div_card_sub_one`,
  `Papers.arxiv_2403_18685.exists_isExtremeSample_pearsonChiSquared_uniform_eq`
* `Papers.arxiv_2403_18685.exists_threshold_chiSquared_gt_critical_of_isExtremeSample`,
  `Papers.arxiv_2403_18685.exists_threshold_mem_chiSquaredRejectSet_of_isExtremeSample`
* `Papers.arxiv_2403_18685.expected_count_multinomialMeasure`,
  `Papers.arxiv_2403_18685.multinomialMeasure_real_count_eq_zero`,
  `Papers.arxiv_2403_18685.strictAnti_multinomialMeasure_count_eq_zero`,
  `Papers.arxiv_2403_18685.tendsto_multinomialMeasure_count_eq_zero`,
  `Papers.arxiv_2403_18685.antitone_multinomialMeasure_isExtremeSample`,
  `Papers.arxiv_2403_18685.exists_sample_size_prob_totallyRepresentative_ge`
* `Papers.arxiv_2403_18685.table32Observed`,
  `Papers.arxiv_2403_18685.pearsonChiSquared_table32Observed`,
  `Papers.arxiv_2403_18685.exists_smaller_extreme_slope_of_ne_uniform`

## Source correspondence

* Formalizes `arXiv:2403.18685v1`, `Capitulo03.tex`, Chapter 3
  Section 3.4.4 (lines 281--363, plus lines 206 and 257): total sample representativeness
  (line 293), extreme samples (line 303), Table 3.2 (, lines 305--338), the
  unnumbered threshold lemma (`\begin{lema*}`, lines 340--342) and its multinomial proof sketch
  (lines 344--346), and the non-uniform comparison (lines 350--355, ).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_18685

open Convexity Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Total Representativeness and Extreme Samples -/

/-- A count vector `O : ι → ℕ` is totally representative if every outcome cell `i : ι` is observed
at least once (`0 < O i`). -/
def IsTotallyRepresentative {ι : Type*} (O : ι → ℕ) : Prop := ∀ i : ι, 0 < O i

theorem isTotallyRepresentative_def {ι : Type*} (O : ι → ℕ) :
    IsTotallyRepresentative O = ∀ i : ι, 0 < O i := by rfl

@[simp]
theorem isTotallyRepresentative_iff {ι : Type*} {O : ι → ℕ} :
    IsTotallyRepresentative O ↔ ∀ i : ι, 0 < O i := Iff.rfl

/-- A count vector `O : ι → ℕ` is an extreme sample if at least one outcome cell `i : ι` has zero
observed frequency (`O i = 0`). -/
def IsExtremeSample {ι : Type*} (O : ι → ℕ) : Prop := ∃ i : ι, O i = 0

theorem isExtremeSample_def {ι : Type*} (O : ι → ℕ) :
    IsExtremeSample O = ∃ i : ι, O i = 0 := by rfl

@[simp]
theorem isExtremeSample_iff {ι : Type*} {O : ι → ℕ} :
    IsExtremeSample O ↔ ∃ i : ι, O i = 0 := Iff.rfl

/-- An observed count vector is an extreme sample if and only if it is not totally
representative. -/
theorem isExtremeSample_iff_not_isTotallyRepresentative {ι : Type*} {O : ι → ℕ} :
    IsExtremeSample O ↔ ¬ IsTotallyRepresentative O := by
  simp [Nat.pos_iff_ne_zero]

/-- Negation of `IsExtremeSample` is equivalent to `IsTotallyRepresentative`. -/
theorem not_isExtremeSample_iff_isTotallyRepresentative {ι : Type*} {O : ι → ℕ} :
    ¬ IsExtremeSample O ↔ IsTotallyRepresentative O := by
  rw [isExtremeSample_iff_not_isTotallyRepresentative, not_not]

/-- If the total sample size `∑ i, O i` is strictly smaller than `Fintype.card ι`, then `O` must
leave at least one outcome cell empty. -/
theorem isExtremeSample_of_sum_lt_card {ι : Type*} [Fintype ι] {O : ι → ℕ}
    (hsum : ∑ i : ι, O i < Fintype.card ι) : IsExtremeSample O := by
  rw [isExtremeSample_iff_not_isTotallyRepresentative]
  intro hrep
  have hle : Fintype.card ι ≤ ∑ i : ι, O i := by
    calc
      Fintype.card ι = ∑ _ : ι, 1 := by simp
      _ ≤ ∑ i : ι, O i := Finset.sum_le_sum fun i _ ↦ Nat.succ_le_of_lt (hrep i)
  exact not_lt_of_ge hle hsum

/-- Conversely, whenever `Fintype.card ι ≤ m` on a nonempty finite outcome space `ι`, there exists
a totally representative count vector of total size `m`. -/
theorem exists_isTotallyRepresentative_of_card_le {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ}
    (hm : Fintype.card ι ≤ m) :
    ∃ O : ι → ℕ, (∑ i : ι, O i = m) ∧ IsTotallyRepresentative O := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨fun i ↦ if i = i₀ then m - Fintype.card ι + 1 else 1, ?_, fun i ↦ ?_⟩
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have herase : ∑ i ∈ Finset.univ.erase i₀,
        (if i = i₀ then m - Fintype.card ι + 1 else 1) = Fintype.card ι - 1 := by
      calc
        _ = ∑ _ ∈ Finset.univ.erase i₀, 1 :=
          Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_erase.mp hi).1
        _ = Fintype.card ι - 1 := by simp [Finset.card_erase_of_mem]
    simp only [↓reduceIte, herase]
    have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos
    omega
  · dsimp only
    split_ifs <;> omega

/-- On any finite outcome space with at least two cells, extreme samples exist at every sample size
`m : ℕ`. -/
theorem exists_isExtremeSample_of_card_ge_two {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) (m : ℕ) :
    ∃ O : ι → ℕ, (∑ i : ι, O i = m) ∧ IsExtremeSample O := by
  classical
  have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne ι
  exact ⟨fun i ↦ if i = i₀ then m else 0, by simp, ⟨i₁, ite_eq_right hne.symm⟩⟩

/-! ### Pearson Chi-Squared Statistic, Critical Threshold, and Uniform Simplex -/

/-- Pearson's $\chi^2$ goodness-of-fit statistic $\sum_i (O_i - m p_i)^2 / (m p_i)$ comparing an
observed count vector `O : ι → ℕ` of nominal sample size `m` against multinomial cell probabilities
`p : StdSimplex ℝ≥0 ι`. -/
def pearsonChiSquared {ι : Type*} [Fintype ι] (m : ℕ) (p : StdSimplex ℝ≥0 ι) (O : ι → ℕ) : ℝ :=
  ∑ i : ι, ((O i : ℝ) - (m : ℝ) * (p.weights i : ℝ)) ^ 2 / ((m : ℝ) * (p.weights i : ℝ))

theorem pearsonChiSquared_def {ι : Type*} [Fintype ι] (m : ℕ) (p : StdSimplex ℝ≥0 ι)
    (O : ι → ℕ) :
    pearsonChiSquared m p O =
      ∑ i : ι, ((O i : ℝ) - (m : ℝ) * (p.weights i : ℝ)) ^ 2 / ((m : ℝ) * (p.weights i : ℝ)) := by
  rfl

@[simp]
theorem pearsonChiSquared_zero {ι : Type*} [Fintype ι] (p : StdSimplex ℝ≥0 ι) (O : ι → ℕ) :
    pearsonChiSquared 0 p O = 0 := by simp [pearsonChiSquared_def]

/-- Pearson's $\chi^2$ statistic is always nonnegative. -/
theorem pearsonChiSquared_nonneg {ι : Type*} [Fintype ι] (m : ℕ) (p : StdSimplex ℝ≥0 ι)
    (O : ι → ℕ) : 0 ≤ pearsonChiSquared m p O := by
  rw [pearsonChiSquared_def]
  exact Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (by positivity)

/-- Upper-tail $\chi^2$ critical threshold at `df` degrees of freedom and significance level `α`,
defined as the `(1 - α)`-quantile of `TauCeti.Probability.chiSquaredMeasure (df : ℝ)`. -/
def chiSquaredCriticalValue (df : ℕ) (α : ℝ) : ℝ :=
  (chiSquaredMeasure (df : ℝ)).quantile (1 - α)

theorem chiSquaredCriticalValue_def (df : ℕ) (α : ℝ) :
    chiSquaredCriticalValue df α = (chiSquaredMeasure (df : ℝ)).quantile (1 - α) := by rfl

/-- For `0 < df` and `α ∈ (0, 1)`, `chiSquaredCriticalValue df α` is strictly positive. -/
theorem chiSquaredCriticalValue_pos {df : ℕ} (hdf : 0 < df) {α : ℝ} (hα : α ∈ Ioo 0 1) :
    0 < chiSquaredCriticalValue df α := by
  rw [chiSquaredCriticalValue_def]
  exact chiSquaredMeasure_quantile_pos (Nat.cast_pos.mpr hdf) (sub_pos.mpr hα.2)
    (sub_lt_self 1 hα.1)

/-- Exact cumulative-distribution-function calibration at `chiSquaredCriticalValue df α` for
`0 < df` and `α ∈ (0, 1)`. -/
theorem cdf_chiSquaredMeasure_chiSquaredCriticalValue {df : ℕ} (hdf : 0 < df) {α : ℝ}
    (hα : α ∈ Ioo 0 1) :
    cdf (chiSquaredMeasure (df : ℝ)) (chiSquaredCriticalValue df α) = 1 - α := by
  rw [chiSquaredCriticalValue_def]
  exact cdf_chiSquaredMeasure_quantile (Nat.cast_pos.mpr hdf) hα.1 hα.2

theorem mem_chiSquaredRejectSet_pearsonChiSquared_iff {ι : Type*} [Fintype ι] {df m : ℕ} {α : ℝ}
    {p : StdSimplex ℝ≥0 ι} {O : ι → ℕ} :
    O ∈ chiSquaredRejectSet (df : ℝ) α (pearsonChiSquared m p) ↔
      chiSquaredCriticalValue df α < pearsonChiSquared m p O := by
  rw [mem_chiSquaredRejectSet, chiSquaredCriticalValue_def]

theorem mem_chiSquaredAcceptSet_pearsonChiSquared_iff {ι : Type*} [Fintype ι] {df m : ℕ} {α : ℝ}
    {p : StdSimplex ℝ≥0 ι} {O : ι → ℕ} :
    O ∈ chiSquaredAcceptSet (df : ℝ) α (pearsonChiSquared m p) ↔
      pearsonChiSquared m p O ≤ chiSquaredCriticalValue df α := by
  rw [mem_chiSquaredAcceptSet, chiSquaredCriticalValue_def]

private lemma uniformStdSimplex_weights_pos {ι : Type*} [Fintype ι] [Nonempty ι] (i : ι) :
    0 < (uniformStdSimplex ι).weights i := by
  rw [uniformStdSimplex_weights]
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

/-! ### Sharp Extreme-Sample Algebraic Lower Bound and Uniform Attainment -/

private lemma sum_weights_erase_eq_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 ι) (j : ι) :
    ∑ i ∈ Finset.univ.erase j, (p.weights i : ℝ) = 1 - (p.weights j : ℝ) := by
  have htot : (p.weights j : ℝ) + ∑ i ∈ Finset.univ.erase j, (p.weights i : ℝ) = 1 := by
    rw [Finset.add_sum_erase Finset.univ (fun i ↦ (p.weights i : ℝ)) (Finset.mem_univ j)]
    exact_mod_cast p.total_of_fintype
  linarith

private lemma one_sub_weight_pos {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {p : StdSimplex ℝ≥0 ι} (hp : ∀ i : ι, 0 < p.weights i) (j : ι) :
    0 < 1 - (p.weights j : ℝ) := by
  classical
  have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨k, hk⟩ := exists_ne j
  rw [← sum_weights_erase_eq_one_sub p j]
  exact Finset.sum_pos' (fun _ _ ↦ NNReal.coe_nonneg _)
    ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩, NNReal.coe_pos.mpr (hp k)⟩

private lemma sq_sum_div_le_sum_sq_div {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 < b i) (hB : 0 < ∑ i ∈ s, b i) :
    (∑ i ∈ s, a i) ^ 2 / (∑ i ∈ s, b i) ≤ ∑ i ∈ s, a i ^ 2 / b i := by
  set A : ℝ := ∑ i ∈ s, a i
  set B : ℝ := ∑ i ∈ s, b i
  have hnonneg : 0 ≤ ∑ i ∈ s, b i * (a i / b i - A / B) ^ 2 :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hb i hi).le (sq_nonneg _)
  have hexpand : ∑ i ∈ s, b i * (a i / b i - A / B) ^ 2 =
      (∑ i ∈ s, a i ^ 2 / b i) - A ^ 2 / B := by
    have hcongr : ∑ i ∈ s, b i * (a i / b i - A / B) ^ 2 =
        ∑ i ∈ s, (a i ^ 2 / b i - 2 * (A / B) * a i + (A / B) ^ 2 * b i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hbi : b i ≠ 0 := (hb i hi).ne'
      field_simp [hbi, hB.ne']; ring
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    change (∑ i ∈ s, a i ^ 2 / b i) - 2 * (A / B) * A + (A / B) ^ 2 * B = _
    field_simp [hB.ne']; ring
  linarith

/-- Sharp Cauchy--Schwarz lower bound on Pearson's $\chi^2$ statistic when cell `j` is empty:
for any strictly positive probability vector `p` on an outcome space with `2 ≤ Fintype.card ι` and
any count vector `O` of total size `m` with `O j = 0`,
`m * p_j / (1 - p_j) ≤ pearsonChiSquared m p O`. -/
theorem pearsonChiSquared_ge_of_apply_eq_zero {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {m : ℕ} {p : StdSimplex ℝ≥0 ι}
    (hp : ∀ i : ι, 0 < p.weights i) {O : ι → ℕ} (hm : ∑ i : ι, O i = m) {j : ι}
    (hj : O j = 0) :
    (m : ℝ) * (p.weights j : ℝ) / (1 - (p.weights j : ℝ)) ≤ pearsonChiSquared m p O := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hpj_pos : (0 : ℝ) < (p.weights j : ℝ) := NNReal.coe_pos.mpr (hp j)
  have h1sub : 0 < 1 - (p.weights j : ℝ) := one_sub_weight_pos hcard hp j
  rw [pearsonChiSquared_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hj_term : (((O j : ℝ) - (m : ℝ) * (p.weights j : ℝ)) ^ 2 /
      ((m : ℝ) * (p.weights j : ℝ))) = (m : ℝ) * (p.weights j : ℝ) := by
    rw [hj, Nat.cast_zero, zero_sub, neg_sq]
    have hmpj : (m : ℝ) * (p.weights j : ℝ) ≠ 0 := mul_ne_zero hm_real.ne' hpj_pos.ne'
    field_simp [hmpj]
  have hB_eq : ∑ i ∈ Finset.univ.erase j, (m : ℝ) * (p.weights i : ℝ) =
      (m : ℝ) * (1 - (p.weights j : ℝ)) := by
    rw [← Finset.mul_sum, sum_weights_erase_eq_one_sub]
  have hA_eq : ∑ i ∈ Finset.univ.erase j, ((O i : ℝ) - (m : ℝ) * (p.weights i : ℝ)) =
      (m : ℝ) * (p.weights j : ℝ) := by
    rw [Finset.sum_sub_distrib, hB_eq]
    have hO_sum : ∑ i ∈ Finset.univ.erase j, (O i : ℝ) = (m : ℝ) := by
      have htot : (O j : ℝ) + ∑ i ∈ Finset.univ.erase j, (O i : ℝ) = (m : ℝ) := by
        rw [Finset.add_sum_erase Finset.univ (fun i ↦ (O i : ℝ)) (Finset.mem_univ j)]
        exact_mod_cast hm
      rw [hj, Nat.cast_zero, zero_add] at htot
      exact htot
    rw [hO_sum]; ring
  have hcs := sq_sum_div_le_sum_sq_div (Finset.univ.erase j)
    (fun i ↦ (O i : ℝ) - (m : ℝ) * (p.weights i : ℝ))
    (fun i ↦ (m : ℝ) * (p.weights i : ℝ))
    (fun i _ ↦ mul_pos hm_real (NNReal.coe_pos.mpr (hp i)))
    (by rw [hB_eq]; exact mul_pos hm_real h1sub)
  rw [hA_eq, hB_eq] at hcs
  have hcomb : (m : ℝ) * (p.weights j : ℝ) +
      ((m : ℝ) * (p.weights j : ℝ)) ^ 2 / ((m : ℝ) * (1 - (p.weights j : ℝ))) =
      (m : ℝ) * (p.weights j : ℝ) / (1 - (p.weights j : ℝ)) := by
    field_simp [hm_real.ne', h1sub.ne']; ring
  linarith

/-- Under `uniformStdSimplex ι` on a finite space with `2 ≤ Fintype.card ι`, every extreme sample
`O` of total size `m` satisfies
`(m : ℝ) / ((Fintype.card ι : ℝ) - 1) ≤ pearsonChiSquared m (uniformStdSimplex ι) O`. -/
theorem pearsonChiSquared_uniform_ge_div_card_sub_one {ι : Type*} [Fintype ι] [Nonempty ι]
    (hcard : 2 ≤ Fintype.card ι) {m : ℕ} {O : ι → ℕ} (hm : ∑ i : ι, O i = m)
    (hExt : IsExtremeSample O) :
    (m : ℝ) / ((Fintype.card ι : ℝ) - 1) ≤ pearsonChiSquared m (uniformStdSimplex ι) O := by
  obtain ⟨j, hj⟩ := hExt
  have hle := pearsonChiSquared_ge_of_apply_eq_zero hcard uniformStdSimplex_weights_pos hm hj
  have hk : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hk_ne : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have hk1_ne : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  have hsim : (m : ℝ) * ((uniformStdSimplex ι).weights j : ℝ) /
      (1 - ((uniformStdSimplex ι).weights j : ℝ)) = (m : ℝ) / ((Fintype.card ι : ℝ) - 1) := by
    rw [uniformStdSimplex_weights]; push_cast; field_simp [hk_ne, hk1_ne]
  rwa [hsim] at hle

/-- Exact attainment of the uniform extreme-sample lower bound: whenever `2 ≤ Fintype.card ι` and
`(Fintype.card ι - 1) ∣ m`, distributing `m` evenly across `Fintype.card ι - 1` cells and leaving
one cell empty achieves `pearsonChiSquared m (uniformStdSimplex ι) O = m / (Fintype.card ι - 1)`. -/
theorem exists_isExtremeSample_pearsonChiSquared_uniform_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (hcard : 2 ≤ Fintype.card ι) {m : ℕ} (hdvd : (Fintype.card ι - 1) ∣ m) :
    ∃ O : ι → ℕ, (∑ i : ι, O i = m) ∧ IsExtremeSample O ∧
      pearsonChiSquared m (uniformStdSimplex ι) O = (m : ℝ) / ((Fintype.card ι : ℝ) - 1) := by
  classical
  obtain ⟨q, hq⟩ := hdvd
  let j₀ : ι := Classical.arbitrary ι
  let O : ι → ℕ := fun i ↦ if i = j₀ then 0 else q
  have hcard1 : 1 ≤ Fintype.card ι := Nat.one_le_of_lt hcard
  have hsum : ∑ i : ι, O i = m := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have herase : ∑ i ∈ Finset.univ.erase j₀, O i = (Fintype.card ι - 1) * q := by
      calc
        ∑ i ∈ Finset.univ.erase j₀, O i = ∑ _ ∈ Finset.univ.erase j₀, q :=
          Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_erase.mp hi).1
        _ = (Fintype.card ι - 1) * q := by simp [Finset.card_erase_of_mem]
    simp only [O, ↓reduceIte, zero_add, herase, hq]
  refine ⟨O, hsum, ⟨j₀, ite_eq_left rfl⟩, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hk : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hk_ne : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have hk1_ne : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  have hmq_real : (m : ℝ) = ((Fintype.card ι : ℝ) - 1) * (q : ℝ) := by
    calc
      (m : ℝ) = (((Fintype.card ι - 1) * q : ℕ) : ℝ) := by rw [hq]
      _ = ((Fintype.card ι : ℝ) - 1) * (q : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub hcard1, Nat.cast_one]
  rw [pearsonChiSquared_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hj_term : ((O j₀ : ℝ) - (m : ℝ) * ((uniformStdSimplex ι).weights j₀ : ℝ)) ^ 2 /
      ((m : ℝ) * ((uniformStdSimplex ι).weights j₀ : ℝ)) = (m : ℝ) / (Fintype.card ι : ℝ) := by
    simp only [O, ↓reduceIte, Nat.cast_zero, uniformStdSimplex_weights]
    push_cast; field_simp [hm_real.ne', hk_ne]; ring
  have herase_terms : ∑ i ∈ Finset.univ.erase j₀,
      ((O i : ℝ) - (m : ℝ) * ((uniformStdSimplex ι).weights i : ℝ)) ^ 2 /
        ((m : ℝ) * ((uniformStdSimplex ι).weights i : ℝ)) =
      (m : ℝ) / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
    have hconst : ∀ i ∈ Finset.univ.erase j₀,
        ((O i : ℝ) - (m : ℝ) * ((uniformStdSimplex ι).weights i : ℝ)) ^ 2 /
          ((m : ℝ) * ((uniformStdSimplex ι).weights i : ℝ)) =
        (m : ℝ) / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) ^ 2) := by
      intro i hi
      have hOi : (O i : ℝ) = (q : ℝ) := by simp [O, (Finset.mem_erase.mp hi).1]
      have hq_eq : (q : ℝ) = (m : ℝ) / ((Fintype.card ι : ℝ) - 1) := by
        field_simp [hk1_ne]; linarith
      rw [hOi, hq_eq, uniformStdSimplex_weights]
      push_cast; field_simp [hm_real.ne', hk_ne, hk1_ne]; ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub hcard1, Nat.cast_one]
    field_simp [hk_ne, hk1_ne]
  rw [hj_term, herase_terms]; field_simp [hk_ne, hk1_ne]; ring

/-! ### Extreme-Sample Rejection Threshold Lemma -/

/-- For any finite outcome space `ι`, strictly positive multinomial parameter
`p : StdSimplex ℝ≥0 ι`, and significance level `α ∈ (0, 1)`, there exists an integer threshold
`mStar > 1` such that every sample size `m > mStar` satisfies `Fintype.card ι < m` and every
extreme sample `O` of size `m` strictly exceeds `chiSquaredCriticalValue (Fintype.card ι - 1) α`. -/
theorem exists_threshold_chiSquared_gt_critical_of_isExtremeSample {ι : Type*} [Fintype ι]
    (p : StdSimplex ℝ≥0 ι) (hp : ∀ i : ι, 0 < p.weights i) {α : ℝ} (hα : α ∈ Ioo 0 1) :
    ∃ mStar : ℕ, 1 < mStar ∧ ∀ m : ℕ, mStar < m →
      Fintype.card ι < m ∧
        ∀ O : ι → ℕ, ∑ i : ι, O i = m → IsExtremeSample O →
          chiSquaredCriticalValue (Fintype.card ι - 1) α < pearsonChiSquared m p O := by
  have hne : Nonempty ι := p.nonempty
  by_cases hcard : Fintype.card ι ≤ 1
  · refine ⟨2, one_lt_two, fun m hm ↦ ⟨by omega, fun O hsum ⟨j, hj⟩ ↦ ?_⟩⟩
    have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard
    have hall : ∑ i : ι, O i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [Subsingleton.elim i j, hj]
    omega
  · push Not at hcard
    have hcard2 : 2 ≤ Fintype.card ι := by omega
    let slope : ι → ℝ := fun i ↦ (p.weights i : ℝ) / (1 - (p.weights i : ℝ))
    have hslope_pos : ∀ i : ι, 0 < slope i := fun i ↦
      div_pos (NNReal.coe_pos.mpr (hp i)) (one_sub_weight_pos hcard2 hp i)
    let cMin : ℝ := Finset.univ.inf' Finset.univ_nonempty slope
    have hcMin_pos : 0 < cMin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hslope_pos i
    have hcrit_pos : 0 < chiSquaredCriticalValue (Fintype.card ι - 1) α :=
      chiSquaredCriticalValue_pos (by omega) hα
    let q : ℝ := chiSquaredCriticalValue (Fintype.card ι - 1) α / cMin
    have hceil_pos : 0 < ⌈q⌉₊ := Nat.ceil_pos.mpr (div_pos hcrit_pos hcMin_pos)
    let mStar : ℕ := max (Fintype.card ι) (⌈q⌉₊ + 1)
    have hmStar_gt : 1 < mStar :=
      lt_of_lt_of_le (by omega : 1 < ⌈q⌉₊ + 1) (le_max_right _ _)
    refine ⟨mStar, hmStar_gt, fun m hm ↦ ?_⟩
    have hcard_lt : Fintype.card ι < m := lt_of_le_of_lt (le_max_left _ _) hm
    have hceil_lt : ⌈q⌉₊ < m := lt_of_lt_of_le (Nat.lt_succ_self _)
      ((le_max_right _ _).trans hm.le)
    refine ⟨hcard_lt, fun O hsum ⟨j, hj⟩ ↦ ?_⟩
    have hq_lt : q < (m : ℝ) := (Nat.le_ceil q).trans_lt (Nat.cast_lt.mpr hceil_lt)
    have hcrit_lt : chiSquaredCriticalValue (Fintype.card ι - 1) α < (m : ℝ) * cMin :=
      (div_lt_iff₀ hcMin_pos).mp hq_lt
    have hcMin_le : cMin ≤ slope j := Finset.inf'_le slope (Finset.mem_univ j)
    have hmul_le : (m : ℝ) * cMin ≤ (m : ℝ) * (p.weights j : ℝ) / (1 - (p.weights j : ℝ)) := by
      calc
        (m : ℝ) * cMin ≤ (m : ℝ) * slope j :=
          mul_le_mul_of_nonneg_left hcMin_le (Nat.cast_nonneg m)
        _ = (m : ℝ) * (p.weights j : ℝ) / (1 - (p.weights j : ℝ)) := (mul_div_assoc _ _ _).symm
    exact hcrit_lt.trans_le
      (hmul_le.trans (pearsonChiSquared_ge_of_apply_eq_zero hcard2 hp hsum hj))

/-- Decision-region form of `exists_threshold_chiSquared_gt_critical_of_isExtremeSample`: above
`mStar`, every extreme sample of size `m` lies in `ProbabilityTheory.chiSquaredRejectSet`. -/
theorem exists_threshold_mem_chiSquaredRejectSet_of_isExtremeSample {ι : Type*} [Fintype ι]
    (p : StdSimplex ℝ≥0 ι) (hp : ∀ i : ι, 0 < p.weights i) {α : ℝ} (hα : α ∈ Ioo 0 1) :
    ∃ mStar : ℕ, 1 < mStar ∧ ∀ m : ℕ, mStar < m →
      Fintype.card ι < m ∧
        ∀ O : ι → ℕ, ∑ i : ι, O i = m → IsExtremeSample O →
          O ∈ chiSquaredRejectSet ((Fintype.card ι - 1 : ℕ) : ℝ) α (pearsonChiSquared m p) := by
  obtain ⟨mStar, hm1, hmStar⟩ := exists_threshold_chiSquared_gt_critical_of_isExtremeSample p hp hα
  refine ⟨mStar, hm1, fun m hm ↦ ?_⟩
  obtain ⟨hcard, hrej⟩ := hmStar m hm
  exact ⟨hcard, fun O hsum hExt ↦
    mem_chiSquaredRejectSet_pearsonChiSquared_iff.mpr (hrej O hsum hExt)⟩

/-! ### Multinomial Moments, Monotonicity, and Total-Representativeness Guarantees -/

/-- Under `TauCeti.Probability.multinomialMeasure m p`, the expected count in outcome cell `i` is
`m * p_i`. -/
theorem expected_count_multinomialMeasure {ι : Type*} [Fintype ι] (m : ℕ)
    (p : StdSimplex ℝ≥0 ι) (i : ι) :
    ∫ O, (O i : ℝ) ∂multinomialMeasure m p = (m : ℝ) * (p.weights i : ℝ) :=
  integral_cast_apply_multinomialMeasure m p i

/-- The exact probability of observing zero count in cell `i` under
`TauCeti.Probability.multinomialMeasure m p` is `(1 - p_i) ^ m`. -/
theorem multinomialMeasure_real_count_eq_zero {ι : Type*} [Fintype ι] (m : ℕ)
    (p : StdSimplex ℝ≥0 ι) (i : ι) :
    (multinomialMeasure m p).real {O | O i = 0} = (1 - (p.weights i : ℝ)) ^ m := by
  have h := congr_arg (fun μ : Measure ℕ ↦ μ.real {0}) (map_eval_multinomialMeasure m p i)
  rw [map_measureReal_apply (measurable_pi_apply i) (MeasurableSet.singleton 0),
    binomial_real_zero, StdSimplex.coe_multinomialCellProbability] at h
  exact h

/-- When `2 ≤ Fintype.card ι` and every cell has strictly positive probability, the probability of
observing zero count in cell `i` decreases strictly as sample size `m` increases. -/
theorem strictAnti_multinomialMeasure_count_eq_zero {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {p : StdSimplex ℝ≥0 ι} (hp : ∀ j : ι, 0 < p.weights j)
    (i : ι) :
    StrictAnti fun m : ℕ ↦ (multinomialMeasure m p).real {O | O i = 0} := by
  intro m₁ m₂ hlt
  simp only [multinomialMeasure_real_count_eq_zero]
  have hpos : 0 < 1 - (p.weights i : ℝ) := one_sub_weight_pos hcard hp i
  have hlt1 : 1 - (p.weights i : ℝ) < 1 := sub_lt_self 1 (NNReal.coe_pos.mpr (hp i))
  exact pow_lt_pow_right_of_lt_one₀ hpos hlt1 hlt

/-- For any cell `i` with strictly positive probability `0 < p.weights i`, the probability of
observing zero count in cell `i` converges to `0` as `m → ∞`. -/
theorem tendsto_multinomialMeasure_count_eq_zero {ι : Type*} [Fintype ι] {p : StdSimplex ℝ≥0 ι}
    (hp : ∀ j : ι, 0 < p.weights j) (i : ι) :
    Tendsto (fun m : ℕ ↦ (multinomialMeasure m p).real {O | O i = 0}) atTop (𝓝 0) := by
  simp_rw [multinomialMeasure_real_count_eq_zero]
  have hnonneg : 0 ≤ 1 - (p.weights i : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast p.weights_apply_le_one i)
  have hlt1 : 1 - (p.weights i : ℝ) < 1 := sub_lt_self 1 (NNReal.coe_pos.mpr (hp i))
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hnonneg hlt1

private lemma measurableSet_isExtremeSample {ι : Type*} [Countable ι] :
    MeasurableSet {O : ι → ℕ | IsExtremeSample O} := by
  have heq : {O : ι → ℕ | IsExtremeSample O} = ⋃ i : ι, (fun O : ι → ℕ ↦ O i) ⁻¹' {0} := by
    ext O; simp
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦ measurable_pi_apply i (MeasurableSet.singleton 0)

/-- The probability of drawing an extreme sample under `multinomialMeasure m p` is antitone in the
sample size `m`. -/
theorem antitone_multinomialMeasure_isExtremeSample {ι : Type*} [Fintype ι]
    (p : StdSimplex ℝ≥0 ι) :
    Antitone fun m : ℕ ↦ (multinomialMeasure m p).real {O | IsExtremeSample O} := by
  intro m₁ m₂ hm
  let μ₁ : Measure (ι → ℕ) := multinomialMeasure 1 p
  let _ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_multinomialMeasure 1 p
  let _ : Countable ι := Finite.to_countable
  let P : Measure (ℕ → ι → ℕ) := Measure.infinitePi fun _ : ℕ ↦ μ₁
  have hindep := ProbabilityTheory.iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ μ₁) (X := fun _ ↦ (id : (ι → ℕ) → (ι → ℕ))) (fun _ ↦ measurable_id)
  have hlaw : ∀ m : ℕ, HasLaw (fun ω : ℕ → ι → ℕ ↦ ∑ j ∈ Finset.range m, ω j)
      (multinomialMeasure m p) P := by
    intro m
    have h := hindep.hasLaw_finset_sum_convolutionPower
      (fun j ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₁) j).hasLaw) (Finset.range m)
    simpa only [Finset.card_range, Finset.sum_fn, id_eq, μ₁,
      convolutionPower_multinomialMeasure_one] using h
  have hprob : ∀ m : ℕ, (multinomialMeasure m p).real {O | IsExtremeSample O} =
      P.real {ω | IsExtremeSample (∑ j ∈ Finset.range m, ω j)} := by
    intro m
    rw [← (hlaw m).map_eq,
      map_measureReal_apply_of_aemeasurable (hlaw m).aemeasurable measurableSet_isExtremeSample]
    rfl
  dsimp only
  rw [hprob m₁, hprob m₂]
  refine measureReal_mono fun ω hω ↦ ?_
  obtain ⟨i, hi⟩ := hω
  refine ⟨i, Nat.eq_zero_of_le_zero ?_⟩
  have hle : (∑ j ∈ Finset.range m₁, ω j) i ≤ (∑ j ∈ Finset.range m₂, ω j) i := by
    simp only [Finset.sum_apply]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hm)
  omega

/-- For any strictly positive multinomial parameter `p` on a finite outcome space `ι` and any
`α ∈ (0, 1)`, there exists a sample size `m₀` such that for all `m ≥ m₀`, total representativeness
holds with probability at least `1 - α`. -/
theorem exists_sample_size_prob_totallyRepresentative_ge {ι : Type*} [Fintype ι]
    {p : StdSimplex ℝ≥0 ι} (hp : ∀ i : ι, 0 < p.weights i) {α : ℝ} (hα : α ∈ Ioo 0 1) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      1 - α ≤ (multinomialMeasure m p).real {O | IsTotallyRepresentative O} := by
  classical
  have hsum_lim : ∀ s : Finset ι,
      Tendsto (fun m : ℕ ↦ ∑ i ∈ s, (multinomialMeasure m p).real {O | O i = 0}) atTop (𝓝 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simpa only [Finset.sum_insert hi, add_zero] using
        (tendsto_multinomialMeasure_count_eq_zero hp i).add ih
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp ((hsum_lim Finset.univ).eventually (gt_mem_nhds hα.1))
  refine ⟨m₀, fun m hm ↦ ?_⟩
  let _ : IsProbabilityMeasure (multinomialMeasure m p) :=
    isProbabilityMeasure_multinomialMeasure m p
  let _ : Countable ι := Finite.to_countable
  have hcompl : {O : ι → ℕ | IsTotallyRepresentative O} = {O : ι → ℕ | IsExtremeSample O}ᶜ := by
    ext O; exact not_isExtremeSample_iff_isTotallyRepresentative.symm
  rw [hcompl, probReal_compl_eq_one_sub measurableSet_isExtremeSample]
  have hunion : {O : ι → ℕ | IsExtremeSample O} = ⋃ i : ι, {O : ι → ℕ | O i = 0} := by
    ext O; simp
  have hbound : (multinomialMeasure m p).real {O | IsExtremeSample O} ≤
      ∑ i : ι, (multinomialMeasure m p).real {O | O i = 0} := by
    rw [hunion]; exact measureReal_iUnion_fintype_le _
  have hlt : ∑ i : ι, (multinomialMeasure m p).real {O | O i = 0} < α := hm₀ m hm
  linarith

/-! ### Eight-Cell Equiprobable Benchmark and Non-Uniform Comparison -/

/-- Observed count vector `[14, 14, 14, 15, 15, 0, 14, 14]` of total size `100` on eight
equiprobable binary-triple outcome cells. -/
def table32Observed : Fin 8 → ℕ := ![14, 14, 14, 15, 15, 0, 14, 14]

theorem table32Observed_def : table32Observed = ![14, 14, 14, 15, 15, 0, 14, 14] := by rfl

/-- The observed counts in `table32Observed` sum to `100`. -/
theorem sum_table32Observed : ∑ i : Fin 8, table32Observed i = 100 := by decide

/-- `table32Observed` is an extreme sample (cell `5` has count `0`). -/
theorem isExtremeSample_table32Observed : IsExtremeSample table32Observed := ⟨5, rfl⟩

/-- Under `uniformStdSimplex (Fin 8)` with `m = 100`, `table32Observed` has Pearson $\chi^2$
statistic equal to `72 / 5` (`14.40`). -/
theorem pearsonChiSquared_table32Observed :
    pearsonChiSquared 100 (uniformStdSimplex (Fin 8)) table32Observed = 72 / 5 := by
  rw [pearsonChiSquared_def, table32Observed_def]
  simp only [Fin.sum_univ_eight, uniformStdSimplex_weights, Fintype.card_fin]
  norm_num

/-- On eight equiprobable cells, every extreme sample of size `m ≥ 99` (in particular every
`m ≥ 100`) has Pearson $\chi^2$ strictly exceeding `14.06714 = 1406714 / 100000`. -/
theorem pearsonChiSquared_fin8_gt_table32Critical_of_ge_99 {m : ℕ} (hm : 99 ≤ m) {O : Fin 8 → ℕ}
    (hsum : ∑ i : Fin 8, O i = m) (hExt : IsExtremeSample O) :
    (1406714 : ℝ) / 100000 < pearsonChiSquared m (uniformStdSimplex (Fin 8)) O := by
  have hcard : 2 ≤ Fintype.card (Fin 8) := by decide
  have hle := pearsonChiSquared_uniform_ge_div_card_sub_one hcard hsum hExt
  have hm_real : (99 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  simp only [Fintype.card_fin] at hle
  linarith

/-- At sample size `m = 98` on eight equiprobable cells, there exists an extreme sample whose
Pearson $\chi^2$ statistic equals `14`, strictly below `14.06714 = 1406714 / 100000`. -/
theorem exists_isExtremeSample_fin8_98_pearsonChiSquared_lt_table32Critical :
    ∃ O : Fin 8 → ℕ, (∑ i : Fin 8, O i = 98) ∧ IsExtremeSample O ∧
      pearsonChiSquared 98 (uniformStdSimplex (Fin 8)) O = 14 ∧
      pearsonChiSquared 98 (uniformStdSimplex (Fin 8)) O < (1406714 : ℝ) / 100000 := by
  have hcard : 2 ≤ Fintype.card (Fin 8) := by decide
  have hdvd : (Fintype.card (Fin 8) - 1) ∣ 98 := ⟨14, by decide⟩
  obtain ⟨O, hsum, hExt, heq⟩ := exists_isExtremeSample_pearsonChiSquared_uniform_eq hcard hdvd
  simp only [Fintype.card_fin] at heq
  have h14 : pearsonChiSquared 98 (uniformStdSimplex (Fin 8)) O = 14 := by linarith
  exact ⟨O, hsum, hExt, h14, by linarith⟩

private lemma exists_weight_lt_and_gt_of_ne_uniform {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : StdSimplex ℝ≥0 ι} (hp_ne : p ≠ uniformStdSimplex ι) :
    (∃ j : ι, (p.weights j : ℝ) < 1 / (Fintype.card ι : ℝ)) ∧
      (∃ i : ι, 1 / (Fintype.card ι : ℝ) < (p.weights i : ℝ)) := by
  have hne_fn : ∃ i₀ : ι, (p.weights i₀ : ℝ) ≠ 1 / (Fintype.card ι : ℝ) := by
    by_contra hall
    push Not at hall
    apply hp_ne
    ext i
    rw [uniformStdSimplex_weights, NNReal.coe_inv, NNReal.coe_natCast, ← one_div]
    exact hall i
  obtain ⟨i₀, hi₀⟩ := hne_fn
  have hsum_p : ∑ i : ι, (p.weights i : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  have hsum_u : ∑ _ : ι, (1 / (Fintype.card ι : ℝ)) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  constructor
  · by_contra hno_lt
    push Not at hno_lt
    have hgt : 1 / (Fintype.card ι : ℝ) < (p.weights i₀ : ℝ) :=
      lt_of_le_of_ne (hno_lt i₀) hi₀.symm
    have hlt_sum : ∑ _ : ι, (1 / (Fintype.card ι : ℝ)) < ∑ i : ι, (p.weights i : ℝ) :=
      Finset.sum_lt_sum (fun i _ ↦ hno_lt i) ⟨i₀, Finset.mem_univ i₀, hgt⟩
    linarith
  · by_contra hno_gt
    push Not at hno_gt
    have hlt : (p.weights i₀ : ℝ) < 1 / (Fintype.card ι : ℝ) := lt_of_le_of_ne (hno_gt i₀) hi₀
    have hlt_sum : ∑ i : ι, (p.weights i : ℝ) < ∑ _ : ι, (1 / (Fintype.card ι : ℝ)) :=
      Finset.sum_lt_sum (fun i _ ↦ hno_gt i) ⟨i₀, Finset.mem_univ i₀, hlt⟩
    linarith

/-- Every non-uniform probability distribution `p ≠ uniformStdSimplex ι` on a finite space with
`2 ≤ Fintype.card ι` admits an outcome cell `j` whose extreme-sample $\chi^2$ growth rate
`p_j / (1 - p_j)` is strictly smaller than the uniform rate `1 / (Fintype.card ι - 1)`. -/
theorem exists_smaller_extreme_slope_of_ne_uniform {ι : Type*} [Fintype ι] [Nonempty ι]
    (hcard : 2 ≤ Fintype.card ι) {p : StdSimplex ℝ≥0 ι} (hp_ne : p ≠ uniformStdSimplex ι) :
    ∃ j : ι, (p.weights j : ℝ) / (1 - (p.weights j : ℝ)) < 1 / ((Fintype.card ι : ℝ) - 1) := by
  obtain ⟨⟨j, hj⟩, -⟩ := exists_weight_lt_and_gt_of_ne_uniform hp_ne
  refine ⟨j, ?_⟩
  have hk : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hk_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
  have hj_lt_one : (p.weights j : ℝ) < 1 := by
    have hle : 1 / (Fintype.card ι : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hk
    linarith
  have h1sub_pos : 0 < 1 - (p.weights j : ℝ) := sub_pos.mpr hj_lt_one
  rw [div_lt_div_iff₀ h1sub_pos hk1_pos]
  have hmul : (p.weights j : ℝ) * (Fintype.card ι : ℝ) < 1 := (lt_div_iff₀ hk_pos).mp hj
  linarith

/-- For any non-uniform parameter `p ≠ uniformStdSimplex ι` and positive sample size `0 < m`,
there exists a low-probability cell `j` whose zero-count probability under `multinomialMeasure m p`
is strictly higher than under `multinomialMeasure m (uniformStdSimplex ι)`. -/
theorem exists_higher_zero_prob_of_ne_uniform {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : StdSimplex ℝ≥0 ι} (hp_ne : p ≠ uniformStdSimplex ι) {m : ℕ} (hm : 0 < m) :
    ∃ j : ι, (multinomialMeasure m (uniformStdSimplex ι)).real {O | O j = 0} <
      (multinomialMeasure m p).real {O | O j = 0} := by
  obtain ⟨⟨j, hj⟩, -⟩ := exists_weight_lt_and_gt_of_ne_uniform hp_ne
  refine ⟨j, ?_⟩
  rw [multinomialMeasure_real_count_eq_zero, multinomialMeasure_real_count_eq_zero,
    uniformStdSimplex_weights]
  push_cast
  have hk1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hnonneg : 0 ≤ 1 - ((Fintype.card ι : ℝ))⁻¹ := by
    have hle : ((Fintype.card ι : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
    linarith
  rw [one_div] at hj
  exact pow_lt_pow_left₀ (by linarith) hnonneg hm.ne'

/-- Symmetrically, for any non-uniform parameter `p ≠ uniformStdSimplex ι` and positive sample size
`0 < m`, there exists a high-probability cell `i` whose zero-count probability under
`multinomialMeasure m p` is strictly lower than under
`multinomialMeasure m (uniformStdSimplex ι)`. -/
theorem exists_lower_zero_prob_of_ne_uniform {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : StdSimplex ℝ≥0 ι} (hp_ne : p ≠ uniformStdSimplex ι) {m : ℕ} (hm : 0 < m) :
    ∃ i : ι, (multinomialMeasure m p).real {O | O i = 0} <
      (multinomialMeasure m (uniformStdSimplex ι)).real {O | O i = 0} := by
  obtain ⟨-, ⟨i, hi⟩⟩ := exists_weight_lt_and_gt_of_ne_uniform hp_ne
  refine ⟨i, ?_⟩
  rw [multinomialMeasure_real_count_eq_zero, multinomialMeasure_real_count_eq_zero,
    uniformStdSimplex_weights]
  push_cast
  have hnonneg : 0 ≤ 1 - (p.weights i : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast p.weights_apply_le_one i)
  rw [one_div] at hi
  exact pow_lt_pow_left₀ (by linarith) hnonneg hm.ne'

end Papers.arxiv_2403_18685
