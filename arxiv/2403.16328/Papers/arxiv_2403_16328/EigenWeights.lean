module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Chowdhury, Subhajit Dutta, Marc G.
   Genton, "Uniform-over-dimension convergence with application to location tests for
   high-dimensional data", arXiv:2403.16328, https://arxiv.org/abs/2403.16328. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2403_16328.Basic
public import Papers.arxiv_2403_16328.Tightness
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.Variance

/-!
# Eigenvalue Weights, Tail Decay, and Weighted Chi-Squared Laws

This module develops the eigenvalue-weight normalization, uniform `ℓ¹` tail-decay condition,
limiting weighted centered and uncentered `χ²₁` laws, moments, uniform tightness, and
characteristic-function truncation bounds used in the quadratic-form limit theory of
`arXiv:2403.16328` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_16328.normalizedWeights`,
  `Papers.arxiv_2403_16328.IsUniformEigenvalueTail`,
  `Papers.arxiv_2403_16328.isUniformEigenvalueTail_of_le_summable`,
  `Papers.arxiv_2403_16328.isUniformEigenvalueTail_of_tendsto_sum`,
  `Papers.arxiv_2403_16328.IsUniformEigenvalueTail.exists_pos_le_normalizedWeights`: normalized
  eigenvalue weights, uniform `ℓ¹` tail decay, sufficient criteria, and uniform lower bound on a
  coordinate weight.
* `Papers.arxiv_2403_16328.weightedChiSqCenteredLaw`,
  `Papers.arxiv_2403_16328.weightedChiSqLaw`: limiting laws of weighted centered and uncentered
  independent `χ²₁` variables, with exact characteristic functions, moments, uniform tightness, and
  characteristic truncation bounds.

## Source correspondence

Supports Lemma and Theorem (`\label{thm:1}`, `\label{thm:2}`(a)) of
`arXiv:2403.16328` under standard Lean axioms.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2403_16328

/-! ### 1. Normalized Eigenvalue Weights and Uniform Tail Condition -/

section WeightsAndTail

/-- Normalized eigenvalue weights `δ k / √(2 * ∑ j, (δ j) ^ 2)`. -/
def normalizedWeights {m : ℕ} (δ : Fin m → ℝ) (k : Fin m) : ℝ :=
  δ k / √(2 * ∑ j : Fin m, (δ j) ^ 2)

/-- Definitional unfolding of `normalizedWeights`. -/
theorem normalizedWeights_def {m : ℕ} (δ : Fin m → ℝ) (k : Fin m) :
    normalizedWeights δ k = δ k / √(2 * ∑ j : Fin m, (δ j) ^ 2) := (rfl)

/-- Nonnegativity of `normalizedWeights` when eigenvalues are nonnegative. -/
theorem normalizedWeights_nonneg {m : ℕ} {δ : Fin m → ℝ} (hδ : ∀ k, 0 ≤ δ k) (k : Fin m) :
    0 ≤ normalizedWeights δ k := div_nonneg (hδ k) (Real.sqrt_nonneg _)

/-- Total variance identity `2 * ∑ k, (normalizedWeights δ k) ^ 2 = 1` when
`∑ j, (δ j) ^ 2 > 0`. -/
theorem two_mul_sum_sq_normalizedWeights {m : ℕ} {δ : Fin m → ℝ}
    (hpos : 0 < ∑ j : Fin m, (δ j) ^ 2) :
    2 * ∑ k : Fin m, (normalizedWeights δ k) ^ 2 = 1 := by
  have h2pos : 0 < 2 * ∑ j : Fin m, (δ j) ^ 2 := by positivity
  simp_rw [normalizedWeights_def, div_pow, Real.sq_sqrt h2pos.le, ← Finset.sum_div]; field_simp

/-- Every normalized weight satisfies `normalizedWeights δ k ≤ 1` when `∑ j, (δ j) ^ 2 > 0`. -/
theorem normalizedWeights_le_one {m : ℕ} {δ : Fin m → ℝ}
    (hpos : 0 < ∑ j : Fin m, (δ j) ^ 2) (k : Fin m) : normalizedWeights δ k ≤ 1 := by
  have hsq := Finset.single_le_sum (fun j _ ↦ sq_nonneg (normalizedWeights δ j)) (Finset.mem_univ k)
  nlinarith [two_mul_sum_sq_normalizedWeights hpos]

/-- Sum of `normalizedWeights δ` expressed via the trace divided by `√(2 * ∑ j, (δ j) ^ 2)`. -/
theorem sum_normalizedWeights_eq {m : ℕ} (δ : Fin m → ℝ) :
    ∑ k : Fin m, normalizedWeights δ k =
      (∑ k : Fin m, δ k) / √(2 * ∑ j : Fin m, (δ j) ^ 2) := by
  simp_rw [normalizedWeights_def, Finset.sum_div]

/-- Bound `normalizedWeights δ k ≤ δ k / √(∑ j, (δ j) ^ 2)` for nonnegative `δ`. -/
theorem normalizedWeights_le_div_sqrt_sum_sq {m : ℕ} {δ : Fin m → ℝ}
    (hδ : ∀ k, 0 ≤ δ k) (k : Fin m) :
    normalizedWeights δ k ≤ δ k / √(∑ j : Fin m, (δ j) ^ 2) := by
  rw [normalizedWeights_def, Real.sqrt_mul zero_le_two, mul_comm √2, ← div_div]
  exact div_le_self (div_nonneg (hδ k) (Real.sqrt_nonneg _)) (Real.one_le_sqrt.mpr one_le_two)

/-- Uniform `ℓ¹` tail decay of normalized eigenvalues. -/
def IsUniformEigenvalueTail {ι : Type*} (d : ι → ℕ) (δ : (p : ι) → Fin (d p) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ (q : ℕ) (p : ι), Q ≤ q →
    ∑ k : Fin (d p) with q ≤ k.1, δ p k / √(∑ j : Fin (d p), (δ p j) ^ 2) < ε

/-- Definitional characterization of `IsUniformEigenvalueTail`. -/
theorem isUniformEigenvalueTail_def {ι : Type*} (d : ι → ℕ) (δ : (p : ι) → Fin (d p) → ℝ) :
    IsUniformEigenvalueTail d δ ↔
      ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ (q : ℕ) (p : ι), Q ≤ q →
        ∑ k : Fin (d p) with q ≤ k.1, δ p k / √(∑ j : Fin (d p), (δ p j) ^ 2) < ε := Iff.rfl

private lemma tendsto_tsum_nat_add_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun Q : ℕ ↦ ∑' k : ℕ, f (k + Q)) atTop (𝓝 0) := by
  rw [show (fun Q : ℕ ↦ ∑' k : ℕ, f (k + Q)) =
      fun Q ↦ (∑' k : ℕ, f k) - ∑ k ∈ Finset.range Q, f k from
    funext fun Q ↦ eq_sub_of_add_eq' (hf.sum_add_tsum_nat_add Q), ← sub_self (∑' k : ℕ, f k)]
  exact tendsto_const_nhds.sub hf.hasSum.tendsto_sum_nat

/-- A common summable majorant implies `IsUniformEigenvalueTail`. -/
theorem isUniformEigenvalueTail_of_le_summable {ι : Type*} {d : ι → ℕ}
    {δ : (p : ι) → Fin (d p) → ℝ} {ρ : ℕ → ℝ} (hρ : Summable ρ)
    (hle : ∀ p (k : Fin (d p)), δ p k / √(∑ j : Fin (d p), (δ p j) ^ 2) ≤ ρ k.1) :
    IsUniformEigenvalueTail d δ := by
  intro ε hε; let ρ' : ℕ → ℝ := fun k ↦ max (ρ k) 0
  have hρ'_nn : ∀ k, 0 ≤ ρ' k := fun k ↦ le_max_right _ _
  have hρ'_sum : Summable ρ' :=
    Summable.of_nonneg_of_le hρ'_nn (fun k ↦ max_le (le_abs_self _) (abs_nonneg _)) hρ.abs
  obtain ⟨Q, hQ⟩ := (Metric.tendsto_atTop.mp (tendsto_tsum_nat_add_zero hρ'_sum)) ε hε
  refine ⟨Q, fun q p hq ↦ ?_⟩
  let s : Finset (Fin (d p)) := Finset.univ.filter fun k : Fin (d p) ↦ q ≤ k.1
  calc ∑ k ∈ s, δ p k / √(∑ j : Fin (d p), (δ p j) ^ 2)
    _ ≤ ∑ k ∈ s, ρ' k.1 := Finset.sum_le_sum fun k _ ↦ (hle p k).trans (le_max_left _ _)
    _ = ∑ m ∈ s.image Fin.val, ρ' m := (Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext h)).symm
    _ ≤ ∑ m ∈ Finset.Ico Q (Q + d p), ρ' m := Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_Ico.mpr ⟨hq.trans (Finset.mem_filter.mp hk).2,
        lt_of_lt_of_le k.2 (Nat.le_add_left _ _)⟩) fun _ _ _ ↦ hρ'_nn _
    _ = ∑ k ∈ Finset.range (d p), ρ' (k + Q) := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [add_comm]
    _ ≤ ∑' k : ℕ, ρ' (k + Q) :=
      (hρ'_sum.comp_injective (add_left_injective Q)).sum_le_tsum _ fun _ _ ↦ hρ'_nn _
    _ < ε := by simpa only [Real.dist_eq, sub_zero,
      abs_of_nonneg (tsum_nonneg fun _ ↦ hρ'_nn _)] using hQ Q le_rfl

/-- Discrete Scheffé criterion for `IsUniformEigenvalueTail`. -/
theorem isUniformEigenvalueTail_of_tendsto_sum {d : ℕ → ℕ} {δ : (p : ℕ) → Fin (d p) → ℝ}
    (hδ : ∀ p k, 0 ≤ δ p k) {ρ : ℕ → ℝ} (hρ : Summable ρ)
    (htend_coord : ∀ k : ℕ, Tendsto
      (fun p : ℕ ↦ if hk : k < d p then δ p ⟨k, hk⟩ / √(∑ j : Fin (d p), (δ p j) ^ 2) else 0)
      atTop (𝓝 (ρ k)))
    (htend_sum : Tendsto
      (fun p : ℕ ↦ ∑ j : Fin (d p), δ p j / √(∑ i : Fin (d p), (δ p i) ^ 2))
      atTop (𝓝 (∑' k : ℕ, ρ k))) :
    IsUniformEigenvalueTail d δ := by
  let r : ℕ → ℕ → ℝ := fun p k ↦
    if hk : k < d p then δ p ⟨k, hk⟩ / √(∑ j : Fin (d p), (δ p j) ^ 2) else 0
  have hρ_nn : ∀ k, 0 ≤ ρ k := fun k ↦
    ge_of_tendsto (htend_coord k) (Eventually.of_forall fun p ↦ by
      by_cases hk : k < d p
      · simp only [hk, ↓reduceDIte]; exact div_nonneg (hδ p ⟨k, hk⟩) (Real.sqrt_nonneg _)
      · simp [hk])
  intro ε hε
  obtain ⟨Q₀, hQ₀⟩ :=
    (Metric.tendsto_atTop.mp (tendsto_tsum_nat_add_zero hρ)) (ε / 4) (by positivity)
  have htail_ρ : ∑' k : ℕ, ρ (k + Q₀) < ε / 4 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k ↦ hρ_nn _)]
      using hQ₀ Q₀ le_rfl
  obtain ⟨P₀, hP₀⟩ := (Metric.tendsto_atTop.mp htend_sum) (ε / 4) (by positivity)
  choose Pk hPk using fun k : ℕ ↦ by simpa only [Real.dist_eq] using
    (Metric.tendsto_atTop.mp (htend_coord k)) (ε / (4 * ((Q₀ : ℝ) + 1))) (by positivity)
  let P := max P₀ ((Finset.range Q₀).sup Pk); let Q := max Q₀ ((Finset.range P).sup d)
  refine ⟨Q, fun q p hq ↦ ?_⟩
  by_cases hp : p < P
  · have hdp : d p ≤ Q :=
      (Finset.le_sup (f := d) (Finset.mem_range.mpr hp)).trans (le_max_right _ _)
    rw [Finset.filter_eq_empty_iff.mpr (fun k _ ↦ by omega), Finset.sum_empty]; exact hε
  · have hp_ge : P ≤ p := Nat.le_of_not_lt hp
    have hsum_close : |∑ j : Fin (d p), δ p j / √(∑ i : Fin (d p), (δ p i) ^ 2) - ∑' k, ρ k| <
        ε / 4 := by simpa only [Real.dist_eq] using hP₀ p ((le_max_left _ _).trans hp_ge)
    have hsplit : ∑ j : Fin (d p), δ p j / √(∑ i : Fin (d p), (δ p i) ^ 2) =
        (∑ k : Fin (d p) with k.1 < Q₀, r p k.1) +
          ∑ k : Fin (d p) with Q₀ ≤ k.1, δ p k / √(∑ i : Fin (d p), (δ p i) ^ 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (d p) ↦ k.1 < Q₀)]
      simp [r, not_lt]
    have hhead_eq : (∑ k : Fin (d p) with k.1 < Q₀, r p k.1) = ∑ k ∈ Finset.range Q₀, r p k := by
      rw [← Finset.sum_image (f := r p) (fun _ _ _ _ h ↦ Fin.ext h)]
      refine Finset.sum_subset (fun m hm ↦ ?_) fun m hm hnot ↦ ?_
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      · have hnot_lt : ¬ m < d p := fun hlt ↦ hnot <| Finset.mem_image.mpr
          ⟨⟨m, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
        simp only [r, hnot_lt, ↓reduceDIte]
    have hhead_diff : |∑ k ∈ Finset.range Q₀, r p k - ∑ k ∈ Finset.range Q₀, ρ k| ≤ ε / 4 := by
      rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hQ1 : ((Q₀ : ℝ) + 1) ≠ 0 := by positivity
      calc ∑ k ∈ Finset.range Q₀, |r p k - ρ k|
        _ ≤ ∑ _k ∈ Finset.range Q₀, ε / (4 * ((Q₀ : ℝ) + 1)) := Finset.sum_le_sum fun k hk ↦
          (hPk k p (((Finset.le_sup (f := Pk) hk).trans (le_max_right _ _)).trans hp_ge)).le
        _ = ((Q₀ : ℝ) / ((Q₀ : ℝ) + 1)) * (ε / 4) := by simp; field_simp [hQ1]
        _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
        _ = ε / 4 := one_mul _
    have htail_le : (∑ k : Fin (d p) with q ≤ k.1, δ p k / √(∑ i : Fin (d p), (δ p i) ^ 2)) ≤
          ∑ k : Fin (d p) with Q₀ ≤ k.1, δ p k / √(∑ i : Fin (d p), (δ p i) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact ((le_max_left _ _).trans hq).trans hk)
        fun k _ _ ↦ div_nonneg (hδ p k) (Real.sqrt_nonneg _)
    linarith [abs_lt.mp hsum_close, abs_le.mp hhead_diff, hρ.sum_add_tsum_nat_add Q₀]

private lemma card_filter_lt_le {m : ℕ} (Q : ℕ) :
    (Finset.univ.filter fun k : Fin m ↦ k.1 < Q).card ≤ Q :=
  ((Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext h)).symm.trans_le
    (Finset.card_le_card fun _ hm ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)).trans_eq (Finset.card_range Q)

/-- Uniform `ℓ¹` tail decay implies a uniform upper bound on `∑ k, normalizedWeights (δ p) k`. -/
theorem IsUniformEigenvalueTail.exists_sum_normalizedWeights_le {ι : Type*} {d : ι → ℕ}
    {δ : (p : ι) → Fin (d p) → ℝ} (hδ : ∀ p k, 0 ≤ δ p k)
    (hpos : ∀ p, 0 < ∑ j : Fin (d p), (δ p j) ^ 2) (htail : IsUniformEigenvalueTail d δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ι, ∑ k : Fin (d p), normalizedWeights (δ p) k ≤ B := by
  obtain ⟨Q, hQ⟩ := htail 1 zero_lt_one; refine ⟨(Q : ℝ) + 1, by positivity, fun p ↦ ?_⟩
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin (d p) ↦ k.1 < Q) (normalizedWeights (δ p))).symm
  simp only [not_lt] at hsplit
  have hhead : (∑ k : Fin (d p) with k.1 < Q, normalizedWeights (δ p) k) ≤ Q :=
    (Finset.sum_le_sum fun k _ ↦ normalizedWeights_le_one (hpos p) k).trans
      (by simpa using (Nat.cast_le (α := ℝ)).mpr (card_filter_lt_le (m := d p) Q))
  have htail_w : (∑ k : Fin (d p) with Q ≤ k.1, normalizedWeights (δ p) k) ≤ 1 :=
    (Finset.sum_le_sum fun k _ ↦ normalizedWeights_le_div_sqrt_sum_sq (hδ p) k).trans
      (hQ Q p le_rfl).le
  linarith

private lemma sum_sq_le_sq_sum_of_nonneg {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi ↦ by
    rw [sq]; exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hi) (hf i hi)

/-- Uniform `ℓ¹` tail decay implies a uniform strictly positive lower bound on at least one
coordinate weight `normalizedWeights (δ p) k` for each `p`. -/
theorem IsUniformEigenvalueTail.exists_pos_le_normalizedWeights {ι : Type*} {d : ι → ℕ}
    {δ : (p : ι) → Fin (d p) → ℝ} (hδ : ∀ p k, 0 ≤ δ p k)
    (hpos : ∀ p, 0 < ∑ j : Fin (d p), (δ p j) ^ 2) (htail : IsUniformEigenvalueTail d δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ι, ∃ k : Fin (d p), c ≤ normalizedWeights (δ p) k := by
  by_cases hι : IsEmpty ι
  · exact ⟨1, zero_lt_one, fun p ↦ hι.elim p⟩
  rw [not_isEmpty_iff] at hι; obtain ⟨p₀⟩ := hι; obtain ⟨Q, hQ⟩ := htail (1 / 2) (by norm_num)
  let r : (p : ι) → Fin (d p) → ℝ := fun p k ↦ δ p k / √(∑ j : Fin (d p), (δ p j) ^ 2)
  have hr_nn : ∀ p k, 0 ≤ r p k := fun p k ↦ div_nonneg (hδ p k) (Real.sqrt_nonneg _)
  have hhead_gt : ∀ p : ι, 3 / 4 < ∑ k : Fin (d p) with k.1 < Q, r p k ^ 2 := fun p ↦ by
    have hsum1 : ∑ j : Fin (d p), r p j ^ 2 = 1 := by
      simp_rw [r, div_pow, Real.sq_sqrt (hpos p).le, ← Finset.sum_div]; exact div_self (hpos p).ne'
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin (d p) ↦ k.1 < Q) (fun k ↦ r p k ^ 2)).symm
    simp only [not_lt] at hsplit
    have htail_sq_lt : ∑ k : Fin (d p) with Q ≤ k.1, r p k ^ 2 < 1 / 4 := by
      have h0 : 0 ≤ ∑ k : Fin (d p) with Q ≤ k.1, r p k := Finset.sum_nonneg fun k _ ↦ hr_nn p k
      have hsq1 := sum_sq_le_sq_sum_of_nonneg (Finset.univ.filter fun k : Fin (d p) ↦ Q ≤ k.1)
        fun k _ ↦ hr_nn p k
      have hsq2 : (∑ k : Fin (d p) with Q ≤ k.1, r p k) ^ 2 < (1 / 2 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ (hQ Q p le_rfl) h0 (by norm_num)
      linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    linarith [hsum1, hsplit]
  have hQ_pos : 0 < Q := by
    by_contra hQ0
    have hQeq : Q = 0 := Nat.eq_zero_of_not_pos hQ0
    have h0 : ∑ k : Fin (d p₀) with k.1 < Q, r p₀ k ^ 2 = 0 := by
      rw [Finset.filter_eq_empty_iff.mpr (fun k _ ↦ by omega), Finset.sum_empty]
    linarith [hhead_gt p₀]
  have hQ_real : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  refine ⟨√(3 / (8 * (Q : ℝ))), by positivity, fun p ↦ ?_⟩
  let s : Finset (Fin (d p)) := Finset.univ.filter fun k : Fin (d p) ↦ k.1 < Q
  have hex_coord : ∃ k ∈ s, 3 / (4 * (Q : ℝ)) ≤ r p k ^ 2 := by
    by_contra hnone; push Not at hnone
    have hle : ∑ k ∈ s, r p k ^ 2 ≤ 3 / 4 := calc
      ∑ k ∈ s, r p k ^ 2 ≤ ∑ _k ∈ s, (3 / (4 * (Q : ℝ))) :=
        Finset.sum_le_sum fun k hk ↦ (hnone k hk).le
      _ = (s.card : ℝ) * (3 / (4 * (Q : ℝ))) := by simp
      _ ≤ (Q : ℝ) * (3 / (4 * (Q : ℝ))) := by gcongr; exact card_filter_lt_le (m := d p) Q
      _ = 3 / 4 := by field_simp [hQ_real.ne']
    linarith [hhead_gt p]
  obtain ⟨k, _, hk⟩ := hex_coord; refine ⟨k, ?_⟩
  have hsqrt : √(3 / (4 * (Q : ℝ))) ≤ r p k := (Real.sqrt_sq (hr_nn p k)) ▸ Real.sqrt_le_sqrt hk
  rw [show normalizedWeights (δ p) k = r p k / √2 by
      rw [normalizedWeights_def, Real.sqrt_mul zero_le_two, mul_comm √2, ← div_div],
    show √(3 / (8 * (Q : ℝ))) = √(3 / (4 * (Q : ℝ))) / √2 by
      rw [← Real.sqrt_div (by positivity), show (3 : ℝ) / (4 * (Q : ℝ)) / 2 = 3 / (8 * (Q : ℝ)) by
        ring]]
  exact div_le_div_of_nonneg_right hsqrt (Real.sqrt_nonneg 2)

end WeightsAndTail

/-! ### 2. Weighted Chi-Squared Laws, Moments, Tightness, and Truncation Bounds -/

section WeightedChiSqLaws

/-- Law of `∑ k, w k * (W k - 1)` for independent `W k ~ χ²₁`. -/
def weightedChiSqCenteredLaw {m : ℕ} (w : Fin m → ℝ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1)).map
    (fun W ↦ ∑ k : Fin m, w k * (W k - 1))

/-- Definitional unfolding of `weightedChiSqCenteredLaw`. -/
theorem weightedChiSqCenteredLaw_def {m : ℕ} (w : Fin m → ℝ) :
    weightedChiSqCenteredLaw w =
      (Measure.pi (fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1)).map
        (fun W ↦ ∑ k : Fin m, w k * (W k - 1)) := (rfl)

/-- Law of `∑ k, w k * W k` for independent `W k ~ χ²₁`. -/
def weightedChiSqLaw {m : ℕ} (w : Fin m → ℝ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1)).map
    (fun W ↦ ∑ k : Fin m, w k * W k)

/-- Definitional unfolding of `weightedChiSqLaw`. -/
theorem weightedChiSqLaw_def {m : ℕ} (w : Fin m → ℝ) :
    weightedChiSqLaw w =
      (Measure.pi (fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1)).map
        (fun W ↦ ∑ k : Fin m, w k * W k) := (rfl)

private instance isProbabilityMeasure_chiSquaredOne :
    IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
  TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one

private lemma measurable_weightedSum {m : ℕ} (w : Fin m → ℝ) (c : ℝ) (s : Finset (Fin m)) :
    Measurable (fun W : Fin m → ℝ ↦ ∑ k ∈ s, w k * (W k - c)) :=
  Finset.measurable_sum _ fun k _ ↦
    measurable_const.mul ((measurable_pi_apply k).sub measurable_const)

private lemma measurable_weightedSum_zero {m : ℕ} (w : Fin m → ℝ) :
    Measurable (fun W : Fin m → ℝ ↦ ∑ k : Fin m, w k * W k) := by
  simpa using measurable_weightedSum w 0 Finset.univ

/-- Probability measure instance for `weightedChiSqCenteredLaw w`. -/
instance isProbabilityMeasure_weightedChiSqCenteredLaw {m : ℕ} (w : Fin m → ℝ) :
    IsProbabilityMeasure (weightedChiSqCenteredLaw w) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_weightedSum w 1 _).aemeasurable).mpr
    inferInstance

/-- Probability measure instance for `weightedChiSqLaw w`. -/
instance isProbabilityMeasure_weightedChiSqLaw {m : ℕ} (w : Fin m → ℝ) :
    IsProbabilityMeasure (weightedChiSqLaw w) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_weightedSum_zero w).aemeasurable).mpr
    inferInstance

/-- Shifting `weightedChiSqLaw w` by `-∑ k, w k` yields `weightedChiSqCenteredLaw w`. -/
theorem weightedChiSqCenteredLaw_eq_map_sub {m : ℕ} (w : Fin m → ℝ) :
    weightedChiSqCenteredLaw w = (weightedChiSqLaw w).map (· - ∑ k : Fin m, w k) := by
  rw [weightedChiSqCenteredLaw_def, weightedChiSqLaw_def,
    Measure.map_map (by fun_prop) (measurable_weightedSum_zero w)]
  congr 1; ext W; simp [mul_sub, Finset.sum_sub_distrib]

/-- Characteristic function of `weightedChiSqLaw w`. -/
theorem charFun_weightedChiSqLaw {m : ℕ} (w : Fin m → ℝ) (t : ℝ) :
    charFun (weightedChiSqLaw w) t =
      ∏ k : Fin m, (1 - 2 * Complex.I * ((t * w k : ℝ) : ℂ)) ^ (-(1 : ℂ) / 2) := by
  rw [charFun_apply_real, weightedChiSqLaw_def,
    integral_map (measurable_weightedSum_zero w).aemeasurable (by fun_prop)]
  simp_rw [show ∀ W : Fin m → ℝ, Complex.exp ((t : ℂ) * ((∑ k : Fin m, w k * W k : ℝ) : ℂ) *
      Complex.I) = ∏ k : Fin m, Complex.exp (((t * (w k * W k) : ℝ) : ℂ) * Complex.I) from
        fun W ↦ by
          rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
          exact Finset.prod_congr rfl fun _ _ ↦ by congr 1; push_cast; ring,
    integral_fintype_prod_eq_prod (μ := fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1)
      (f := fun k x ↦ Complex.exp (((t * (w k * x) : ℝ) : ℂ) * Complex.I))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hcf := TauCeti.Probability.charFun_chiSquaredMeasure (k := 1) zero_le_one (t * w k)
  rw [charFun_apply_real] at hcf; push_cast at hcf ⊢
  exact hcf ▸ integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; congr 1; ring)

/-- Characteristic function of `weightedChiSqCenteredLaw w`. -/
theorem charFun_weightedChiSqCenteredLaw {m : ℕ} (w : Fin m → ℝ) (t : ℝ) :
    charFun (weightedChiSqCenteredLaw w) t =
      Complex.exp (-((t * ∑ k : Fin m, w k : ℝ) : ℂ) * Complex.I) *
        ∏ k : Fin m, (1 - 2 * Complex.I * ((t * w k : ℝ) : ℂ)) ^ (-(1 : ℂ) / 2) := by
  rw [weightedChiSqCenteredLaw_eq_map_sub, charFun_apply_real,
    integral_map (by fun_prop) (by fun_prop),
    show (fun x : ℝ ↦ Complex.exp ((t : ℂ) * ((x - ∑ k : Fin m, w k : ℝ) : ℂ) * Complex.I)) =
      fun x : ℝ ↦ Complex.exp (-((t * ∑ k : Fin m, w k : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) from funext fun _ ↦ by
          rw [← Complex.exp_add]; congr 1; push_cast; ring,
    integral_const_mul, ← charFun_apply_real, charFun_weightedChiSqLaw]

private lemma memLp_id_chiSquaredOne :
    MemLp (id : ℝ → ℝ) 2 (TauCeti.Probability.chiSquaredMeasure 1) := by
  rw [← TauCeti.Probability.gaussianReal_map_sq,
    memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop),
    memLp_two_iff_integrable_sq (by fun_prop)]
  have h4 : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 1) := by
    simpa using memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by simp)
  exact (by simpa [Real.norm_eq_abs] using h4.integrable_norm_pow (by norm_num) :
    Integrable (fun x : ℝ ↦ |x| ^ 4) (gaussianReal 0 1)).congr (ae_of_all _ fun x ↦ by
      dsimp only [Function.comp_apply, id_eq]; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs])

private lemma memLp_weightedChiSq_sum {m : ℕ} (w : Fin m → ℝ) (c : ℝ) :
    MemLp (fun W : Fin m → ℝ ↦ ∑ k : Fin m, w k * (W k - c)) 2
      (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1) :=
  (memLp_finsetSum' (Finset.univ : Finset (Fin m)) fun k _ ↦
    ((memLp_id_chiSquaredOne.comp_measurePreserving (measurePreserving_eval _ k)).sub
      (memLp_const c)).const_mul (w k)).ae_eq (ae_of_all _ fun _ ↦ by simp [Finset.sum_apply])

/-- Mean of `weightedChiSqCenteredLaw w` is `0`. -/
theorem integral_id_weightedChiSqCenteredLaw {m : ℕ} (w : Fin m → ℝ) :
    ∫ x : ℝ, x ∂weightedChiSqCenteredLaw w = 0 := by
  have hint : ∀ k : Fin m, Integrable (fun W : Fin m → ℝ ↦ w k * (W k - 1))
      (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1) := fun k ↦
    (((memLp_id_chiSquaredOne.comp_measurePreserving (measurePreserving_eval _ k)).sub
      (memLp_const 1)).integrable one_le_two).const_mul _
  rw [weightedChiSqCenteredLaw_def,
    integral_map (measurable_weightedSum w 1 _).aemeasurable (by fun_prop),
    integral_finsetSum _ fun k _ ↦ hint k]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_const_mul, integral_comp_eval (μ := fun _ : Fin m ↦
      TauCeti.Probability.chiSquaredMeasure 1) (f := fun x : ℝ ↦ x - 1) (by fun_prop),
    integral_sub (f := fun x : ℝ ↦ x) (memLp_id_chiSquaredOne.integrable one_le_two)
      (integrable_const 1), TauCeti.Probability.integral_id_chiSquaredMeasure zero_le_one]; simp

/-- Exact second moment `2 * ∑ k, w k ^ 2` of `weightedChiSqCenteredLaw w`. -/
theorem integral_sq_weightedChiSqCenteredLaw {m : ℕ} (w : Fin m → ℝ) :
    ∫ x : ℝ, x ^ 2 ∂weightedChiSqCenteredLaw w = 2 * ∑ k : Fin m, w k ^ 2 := by
  let Pμ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1
  let X : Fin m → (Fin m → ℝ) → ℝ := fun k W ↦ W k - 1
  have hX_mem : ∀ k : Fin m, MemLp (X k) 2 Pμ := fun k ↦
    (memLp_id_chiSquaredOne.comp_measurePreserving (measurePreserving_eval _ k)).sub
      (memLp_const 1)
  have hX_var : ∀ k : Fin m, Var[X k; Pμ] = 2 := fun k ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1) k
    rw [show X k = (· - 1) ∘ Function.eval k from rfl,
      ← variance_map (by fun_prop) hmp.measurable.aemeasurable, hmp.map_eq,
      show (fun x : ℝ ↦ x - 1) = (fun x : ℝ ↦ id x - 1) from rfl,
      variance_sub_const aestronglyMeasurable_id 1]
    have hv := TauCeti.Probability.variance_id_chiSquaredMeasure (k := 1) zero_le_one
    linarith
  have hindep : Pairwise fun k l ↦ IndepFun (X k) (X l) Pμ := fun _ _ hkl ↦
    (iIndepFun_pi (μ := fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1)
      (X := fun (_ : Fin m) x ↦ x - 1) fun _ ↦ by fun_prop).indepFun hkl
  have hmean := integral_id_weightedChiSqCenteredLaw w
  rw [weightedChiSqCenteredLaw_def,
    integral_map (measurable_weightedSum w 1 _).aemeasurable (by fun_prop)] at hmean ⊢
  have hvar_eq := variance_eq_integral (memLp_weightedChiSq_sum w 1).aemeasurable
  simp only [hmean, sub_zero] at hvar_eq
  rw [← hvar_eq, TauCeti.Probability.variance_weighted_coordinate_sum w hX_mem hindep]
  simp_rw [hX_var, ← Finset.sum_mul, mul_comm]

/-- Exact second moment of `weightedChiSqLaw w`. -/
theorem integral_sq_weightedChiSqLaw {m : ℕ} (w : Fin m → ℝ) :
    ∫ x : ℝ, x ^ 2 ∂weightedChiSqLaw w = 2 * ∑ k : Fin m, w k ^ 2 + (∑ k : Fin m, w k) ^ 2 := by
  let C := ∑ k : Fin m, w k
  have hc_mem : MemLp (id : ℝ → ℝ) 2 (weightedChiSqCenteredLaw w) := by
    rw [weightedChiSqCenteredLaw_def,
      memLp_map_measure_iff aestronglyMeasurable_id (measurable_weightedSum w 1 _).aemeasurable]
    exact memLp_weightedChiSq_sum w 1
  have hshift : weightedChiSqLaw w = (weightedChiSqCenteredLaw w).map (· + C) := by
    rw [weightedChiSqCenteredLaw_eq_map_sub, Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def, C]
  rw [hshift, integral_map (by fun_prop) (by fun_prop)]
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (weightedChiSqCenteredLaw w) := hc_mem.integrable_sq
  have hlin : Integrable (fun x : ℝ ↦ 2 * C * x) (weightedChiSqCenteredLaw w) :=
    (hc_mem.integrable one_le_two).const_mul (2 * C)
  calc ∫ x : ℝ, (x + C) ^ 2 ∂weightedChiSqCenteredLaw w
    _ = ∫ x : ℝ, (x ^ 2 + 2 * C * x) + C ^ 2 ∂weightedChiSqCenteredLaw w :=
      integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)
    _ = (∫ x : ℝ, x ^ 2 ∂weightedChiSqCenteredLaw w) +
        (∫ x : ℝ, 2 * C * x ∂weightedChiSqCenteredLaw w) +
        ∫ _x : ℝ, C ^ 2 ∂weightedChiSqCenteredLaw w := by
      rw [integral_add (f := fun x ↦ x ^ 2 + 2 * C * x) (g := fun _ ↦ C ^ 2)
        (hsq.add hlin) (integrable_const _),
        integral_add (f := fun x ↦ x ^ 2) (g := fun x ↦ 2 * C * x) hsq hlin]
    _ = 2 * ∑ k : Fin m, w k ^ 2 + (∑ k : Fin m, w k) ^ 2 := by
      rw [integral_const_mul, integral_id_weightedChiSqCenteredLaw, integral_const, probReal_univ,
        one_smul, integral_sq_weightedChiSqCenteredLaw]; ring

private lemma isTightFamilyMeasures_of_bounded_integral_sq {ι : Type*} {ν : ι → Measure ℝ}
    [∀ p, IsProbabilityMeasure (ν p)] {B : ℝ} (hB_nn : 0 ≤ B)
    (hint : ∀ p, Integrable (fun x : ℝ ↦ x ^ 2) (ν p))
    (hB : ∀ p, ∫ x : ℝ, x ^ 2 ∂(ν p) ≤ B) : IsTightFamilyMeasures ν := by
  rw [isTightFamilyMeasures_def]; intro ε hε
  let R : ℝ := √(2 * (B + 1) / ε)
  refine ⟨Set.Icc (-R) R, isCompact_Icc, fun p ↦ ?_⟩
  have hsub : (Set.Icc (-R) R)ᶜ ⊆ {x : ℝ | R ≤ ‖(id : ℝ → ℝ) x‖} := fun x hx ↦ by
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, Set.mem_ofPred_eq, id_eq,
      Real.norm_eq_abs] at hx ⊢
    rcases hx with h | h
    · exact le_trans (by linarith) (neg_le_abs x)
    · exact h.le.trans (le_abs_self x)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos (by linarith) hε)
  have hcheb := TauCeti.meas_ge_le_integral_norm_sq_div_sq (μ := ν p) (Y := id)
    (by simpa only [id_eq, Real.norm_eq_abs, sq_abs] using hint p) hR_pos
  have hdiv : (∫ x, ‖(id : ℝ → ℝ) x‖ ^ 2 ∂(ν p)) / R ^ 2 ≤ ε / 2 := by
    have hR2 : R ^ 2 = 2 * (B + 1) / ε := Real.sq_sqrt (div_nonneg (by linarith) hε.le)
    have hB1 : B + 1 ≠ 0 := by linarith
    calc (∫ x, ‖(id : ℝ → ℝ) x‖ ^ 2 ∂(ν p)) / R ^ 2
      _ ≤ B / R ^ 2 := div_le_div_of_nonneg_right
        (by simpa only [id_eq, Real.norm_eq_abs, sq_abs] using hB p) (sq_nonneg R)
      _ = B * ε / (2 * (B + 1)) := by rw [hR2]; field_simp [hB1, hε.ne']
      _ ≤ (B + 1) * ε / (2 * (B + 1)) := by gcongr; linarith
      _ = ε / 2 := by field_simp [hB1]
  have hcompl := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal hdiv)))
  rw [ENNReal.toReal_ofReal (half_pos hε).le, ← measureReal_def,
    probReal_compl_eq_one_sub isClosed_Icc.measurableSet] at hcompl; linarith

/-- Uniform tightness of `weightedChiSqCenteredLaw (w p)` under uniform boundedness of
`2 * ∑ w ^ 2`. -/
theorem isTightFamilyMeasures_weightedChiSqCenteredLaw {ι : Type*} {d : ι → ℕ}
    {w : (p : ι) → Fin (d p) → ℝ} {B : ℝ} (hB : ∀ p, 2 * ∑ k : Fin (d p), w p k ^ 2 ≤ B) :
    IsTightFamilyMeasures (fun p : ι ↦ weightedChiSqCenteredLaw (w p)) := by
  by_cases hι : IsEmpty ι
  · rw [isTightFamilyMeasures_def]; intro ε _; exact ⟨∅, isCompact_empty, fun p ↦ hι.elim p⟩
  · rw [not_isEmpty_iff] at hι; obtain ⟨p₀⟩ := hι
    refine isTightFamilyMeasures_of_bounded_integral_sq
      ((by positivity : 0 ≤ 2 * ∑ k : Fin (d p₀), w p₀ k ^ 2).trans (hB p₀))
      (fun p ↦ ?_) (fun p ↦ (integral_sq_weightedChiSqCenteredLaw (w p)).symm ▸ hB p)
    rw [weightedChiSqCenteredLaw_def,
      integrable_map_measure (by fun_prop) (measurable_weightedSum (w p) 1 _).aemeasurable]
    exact (memLp_weightedChiSq_sum (w p) 1).integrable_sq

/-- Uniform tightness of `weightedChiSqCenteredLaw (normalizedWeights (δ p))`. -/
theorem isTightFamilyMeasures_weightedChiSqCenteredLaw_normalizedWeights {ι : Type*} {d : ι → ℕ}
    {δ : (p : ι) → Fin (d p) → ℝ} (hpos : ∀ p, 0 < ∑ j : Fin (d p), (δ p j) ^ 2) :
    IsTightFamilyMeasures (fun p : ι ↦ weightedChiSqCenteredLaw (normalizedWeights (δ p))) :=
  isTightFamilyMeasures_weightedChiSqCenteredLaw (B := 1) fun p ↦
    (two_mul_sum_sq_normalizedWeights (hpos p)).le

/-- Uniform tightness of `weightedChiSqLaw (w p)` under bounded second moments and weight sums. -/
theorem isTightFamilyMeasures_weightedChiSqLaw {ι : Type*} {d : ι → ℕ}
    {w : (p : ι) → Fin (d p) → ℝ} {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁)
    (hw₁ : ∀ p, 2 * ∑ k : Fin (d p), w p k ^ 2 ≤ B₁)
    (hw₂ : ∀ p, |∑ k : Fin (d p), w p k| ≤ B₂) :
    IsTightFamilyMeasures (fun p : ι ↦ weightedChiSqLaw (w p)) := by
  refine isTightFamilyMeasures_of_bounded_integral_sq (by positivity : 0 ≤ B₁ + B₂ ^ 2)
    (fun p ↦ ?_) fun p ↦ ?_
  · rw [weightedChiSqLaw_def,
      integrable_map_measure (by fun_prop) (measurable_weightedSum_zero (w p)).aemeasurable]
    exact (memLp_weightedChiSq_sum (w p) 0).integrable_sq.congr (ae_of_all _ fun _ ↦ by simp)
  · rw [integral_sq_weightedChiSqLaw]
    exact add_le_add (hw₁ p) (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hw₂ p) 2)

/-- Uniform tightness of `weightedChiSqLaw (normalizedWeights (δ p))` under uniform tail
decay. -/
theorem isTightFamilyMeasures_weightedChiSqLaw_of_isUniformEigenvalueTail {ι : Type*} {d : ι → ℕ}
    {δ : (p : ι) → Fin (d p) → ℝ} (hδ : ∀ p k, 0 ≤ δ p k)
    (hpos : ∀ p, 0 < ∑ j : Fin (d p), (δ p j) ^ 2) (htail : IsUniformEigenvalueTail d δ) :
    IsTightFamilyMeasures (fun p : ι ↦ weightedChiSqLaw (normalizedWeights (δ p))) := by
  obtain ⟨B, -, hB⟩ := htail.exists_sum_normalizedWeights_le hδ hpos
  refine isTightFamilyMeasures_weightedChiSqLaw (B₁ := 1) (B₂ := B) zero_le_one
    (fun p ↦ (two_mul_sum_sq_normalizedWeights (hpos p)).le) fun p ↦ ?_
  rw [abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ normalizedWeights_nonneg (hδ p) k)]; exact hB p

private lemma integrable_cexp_mul_I {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (t : ℝ) {G : Ω → ℝ} (hG : Measurable G) :
    Integrable (fun ω ↦ Complex.exp ((t : ℂ) * (G ω : ℂ) * Complex.I)) P :=
  Integrable.of_bound
    ((Complex.continuous_exp.comp (by fun_prop : Continuous fun x : ℝ ↦
      (t : ℂ) * (x : ℂ) * Complex.I)).measurable.comp hG).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by
      rw [show (t : ℂ) * (G ω : ℂ) * Complex.I = ((t * G ω : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I])

/-- Characteristic-function tail bound for truncating a finite weighted sum of `L¹` random
variables. -/
theorem norm_charFun_sum_sub_trunc_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {w : Fin m → ℝ} {X : Fin m → Ω → ℝ} {F : Ω → ℝ} {B : ℝ}
    (hF : Measurable F) (hX_meas : ∀ k, Measurable (X k))
    (hae : ∀ᵐ ω ∂P, F ω = ∑ k : Fin m, w k * X k ω)
    (hX_int : ∀ k, Integrable (fun ω ↦ |w k| * |X k ω|) P)
    (hbound : ∀ k, ∫ ω, |w k| * |X k ω| ∂P ≤ |w k| * B) (q : ℕ) (t : ℝ) :
    ‖charFun (P.map F) t -
        charFun (P.map fun ω ↦ ∑ k : Fin m with k.1 < q, w k * X k ω) t‖ ≤
      |t| * B * ∑ k : Fin m with q ≤ k.1, |w k| := by
  let Fq : Ω → ℝ := fun ω ↦ ∑ k : Fin m with k.1 < q, w k * X k ω
  have hFq_meas : Measurable Fq :=
    Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (hX_meas k)
  rw [charFun_apply_real, charFun_apply_real, integral_map hF.aemeasurable (by fun_prop),
    integral_map hFq_meas.aemeasurable (by fun_prop),
    ← integral_sub (integrable_cexp_mul_I P t hF) (integrable_cexp_mul_I P t hFq_meas)]
  have hpt : ∀ᵐ ω ∂P, ‖Complex.exp ((t : ℂ) * (F ω : ℂ) * Complex.I) -
        Complex.exp ((t : ℂ) * (Fq ω : ℂ) * Complex.I)‖ ≤
      |t| * ∑ k : Fin m with q ≤ k.1, |w k| * |X k ω| := by
    filter_upwards [hae] with ω hω
    have hdiff : F ω - Fq ω = ∑ k : Fin m with q ≤ k.1, w k * X k ω := by
      have hp := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m ↦ k.1 < q)
        (fun k ↦ w k * X k ω)).symm
      simp only [not_lt] at hp; rw [hω]; linarith
    refine (show ‖Complex.exp ((t : ℂ) * (F ω : ℂ) * Complex.I) -
        Complex.exp ((t : ℂ) * (Fq ω : ℂ) * Complex.I)‖ ≤ |t| * |F ω - Fq ω| by
      rw [show Complex.exp ((t : ℂ) * (F ω : ℂ) * Complex.I) -
          Complex.exp ((t : ℂ) * (Fq ω : ℂ) * Complex.I) =
          Complex.exp (((t * Fq ω : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (Complex.I * ((t * (F ω - Fq ω) : ℝ) : ℂ)) - 1) by
            rw [mul_sub, mul_one, ← Complex.exp_add]
            exact congrArg₂ (· - ·) (congrArg Complex.exp (by push_cast; ring))
              (congrArg Complex.exp (by push_cast; ring)),
        norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      simpa only [Real.norm_eq_abs, abs_mul] using
        Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * (F ω - Fq ω))).trans ?_
    rw [hdiff]; refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)) (abs_nonneg t)
  refine (norm_integral_le_of_norm_le ((integrable_finsetSum _ fun k _ ↦ hX_int k).const_mul _)
    hpt).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hX_int k]
  calc |t| * ∑ k : Fin m with q ≤ k.1, ∫ ω, |w k| * |X k ω| ∂P
    _ ≤ |t| * ∑ k : Fin m with q ≤ k.1, |w k| * B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hbound k) (abs_nonneg t)
    _ = |t| * B * ∑ k : Fin m with q ≤ k.1, |w k| := by rw [← Finset.sum_mul]; ring

/-- Characteristic-function truncation error bound for `weightedChiSqCenteredLaw w`. -/
theorem norm_charFun_weightedChiSqCenteredLaw_sub_trunc_le {m : ℕ} (w : Fin m → ℝ)
    (q : ℕ) (t : ℝ) :
    ‖charFun (weightedChiSqCenteredLaw w) t -
        charFun ((Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1).map
          fun W ↦ ∑ k : Fin m with k.1 < q, w k * (W k - 1)) t‖ ≤
      |t| * √2 * ∑ k : Fin m with q ≤ k.1, |w k| := by
  let Pμ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1
  have hmem : ∀ k : Fin m, MemLp (fun W : Fin m → ℝ ↦ W k - 1) 2 Pμ := fun k ↦
    (memLp_id_chiSquaredOne.comp_measurePreserving (measurePreserving_eval _ k)).sub
      (memLp_const 1)
  rw [weightedChiSqCenteredLaw_def]
  refine norm_charFun_sum_sub_trunc_le (X := fun k W ↦ W k - 1) (measurable_weightedSum w 1 _)
    (fun k ↦ (measurable_pi_apply k).sub measurable_const) (ae_of_all _ fun _ ↦ rfl)
    (fun k ↦ ((hmem k).integrable one_le_two).norm.const_mul _) (fun k ↦ ?_) q t
  rw [integral_const_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hsq2 : ∫ W, (W k - 1) ^ 2 ∂Pμ = 2 := by
    rw [integral_comp_eval (μ := fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1)
      (f := fun x : ℝ ↦ (x - 1) ^ 2) (by fun_prop)]
    have hvar := TauCeti.Probability.variance_id_chiSquaredMeasure zero_le_one
    rw [variance_eq_integral memLp_id_chiSquaredOne.aemeasurable] at hvar
    simp only [id_eq, TauCeti.Probability.integral_id_chiSquaredMeasure zero_le_one] at hvar
    linarith
  simpa only [Pi.abs_apply, sq_abs, hsq2] using integral_le_sqrt_integral_sq (hmem k).abs

end WeightedChiSqLaws

/-! ### 3. Non-Vacuity Witness -/

section NonVacuity

private example :
    let d : ℕ → ℕ := fun p ↦ p + 1
    let δ : (p : ℕ) → Fin (d p) → ℝ := fun _ k ↦ (2 : ℝ)⁻¹ ^ k.1
    IsUniformEigenvalueTail d δ ∧
      IsTightFamilyMeasures (fun p ↦ weightedChiSqLaw (normalizedWeights (δ p))) := by
  intro d δ
  have hδ : ∀ p k, 0 ≤ δ p k := fun _ _ ↦ by positivity
  have hsum1 : ∀ p, 1 ≤ ∑ j : Fin (d p), (δ p j) ^ 2 := fun p ↦ by
    have h0 := Finset.single_le_sum (f := fun j : Fin (d p) ↦ (δ p j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin (d p)))
    simpa [δ] using h0
  have hpos : ∀ p, 0 < ∑ j : Fin (d p), (δ p j) ^ 2 := fun p ↦ by linarith [hsum1 p]
  have htail : IsUniformEigenvalueTail d δ :=
    isUniformEigenvalueTail_of_le_summable (ρ := fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k)
      (by simpa only [one_div] using summable_geometric_two) fun p k ↦
      div_le_self (hδ p k) (Real.one_le_sqrt.mpr (hsum1 p))
  exact ⟨htail, isTightFamilyMeasures_weightedChiSqLaw_of_isUniformEigenvalueTail hδ hpos htail⟩

end NonVacuity

end Papers.arxiv_2403_16328
