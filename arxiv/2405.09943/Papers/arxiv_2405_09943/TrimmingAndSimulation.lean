module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tino Werner, "Robust Statistics meets
   elicitability: When fair model validation breaks down", arXiv:2405.09943,
   https://arxiv.org/abs/2405.09943v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.UStatisticMoment
public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Resampling.Subsampling
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Trimming Strategies and Simulation Design

Formalization of trimming procedures, cross-validation combinatorics, empirical breakdown
asymptotics, and simulation designs from Tino Werner, *Robust Statistics meets elicitability: When
fair model validation breaks down* (`arXiv:2405.09943v1`, `arXiv:2405.09943`, Sections 3.2, 3.5,
4.1–4.2, and 5.1–5.2).

## Main declarations

- Trimmed loss (Sec. 3.2): `sqResidual`, `trimmedIndexSet`, `trimmedTestMSE`,
  `score_le_of_mem_sdiff_trimmedIndexSet`, `card_trimmedIndexSet_le`,
  `card_trimmedIndexSet_eq_of_injective`, `trimmedTestMSE_le_untrimmed`.
- Empirical BDP & CV (Sec. 3.5, 4.1–4.2): `empiricalBDP`,
  `empiricalUStat_eq_integral_subsampleSampleLaw`, `tendsto_empiricalBDP_choose`,
  `tendsto_empiricalBDP_cv`, `contaminationRate`, `globalContaminationRate`,
  `exists_fold_contamination_gt_half`, `exists_fold_contamination_le_global`,
  `loo_contamination_rate_le_half`, `loo_contamination_rate_lt_half`.
- LOO & inner/outer trimming (Sec. 4.2): `looSquaredLoss`, `coeffDeviation`, `innerTrimmedMean`,
  `outerTrimmedMean`, `innerTrimmedMean_unbounded_of_one_bad_batch`,
  `outerTrimmedMean_le_of_clean_batches`.
- Simulation designs (Sec. 5.1–5.2): `variance_sum_gaussian_signal`, `signalVar_div_noiseVar`,
  `gaussianSignalMeasure`, `variance_gaussianSignalMeasure`, `variance_sum_fixed_beta_gaussian`,
  `noiseVar`, `centeredLogitProb`, `casewiseOutlierCount`, `cellwiseOutlierCells`,
  `RegressionScenario`, `ClassificationScenario`, `regressionBenchmarkScenarios`,
  `classificationBenchmarkScenarios`.

All main declarations live in `Papers.arxiv_2405_09943`.

## Source correspondence

From `RobElic.tex`: Sec. 3.2, Sec. 3.5, Sec. 4.1–4.2, and Sec. 5.1–5.2.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2405_09943

private lemma card_fin_filter_ge (n c : ℕ) :
    (Finset.univ.filter fun a : Fin n ↦ c ≤ a.val).card = n - c := by
  have hbij : (Finset.univ.filter fun a : Fin n ↦ c ≤ a.val).card = (Finset.Ico c n).card := by
    refine Finset.card_bij (fun a _ ↦ a.val)
      (fun a ha ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp ha).2, a.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun x hx ↦ ?_)
    rcases Finset.mem_Ico.mp hx with ⟨h1, h2⟩
    exact ⟨⟨x, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

/-! ### Section 1: Trimmed Test Squared Loss -/

section TrimmedTestLoss

/-- Squared prediction residual `(y i - ⟪x i, βHat⟫) ^ 2` for linear regression. -/
noncomputable def sqResidual {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (βHat : EuclideanSpace ℝ (Fin p)) (i : Fin n) : ℝ :=
  (y i - ⟪x i, βHat⟫) ^ 2

theorem sqResidual_def {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (βHat : EuclideanSpace ℝ (Fin p)) :
    sqResidual x y βHat = fun i ↦ (y i - ⟪x i, βHat⟫) ^ 2 := rfl

@[simp, grind =]
theorem sqResidual_apply {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (βHat : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    sqResidual x y βHat i = (y i - ⟪x i, βHat⟫) ^ 2 := rfl

theorem sqResidual_nonneg {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (βHat : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    0 ≤ sqResidual x y βHat i := sq_nonneg _

/-- Index set of the largest scores trimmed at rate `α`:
`{i | #{k | scores i ≤ scores k} ≤ ⌊n * α⌋₊}`. -/
noncomputable def trimmedIndexSet {n : ℕ} (scores : Fin n → ℝ) (α : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (Finset.univ.filter fun k ↦ scores i ≤ scores k).card ≤ ⌊(n : ℝ) * α⌋₊

theorem trimmedIndexSet_def {n : ℕ} (scores : Fin n → ℝ) (α : ℝ) :
    trimmedIndexSet scores α = Finset.univ.filter fun i ↦
      (Finset.univ.filter fun k ↦ scores i ≤ scores k).card ≤ ⌊(n : ℝ) * α⌋₊ := rfl

@[simp, grind =]
theorem mem_trimmedIndexSet_iff {n : ℕ} {scores : Fin n → ℝ} {α : ℝ} {i : Fin n} :
    i ∈ trimmedIndexSet scores α ↔
      (Finset.univ.filter fun k ↦ scores i ≤ scores k).card ≤ ⌊(n : ℝ) * α⌋₊ := by
  simp [trimmedIndexSet_def]

/-- Trimmed test mean squared error at trimming rate `α`:
`⌈(1 - α) * n⌉₊⁻¹ * ∑_{i ∉ I^{trim}(α)} (y_i - ⟪x_i, βHat⟫)^2`. -/
noncomputable def trimmedTestMSE {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (βHat : EuclideanSpace ℝ (Fin p)) (α : ℝ) : ℝ :=
  (∑ i ∈ Finset.univ \ trimmedIndexSet (sqResidual x y βHat) α, sqResidual x y βHat i) /
    (⌈(1 - α) * (n : ℝ)⌉₊ : ℝ)

theorem trimmedTestMSE_def {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (βHat : EuclideanSpace ℝ (Fin p)) (α : ℝ) :
    trimmedTestMSE x y βHat α =
      (∑ i ∈ Finset.univ \ trimmedIndexSet (sqResidual x y βHat) α, sqResidual x y βHat i) /
        (⌈(1 - α) * (n : ℝ)⌉₊ : ℝ) := rfl

theorem trimmedTestMSE_nonneg {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (βHat : EuclideanSpace ℝ (Fin p)) (α : ℝ) : 0 ≤ trimmedTestMSE x y βHat α :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ sqResidual_nonneg x y βHat i) (Nat.cast_nonneg _)

@[simp]
theorem trimmedIndexSet_zero {n : ℕ} (scores : Fin n → ℝ) : trimmedIndexSet scores 0 = ∅ := by
  ext i; simp only [mem_trimmedIndexSet_iff, mul_zero, Nat.floor_zero, Nat.le_zero,
    Finset.card_eq_zero, Finset.notMem_empty, iff_false]
  exact fun h ↦ Finset.notMem_empty i (h ▸ (by simp : i ∈ Finset.univ.filter _))

@[simp] theorem trimmedIndexSet_one {n : ℕ} (scores : Fin n → ℝ) :
    trimmedIndexSet scores 1 = Finset.univ := by
  ext i; simp only [mem_trimmedIndexSet_iff, mul_one, Nat.floor_natCast, Finset.mem_univ, iff_true]
  exact (Finset.card_filter_le Finset.univ _).trans (by simp)

theorem trimmedTestMSE_zero {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (βHat : EuclideanSpace ℝ (Fin p)) :
    trimmedTestMSE x y βHat 0 = (∑ i : Fin n, sqResidual x y βHat i) / (n : ℝ) := by
  rw [trimmedTestMSE_def, trimmedIndexSet_zero, Finset.sdiff_empty, sub_zero, one_mul,
    Nat.ceil_natCast]

theorem trimmedTestMSE_one {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (βHat : EuclideanSpace ℝ (Fin p)) : trimmedTestMSE x y βHat 1 = 0 := by
  rw [trimmedTestMSE_def, trimmedIndexSet_one, Finset.sdiff_self, Finset.sum_empty, zero_div]

/-- Every retained score is at most every trimmed score. -/
theorem score_le_of_mem_sdiff_trimmedIndexSet {n : ℕ} {scores : Fin n → ℝ} {α : ℝ}
    {i j : Fin n} (hi : i ∉ trimmedIndexSet scores α) (hj : j ∈ trimmedIndexSet scores α) :
    scores i ≤ scores j := by
  by_contra hlt; push Not at hlt
  exact hi (mem_trimmedIndexSet_iff.mpr ((Finset.card_le_card (s := Finset.univ.filter
    fun k ↦ scores i ≤ scores k) fun k hk ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hlt.le.trans (Finset.mem_filter.mp hk).2⟩).trans
    (mem_trimmedIndexSet_iff.mp hj)))

/-- Unconditional upper bound `(trimmedIndexSet scores α).card ≤ ⌊n * α⌋₊`. -/
theorem card_trimmedIndexSet_le {n : ℕ} (scores : Fin n → ℝ) (α : ℝ) :
    (trimmedIndexSet scores α).card ≤ ⌊(n : ℝ) * α⌋₊ := by
  by_cases hne : (trimmedIndexSet scores α).Nonempty
  · obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image (trimmedIndexSet scores α) scores hne
    exact (Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hmin j hj⟩).trans (mem_trimmedIndexSet_iff.mp hi₀)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-- For `α ∈ [0, 1]`, `⌈(1 - α) * n⌉₊ = n - ⌊n * α⌋₊`. -/
theorem natCeil_one_sub_mul_eq_sub_natFloor {n : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ⌈(1 - α) * (n : ℝ)⌉₊ = n - ⌊(n : ℝ) * α⌋₊ := by
  have hnn : 0 ≤ (n : ℝ) * α := mul_nonneg (Nat.cast_nonneg n) h0
  have hle : (n : ℝ) * α ≤ (n : ℝ) := by nlinarith
  have hfl : ⌊(n : ℝ) * α⌋₊ ≤ n := Nat.floor_le_of_le hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [show ⌊(n : ℝ) * α⌋₊ = n by rw [heq, Nat.floor_natCast], Nat.sub_self,
      show (1 - α) * (n : ℝ) = 0 by linarith, Nat.ceil_zero]
  · have hpos : 0 < n - ⌊(n : ℝ) * α⌋₊ :=
      Nat.sub_pos_of_lt (by exact_mod_cast (Nat.floor_le hnn).trans_lt hlt)
    rw [Nat.ceil_eq_iff hpos.ne', Nat.cast_sub hpos, Nat.cast_sub hfl]; push_cast
    exact ⟨by linarith [Nat.lt_floor_add_one ((n : ℝ) * α)], by linarith [Nat.floor_le hnn]⟩

/-- When scores are pairwise distinct and `α ∈ [0, 1]`, trimming removes `⌊n * α⌋₊` indices and
retains `⌈(1 - α) * n⌉₊` indices. -/
theorem card_trimmedIndexSet_eq_of_injective {n : ℕ} {scores : Fin n → ℝ}
    (hinj : Function.Injective scores) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    (trimmedIndexSet scores α).card = ⌊(n : ℝ) * α⌋₊ ∧
      (Finset.univ \ trimmedIndexSet scores α).card = ⌈(1 - α) * (n : ℝ)⌉₊ := by
  let m := ⌊(n : ℝ) * α⌋₊
  let T := Finset.univ.image scores
  have hTcard : T.card = n := by
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
  let e : Fin n ≃o T := T.orderIsoOfFin hTcard
  have hge_count : ∀ j : Fin n,
      (Finset.univ.filter fun k : Fin n ↦ (e j : ℝ) ≤ scores k).card = n - j.val := fun j ↦ by
    have hcard_T : (Finset.univ.filter fun k : Fin n ↦ (e j : ℝ) ≤ scores k).card =
        (T.filter fun y : ℝ ↦ (e j : ℝ) ≤ y).card := by
      refine Finset.card_bij (fun k _ ↦ scores k) (fun k hk ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ _ _ h ↦ hinj h) (fun y hy ↦ ?_)
      simp only [Finset.mem_filter, T, Finset.mem_image, Finset.mem_univ, true_and] at hy
      obtain ⟨⟨k, rfl⟩, hyk⟩ := hy; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyk⟩, rfl⟩
    have hcard_fin : (Finset.univ.filter fun a : Fin n ↦ j ≤ a).card =
        (T.filter fun y : ℝ ↦ (e j : ℝ) ≤ y).card := by
      refine Finset.card_bij (fun a _ ↦ (e a : ℝ))
        (fun a ha ↦ Finset.mem_filter.mpr ⟨(e a).2,
          Subtype.coe_le_coe.mpr (e.monotone (Finset.mem_filter.mp ha).2)⟩)
        (fun a b _ _ h ↦ e.injective (Subtype.ext h)) (fun y hy ↦ ?_)
      obtain ⟨a, ha⟩ := e.surjective ⟨y, (Finset.mem_filter.mp hy).1⟩
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.le_iff_le.mp
        (Subtype.coe_le_coe.mp (by rw [ha]; exact (Finset.mem_filter.mp hy).2))⟩,
        congrArg Subtype.val ha⟩
    rw [hcard_T, ← hcard_fin]; exact card_fin_filter_ge n j.val
  have htrim_card : (trimmedIndexSet scores α).card = m := by
    have hbij : (trimmedIndexSet scores α).card =
        (Finset.univ.filter fun j : Fin n ↦ n - m ≤ j.val).card := by
      refine Finset.card_bij
        (fun i _ ↦ e.symm ⟨scores i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
        (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_) (fun j hj ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        set j := e.symm ⟨scores i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        have hcnt := hge_count j; rw [show (e j : ℝ) = scores i by simp [j]] at hcnt
        have : n - j.val ≤ m := hcnt ▸ mem_trimmedIndexSet_iff.mp hi; omega
      · exact hinj (by simpa using congrArg (fun k ↦ (e k : ℝ)) h)
      · obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp (e j).2
        refine ⟨i, mem_trimmedIndexSet_iff.mpr ?_, by apply e.injective; simp [hi_eq]⟩
        have hcnt := hge_count j; rw [← hi_eq] at hcnt
        change (Finset.univ.filter fun k ↦ scores i ≤ scores k).card ≤ m
        have := (Finset.mem_filter.mp hj).2; rw [hcnt]; omega
    rw [hbij, card_fin_filter_ge]; have hm_le : m ≤ n := Nat.floor_le_of_le (by nlinarith); omega
  exact ⟨htrim_card, by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, htrim_card, natCeil_one_sub_mul_eq_sub_natFloor h0 h1]⟩

/-- When the trimmed set reaches size `⌊n * α⌋₊`, trimming does not exceed the untrimmed test
MSE. -/
theorem trimmedTestMSE_le_untrimmed {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (βHat : EuclideanSpace ℝ (Fin p)) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (hcard : (trimmedIndexSet (sqResidual x y βHat) α).card = ⌊(n : ℝ) * α⌋₊) :
    trimmedTestMSE x y βHat α ≤ trimmedTestMSE x y βHat 0 := by
  rw [trimmedTestMSE_zero, trimmedTestMSE_def]
  set S := trimmedIndexSet (sqResidual x y βHat) α
  set R := Finset.univ \ S
  have hRcard : R.card = ⌈(1 - α) * (n : ℝ)⌉₊ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hcard, natCeil_one_sub_mul_eq_sub_natFloor h0 h1]
  by_cases hR0 : R.card = 0
  · rw [Finset.card_eq_zero.mp hR0, Finset.sum_empty, zero_div]
    exact div_nonneg (Finset.sum_nonneg fun i _ ↦ sqResidual_nonneg x y βHat i) (Nat.cast_nonneg n)
  · have hRp : 0 < (R.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hR0)
    have hnp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hR0)
      (by simpa [Fintype.card_fin] using Finset.card_le_univ R))
    by_cases hS0 : S.card = 0
    · have hRn : R.card = n := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, hS0, Nat.sub_zero]
      rw [← hRcard, hRn, show R = Finset.univ by simp [R, Finset.card_eq_zero.mp hS0]]
    · have hcross : (S.card : ℝ) * ∑ i ∈ R, sqResidual x y βHat i ≤
          (R.card : ℝ) * ∑ j ∈ S, sqResidual x y βHat j := calc
        (S.card : ℝ) * ∑ i ∈ R, sqResidual x y βHat i
            = ∑ _j ∈ S, ∑ i ∈ R, sqResidual x y βHat i := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ S, ∑ _i ∈ R, sqResidual x y βHat j := Finset.sum_le_sum fun j hj ↦
            Finset.sum_le_sum fun i hi ↦
              score_le_of_mem_sdiff_trimmedIndexSet (Finset.mem_sdiff.mp hi).2 hj
        _ = (R.card : ℝ) * ∑ j ∈ S, sqResidual x y βHat j := by
            rw [Finset.sum_congr rfl (fun j _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]),
              ← Finset.mul_sum]
      have hsplit : ∑ i : Fin n, sqResidual x y βHat i =
          (∑ i ∈ R, sqResidual x y βHat i) + ∑ j ∈ S, sqResidual x y βHat j :=
        (Finset.sum_sdiff (Finset.subset_univ S)).symm
      have hn_card : (n : ℝ) = (R.card : ℝ) + (S.card : ℝ) := by
        exact_mod_cast (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin]; exact (Nat.sub_add_cancel
          (by simpa [Fintype.card_fin] using Finset.card_le_univ S)).symm : n = R.card + S.card)
      rw [← hRcard, div_le_div_iff₀ hRp hnp, hsplit, hn_card]; linarith

end TrimmedTestLoss

/-! ### Section 2: Empirical Breakdown Point and Cross-Validation Combinatorics -/

section EmpiricalBDPAndCV

/-- Empirical breakdown point `c / evalCount`. -/
noncomputable def empiricalBDP (c : ℝ) (evalCount : ℕ) : ℝ := c / (evalCount : ℝ)

theorem empiricalBDP_def (c : ℝ) (evalCount : ℕ) :
    empiricalBDP c evalCount = c / (evalCount : ℝ) := rfl

/-- Under a measurable symmetric kernel, `ProbabilityTheory.empiricalUStat` equals the subsampling
expectation under `ProbabilityTheory.subsampleSampleLaw`. -/
theorem empiricalUStat_eq_integral_subsampleSampleLaw {n k : ℕ} {α : Type*}
    [MeasurableSpace α] (h : (Fin k → α) → ℝ) (hh : StronglyMeasurable h)
    (hsym : ProbabilityTheory.IsSymmetricKernel h) (x : Fin n → α) :
    ProbabilityTheory.empiricalUStat k h x =
      ∫ y, h y ∂ProbabilityTheory.subsampleSampleLaw (Fin k) x := by
  rw [ProbabilityTheory.empiricalUStat_eq_orderedUStatistic hsym x,
    ProbabilityTheory.integral_subsampleSampleLaw hh x]

private lemma nat_sub_add_one_le_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    n - k + 1 ≤ n.choose k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · simp
    · rcases k with _ | k'
      · omega
      · rcases eq_or_lt_of_le hk with hk1 | _
        · cases hk1; simp
        · have hchoose : (n + 1).choose (k' + 1) = n.choose k' + n.choose (k' + 1) :=
            Nat.choose_succ_succ n k'
          have hih := ih (by omega : 1 ≤ k' + 1) (Nat.lt_succ_iff.mp hlt)
          have hpos : 1 ≤ n.choose k' := Nat.choose_pos (by omega : k' ≤ n)
          omega

/-- For `k ≥ 1`, `n ↦ n.choose k` diverges to `atTop`. -/
theorem tendsto_choose_atTop {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ n.choose k) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦
    ⟨b + k, fun n hn ↦ by have := nat_sub_add_one_le_choose hk (by omega : k ≤ n); omega⟩

/-- The empirical BDP tends to zero along any divergent evaluation-count sequence. -/
theorem tendsto_empiricalBDP_zero (c : ℝ) {evalCount : ℕ → ℕ}
    (heval : Tendsto evalCount atTop atTop) :
    Tendsto (fun n ↦ empiricalBDP c (evalCount n)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp heval)

/-- For `k ≥ 1`, the U-statistic empirical BDP `c / C(n, k)` tends to `0`. -/
theorem tendsto_empiricalBDP_choose (c : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ empiricalBDP c (Nat.choose n k)) atTop (𝓝 0) :=
  tendsto_empiricalBDP_zero c (tendsto_choose_atTop hk)

/-- For `B ≥ 1` resamples and `k ≥ 1`, `c / (B * C(n, k))` tends to `0`. -/
theorem tendsto_empiricalBDP_cv (c : ℝ) {B k : ℕ} (hB : 0 < B) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ empiricalBDP c (B * Nat.choose n k)) atTop (𝓝 0) := by
  refine tendsto_empiricalBDP_zero c (tendsto_atTop_atTop.mpr fun b ↦ ?_)
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (tendsto_choose_atTop hk) b
  exact ⟨N, fun n hn ↦ (hN n hn).trans (Nat.le_mul_of_pos_left _ hB)⟩

/-- Contamination rate of subset `bad` inside `fold`. -/
noncomputable def contaminationRate {ι : Type*} [DecidableEq ι] (bad fold : Finset ι) : ℝ :=
  ((bad ∩ fold).card : ℝ) / (fold.card : ℝ)

theorem contaminationRate_def {ι : Type*} [DecidableEq ι] (bad fold : Finset ι) :
    contaminationRate bad fold = ((bad ∩ fold).card : ℝ) / (fold.card : ℝ) := rfl

/-- Global contamination rate of `bad` in finite universe `ι`. -/
noncomputable def globalContaminationRate {ι : Type*} [Fintype ι] (bad : Finset ι) : ℝ :=
  (bad.card : ℝ) / (Fintype.card ι : ℝ)

theorem globalContaminationRate_def {ι : Type*} [Fintype ι] (bad : Finset ι) :
    globalContaminationRate bad = (bad.card : ℝ) / (Fintype.card ι : ℝ) := rfl

/-- For `K ≥ 2` equal folds of size `s ≥ 1`, placing `s` contaminated points into fold `0` yields
global rate `1 / K ≤ 1 / 2` (`< 1 / 2` for `K ≥ 3`) while fold `0` has rate `1 > 1 / 2`. -/
theorem exists_fold_contamination_gt_half {K s : ℕ} (hK : 2 ≤ K) (hs : 1 ≤ s) :
    ∃ (bad : Finset (Fin (K * s))) (folds : Fin K → Finset (Fin (K * s))),
      (∀ j, (folds j).card = s) ∧
      Pairwise (fun j₁ j₂ ↦ Disjoint (folds j₁) (folds j₂)) ∧
      Finset.univ.biUnion folds = Finset.univ ∧
      globalContaminationRate bad = 1 / (K : ℝ) ∧ globalContaminationRate bad ≤ 1 / 2 ∧
      (3 ≤ K → globalContaminationRate bad < 1 / 2) ∧
      1 / 2 < contaminationRate bad (folds ⟨0, by omega⟩) := by
  let folds : Fin K → Finset (Fin (K * s)) := fun j ↦
    Finset.univ.filter fun i ↦ j.val * s ≤ i.val ∧ i.val < (j.val + 1) * s
  let bad : Finset (Fin (K * s)) := folds ⟨0, by omega⟩
  have hcard_j : ∀ j : Fin K, (folds j).card = s := fun j ↦ by
    have hbij : (folds j).card = (Finset.Ico (j.val * s) ((j.val + 1) * s)).card := by
      refine Finset.card_bij (fun i _ ↦ i.val)
        (fun i hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun x hx ↦ ?_)
      rcases Finset.mem_Ico.mp hx with ⟨hx1, hx2⟩
      exact ⟨⟨x, hx2.trans_le (Nat.mul_le_mul_right s j.isLt)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, hx2⟩, rfl⟩
    rw [hbij, Nat.card_Ico, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  have hdisj : Pairwise (fun j₁ j₂ ↦ Disjoint (folds j₁) (folds j₂)) := fun j₁ j₂ hne ↦ by
    dsimp only; rw [Finset.disjoint_left]; intro i hi₁ hi₂
    have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have : (j₁.val + 1) * s ≤ j₂.val * s := Nat.mul_le_mul_right s hlt; omega
    · have : (j₂.val + 1) * s ≤ j₁.val * s := Nat.mul_le_mul_right s hgt; omega
  have hcover : Finset.univ.biUnion folds = Finset.univ := by
    ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    refine ⟨⟨i.val / s, (Nat.div_lt_iff_lt_mul hs).mpr (by have := i.isLt; linarith)⟩, ?_⟩
    simp only [folds, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdiv := Nat.div_add_mod i.val s; have hmod := Nat.mod_lt i.val hs
    have hcomm : (i.val / s) * s = s * (i.val / s) := Nat.mul_comm _ _
    exact ⟨by omega, by rw [Nat.add_mul, one_mul, hcomm]; omega⟩
  have hglob : globalContaminationRate bad = 1 / (K : ℝ) := by
    rw [globalContaminationRate_def, Fintype.card_fin, hcard_j ⟨0, by omega⟩]
    have hsne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hsne, hKne]
  have hfold0 : 1 / 2 < contaminationRate bad (folds ⟨0, by omega⟩) := by
    rw [contaminationRate_def, show bad ∩ folds ⟨0, by omega⟩ = folds ⟨0, by omega⟩ from
      Finset.inter_self _, hcard_j ⟨0, by omega⟩, div_self (Nat.cast_pos.mpr hs).ne']; norm_num
  refine ⟨bad, folds, hcard_j, hdisj, hcover, hglob,
    by rw [hglob]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hK), ?_, hfold0⟩
  intro hK3; rw [hglob]
  have hK3r : (2 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 2 < K)
  exact one_div_lt_one_div_of_lt (by norm_num) hK3r

/-- In any finite partition into nonempty folds, at least one fold has contamination rate at most
the global contamination rate. -/
theorem exists_fold_contamination_le_global {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {l : ℕ} (hl : 0 < l) (bad : Finset ι) (folds : Fin l → Finset ι)
    (hne : ∀ j, (folds j).Nonempty)
    (hdisj : Pairwise (fun j₁ j₂ ↦ Disjoint (folds j₁) (folds j₂)))
    (hcover : Finset.univ.biUnion folds = Finset.univ) :
    ∃ j : Fin l, contaminationRate bad (folds j) ≤ globalContaminationRate bad := by
  by_contra hnone; push Not at hnone
  have hneL : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    fun j _ ↦ (lt_div_iff₀ (Nat.cast_pos.mpr (hne j).card_pos)).mp (hnone j)
  have htot : (∑ j : Fin l, ((folds j).card : ℝ)) = (Fintype.card ι : ℝ) := by
    exact_mod_cast (by rw [← Finset.card_biUnion (fun j₁ _ j₂ _ h ↦ hdisj h), hcover,
      Finset.card_univ] : ∑ j : Fin l, (folds j).card = Fintype.card ι)
  have hbad : (∑ j : Fin l, ((bad ∩ folds j).card : ℝ)) = (bad.card : ℝ) := by
    have hnat : ∑ j : Fin l, (bad ∩ folds j).card = bad.card := by
      rw [← Finset.card_biUnion (fun j₁ _ j₂ _ h ↦
        (hdisj h).mono Finset.inter_subset_right Finset.inter_subset_right)]
      congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ by
        obtain ⟨j, _, hjx⟩ := Finset.mem_biUnion.mp (hcover ▸ Finset.mem_univ x)
        exact ⟨j, hx, hjx⟩⟩
    exact_mod_cast hnat
  rw [← Finset.mul_sum, htot, hbad, globalContaminationRate_def,
    div_mul_cancel₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne'] at hsum_lt
  exact lt_irrefl _ hsum_lt

private lemma globalContaminationRate_lt_half_nat {n : ℕ} (hn : 0 < n) (bad : Finset (Fin n))
    (hlt : globalContaminationRate bad < 1 / 2) : 2 * bad.card < n := by
  rw [globalContaminationRate_def, Fintype.card_fin,
    div_lt_div_iff₀ (Nat.cast_pos.mpr hn) (by norm_num)] at hlt
  exact_mod_cast (by push_cast; linarith : ((2 * bad.card : ℕ) : ℝ) < (n : ℝ))

/-- Leave-one-out training preserves the `≤ 1 / 2` contamination threshold when `n ≥ 2` and global
contamination is `< 1 / 2`. -/
theorem loo_contamination_rate_le_half {n : ℕ} (hn : 2 ≤ n) (bad : Finset (Fin n))
    (hlt : globalContaminationRate bad < 1 / 2) (i : Fin n) :
    contaminationRate bad (Finset.univ.erase i) ≤ 1 / 2 := by
  have hlt2 := globalContaminationRate_lt_half_nat (by omega) bad hlt
  have hec : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hsub : (bad ∩ Finset.univ.erase i).card ≤ bad.card :=
    Finset.card_le_card Finset.inter_subset_left
  rw [contaminationRate_def, hec,
    div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < n - 1)) (by norm_num)]
  exact_mod_cast (by omega : (bad ∩ Finset.univ.erase i).card * 2 ≤ 1 * (n - 1))

/-- Strict `< 1 / 2` leave-one-out contamination preservation when `globalContaminationRate < 1 / 2`
and either `i ∈ bad` or `2 * bad.card + 1 < n`. -/
theorem loo_contamination_rate_lt_half {n : ℕ} (hn : 2 ≤ n) (bad : Finset (Fin n))
    (hlt : globalContaminationRate bad < 1 / 2) (i : Fin n)
    (hstrong : i ∈ bad ∨ 2 * bad.card + 1 < n) :
    contaminationRate bad (Finset.univ.erase i) < 1 / 2 := by
  have hlt2 := globalContaminationRate_lt_half_nat (by omega) bad hlt
  have hec : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [contaminationRate_def, hec,
    div_lt_div_iff₀ (by exact_mod_cast (by omega : 0 < n - 1)) (by norm_num)]
  rcases hstrong with hibad | _
  · have hinter : (bad ∩ Finset.univ.erase i).card = bad.card - 1 := by
      rw [show bad ∩ Finset.univ.erase i = bad.erase i by
        ext k; simp [Finset.mem_inter, Finset.mem_erase, and_comm], Finset.card_erase_of_mem hibad]
    have hbad_pos : 1 ≤ bad.card := Finset.card_pos.mpr ⟨i, hibad⟩
    exact_mod_cast (by omega : (bad ∩ Finset.univ.erase i).card * 2 < 1 * (n - 1))
  · have hsub : (bad ∩ Finset.univ.erase i).card ≤ bad.card :=
      Finset.card_le_card Finset.inter_subset_left
    exact_mod_cast (by omega : (bad ∩ Finset.univ.erase i).card * 2 < 1 * (n - 1))

end EmpiricalBDPAndCV

/-! ### Section 3: LOO Losses, Inner/Outer Batch Trimming, and Coefficient Deviation -/

section InnerOuterTrimming

/-- Leave-one-out squared prediction loss `(y i - ⟪x i, fit (i.removeNth ...)⟫) ^ 2`. -/
noncomputable def looSquaredLoss {n p : ℕ}
    (fit : (Fin n → EuclideanSpace ℝ (Fin p) × ℝ) → EuclideanSpace ℝ (Fin p))
    (x : Fin (n + 1) → EuclideanSpace ℝ (Fin p)) (y : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  (y i - ⟪x i, fit (i.removeNth fun j ↦ (x j, y j))⟫) ^ 2

theorem looSquaredLoss_def {n p : ℕ}
    (fit : (Fin n → EuclideanSpace ℝ (Fin p) × ℝ) → EuclideanSpace ℝ (Fin p))
    (x : Fin (n + 1) → EuclideanSpace ℝ (Fin p)) (y : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    looSquaredLoss fit x y i = (y i - ⟪x i, fit (i.removeNth fun j ↦ (x j, y j))⟫) ^ 2 := rfl

theorem looSquaredLoss_nonneg {n p : ℕ}
    (fit : (Fin n → EuclideanSpace ℝ (Fin p) × ℝ) → EuclideanSpace ℝ (Fin p))
    (x : Fin (n + 1) → EuclideanSpace ℝ (Fin p)) (y : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    0 ≤ looSquaredLoss fit x y i := sq_nonneg _

/-- Euclidean coefficient-vector deviation `‖βClassical - βRobust‖`. -/
noncomputable def coeffDeviation {p : ℕ} (βClassical βRobust : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ‖βClassical - βRobust‖

theorem coeffDeviation_def {p : ℕ} (βClassical βRobust : EuclideanSpace ℝ (Fin p)) :
    coeffDeviation βClassical βRobust = ‖βClassical - βRobust‖ := rfl

theorem coeffDeviation_nonneg {p : ℕ} (βClassical βRobust : EuclideanSpace ℝ (Fin p)) :
    0 ≤ coeffDeviation βClassical βRobust := norm_nonneg _

theorem coeffDeviation_symm {p : ℕ} (βClassical βRobust : EuclideanSpace ℝ (Fin p)) :
    coeffDeviation βClassical βRobust = coeffDeviation βRobust βClassical := norm_sub_rev _ _

theorem coeffDeviation_eq_zero_iff {p : ℕ} (βClassical βRobust : EuclideanSpace ℝ (Fin p)) :
    coeffDeviation βClassical βRobust = 0 ↔ βClassical = βRobust := norm_sub_eq_zero_iff

theorem coeffDeviation_triangle {p : ℕ} (β₁ β₂ β₃ : EuclideanSpace ℝ (Fin p)) :
    coeffDeviation β₁ β₃ ≤ coeffDeviation β₁ β₂ + coeffDeviation β₂ β₃ :=
  norm_sub_le_norm_sub_add_norm_sub β₁ β₂ β₃

/-- Batch-wise inner trimmed mean: trims each batch at rate `α` and averages across `B` batches. -/
noncomputable def innerTrimmedMean {B m : ℕ} (batchLosses : Fin B → Fin m → ℝ) (α : ℝ) : ℝ :=
  (∑ b : Fin B, (∑ i ∈ Finset.univ \ trimmedIndexSet (batchLosses b) α, batchLosses b i) /
    (⌈(1 - α) * (m : ℝ)⌉₊ : ℝ)) / (B : ℝ)

theorem innerTrimmedMean_def {B m : ℕ} (batchLosses : Fin B → Fin m → ℝ) (α : ℝ) :
    innerTrimmedMean batchLosses α = (∑ b : Fin B, (∑ i ∈ Finset.univ \
      trimmedIndexSet (batchLosses b) α, batchLosses b i) / (⌈(1 - α) * (m : ℝ)⌉₊ : ℝ)) /
      (B : ℝ) := rfl

/-- Outer batch trimming: trims the largest `α`-fraction of batch summaries and averages the rest.
-/
noncomputable def outerTrimmedMean {B : ℕ} (batchSummary : Fin B → ℝ) (α : ℝ) : ℝ :=
  (∑ b ∈ Finset.univ \ trimmedIndexSet batchSummary α, batchSummary b) /
    (⌈(1 - α) * (B : ℝ)⌉₊ : ℝ)

theorem outerTrimmedMean_def {B : ℕ} (batchSummary : Fin B → ℝ) (α : ℝ) :
    outerTrimmedMean batchSummary α = (∑ b ∈ Finset.univ \ trimmedIndexSet batchSummary α,
      batchSummary b) / (⌈(1 - α) * (B : ℝ)⌉₊ : ℝ) := rfl

theorem innerTrimmedMean_nonneg {B m : ℕ} {batchLosses : Fin B → Fin m → ℝ}
    (hnn : ∀ b i, 0 ≤ batchLosses b i) (α : ℝ) : 0 ≤ innerTrimmedMean batchLosses α :=
  div_nonneg (Finset.sum_nonneg fun b _ ↦ div_nonneg (Finset.sum_nonneg fun i _ ↦ hnn b i)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem outerTrimmedMean_nonneg {B : ℕ} {batchSummary : Fin B → ℝ}
    (hnn : ∀ b, 0 ≤ batchSummary b) (α : ℝ) : 0 ≤ outerTrimmedMean batchSummary α :=
  div_nonneg (Finset.sum_nonneg fun b _ ↦ hnn b) (Nat.cast_nonneg _)

theorem outerTrimmedMean_zero {B : ℕ} (batchSummary : Fin B → ℝ) :
    outerTrimmedMean batchSummary 0 = (∑ b : Fin B, batchSummary b) / (B : ℝ) := by
  rw [outerTrimmedMean_def, trimmedIndexSet_zero, Finset.sdiff_empty, sub_zero, one_mul,
    Nat.ceil_natCast]

/-- Breakdown of foldwise inner trimming: if batch `b₀` has `> ⌊m * α⌋₊` nonnegative entries `≥ M`,
at least one survives trimming and `innerTrimmedMean ≥ M / (B * ⌈(1 - α) * m⌉₊)`. -/
theorem innerTrimmedMean_unbounded_of_one_bad_batch {B m : ℕ} (hB : 0 < B) (hm : 0 < m)
    {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) {batchLosses : Fin B → Fin m → ℝ}
    (hnn : ∀ b i, 0 ≤ batchLosses b i) (b₀ : Fin B) {M : ℝ}
    (hbad : ⌊(m : ℝ) * α⌋₊ < (Finset.univ.filter fun i : Fin m ↦ M ≤ batchLosses b₀ i).card) :
    M / ((B : ℝ) * (⌈(1 - α) * (m : ℝ)⌉₊ : ℝ)) ≤ innerTrimmedMean batchLosses α := by
  set trim₀ := trimmedIndexSet (batchLosses b₀) α
  have hsurv : ∃ i₀ ∈ Finset.univ.filter (fun i : Fin m ↦ M ≤ batchLosses b₀ i), i₀ ∉ trim₀ := by
    by_contra hnone; push Not at hnone
    have hle := (Finset.card_le_card (hnone : _ ⊆ trim₀)).trans
      (card_trimmedIndexSet_le (batchLosses b₀) α)
    omega
  obtain ⟨i₀, hi₀_mem, hi₀_not⟩ := hsurv
  have hsum_b₀ : M ≤ ∑ i ∈ Finset.univ \ trim₀, batchLosses b₀ i :=
    (Finset.mem_filter.mp hi₀_mem).2.trans (Finset.single_le_sum (fun i _ ↦ hnn b₀ i)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi₀_not⟩))
  have hceil_pos : (0 : ℝ) < (⌈(1 - α) * (m : ℝ)⌉₊ : ℝ) := by
    rw [natCeil_one_sub_mul_eq_sub_natFloor h0 h1.le]
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hfl_r : (⌊(m : ℝ) * α⌋₊ : ℝ) < (m : ℝ) :=
      (Nat.floor_le (mul_nonneg hmpos.le h0)).trans_lt (by nlinarith)
    have hfl_lt : ⌊(m : ℝ) * α⌋₊ < m := by exact_mod_cast hfl_r
    exact_mod_cast Nat.sub_pos_of_lt hfl_lt
  have hsum_all := Finset.single_le_sum
    (f := fun b : Fin B ↦ (∑ i ∈ Finset.univ \ trimmedIndexSet (batchLosses b) α,
      batchLosses b i) / (⌈(1 - α) * (m : ℝ)⌉₊ : ℝ))
    (fun b _ ↦ div_nonneg (Finset.sum_nonneg fun i _ ↦ hnn b i) hceil_pos.le) (Finset.mem_univ b₀)
  rw [innerTrimmedMean_def, mul_comm (B : ℝ), ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right hsum_b₀ hceil_pos.le).trans
    hsum_all) (Nat.cast_pos.mpr hB).le

/-- Robustness of outer batch trimming: if `bad.card ≤ ⌊B * α⌋₊`, clean batches are `≤ C`, corrupted
batches are `> C`, and `(trimmedIndexSet batchSummary α).card = ⌊B * α⌋₊`, then
`outerTrimmedMean ≤ C`. -/
theorem outerTrimmedMean_le_of_clean_batches {B : ℕ} {batchSummary : Fin B → ℝ}
    {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (bad : Finset (Fin B)) {C : ℝ} (hC : 0 ≤ C)
    (hbad_card : bad.card ≤ ⌊(B : ℝ) * α⌋₊) (hclean : ∀ b ∉ bad, batchSummary b ≤ C)
    (hcorrupt : ∀ b ∈ bad, C < batchSummary b)
    (htrim_card : (trimmedIndexSet batchSummary α).card = ⌊(B : ℝ) * α⌋₊) :
    outerTrimmedMean batchSummary α ≤ C := by
  have hbad_sub : bad ⊆ trimmedIndexSet batchSummary α := fun b hb ↦ mem_trimmedIndexSet_iff.mpr <|
    (Finset.card_le_card fun k hk ↦ by
      by_contra hk_clean
      linarith [hclean k hk_clean, hcorrupt b hb, (Finset.mem_filter.mp hk).2]).trans hbad_card
  set R := Finset.univ \ trimmedIndexSet batchSummary α
  have hRcard : R.card = ⌈(1 - α) * (B : ℝ)⌉₊ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      htrim_card, natCeil_one_sub_mul_eq_sub_natFloor h0 h1.le]
  rw [outerTrimmedMean_def, ← hRcard]
  change (∑ b ∈ R, batchSummary b) / (R.card : ℝ) ≤ C
  by_cases hR0 : R.card = 0
  · rw [Finset.card_eq_zero.mp hR0, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, div_zero]
    exact hC
  · have hsum_le : ∑ b ∈ R, batchSummary b ≤ (R.card : ℝ) * C := by
      simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (s := R) fun b hb ↦
        hclean b fun hbb ↦ (Finset.mem_sdiff.mp hb).2 (hbad_sub hbb)
    rw [mul_comm] at hsum_le
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hR0))).mpr hsum_le

end InnerOuterTrimming

/-! ### Section 4: Simulation Data-Generating Mechanism and Benchmark Tables -/

section SimulationDGP

/-- Gaussian noise variance calibrated to achieve prescribed `snr` when `p` active predictors
satisfy `X_j ∼ N(μ, 1)` and `β_j ∼ N(1, σ_β^2)` independently. -/
noncomputable def noiseVar (p : ℕ) (μ σ_β snr : ℝ) : ℝ :=
  (p : ℝ) * ((μ ^ 2 + 1) * σ_β ^ 2 + 1) / snr

theorem noiseVar_def (p : ℕ) (μ σ_β snr : ℝ) :
    noiseVar p μ σ_β snr = (p : ℝ) * ((μ ^ 2 + 1) * σ_β ^ 2 + 1) / snr := rfl

theorem noiseVar_nonneg {p : ℕ} (μ σ_β : ℝ) {snr : ℝ} (hsnr : 0 ≤ snr) :
    0 ≤ noiseVar p μ σ_β snr := by rw [noiseVar_def]; positivity

theorem noiseVar_pos {p : ℕ} (hp : 0 < p) (μ σ_β : ℝ) {snr : ℝ} (hsnr : 0 < snr) :
    0 < noiseVar p μ σ_β snr := by
  rw [noiseVar_def]; have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp; positivity

private lemma memLp_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal m v) P) : MemLp Z 2 P := by
  have hmap : MemLp (id : ℝ → ℝ) 2 (P.map Z) := by
    rw [hZ.map_eq]; exact memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  exact (memLp_map_measure_iff hmap.aestronglyMeasurable hZ.aemeasurable).mp hmap

private lemma integral_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal m v) P) : ∫ ω, Z ω ∂P = m := by
  have h : ∫ ω, Z ω ∂P = ∫ x : ℝ, x ∂P.map Z :=
    (integral_map hZ.aemeasurable aestronglyMeasurable_id).symm
  rw [h, hZ.map_eq, integral_id_gaussianReal]

private lemma integral_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal m v) P) :
    ∫ ω, (Z ω) ^ 2 ∂P = (v : ℝ) + m ^ 2 := by
  rw [← integral_map hZ.aemeasurable (continuous_pow 2).aestronglyMeasurable, hZ.map_eq,
    TauCeti.Probability.integral_sq_gaussianReal]

private lemma variance_sum_gaussian_signal_nnreal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} (X β : Fin p → Ω → ℝ) (μ : ℝ) (vβ : ℝ≥0)
    (hX : ∀ j, HasLaw (X j) (gaussianReal μ 1) P)
    (hβ : ∀ j, HasLaw (β j) (gaussianReal 1 vβ) P)
    (hXY : ∀ j, X j ⟂ᵢ[P] β j) (hindep : iIndepFun (fun j ω ↦ (X j ω, β j ω)) P) :
    Var[fun ω ↦ ∑ j : Fin p, X j ω * β j ω; P] = (p : ℝ) * ((μ ^ 2 + 1) * (vβ : ℝ) + 1) := by
  have hXmem : ∀ j, MemLp (X j) 2 P := fun j ↦ memLp_of_hasLaw_gaussianReal (hX j)
  have hβmem : ∀ j, MemLp (β j) 2 P := fun j ↦ memLp_of_hasLaw_gaussianReal (hβ j)
  have hsq_indep : ∀ j, (fun ω ↦ (X j ω) ^ 2) ⟂ᵢ[P] (fun ω ↦ (β j ω) ^ 2) :=
    fun j ↦ (hXY j).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hmem : ∀ j, MemLp (fun ω ↦ X j ω * β j ω) 2 P := fun j ↦ by
    refine (memLp_two_iff_integrable_sq
      ((hXmem j).aestronglyMeasurable.mul (hβmem j).aestronglyMeasurable)).2 ?_
    change Integrable (fun ω ↦ (X j ω * β j ω) ^ 2) P
    rw [show (fun ω ↦ (X j ω * β j ω) ^ 2) = (fun ω ↦ (X j ω) ^ 2) * (fun ω ↦ (β j ω) ^ 2)
      from by ext ω; simp [mul_pow]]
    exact (hsq_indep j).integrable_mul (hXmem j).integrable_sq (hβmem j).integrable_sq
  have hindep_prod : iIndepFun (fun j ω ↦ X j ω * β j ω) P :=
    hindep.comp (fun _ z ↦ z.1 * z.2) (fun _ ↦ measurable_fst.mul measurable_snd)
  rw [show (fun ω ↦ ∑ j : Fin p, X j ω * β j ω) = ∑ j : Fin p, fun ω ↦ X j ω * β j ω
    from by ext ω; simp,
    IndepFun.variance_sum (fun j _ ↦ hmem j) (fun i _ j _ hij ↦ hindep_prod.indepFun hij)]
  have hvar_j : ∀ j : Fin p, Var[fun ω ↦ X j ω * β j ω; P] = (μ ^ 2 + 1) * (vβ : ℝ) + 1 :=
    fun j ↦ by
      rw [variance_eq_sub (hmem j)]
      have hmean : ∫ ω, X j ω * β j ω ∂P = μ := by
        rw [(hXY j).integral_fun_mul_eq_mul_integral (hXmem j).aestronglyMeasurable
          (hβmem j).aestronglyMeasurable, integral_of_hasLaw_gaussianReal (hX j),
          integral_of_hasLaw_gaussianReal (hβ j), mul_one]
      have hsq : ∫ ω, (X j ω * β j ω) ^ 2 ∂P = (μ ^ 2 + 1) * ((vβ : ℝ) + 1) := by
        simp_rw [show ∀ ω, (X j ω * β j ω) ^ 2 = (X j ω) ^ 2 * (β j ω) ^ 2 from fun ω ↦ by ring]
        rw [(hsq_indep j).integral_fun_mul_eq_mul_integral
          (hXmem j).integrable_sq.aestronglyMeasurable (hβmem j).integrable_sq.aestronglyMeasurable,
          integral_sq_of_hasLaw_gaussianReal (hX j), integral_sq_of_hasLaw_gaussianReal (hβ j)]
        simp only [NNReal.coe_one, one_pow]; ring
      simp only [Pi.pow_apply]; rw [hmean, hsq]; ring
  simp [hvar_j]; ring

/-- Exact signal variance for `p` active independent coordinates `X_j ∼ N(μ, 1)` and
`β_j ∼ N(1, σ_β^2)`: `Var(∑ j, X_j * β_j) = p * ((μ ^ 2 + 1) * σ_β ^ 2 + 1)`. -/
theorem variance_sum_gaussian_signal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} (X β : Fin p → Ω → ℝ) (μ σ_β : ℝ)
    (hX : ∀ j, HasLaw (X j) (gaussianReal μ 1) P)
    (hβ : ∀ j, HasLaw (β j) (gaussianReal 1 ⟨σ_β ^ 2, sq_nonneg σ_β⟩) P)
    (hXY : ∀ j, X j ⟂ᵢ[P] β j) (hindep : iIndepFun (fun j ω ↦ (X j ω, β j ω)) P) :
    Var[fun ω ↦ ∑ j : Fin p, X j ω * β j ω; P] = (p : ℝ) * ((μ ^ 2 + 1) * σ_β ^ 2 + 1) :=
  (variance_sum_gaussian_signal_nnreal X β μ ⟨σ_β ^ 2, sq_nonneg σ_β⟩ hX hβ hXY hindep).trans rfl

/-- Dividing active signal variance by `noiseVar p μ σ_β snr` recovers `snr`. -/
theorem signalVar_div_noiseVar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} (hp : 0 < p) (X β : Fin p → Ω → ℝ) (μ σ_β : ℝ)
    {snr : ℝ} (hsnr : 0 < snr) (hX : ∀ j, HasLaw (X j) (gaussianReal μ 1) P)
    (hβ : ∀ j, HasLaw (β j) (gaussianReal 1 ⟨σ_β ^ 2, sq_nonneg σ_β⟩) P)
    (hXY : ∀ j, X j ⟂ᵢ[P] β j) (hindep : iIndepFun (fun j ω ↦ (X j ω, β j ω)) P) :
    Var[fun ω ↦ ∑ j : Fin p, X j ω * β j ω; P] / noiseVar p μ σ_β snr = snr := by
  rw [variance_sum_gaussian_signal X β μ σ_β hX hβ hXY hindep, noiseVar_def]
  have hpos : (p : ℝ) * ((μ ^ 2 + 1) * σ_β ^ 2 + 1) ≠ 0 := by
    have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp; positivity
  field_simp [hpos, hsnr.ne']

/-- Canonical product probability measure witnessing `variance_sum_gaussian_signal`. -/
noncomputable def gaussianSignalMeasure (p : ℕ) (μ σ_β : ℝ) : Measure (Fin p → ℝ × ℝ) :=
  Measure.pi fun _ : Fin p ↦ (gaussianReal μ 1).prod (gaussianReal 1 ⟨σ_β ^ 2, sq_nonneg σ_β⟩)

theorem gaussianSignalMeasure_def (p : ℕ) (μ σ_β : ℝ) :
    gaussianSignalMeasure p μ σ_β = Measure.pi fun _ : Fin p ↦
      (gaussianReal μ 1).prod (gaussianReal 1 ⟨σ_β ^ 2, sq_nonneg σ_β⟩) := rfl

private lemma variance_gaussianSignalMeasure_nnreal (p : ℕ) (μ : ℝ) (vβ : ℝ≥0) :
    Var[fun ω : Fin p → ℝ × ℝ ↦ ∑ j : Fin p, (ω j).1 * (ω j).2;
      Measure.pi fun _ : Fin p ↦ (gaussianReal μ 1).prod (gaussianReal 1 vβ)] =
      (p : ℝ) * ((μ ^ 2 + 1) * (vβ : ℝ) + 1) := by
  let μ0 : Measure (ℝ × ℝ) := (gaussianReal μ 1).prod (gaussianReal 1 vβ)
  let P : Measure (Fin p → ℝ × ℝ) := Measure.pi fun _ : Fin p ↦ μ0
  have hcoord : ∀ j : Fin p, MeasurePreserving (fun ω : Fin p → ℝ × ℝ ↦ ω j) P μ0 :=
    fun j ↦ measurePreserving_eval _ j
  have hindep : iIndepFun (fun (j : Fin p) (ω : Fin p → ℝ × ℝ) ↦ ((ω j).1, (ω j).2)) P :=
    iIndepFun_pi (X := fun _ (q : ℝ × ℝ) ↦ (q.1, q.2)) (μ := fun _ : Fin p ↦ μ0)
      fun _ ↦ (measurable_fst.prodMk measurable_snd).aemeasurable
  exact variance_sum_gaussian_signal_nnreal (P := P)
    (fun j ω ↦ (ω j).1) (fun j ω ↦ (ω j).2) μ vβ
    (fun j ↦ (measurePreserving_fst.comp (hcoord j)).hasLaw)
    (fun j ↦ (measurePreserving_snd.comp (hcoord j)).hasLaw)
    (fun j ↦ (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.comp (measurable_pi_apply j)).aemeasurable
      (measurable_snd.comp (measurable_pi_apply j)).aemeasurable).2 <| by
        have h1 : Measure.map (Prod.fst ∘ fun ω : Fin p → ℝ × ℝ ↦ ω j) P = gaussianReal μ 1 :=
          (measurePreserving_fst.comp (hcoord j)).map_eq
        have h2 : Measure.map (Prod.snd ∘ fun ω : Fin p → ℝ × ℝ ↦ ω j) P = gaussianReal 1 vβ :=
          (measurePreserving_snd.comp (hcoord j)).map_eq
        rw [h1, h2, show (fun ω : Fin p → ℝ × ℝ ↦ ((Prod.fst ∘ fun ω ↦ ω j) ω,
          (Prod.snd ∘ fun ω ↦ ω j) ω)) = fun ω ↦ ω j from rfl, (hcoord j).map_eq])
    hindep

theorem variance_gaussianSignalMeasure (p : ℕ) (μ σ_β : ℝ) :
    Var[fun ω : Fin p → ℝ × ℝ ↦ ∑ j : Fin p, (ω j).1 * (ω j).2;
      gaussianSignalMeasure p μ σ_β] = (p : ℝ) * ((μ ^ 2 + 1) * σ_β ^ 2 + 1) := by
  rw [gaussianSignalMeasure_def]
  exact (variance_gaussianSignalMeasure_nnreal p μ ⟨σ_β ^ 2, sq_nonneg σ_β⟩).trans rfl

/-- Conditional signal variance for fixed `β : EuclideanSpace ℝ (Fin p)` and independent
`X_j ∼ N(μ, 1)`: `Var(⟪X, β⟫) = ‖β‖ ^ 2`. -/
theorem variance_sum_fixed_beta_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ} (X : Fin p → Ω → ℝ) (μ : ℝ)
    (hX : ∀ j, HasLaw (X j) (gaussianReal μ 1) P) (hindep : iIndepFun X P)
    (β : EuclideanSpace ℝ (Fin p)) :
    Var[fun ω ↦ ∑ j : Fin p, X j ω * β j; P] = ‖β‖ ^ 2 := by
  have hmem : ∀ j, MemLp (fun ω ↦ X j ω * β j) 2 P := fun j ↦
    (memLp_of_hasLaw_gaussianReal (hX j)).mul_const (β j)
  have hindep_β : iIndepFun (fun j ω ↦ X j ω * β j) P :=
    hindep.comp (fun j t ↦ t * β j) (fun j ↦ measurable_id.mul_const (β j))
  rw [show (fun ω ↦ ∑ j : Fin p, X j ω * β j) = ∑ j : Fin p, fun ω ↦ X j ω * β j
    from by ext ω; simp,
    IndepFun.variance_sum (fun j _ ↦ hmem j) (fun i _ j _ hij ↦ hindep_β.indepFun hij)]
  have hterm : ∀ j : Fin p, Var[fun ω ↦ X j ω * β j; P] = (β j) ^ 2 := fun j ↦ by
    rw [variance_mul_const, (hX j).variance_eq, variance_id_gaussianReal]; simp
  simp_rw [hterm, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

/-- Centered logistic success probability `Real.sigmoid (raw i - sampleMean raw)`. -/
noncomputable def centeredLogitProb {n : ℕ} (raw : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.sigmoid (raw i - ProbabilityTheory.sampleMean raw)

theorem centeredLogitProb_def {n : ℕ} (raw : Fin n → ℝ) (i : Fin n) :
    centeredLogitProb raw i = Real.sigmoid (raw i - ProbabilityTheory.sampleMean raw) := rfl

theorem centeredLogitProb_eq_exp_div {n : ℕ} (raw : Fin n → ℝ) (i : Fin n) :
    centeredLogitProb raw i = Real.exp (raw i - ProbabilityTheory.sampleMean raw) /
      (1 + Real.exp (raw i - ProbabilityTheory.sampleMean raw)) := by
  rw [centeredLogitProb_def, Real.sigmoid_def]
  set y := raw i - ProbabilityTheory.sampleMean raw
  rw [Real.exp_neg y]; field_simp [Real.exp_pos y |>.ne']; ring

theorem centeredLogitProb_pos {n : ℕ} (raw : Fin n → ℝ) (i : Fin n) :
    0 < centeredLogitProb raw i := Real.sigmoid_pos _

theorem centeredLogitProb_lt_one {n : ℕ} (raw : Fin n → ℝ) (i : Fin n) :
    centeredLogitProb raw i < 1 := Real.sigmoid_lt_one _

/-- Constant shifts of raw linear predictors preserve centered logistic probabilities (`n > 0`). -/
theorem centeredLogitProb_add_const {n : ℕ} (hn : 0 < n) (raw : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    centeredLogitProb (fun j ↦ raw j + c) i = centeredLogitProb raw i := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [centeredLogitProb_def, centeredLogitProb_def, show ProbabilityTheory.sampleMean
      (fun j ↦ raw j + c) = ProbabilityTheory.sampleMean raw + c by
    rw [ProbabilityTheory.sampleMean_apply, ProbabilityTheory.sampleMean_apply,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      add_div, mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr hn.ne')]]
  ring_nf

/-- Case-wise deterministic contamination budget `⌊r * n⌋₊`. -/
noncomputable def casewiseOutlierCount (n : ℕ) (r : ℝ) : ℕ := ⌊r * (n : ℝ)⌋₊

theorem casewiseOutlierCount_def (n : ℕ) (r : ℝ) :
    casewiseOutlierCount n r = ⌊r * (n : ℝ)⌋₊ := rfl

/-- Cell-wise predictor contamination budget `⌊0.1 * p⌋₊`. -/
noncomputable def cellwiseOutlierCells (p : ℕ) : ℕ := ⌊(0.1 : ℝ) * (p : ℝ)⌋₊

theorem cellwiseOutlierCells_def (p : ℕ) :
    cellwiseOutlierCells p = ⌊(0.1 : ℝ) * (p : ℝ)⌋₊ := rfl

/-- When `r ≤ 1`, the case-wise outlier budget never exceeds `n`. -/
theorem casewiseOutlierCount_le {n : ℕ} {r : ℝ} (hr : r ≤ 1) :
    casewiseOutlierCount n r ≤ n := Nat.floor_le_of_le (by nlinarith)

/-- Cell-wise contamination count for `p = 20`. -/
theorem cellwiseOutlierCells_20 : cellwiseOutlierCells 20 = 2 := by
  rw [cellwiseOutlierCells_def]; norm_num [Nat.floor_eq_iff]

/-- Cell-wise contamination count for `p = 250`. -/
theorem cellwiseOutlierCells_250 : cellwiseOutlierCells 250 = 25 := by
  rw [cellwiseOutlierCells_def]; norm_num [Nat.floor_eq_iff]

/-- Cell-wise contamination count for `p = 500`. -/
theorem cellwiseOutlierCells_500 : cellwiseOutlierCells 500 = 50 := by
  rw [cellwiseOutlierCells_def]; norm_num [Nat.floor_eq_iff]

/-- Expected number of contaminated rows under binomial `Y`-contamination `Bin(n, r)` is `n * r`. -/
theorem expected_binomial_casewiseOutliers (n : ℕ) (r : unitInterval) :
    ∫ x : ℝ, x ∂Bin(ℝ, n, r) = (r : ℝ) * (n : ℝ) :=
  integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, n, r)))

/-- Simulation benchmark configuration for linear regression. -/
@[ext]
structure RegressionScenario where
  /-- Ambient feature dimension `p`. -/
  p : ℕ
  /-- Training sample size `n`. -/
  n : ℕ
  /-- Test sample size for randomized cross-validation. -/
  nTest : ℕ
  /-- Subsample batch size for randomized cross-validation. -/
  nSub : ℕ
  /-- Number of nonzero true regression coefficients. -/
  s0 : ℕ
  /-- Common coordinate mean `μ` of the Gaussian regressor distribution. -/
  μ : ℝ
  /-- Target signal-to-noise ratio. -/
  snr : ℝ
  /-- Contamination radius `r` (also used as trimming rate). -/
  r : ℝ
  /-- Number of simulation repetitions. -/
  repetitions : ℕ

/-- Simulation benchmark configuration for binary classification. -/
@[ext]
structure ClassificationScenario where
  /-- Ambient feature dimension `p`. -/
  p : ℕ
  /-- Training sample size `n`. -/
  n : ℕ
  /-- Test sample size for randomized cross-validation. -/
  nTest : ℕ
  /-- Subsample batch size for randomized cross-validation. -/
  nSub : ℕ
  /-- Number of nonzero true regression coefficients. -/
  s0 : ℕ
  /-- Common coordinate mean `μ` of the Gaussian regressor distribution. -/
  μ : ℝ
  /-- Contamination radius `r` (also used as trimming rate). -/
  r : ℝ
  /-- Number of simulation repetitions. -/
  repetitions : ℕ

/-- Complete `36`-configuration regression simulation grid (`3 × 3 × 4`). -/
def regressionBenchmarkScenarios : List RegressionScenario :=
  [(20, 250, 100, 125, 20, 1000), (250, 100, 50, 50, 15, 1000),
    (500, 100, 50, 50, 15, 500)].flatMap fun (p, n, nt, ns, s0, rep) ↦
    ([0.5, 2, 5] : List ℝ).flatMap fun snr ↦
      ([0.05, 0.15, 0.25, 0.5] : List ℝ).map fun r ↦ ⟨p, n, nt, ns, s0, 2, snr, r, rep⟩

theorem regressionBenchmarkScenarios_def :
    regressionBenchmarkScenarios =
      [(20, 250, 100, 125, 20, 1000), (250, 100, 50, 50, 15, 1000),
        (500, 100, 50, 50, 15, 500)].flatMap fun (p, n, nt, ns, s0, rep) ↦
        ([0.5, 2, 5] : List ℝ).flatMap fun snr ↦
          ([0.05, 0.15, 0.25, 0.5] : List ℝ).map fun r ↦ ⟨p, n, nt, ns, s0, 2, snr, r, rep⟩ :=
  rfl

/-- Complete `36`-configuration classification simulation grid (`3 × 3 × 4`). -/
def classificationBenchmarkScenarios : List ClassificationScenario :=
  [(20, 250, 100, 125, 20, 1000), (250, 100, 50, 50, 15, 1000),
    (500, 100, 50, 50, 15, 500)].flatMap fun (p, n, nt, ns, s0, rep) ↦
    ([0.5, 3, 8] : List ℝ).flatMap fun μ ↦
      ([0.05, 0.15, 0.25, 0.5] : List ℝ).map fun r ↦ ⟨p, n, nt, ns, s0, μ, r, rep⟩

theorem classificationBenchmarkScenarios_def :
    classificationBenchmarkScenarios =
      [(20, 250, 100, 125, 20, 1000), (250, 100, 50, 50, 15, 1000),
        (500, 100, 50, 50, 15, 500)].flatMap fun (p, n, nt, ns, s0, rep) ↦
        ([0.5, 3, 8] : List ℝ).flatMap fun μ ↦
          ([0.05, 0.15, 0.25, 0.5] : List ℝ).map fun r ↦ ⟨p, n, nt, ns, s0, μ, r, rep⟩ :=
  rfl

/-- Every entry in `regressionBenchmarkScenarios` satisfies the parameter bounds. -/
theorem regressionBenchmarkScenarios_valid :
    regressionBenchmarkScenarios.length = 36 ∧ ∀ sc ∈ regressionBenchmarkScenarios,
      sc.s0 ≤ sc.p ∧ sc.nTest ≤ sc.n ∧ sc.nSub ≤ sc.n ∧ 0 < sc.snr ∧ 0 ≤ sc.r ∧ sc.r ≤ 1 := by
  refine ⟨by rw [regressionBenchmarkScenarios_def]; norm_num, fun sc hsc ↦ ?_⟩
  rw [regressionBenchmarkScenarios_def] at hsc
  simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hsc
  rcases hsc with ⟨⟨p, n, nt, ns, s0, rep⟩, hrow, snr, hsnr, r, hr, rfl⟩
  rcases hrow with h1 | h1 | h1 <;> cases h1 <;>
    (rcases hsnr with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl <;> norm_num)

/-- Every entry in `classificationBenchmarkScenarios` satisfies the parameter bounds. -/
theorem classificationBenchmarkScenarios_valid :
    classificationBenchmarkScenarios.length = 36 ∧ ∀ sc ∈ classificationBenchmarkScenarios,
      sc.s0 ≤ sc.p ∧ sc.nTest ≤ sc.n ∧ sc.nSub ≤ sc.n ∧ 0 < sc.μ ∧ 0 ≤ sc.r ∧ sc.r ≤ 1 := by
  refine ⟨by rw [classificationBenchmarkScenarios_def]; norm_num, fun sc hsc ↦ ?_⟩
  rw [classificationBenchmarkScenarios_def] at hsc
  simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hsc
  rcases hsc with ⟨⟨p, n, nt, ns, s0, rep⟩, hrow, μ, hμ, r, hr, rfl⟩
  rcases hrow with h1 | h1 | h1 <;> cases h1 <;>
    (rcases hμ with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl <;> norm_num)

end SimulationDGP

end Papers.arxiv_2405_09943
