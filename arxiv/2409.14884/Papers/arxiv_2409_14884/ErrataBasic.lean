module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaranjan Pradhan, Madan Mohan Soren,
   "Weighted Approximation By Max-Product Generalized Exponential Sampling Series",
   arXiv:2409.14884, https://arxiv.org/abs/2409.14884. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14884.MaxProductOperators

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Statement Discrepancies and Counterexamples: Sampling Index Sets, Norms, and Rates

This module documents the first three formal statement discrepancies in `arXiv:2409.14884`
(`main.tex`) with explicit counterexamples on genuine kernels and
weighted functions satisfying all standing hypotheses, under standard Lean axioms:

1. **Bounded-interval sampling index set (`Lemma 2.3(1)`)**:
   Using `⌈w * Real.log a⌉` as the lower endpoint of `paperIndexSet a b w` can make the index
   set empty (`erratum_lemma2_3_empty`) or omit the witness `⌊w * Real.log x⌋`
   (`erratum_lemma2_3_miss`), violating the lower bound `η ≤ bigVeeOn`.
2. **Weighted operator norm factor (`Theorem 3.2`)**:
   For `η > 1` (e.g. `scaledBoxKernel = 10 * boxKernel`, `η = 10`), the claimed bound with
   `1 / η ^ 2` is strictly smaller than `weightedNorm (maxProductOp χ 1 (fun _ ↦ 1)) = 1`
   (`erratum_theorem3_2_inv_sq_fails`), whereas the sharp `1 / η` bound holds.
3. **Quantitative weighted rate hypotheses and moments (`Theorem 3.4`)**:
   Omitting `1 ≤ w` fails for `w = 1 / 100` (`erratum_theorem3_4_small_w_fails`), and using
   algebraic moments `M₀ + M₅` rather than discrete absolute moments `m₀ + m₅` fails even for
   `w = 1` and `0 ≤ χ` (`erratum_theorem3_4_alg_moments_fail`).

## Main declarations

- `Papers.arxiv_2409_14884.paperIndexSet`, `Papers.arxiv_2409_14884.boxKernel`,
  `Papers.arxiv_2409_14884.erratum_lemma2_3_empty`,
  `Papers.arxiv_2409_14884.erratum_lemma2_3_miss`: counterexamples for the un-repaired lower
  endpoint `⌈w * Real.log a⌉`.
- `Papers.arxiv_2409_14884.scaledBoxKernel`,
  `Papers.arxiv_2409_14884.scaledBoxKernel_props`,
  `Papers.arxiv_2409_14884.erratum_theorem3_2_inv_sq_fails`: counterexample to `1 / η ^ 2`
  when `η > 1`.
- `Papers.arxiv_2409_14884.erratum_theorem3_4_small_w_fails`,
  `Papers.arxiv_2409_14884.twoBumpKernel`,
  `Papers.arxiv_2409_14884.twoBumpKernel_props`,
  `Papers.arxiv_2409_14884.erratum_theorem3_4_alg_moments_fail`: counterexamples for `w < 1`
  and algebraic moments `M₀ + M₅`.

## Source correspondence

Formalizes and disproves the un-repaired statements in `main.tex`
(Section 2 Lemma 2.3(1), Section 3 Theorem 3.2, and Section 3 Theorem 3.4) and supplies the
counterexamples recorded in `README.md#formalization-notes`.

## Formalization Notes

See `README.md#formalization-notes` (Items 1–3).
-/

public section

namespace Papers.arxiv_2409_14884

open Set Real Filter

/-! ### Erratum 1: Un-repaired lower endpoint `⌈w * Real.log a⌉` -/

/-- Un-repaired bounded-interval sampling index set
`{k : ℤ | ⌈w * log a⌉ ≤ k ∧ k ≤ ⌊w * log b⌋}` using the ceiling at the left endpoint `a`. -/
@[expose] def paperIndexSet (a b w : ℝ) : Set ℤ :=
  {k : ℤ | ⌈w * Real.log a⌉ ≤ k ∧ k ≤ ⌊w * Real.log b⌋}

/-- Definitional unfolding of `paperIndexSet`. -/
theorem paperIndexSet_def (a b w : ℝ) :
    paperIndexSet a b w = {k : ℤ | ⌈w * Real.log a⌉ ≤ k ∧ k ≤ ⌊w * Real.log b⌋} :=
  rfl

/-- Indicator kernel `1_{[1, exp 1]}` on `ℝ`. -/
@[expose] noncomputable def boxKernel : ℝ → ℝ :=
  Set.indicator (Set.Icc (1 : ℝ) (Real.exp 1)) (fun _ ↦ 1)

/-- Definitional unfolding of `boxKernel`. -/
theorem boxKernel_def :
    boxKernel = Set.indicator (Set.Icc (1 : ℝ) (Real.exp 1)) (fun _ ↦ 1) :=
  rfl

/-- Pointwise evaluation of `boxKernel` inside `[1, exp 1]`. -/
@[simp]
theorem boxKernel_of_mem {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) (Real.exp 1)) : boxKernel x = 1 :=
  Set.indicator_of_mem hx _

/-- Pointwise evaluation of `boxKernel` outside `[1, exp 1]`. -/
@[simp]
theorem boxKernel_of_notMem {x : ℝ} (hx : x ∉ Set.Icc (1 : ℝ) (Real.exp 1)) : boxKernel x = 0 :=
  Set.indicator_of_notMem hx _

/-- `boxKernel` is bounded on `(0, ∞)`. -/
theorem isBoundedOnIoi_boxKernel : IsBoundedOnIoi boxKernel := by
  refine ⟨1, fun x _ ↦ ?_⟩
  by_cases hx : x ∈ Set.Icc (1 : ℝ) (Real.exp 1)
  · rw [boxKernel_of_mem hx, abs_one]
  · rw [boxKernel_of_notMem hx, abs_zero]
    exact zero_le_one

/-- `boxKernel` is a bounded measurable kernel on `(0, ∞)`. -/
theorem isKernelBoundedMeasurable_boxKernel : IsKernelBoundedMeasurable boxKernel :=
  ⟨isBoundedOnIoi_boxKernel,
    (measurable_const.indicator measurableSet_Icc).comp measurable_subtype_coe⟩

/-- `boxKernel` satisfies `KernelLowerBound boxKernel 1`. -/
theorem kernelLowerBound_boxKernel : KernelLowerBound boxKernel 1 :=
  ⟨one_pos, fun _ hx ↦ by rw [boxKernel_of_mem hx]⟩

/-- For every `μ ≥ 0`, `boxKernel` has finite discrete absolute moment `≤ 1`. -/
theorem discreteAbsMoment_boxKernel_le_one {μ : ℝ} (hμ : 0 ≤ μ) :
    KernelMomentFinite boxKernel μ ∧ discreteAbsMoment boxKernel μ ≤ 1 := by
  have hterm : ∀ u > 0, ∀ k : ℤ,
      |boxKernel (Real.exp (-(k : ℝ)) * u)| * |(k : ℝ) - Real.log u| ^ μ ≤ 1 := by
    intro u hu k
    by_cases hmem : Real.exp (-(k : ℝ)) * u ∈ Set.Icc (1 : ℝ) (Real.exp 1)
    · have hpos : 0 < Real.exp (-(k : ℝ)) * u := mul_pos (Real.exp_pos _) hu
      have h1 : (0 : ℝ) ≤ -(k : ℝ) + Real.log u := by
        have hlog := Real.log_le_log one_pos hmem.1
        rwa [Real.log_one, Real.log_mul (Real.exp_pos _).ne' hu.ne', Real.log_exp] at hlog
      have h2 : -(k : ℝ) + Real.log u ≤ 1 := by
        have hlog := Real.log_le_log hpos hmem.2
        rwa [Real.log_exp, Real.log_mul (Real.exp_pos _).ne' hu.ne', Real.log_exp] at hlog
      have habs : |(k : ℝ) - Real.log u| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have hrpow : |(k : ℝ) - Real.log u| ^ μ ≤ 1 := Real.rpow_le_one (abs_nonneg _) habs hμ
      simpa [boxKernel_of_mem hmem] using hrpow
    · rw [boxKernel_of_notMem hmem, abs_zero, zero_mul]
      exact zero_le_one
  refine ⟨(kernelMomentFinite_iff_exists_bound boxKernel μ).2 ⟨1, hterm⟩, ?_⟩
  rw [discreteAbsMoment_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨u, rfl⟩
  exact bigVee_le fun k ↦ hterm u.1 u.2 k

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  have hlog2 : Real.log 2 < 2 - 1 :=
    Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
  exact (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)).1 (by linarith)

/-- Counterexample 1a: on `[3/2, 2]` with `w = 1`, `paperIndexSet (3 / 2) 2 1` is empty, so the
supremum over `paperIndexSet (3 / 2) 2 1` is `0 < 1 = η`. -/
theorem erratum_lemma2_3_empty :
    (0 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) ≤ 2 ∧ (0 : ℝ) < 1 ∧
      IsKernelBoundedMeasurable boxKernel ∧ KernelLowerBound boxKernel 1 ∧
      (∀ μ ≥ 0, KernelMomentFinite boxKernel μ) ∧
      paperIndexSet (3 / 2) 2 1 = ∅ ∧
      bigVeeOn (paperIndexSet (3 / 2) 2 1)
        (fun k ↦ |boxKernel (Real.exp (-(k : ℝ)) * (3 / 2 : ℝ) ^ (1 : ℝ))|) < 1 := by
  have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)).2 two_lt_exp_one
  have hlog32_le : Real.log (3 / 2) ≤ 1 :=
    (Real.log_le_log (by norm_num) (by norm_num)).trans hlog2_lt.le
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hceil : ⌈(1 : ℝ) * Real.log (3 / 2)⌉ = 1 :=
    Int.ceil_eq_iff.2 ⟨by simpa using hlog32_pos, by simpa using hlog32_le⟩
  have hfloor : ⌊(1 : ℝ) * Real.log 2⌋ = 0 :=
    Int.floor_eq_iff.2 ⟨by simpa using hlog2_nn, by simpa using hlog2_lt⟩
  have hempty : paperIndexSet (3 / 2) 2 1 = ∅ := by
    ext k
    simp only [paperIndexSet_def, Set.mem_ofPred_eq, hceil, hfloor, Set.mem_empty_iff_false,
      iff_false]
    omega
  refine ⟨by norm_num, by norm_num, one_pos, isKernelBoundedMeasurable_boxKernel,
    kernelLowerBound_boxKernel, fun _ hμ ↦ (discreteAbsMoment_boxKernel_le_one hμ).1,
    hempty, ?_⟩
  rw [hempty, bigVeeOn_empty]
  exact one_pos

/-- Counterexample 1b: on `[3/2, e]` with `w = 1` and `x = 3/2`, `paperIndexSet = {1}` misses
the witness `k = 0`, giving `bigVeeOn = 0 < 1 = η`. -/
theorem erratum_lemma2_3_miss :
    (3 / 2 : ℝ) ∈ Set.Icc (3 / 2 : ℝ) (Real.exp 1) ∧
      paperIndexSet (3 / 2) (Real.exp 1) 1 = {1} ∧
      bigVeeOn (paperIndexSet (3 / 2) (Real.exp 1) 1)
        (fun k ↦ |boxKernel (Real.exp (-(k : ℝ)) * (3 / 2 : ℝ) ^ (1 : ℝ))|) < 1 := by
  have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)).2 two_lt_exp_one
  have hlog32_le : Real.log (3 / 2) ≤ 1 :=
    (Real.log_le_log (by norm_num) (by norm_num)).trans hlog2_lt.le
  have hceil : ⌈(1 : ℝ) * Real.log (3 / 2)⌉ = 1 :=
    Int.ceil_eq_iff.2 ⟨by simpa using hlog32_pos, by simpa using hlog32_le⟩
  have hfloor : ⌊(1 : ℝ) * Real.log (Real.exp 1)⌋ = 1 := by
    rw [one_mul, Real.log_exp]
    exact Int.floor_one
  have hset : paperIndexSet (3 / 2) (Real.exp 1) 1 = {1} := by
    ext k
    simp only [paperIndexSet_def, Set.mem_ofPred_eq, hceil, hfloor, Set.mem_singleton_iff]
    omega
  have hlt1 : Real.exp (-(1 : ℝ)) * (3 / 2 : ℝ) ^ (1 : ℝ) < 1 := by
    rw [Real.rpow_one, Real.exp_neg, inv_mul_lt_one₀ (Real.exp_pos 1)]
    exact lt_trans (by norm_num) two_lt_exp_one
  have hmem : (3 / 2 : ℝ) ∈ Set.Icc (3 / 2 : ℝ) (Real.exp 1) :=
    ⟨le_rfl, le_trans (by norm_num) two_lt_exp_one.le⟩
  refine ⟨hmem, hset, ?_⟩
  rw [hset]
  have hsup :
      bigVeeOn {1} (fun k : ℤ ↦
        |boxKernel (Real.exp (-(k : ℝ)) * (3 / 2 : ℝ) ^ (1 : ℝ))|) = 0 := by
    rw [bigVeeOn_def, Set.image_singleton, csSup_singleton]
    have hnot :
        Real.exp (-((1 : ℤ) : ℝ)) * (3 / 2 : ℝ) ^ (1 : ℝ) ∉ Set.Icc (1 : ℝ) (Real.exp 1) := by
      intro h
      simp only [Int.cast_one] at h
      exact hlt1.not_ge h.1
    rw [boxKernel_of_notMem hnot, abs_zero]
  rw [hsup]
  exact one_pos

/-! ### Erratum 2: Operator norm bound `1 / η ^ 2` fails for `η > 1` -/

/-- Scaled indicator kernel `10 * boxKernel` with lower bound `η = 10 > 1`. -/
@[expose] noncomputable def scaledBoxKernel (x : ℝ) : ℝ :=
  10 * boxKernel x

/-- Pointwise evaluation of `scaledBoxKernel`. -/
@[simp, grind =]
theorem scaledBoxKernel_apply (x : ℝ) : scaledBoxKernel x = 10 * boxKernel x :=
  rfl

/-- `scaledBoxKernel` is a bounded measurable kernel with `KernelLowerBound scaledBoxKernel 10`
and `discreteAbsMoment scaledBoxKernel μ ≤ 10` for all `μ ≥ 0`. -/
theorem scaledBoxKernel_props {μ : ℝ} (hμ : 0 ≤ μ) :
    IsKernelBoundedMeasurable scaledBoxKernel ∧
      KernelLowerBound scaledBoxKernel 10 ∧
      KernelMomentFinite scaledBoxKernel μ ∧
      discreteAbsMoment scaledBoxKernel μ ≤ 10 := by
  have hbm : IsKernelBoundedMeasurable scaledBoxKernel :=
    ⟨isBoundedOnIoi_boxKernel.const_mul 10,
      measurable_const.mul ((measurable_const.indicator measurableSet_Icc).comp
        measurable_subtype_coe)⟩
  have hlow : KernelLowerBound scaledBoxKernel 10 :=
    ⟨by norm_num, fun x hx ↦ by rw [scaledBoxKernel_apply, boxKernel_of_mem hx, mul_one]⟩
  have hbox := discreteAbsMoment_boxKernel_le_one hμ
  have hfin : KernelMomentFinite scaledBoxKernel μ := by
    rw [kernelMomentFinite_iff_exists_bound]
    rcases (kernelMomentFinite_iff_exists_bound boxKernel μ).1 hbox.1 with ⟨C, hC⟩
    refine ⟨10 * C, fun u hu k ↦ ?_⟩
    rw [scaledBoxKernel_apply, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC u hu k) (by norm_num)
  have hmom : discreteAbsMoment scaledBoxKernel μ ≤ 10 := by
    rw [discreteAbsMoment_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨u, rfl⟩
    refine bigVee_le fun k ↦ ?_
    rw [scaledBoxKernel_apply, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), mul_assoc]
    calc
      10 * (|boxKernel (Real.exp (-(k : ℝ)) * (u : ℝ))| * |(k : ℝ) - Real.log (u : ℝ)| ^ μ)
        ≤ 10 * discreteAbsMoment boxKernel μ :=
          mul_le_mul_of_nonneg_left (hbox.1.term_le_discreteAbsMoment u.2 k) (by norm_num)
      _ ≤ 10 * 1 := mul_le_mul_of_nonneg_left hbox.2 (by norm_num)
      _ = 10 := mul_one 10
  exact ⟨hbm, hlow, hfin, hmom⟩

/-- Counterexample to the `1 / η ^ 2` operator norm bound: for `scaledBoxKernel` (`η = 10`) and
`f = fun _ ↦ 1` (`weightedNorm f = 1`), `weightedNorm (maxProductOp scaledBoxKernel 1 f) = 1`,
while `(1 / 10 ^ 2) * (m₀ + 2 * m₁ + m₂) ≤ 2 / 5 < 1`. -/
theorem erratum_theorem3_2_inv_sq_fails :
    let f : ℝ → ℝ := fun _ ↦ 1
    IsKernelBoundedMeasurable scaledBoxKernel ∧
      KernelLowerBound scaledBoxKernel 10 ∧
      KernelMomentFinite scaledBoxKernel 2 ∧
      IsWeightedLogUCNonneg f ∧
      weightedNorm f = 1 ∧
      weightedNorm (maxProductOp scaledBoxKernel 1 f) = 1 ∧
      (1 / (10 : ℝ) ^ 2) *
          (discreteAbsMoment scaledBoxKernel 0 + (2 / 1) * discreteAbsMoment scaledBoxKernel 1 +
            (1 / (1 : ℝ) ^ 2) * discreteAbsMoment scaledBoxKernel 2) *
          weightedNorm f <
        weightedNorm (maxProductOp scaledBoxKernel 1 f) := by
  intro f
  have hp0 := scaledBoxKernel_props (μ := 0) (by norm_num)
  have hp1 := scaledBoxKernel_props (μ := 1) (by norm_num)
  have hp2 := scaledBoxKernel_props (μ := 2) (by norm_num)
  have hf_uc : IsWeightedLogUCNonneg f := isWeightedLogUCNonneg_const zero_le_one
  have hf_norm : weightedNorm f = 1 := by
    refine le_antisymm (weightedNorm_le fun x _ ↦ ?_) ?_
    · simpa [f] using omegaBar_le_one x
    · have h := hf_uc.1.isWeightedBounded.omegaBar_mul_abs_le_weightedNorm one_pos
      simpa [f] using h
  have hMG_eq : ∀ x > 0, maxProductOp scaledBoxKernel 1 f x = 1 :=
    fun _ hx ↦ maxProductOp_one 1 hx hp2.2.1 hp2.1.1
  have hMG_norm : weightedNorm (maxProductOp scaledBoxKernel 1 f) = 1 := by
    have hfun : (fun x : Set.Ioi (0 : ℝ) ↦
          omegaBar (x : ℝ) * |maxProductOp scaledBoxKernel 1 f (x : ℝ)|) =
        fun x : Set.Ioi (0 : ℝ) ↦ omegaBar (x : ℝ) * |f (x : ℝ)| := by
      ext x
      rw [hMG_eq (x : ℝ) x.2]
    rw [weightedNorm_def, hfun, ← weightedNorm_def, hf_norm]
  refine ⟨hp2.1, hp2.2.1, hp2.2.2.1, hf_uc, hf_norm, hMG_norm, ?_⟩
  rw [hf_norm, hMG_norm, mul_one]
  linarith [hp0.2.2.2, hp1.2.2.2, hp2.2.2.2]

/-! ### Erratum 3: Missing `1 ≤ w` and algebraic moments in the quantitative rate -/

/-- Counterexample showing `1 ≤ w` cannot be omitted from the `64 * Ω(f, 1 / w)` rate: for
`χ = boxKernel`, `f = psiWeight ∈ IsWeightedLogUCNonneg`, and `w = 1 / 100`, the weighted error
is at least `10000`, while `64 * Ω(psiWeight, 100) * (m₀ + m₅) ≤ 384`. -/
theorem erratum_theorem3_4_small_w_fails :
    IsKernelBoundedMeasurable boxKernel ∧ KernelLowerBound boxKernel 1 ∧
      KernelMomentFinite boxKernel 5 ∧ IsWeightedLogUCNonneg psiWeight ∧
      (0 : ℝ) < 1 / 100 ∧
      (64 * weightedLogModulus psiWeight (1 / (1 / 100 : ℝ)) / 1) *
          (discreteAbsMoment boxKernel 0 + discreteAbsMoment boxKernel 5) <
        weightedNorm (fun x ↦ maxProductOp boxKernel (1 / 100) psiWeight x - psiWeight x) := by
  have hbox0 := discreteAbsMoment_boxKernel_le_one (μ := 0) (by norm_num)
  have hbox5 := discreteAbsMoment_boxKernel_le_one (μ := 5) (by norm_num)
  have hbox2 := discreteAbsMoment_boxKernel_le_one (μ := 2) (by norm_num)
  have hw_pos : (0 : ℝ) < 1 / 100 := by norm_num
  have hden :
      bigVee (fun k : ℤ ↦ boxKernel (Real.exp (-(k : ℝ)) * (1 : ℝ) ^ (1 / 100 : ℝ))) = 1 := by
    refine le_antisymm (bigVee_le fun k ↦ ?_) ?_
    · by_cases hmem :
          Real.exp (-(k : ℝ)) * (1 : ℝ) ^ (1 / 100 : ℝ) ∈ Set.Icc (1 : ℝ) (Real.exp 1)
      · rw [boxKernel_of_mem hmem]
      · rw [boxKernel_of_notMem hmem]; exact zero_le_one
    · simpa using le_bigVee_of_kernelLowerBound (1 / 100) one_pos
        kernelLowerBound_boxKernel isBoundedOnIoi_boxKernel
  have hBnum : BddAbove (Set.range fun k : ℤ ↦
      boxKernel (Real.exp (-(k : ℝ)) * (1 : ℝ) ^ (1 / 100 : ℝ)) *
        psiWeight (Real.exp ((k : ℝ) / (1 / 100 : ℝ)))) :=
    bddAbove_maxProductOp_num isBoundedOnIoi_boxKernel hbox2.1
      isWeightedLogUC_psiWeight.isWeightedBounded hw_pos one_pos
  have hk_neg1 :
      10001 ≤ maxProductOp boxKernel (1 / 100) psiWeight 1 := by
    rw [maxProductOp_def, hden, div_one]
    have hmem :
        Real.exp (-((-1 : ℤ) : ℝ)) * (1 : ℝ) ^ (1 / 100 : ℝ) ∈ Set.Icc (1 : ℝ) (Real.exp 1) := by
      simp
    have hval :
        boxKernel (Real.exp (-((-1 : ℤ) : ℝ)) * (1 : ℝ) ^ (1 / 100 : ℝ)) *
            psiWeight (Real.exp (((-1 : ℤ) : ℝ) / (1 / 100 : ℝ))) = 10001 := by
      rw [boxKernel_of_mem hmem, one_mul, psiWeight_apply, Real.log_exp]
      norm_num
    exact hval ▸ le_bigVee hBnum (-1)
  have hdiff_bdd :
      IsWeightedBounded (fun x ↦ maxProductOp boxKernel (1 / 100) psiWeight x - psiWeight x) :=
    (maxProductOp_isWeightedBounded isBoundedOnIoi_boxKernel hbox2.1 kernelLowerBound_boxKernel
      isWeightedLogUC_psiWeight.isWeightedBounded hw_pos).sub
      isWeightedLogUC_psiWeight.isWeightedBounded
  have hwn_ge :
      10000 ≤
        weightedNorm (fun x ↦ maxProductOp boxKernel (1 / 100) psiWeight x - psiWeight x) := by
    have h1 := hdiff_bdd.omegaBar_mul_abs_le_weightedNorm one_pos
    have h10000 :
        10000 ≤
          omegaBar 1 * |maxProductOp boxKernel (1 / 100) psiWeight 1 - psiWeight 1| := by
      have hpsi1 : psiWeight 1 = 1 := psiWeight_one
      have hω1 : omegaBar 1 = 1 := omegaBar_one
      rw [hω1, one_mul, hpsi1, abs_of_nonneg (by linarith)]
      linarith
    exact h10000.trans h1
  have hΩ_le : weightedLogModulus psiWeight (1 / (1 / 100 : ℝ)) ≤ 3 := by
    simpa [weightedNorm_psiWeight] using
      weightedLogModulus_le_three_mul_weightedNorm isWeightedLogUC_psiWeight.isWeightedBounded
        (1 / (1 / 100 : ℝ))
  have hrhs_le :
      (64 * weightedLogModulus psiWeight (1 / (1 / 100 : ℝ)) / 1) *
          (discreteAbsMoment boxKernel 0 + discreteAbsMoment boxKernel 5) ≤ 384 := by
    have hΩ_nn : 0 ≤ weightedLogModulus psiWeight (1 / (1 / 100 : ℝ)) :=
      weightedLogModulus_nonneg _ _
    have hm0_nn : 0 ≤ discreteAbsMoment boxKernel 0 := discreteAbsMoment_nonneg _ _
    have hm5_nn : 0 ≤ discreteAbsMoment boxKernel 5 := discreteAbsMoment_nonneg _ _
    nlinarith [hbox0.2, hbox5.2]
  refine ⟨isKernelBoundedMeasurable_boxKernel, kernelLowerBound_boxKernel, hbox5.1,
    isWeightedLogUCNonneg_psiWeight, hw_pos, ?_⟩
  linarith

/-- Two-bump kernel `1_{[1, e]} + 1_{[e^{100}, e^{101}]}` satisfying `(χ₁)` for `μ = 5` and `(χ₂)`
with `η = 1`, while having `algebraicMoment _ 0 u = 1` and `algebraicMoment _ 5 u = 0` for all
`u > 0`. -/
@[expose] noncomputable def twoBumpKernel : ℝ → ℝ :=
  Set.indicator (Set.Icc (1 : ℝ) (Real.exp 1) ∪ Set.Icc (Real.exp 100) (Real.exp 101))
    (fun _ ↦ 1)

/-- Definitional unfolding of `twoBumpKernel`. -/
theorem twoBumpKernel_def :
    twoBumpKernel =
      Set.indicator (Set.Icc (1 : ℝ) (Real.exp 1) ∪ Set.Icc (Real.exp 100) (Real.exp 101))
        (fun _ ↦ 1) :=
  rfl

/-- Pointwise evaluation of `twoBumpKernel` on its support. -/
@[simp]
theorem twoBumpKernel_of_mem {x : ℝ}
    (hx : x ∈ Set.Icc (1 : ℝ) (Real.exp 1) ∪ Set.Icc (Real.exp 100) (Real.exp 101)) :
    twoBumpKernel x = 1 :=
  Set.indicator_of_mem hx _

/-- Pointwise evaluation of `twoBumpKernel` off its support. -/
@[simp]
theorem twoBumpKernel_of_notMem {x : ℝ}
    (hx : x ∉ Set.Icc (1 : ℝ) (Real.exp 1) ∪ Set.Icc (Real.exp 100) (Real.exp 101)) :
    twoBumpKernel x = 0 :=
  Set.indicator_of_notMem hx _

/-- `twoBumpKernel` satisfies `(χ₁)` (`μ = 5`), `(χ₂)` (`η = 1`), and has constant algebraic
moments `M₀ = 1`, `M₅ = 0` for all `u > 0`. -/
theorem twoBumpKernel_props :
    IsKernelBoundedMeasurable twoBumpKernel ∧
      KernelLowerBound twoBumpKernel 1 ∧
      KernelMomentFinite twoBumpKernel 5 ∧
      (∀ u > 0, algebraicMoment twoBumpKernel 0 u = 1) ∧
      (∀ u > 0, algebraicMoment twoBumpKernel 5 u = 0) := by
  have hbdd : IsBoundedOnIoi twoBumpKernel := by
    refine ⟨1, fun x _ ↦ ?_⟩
    by_cases h : x ∈ Set.Icc (1 : ℝ) (Real.exp 1) ∪ Set.Icc (Real.exp 100) (Real.exp 101)
    · rw [twoBumpKernel_of_mem h, abs_one]
    · rw [twoBumpKernel_of_notMem h, abs_zero]; exact zero_le_one
  have hmeas : IsKernelBoundedMeasurable twoBumpKernel :=
    ⟨hbdd, ((measurable_const.indicator (measurableSet_Icc.union measurableSet_Icc)).comp
      measurable_subtype_coe)⟩
  have hlow : KernelLowerBound twoBumpKernel 1 :=
    ⟨one_pos, fun x hx ↦ by rw [twoBumpKernel_of_mem (Or.inl hx)]⟩
  have hlog_bounds : ∀ {u : ℝ}, 0 < u → ∀ k : ℤ,
      Real.exp (-(k : ℝ)) * u ∈
          Set.Icc (1 : ℝ) (Real.exp 1) ∪ Set.Icc (Real.exp 100) (Real.exp 101) →
        (k : ℝ) - Real.log u ≤ 0 ∧ -101 ≤ (k : ℝ) - Real.log u := by
    intro u hu k hmem
    have hpos : 0 < Real.exp (-(k : ℝ)) * u := mul_pos (Real.exp_pos _) hu
    rcases hmem with h1 | h2
    · have ha : (0 : ℝ) ≤ -(k : ℝ) + Real.log u := by
        have h := Real.log_le_log one_pos h1.1
        rwa [Real.log_one, Real.log_mul (Real.exp_pos _).ne' hu.ne', Real.log_exp] at h
      have hb : -(k : ℝ) + Real.log u ≤ 1 := by
        have h := Real.log_le_log hpos h1.2
        rwa [Real.log_exp, Real.log_mul (Real.exp_pos _).ne' hu.ne', Real.log_exp] at h
      exact ⟨by linarith, by linarith⟩
    · have ha : (100 : ℝ) ≤ -(k : ℝ) + Real.log u := by
        have h := Real.log_le_log (Real.exp_pos 100) h2.1
        rwa [Real.log_exp, Real.log_mul (Real.exp_pos _).ne' hu.ne', Real.log_exp] at h
      have hb : -(k : ℝ) + Real.log u ≤ 101 := by
        have h := Real.log_le_log hpos h2.2
        rwa [Real.log_exp, Real.log_mul (Real.exp_pos _).ne' hu.ne', Real.log_exp] at h
      exact ⟨by linarith, by linarith⟩
  have hfin5 : KernelMomentFinite twoBumpKernel 5 := by
    rw [kernelMomentFinite_iff_exists_bound]
    refine ⟨101 ^ 5, fun u hu k ↦ ?_⟩
    by_cases hmem : Real.exp (-(k : ℝ)) * u ∈
        Set.Icc (1 : ℝ) (Real.exp 1) ∪ Set.Icc (Real.exp 100) (Real.exp 101)
    · obtain ⟨hhi, hlo⟩ := hlog_bounds hu k hmem
      have habs : |(k : ℝ) - Real.log u| ≤ 101 := abs_le.2 ⟨hlo, by linarith⟩
      rw [twoBumpKernel_of_mem hmem, abs_one, one_mul,
        show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 5
    · rw [twoBumpKernel_of_notMem hmem, abs_zero, zero_mul]
      positivity
  have hM0 : ∀ u > 0, algebraicMoment twoBumpKernel 0 u = 1 := by
    intro u hu
    rw [algebraicMoment_apply]
    refine le_antisymm (bigVee_le fun k ↦ ?_) ?_
    · by_cases hmem : Real.exp (-(k : ℝ)) * u ∈
          Set.Icc (1 : ℝ) (Real.exp 1) ∪ Set.Icc (Real.exp 100) (Real.exp 101)
      · rw [twoBumpKernel_of_mem hmem, pow_zero, mul_one]
      · rw [twoBumpKernel_of_notMem hmem, zero_mul]; exact zero_le_one
    · have hsub : bigVee (fun k : ℤ ↦ twoBumpKernel (Real.exp (-(k : ℝ)) * u)) ≥ 1 :=
        le_bigVee_of_kernelLowerBound 1 hu hlow hbdd |> fun h ↦ by simpa using h
      simpa using hsub
  have hM5 : ∀ u > 0, algebraicMoment twoBumpKernel 5 u = 0 := by
    intro u hu
    rw [algebraicMoment_apply]
    have hle0 : bigVee (fun k : ℤ ↦
        twoBumpKernel (Real.exp (-(k : ℝ)) * u) * ((k : ℝ) - Real.log u) ^ 5) ≤ 0 := by
      refine bigVee_le fun k ↦ ?_
      by_cases hmem : Real.exp (-(k : ℝ)) * u ∈
          Set.Icc (1 : ℝ) (Real.exp 1) ∪ Set.Icc (Real.exp 100) (Real.exp 101)
      · obtain ⟨hhi, _⟩ := hlog_bounds hu k hmem
        rw [twoBumpKernel_of_mem hmem, one_mul]
        exact Odd.pow_nonpos (by decide : Odd 5) hhi
      · rw [twoBumpKernel_of_notMem hmem, zero_mul]
    have hge0 : 0 ≤ bigVee (fun k : ℤ ↦
        twoBumpKernel (Real.exp (-(k : ℝ)) * u) * ((k : ℝ) - Real.log u) ^ 5) := by
      let k₁ : ℤ := ⌈Real.log u⌉ + 1
      have hk1 : (0 : ℝ) < (k₁ : ℝ) - Real.log u := by
        have h := Int.le_ceil (Real.log u)
        dsimp only [k₁]
        push_cast
        linarith
      have hk1_lt : Real.exp (-(k₁ : ℝ)) * u < 1 := by
        rw [← Real.log_lt_log_iff (mul_pos (Real.exp_pos _) hu) one_pos,
          Real.log_one, Real.log_mul (Real.exp_pos _).ne' hu.ne', Real.log_exp]
        linarith
      have hnot : Real.exp (-(k₁ : ℝ)) * u ∉
          Set.Icc (1 : ℝ) (Real.exp 1) ∪ Set.Icc (Real.exp 100) (Real.exp 101) := by
        rintro (h1 | h2)
        · exact hk1_lt.not_ge h1.1
        · have hexp100 : (1 : ℝ) ≤ Real.exp 100 := Real.one_le_exp (by norm_num)
          exact hk1_lt.not_ge (hexp100.trans h2.1)
      have hB : BddAbove (Set.range fun k : ℤ ↦
          twoBumpKernel (Real.exp (-(k : ℝ)) * u) * ((k : ℝ) - Real.log u) ^ 5) :=
        ⟨0, by
          rintro _ ⟨k, rfl⟩
          dsimp only
          by_cases hmem : Real.exp (-(k : ℝ)) * u ∈
              Set.Icc (1 : ℝ) (Real.exp 1) ∪ Set.Icc (Real.exp 100) (Real.exp 101)
          · obtain ⟨hhi, _⟩ := hlog_bounds hu k hmem
            rw [twoBumpKernel_of_mem hmem, one_mul]
            exact Odd.pow_nonpos (by decide : Odd 5) hhi
          · rw [twoBumpKernel_of_notMem hmem, zero_mul]⟩
      have hterm := le_bigVee hB k₁
      rw [twoBumpKernel_of_notMem hnot, zero_mul] at hterm
      exact hterm
    exact le_antisymm hle0 hge0
  exact ⟨hmeas, hlow, hfin5, hM0, hM5⟩

/-- Counterexample showing algebraic moments `M₀ + M₅` cannot replace `m₀ + m₅` even when
`w = 1` and `χ ≥ 0`: for `twoBumpKernel` and `psiWeight`, `64 * Ω(psiWeight, 1) * (M₀ + M₅) ≤ 192`
while `weightedNorm (maxProductOp twoBumpKernel 1 psiWeight - psiWeight) ≥ 10000`. -/
theorem erratum_theorem3_4_alg_moments_fail :
    IsKernelBoundedMeasurable twoBumpKernel ∧ KernelLowerBound twoBumpKernel 1 ∧
      KernelMomentFinite twoBumpKernel 5 ∧ IsWeightedLogUCNonneg psiWeight ∧
      (1 : ℝ) ≤ 1 ∧
      (∀ u > 0, algebraicMoment twoBumpKernel 0 u = 1) ∧
      (∀ u > 0, algebraicMoment twoBumpKernel 5 u = 0) ∧
      (64 * weightedLogModulus psiWeight (1 / 1) / 1) *
          (algebraicMoment twoBumpKernel 0 1 + algebraicMoment twoBumpKernel 5 1) <
        weightedNorm (fun x ↦ maxProductOp twoBumpKernel 1 psiWeight x - psiWeight x) := by
  obtain ⟨hmeas, hlow, hfin5, hM0, hM5⟩ := twoBumpKernel_props
  have hfin2 : KernelMomentFinite twoBumpKernel 2 :=
    kernelMomentFinite_of_le hmeas.1 hfin5 (by norm_num) (by norm_num)
  have hden : bigVee (fun k : ℤ ↦ twoBumpKernel (Real.exp (-(k : ℝ)) * (1 : ℝ) ^ (1 : ℝ))) = 1 :=
    by simpa [algebraicMoment_apply] using hM0 1 one_pos
  have hBnum : BddAbove (Set.range fun k : ℤ ↦
      twoBumpKernel (Real.exp (-(k : ℝ)) * (1 : ℝ) ^ (1 : ℝ)) *
        psiWeight (Real.exp ((k : ℝ) / 1))) :=
    bddAbove_maxProductOp_num hmeas.1 hfin2 isWeightedLogUC_psiWeight.isWeightedBounded
      one_pos one_pos
  have hk100 : 10001 ≤ maxProductOp twoBumpKernel 1 psiWeight 1 := by
    rw [maxProductOp_def, hden, div_one]
    have hmem : Real.exp (-((-100 : ℤ) : ℝ)) * (1 : ℝ) ^ (1 : ℝ) ∈
        Set.Icc (1 : ℝ) (Real.exp 1) ∪ Set.Icc (Real.exp 100) (Real.exp 101) :=
      Or.inr ⟨by norm_num [Real.exp_le_exp], by norm_num [Real.exp_le_exp]⟩
    have hval :
        twoBumpKernel (Real.exp (-((-100 : ℤ) : ℝ)) * (1 : ℝ) ^ (1 : ℝ)) *
            psiWeight (Real.exp (((-100 : ℤ) : ℝ) / 1)) = 10001 := by
      rw [twoBumpKernel_of_mem hmem, one_mul, psiWeight_apply, Real.log_exp]
      norm_num
    exact hval ▸ le_bigVee hBnum (-100)
  have hdiff_bdd :
      IsWeightedBounded (fun x ↦ maxProductOp twoBumpKernel 1 psiWeight x - psiWeight x) :=
    (maxProductOp_isWeightedBounded hmeas.1 hfin2 hlow
      isWeightedLogUC_psiWeight.isWeightedBounded one_pos).sub
      isWeightedLogUC_psiWeight.isWeightedBounded
  have hwn_ge :
      10000 ≤ weightedNorm (fun x ↦ maxProductOp twoBumpKernel 1 psiWeight x - psiWeight x) := by
    have h1 := hdiff_bdd.omegaBar_mul_abs_le_weightedNorm one_pos
    have h10000 :
        10000 ≤ omegaBar 1 * |maxProductOp twoBumpKernel 1 psiWeight 1 - psiWeight 1| := by
      rw [omegaBar_one, one_mul, psiWeight_one, abs_of_nonneg (by linarith)]
      linarith
    exact h10000.trans h1
  have hΩ_le : weightedLogModulus psiWeight (1 / 1) ≤ 3 := by
    simpa [weightedNorm_psiWeight] using
      weightedLogModulus_le_three_mul_weightedNorm
        isWeightedLogUC_psiWeight.isWeightedBounded (1 / 1)
  have hrhs_le :
      (64 * weightedLogModulus psiWeight (1 / 1) / 1) *
          (algebraicMoment twoBumpKernel 0 1 + algebraicMoment twoBumpKernel 5 1) ≤ 192 := by
    rw [hM0 1 one_pos, hM5 1 one_pos]
    have hΩ_nn : 0 ≤ weightedLogModulus psiWeight (1 / 1) := weightedLogModulus_nonneg _ _
    linarith
  refine ⟨hmeas, hlow, hfin5, isWeightedLogUCNonneg_psiWeight, le_rfl, hM0, hM5, ?_⟩
  linarith

end Papers.arxiv_2409_14884
