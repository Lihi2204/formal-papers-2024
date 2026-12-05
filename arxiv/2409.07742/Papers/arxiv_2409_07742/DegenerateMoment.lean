module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "A probabilistic
   proof of a recurrence relation for sums of values of degenerate falling factorials",
   arXiv:2409.07742 (v1), https://arxiv.org/abs/2409.07742v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Tail-Sum Formula for Degenerate Moments of Nonnegative Integer Random Variables

Formalization of the probabilistic tail-sum representation of the $k$-th degenerate moment
$E[(X)_{k,\lambda}]$ (Equation `(21)`, Theorem 3.1) and its finite-support specialization
(Equation `(22)`) from Section 3 of Kim and Kim (`arXiv:2409.07742v1`).

## Main declarations

- `Papers.arxiv_2409_07742.hasSum_degenerateMoment`: Theorem 3.1 in convergent `HasSum` form:
  for any nonnegative integer-valued measurable random variable $X$ with integrable $k$-th
  degenerate falling factorial ($k \ge 1$), the tail series
  $\sum_{x=0}^{\infty} ((x + 1)_{k,\lambda} - (x)_{k,\lambda}) P\{X > x\}$ converges to
  $E[(X)_{k,\lambda}]$.
- `Papers.arxiv_2409_07742.integral_degenerateDescFactorial_eq_tsum`: Theorem 3.1 in `tsum`
  equation form.
- `Papers.arxiv_2409_07742.integrable_degenerateDescFactorial_iff_summable_tail`: equivalence
  between integrability of $(X)_{k,\lambda}$ and summability of the tail series.
- `Papers.arxiv_2409_07742.sum_degenerateDescFactorial_mul_prob_eq_sum_tail`,
  `Papers.arxiv_2409_07742.sum_degenerateDescFactorial_mul_prob_eq_double_sum`: Equation `(22)`
  for random variables supported almost surely in $\{0, 1, \dots, n\}$.

## Source correspondence

Source: `main.tex` (`arXiv:2409.07742v1`, Section 3):

- Eq. `(21)` (`\label{21}`, lines 224–232) and Theorem 3.1 (lines 234–239):
  `hasSum_degenerateDescFactorial_mul_measureReal`,
  `sum_range_diff_mul_measureReal_gt`, `hasSum_degenerateMoment`,
  `integral_degenerateDescFactorial_eq_tsum`,
  `integrable_degenerateDescFactorial_iff_summable_tail`.
- Eq. `(22)` (`\label{22}`, lines 240–245): `integrable_degenerateDescFactorial_of_ae_le`,
  `sum_degenerateDescFactorial_mul_prob_eq_sum_tail`,
  `sum_degenerateDescFactorial_mul_prob_eq_double_sum`.

## Formalization Notes

None on theorem statements; see `README.md#formalization-notes` for a minor typographical
omission in the intermediate display of Equation `(21)` (line 229) and the standard integrability
standing condition for real-valued expectation.
-/

public section

namespace Papers.arxiv_2409_07742

open Finset MeasureTheory
open scoped Topology ENNReal

section PureHelpers

private lemma iUnion_fiber_eq_univ {Ω : Type*} (X : Ω → ℕ) :
    (⋃ x : ℕ, X ⁻¹' ({x} : Set ℕ)) = Set.univ := by
  ext ω
  simp

private lemma pairwise_disjoint_fiber {Ω : Type*} (X : Ω → ℕ) :
    Pairwise (Function.onFun Disjoint fun x : ℕ ↦ X ⁻¹' ({x} : Set ℕ)) := by
  intro x y hxy
  rw [Function.onFun, Set.disjoint_left]
  intro ω hx hy
  exact hxy (hx.symm.trans hy)

private lemma degenerateDescFactorial_nonneg_of_le (lam : ℝ) (k : ℕ) {x : ℕ}
    (hx : (k : ℝ) * max lam 0 ≤ (x : ℝ)) :
    0 ≤ degenerateDescFactorial lam (x : ℝ) k := by
  rw [degenerateDescFactorial_def]
  refine Finset.prod_nonneg fun j hj ↦ ?_
  have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_range.mp hj)
  have hjl : (j : ℝ) * lam ≤ (k : ℝ) * max lam 0 := by
    calc (j : ℝ) * lam ≤ (j : ℝ) * max lam 0 :=
          mul_le_mul_of_nonneg_left (le_max_left lam 0) (Nat.cast_nonneg j)
      _ ≤ (k : ℝ) * max lam 0 := mul_le_mul_of_nonneg_right hjk (le_max_right lam 0)
  linarith

private lemma degenerateDescFactorial_mono_of_le (lam : ℝ) (k : ℕ) {x y : ℕ}
    (hx : (k : ℝ) * max lam 0 ≤ (x : ℝ)) (hxy : x ≤ y) :
    degenerateDescFactorial lam (x : ℝ) k ≤ degenerateDescFactorial lam (y : ℝ) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hxk : (k : ℝ) * max lam 0 ≤ (x : ℝ) := by
      have hk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      have hle := mul_le_mul_of_nonneg_right hk1 (le_max_right lam 0)
      linarith
    have hkl : (k : ℝ) * lam ≤ (x : ℝ) := by
      have h1 : (k : ℝ) * lam ≤ (k : ℝ) * max lam 0 :=
        mul_le_mul_of_nonneg_left (le_max_left lam 0) (Nat.cast_nonneg k)
      linarith
    have hxy' : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hxy
    rw [degenerateDescFactorial_succ, degenerateDescFactorial_succ]
    refine mul_le_mul (ih hxk) (by linarith) (by linarith) ?_
    exact degenerateDescFactorial_nonneg_of_le lam k (le_trans hxk hxy')

private lemma hasSum_of_tendsto_range_of_eventually_nonneg {a : ℕ → ℝ} {S : ℝ} {M : ℕ}
    (hnonneg : ∀ n, M ≤ n → 0 ≤ a n)
    (htend : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n) Filter.atTop (𝓝 S)) :
    HasSum a S := by
  have htail_nonneg : ∀ n : ℕ, 0 ≤ a (n + M) := fun n ↦ hnonneg (n + M) (Nat.le_add_left M n)
  have hshift : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + M), a n) Filter.atTop (𝓝 S) :=
    htend.comp (Filter.tendsto_add_atTop_nat M)
  have htail_tend : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a (n + M))
      Filter.atTop (𝓝 (S - ∑ n ∈ Finset.range M, a n)) := by
    have hsub := hshift.sub (tendsto_const_nhds (x := ∑ n ∈ Finset.range M, a n))
    refine hsub.congr fun N ↦ ?_
    rw [add_comm N M, Finset.sum_range_add]
    have hswap : ∑ x ∈ Finset.range N, a (M + x) = ∑ x ∈ Finset.range N, a (x + M) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [add_comm]
    rw [hswap]
    ring
  have htail_hasSum : HasSum (fun n : ℕ ↦ a (n + M)) (S - ∑ n ∈ Finset.range M, a n) :=
    (hasSum_iff_tendsto_nat_of_nonneg htail_nonneg _).mpr htail_tend
  have hfull := (hasSum_nat_add_iff M).mp htail_hasSum
  simpa only [sub_add_cancel] using hfull

private lemma measureReal_eq_zero_of_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ} {n : ℕ} (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n) {x : ℕ} (hx : n < x) :
    μ.real {ω | X ω = x} = 0 := by
  have hzero : μ {ω | X ω = x} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hsupp)
    simp only [Set.mem_ofPred_eq, not_le] at hω ⊢
    omega
  simp [Measure.real, hzero]

private lemma measureReal_gt_eq_zero_of_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ} {n : ℕ} (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n) {x : ℕ} (hx : n ≤ x) :
    μ.real {ω | x < X ω} = 0 := by
  have hzero : μ {ω | x < X ω} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hsupp)
    simp only [Set.mem_ofPred_eq, not_le] at hω ⊢
    omega
  simp [Measure.real, hzero]

end PureHelpers

section TailSumHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma measurableSet_preimage_nat {X : Ω → ℕ} (hX : Measurable X) (s : Set ℕ) :
    MeasurableSet (X ⁻¹' s) :=
  hX .of_discrete

/-- For any measurable $X : \Omega \to \mathbb{N}$ and any function $g : \mathbb{N} \to \mathbb{R}$
such that $g \circ X$ is integrable, the expectation $E[g(X)]$ is the sum of the series
$\sum_{x=0}^{\infty} g(x) P\{X = x\}$. -/
theorem hasSum_mul_measureReal_eq_integral {X : Ω → ℕ} (hX : Measurable X) {g : ℕ → ℝ}
    (hg : Integrable (fun ω ↦ g (X ω)) μ) :
    HasSum (fun x : ℕ ↦ g x * μ.real {ω | X ω = x}) (∫ ω, g (X ω) ∂μ) := by
  have hion := MeasureTheory.hasSum_integral_iUnion (μ := μ) (f := fun ω ↦ g (X ω))
    (fun x ↦ measurableSet_preimage_nat hX {x}) (pairwise_disjoint_fiber X)
    (by rw [iUnion_fiber_eq_univ]; exact hg.integrableOn)
  rw [iUnion_fiber_eq_univ, MeasureTheory.setIntegral_univ] at hion
  have hterm : (fun x : ℕ ↦ ∫ ω in X ⁻¹' ({x} : Set ℕ), g (X ω) ∂μ) =
      fun x : ℕ ↦ g x * μ.real {ω | X ω = x} := by
    ext x
    have hcongr : ∫ ω in X ⁻¹' ({x} : Set ℕ), g (X ω) ∂μ =
        ∫ _ in X ⁻¹' ({x} : Set ℕ), g x ∂μ := by
      refine MeasureTheory.setIntegral_congr_fun (measurableSet_preimage_nat hX {x}) ?_
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
      dsimp only
      rw [hω]
    rw [hcongr, MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
    rfl
  rwa [hterm] at hion

/-- Series representation of the $k$-th degenerate moment along point masses:
$E[(X)_{k,\lambda}] = \sum_{x=0}^{\infty} (x)_{k,\lambda} P\{X = x\}$. -/
theorem hasSum_degenerateDescFactorial_mul_measureReal {X : Ω → ℕ} (hX : Measurable X)
    (lam : ℝ) (k : ℕ)
    (hInt : Integrable (fun ω ↦ degenerateDescFactorial lam (X ω : ℝ) k) μ) :
    HasSum (fun x : ℕ ↦ degenerateDescFactorial lam (x : ℝ) k * μ.real {ω | X ω = x})
      (∫ ω, degenerateDescFactorial lam (X ω : ℝ) k ∂μ) :=
  hasSum_mul_measureReal_eq_integral hX hInt

variable [IsProbabilityMeasure μ]

/-- Step decomposition of the survival probability:
$P\{X > x\} = P\{X = x + 1\} + P\{X > x + 1\}$. -/
theorem measureReal_gt_eq_add_gt_succ {X : Ω → ℕ} (hX : Measurable X) (x : ℕ) :
    μ.real {ω | x < X ω} = μ.real {ω | X ω = x + 1} + μ.real {ω | x + 1 < X ω} := by
  have hunion : {ω | x < X ω} = {ω | X ω = x + 1} ∪ {ω | x + 1 < X ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    omega
  have hdisj : Disjoint {ω | X ω = x + 1} {ω | x + 1 < X ω} := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    omega
  rw [hunion]
  exact MeasureTheory.measureReal_union hdisj (measurableSet_preimage_nat hX (Set.Ioi (x + 1)))

private lemma measureReal_ge_eq_add_gt {X : Ω → ℕ} (hX : Measurable X) (N : ℕ) :
    μ.real {ω | N ≤ X ω} = μ.real {ω | X ω = N} + μ.real {ω | N < X ω} := by
  have hunion : {ω | N ≤ X ω} = {ω | X ω = N} ∪ {ω | N < X ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    omega
  have hdisj : Disjoint {ω | X ω = N} {ω | N < X ω} := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    omega
  rw [hunion]
  exact MeasureTheory.measureReal_union hdisj (measurableSet_preimage_nat hX (Set.Ioi N))

private lemma hasSum_measureReal_ge {X : Ω → ℕ} (hX : Measurable X) (N : ℕ) :
    HasSum (fun m : ℕ ↦ μ.real {ω | X ω = N + m}) (μ.real {ω | N ≤ X ω}) := by
  have hunion : {ω | N ≤ X ω} = ⋃ m : ℕ, X ⁻¹' ({N + m} : Set ℕ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨X ω - N, by omega⟩
    · rintro ⟨m, hm⟩
      omega
  have hdisj : Pairwise (Function.onFun Disjoint fun m : ℕ ↦ X ⁻¹' ({N + m} : Set ℕ)) := by
    intro m₁ m₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
    exact hne (by omega)
  have hmeas : μ {ω | N ≤ X ω} = ∑' m : ℕ, μ (X ⁻¹' ({N + m} : Set ℕ)) := by
    rw [hunion]
    exact MeasureTheory.measure_iUnion hdisj fun m ↦ measurableSet_preimage_nat hX {N + m}
  have hne : ∑' m : ℕ, μ (X ⁻¹' ({N + m} : Set ℕ)) ≠ ∞ := by
    rw [← hmeas]
    exact measure_ne_top μ _
  have htsum : (∑' m : ℕ, (μ (X ⁻¹' ({N + m} : Set ℕ))).toReal) = (μ {ω | N ≤ X ω}).toReal := by
    rw [← ENNReal.tsum_toReal_eq (fun m ↦ measure_ne_top μ _), ← hmeas]
  have hhs := ENNReal.hasSum_toReal hne
  rw [htsum] at hhs
  simpa [Measure.real, Set.preimage] using hhs

/-- Finite Abel summation-by-parts identity for a nonnegative integer-valued random variable $X$
and any sequence $g : \mathbb{N} \to \mathbb{R}$ with $g(0) = 0$:
$\sum_{x=0}^{N-1} (g(x + 1) - g(x)) P\{X > x\} = \sum_{x=0}^{N-1} g(x) P\{X = x\} +
g(N) P\{X \ge N\}$. -/
theorem sum_range_diff_mul_measureReal_gt {X : Ω → ℕ} (hX : Measurable X) (g : ℕ → ℝ)
    (hg0 : g 0 = 0) (N : ℕ) :
    ∑ x ∈ Finset.range N, (g (x + 1) - g x) * μ.real {ω | x < X ω} =
      (∑ x ∈ Finset.range N, g x * μ.real {ω | X ω = x}) +
        g N * μ.real {ω | N ≤ X ω} := by
  induction N with
  | zero =>
    simp [hg0]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, measureReal_ge_eq_add_gt (μ := μ) hX N]
    have hgt : {ω | N < X ω} = {ω | N + 1 ≤ X ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      omega
    rw [hgt]
    ring

end TailSumHelpers

/-! ### Theorem 3.1: Tail-sum formula for degenerate moments -/

section DegenerateMomentTheorem

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Tail-sum formula for the $k$-th degenerate moment of a nonnegative integer-valued random
variable (convergent `HasSum` form): for $k \ge 1$ and integrable $(X)_{k,\lambda}$,
the series $\sum_{x=0}^{\infty} ((x + 1)_{k,\lambda} - (x)_{k,\lambda}) P\{X > x\}$ converges
to $E[(X)_{k,\lambda}]$. -/
theorem hasSum_degenerateMoment {X : Ω → ℕ} (hX : Measurable X) (lam : ℝ) {k : ℕ}
    (hk : 1 ≤ k)
    (hInt : Integrable (fun ω ↦ degenerateDescFactorial lam (X ω : ℝ) k) μ) :
    HasSum
      (fun x : ℕ ↦
        (degenerateDescFactorial lam ((x : ℝ) + 1) k - degenerateDescFactorial lam (x : ℝ) k) *
          μ.real {ω | x < X ω})
      (∫ ω, degenerateDescFactorial lam (X ω : ℝ) k ∂μ) := by
  let f : ℕ → ℝ := fun x ↦ degenerateDescFactorial lam (x : ℝ) k
  have hf0 : f 0 = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [f]
  have hfiber : HasSum (fun x : ℕ ↦ f x * μ.real {ω | X ω = x}) (∫ ω, f (X ω) ∂μ) :=
    hasSum_degenerateDescFactorial_mul_measureReal hX lam k hInt
  let M : ℕ := Nat.ceil ((k : ℝ) * max lam 0)
  have hM : ∀ n : ℕ, M ≤ n → (k : ℝ) * max lam 0 ≤ (n : ℝ) := fun n hn ↦
    le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have htail_zero : Filter.Tendsto (fun N : ℕ ↦ f N * μ.real {ω | N ≤ X ω})
      Filter.atTop (𝓝 0) := by
    have hrem_tend : Filter.Tendsto
        (fun N : ℕ ↦ (∫ ω, f (X ω) ∂μ) - ∑ x ∈ Finset.range N, f x * μ.real {ω | X ω = x})
        Filter.atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∫ ω, f (X ω) ∂μ)).sub hfiber.tendsto_sum_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrem_tend ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop M] with N hN
      exact mul_nonneg (degenerateDescFactorial_nonneg_of_le lam k (hM N hN))
        MeasureTheory.measureReal_nonneg
    · filter_upwards [Filter.eventually_ge_atTop M] with N hN
      have hge := (hasSum_measureReal_ge (μ := μ) hX N).mul_left (f N)
      have hshift_fiber : HasSum (fun m : ℕ ↦ f (N + m) * μ.real {ω | X ω = N + m})
          ((∫ ω, f (X ω) ∂μ) - ∑ x ∈ Finset.range N, f x * μ.real {ω | X ω = x}) := by
        have hfiber' : HasSum (fun x : ℕ ↦ f x * μ.real {ω | X ω = x})
            (((∫ ω, f (X ω) ∂μ) - ∑ x ∈ Finset.range N, f x * μ.real {ω | X ω = x}) +
              ∑ x ∈ Finset.range N, f x * μ.real {ω | X ω = x}) := by
          rwa [sub_add_cancel]
        have h1 := (hasSum_nat_add_iff N).mpr hfiber'
        have hcomm : (fun m : ℕ ↦ f (m + N) * μ.real {ω | X ω = m + N}) =
            fun m : ℕ ↦ f (N + m) * μ.real {ω | X ω = N + m} := by
          ext m; rw [add_comm]
        rwa [hcomm] at h1
      have hle : ∀ m : ℕ,
          f N * μ.real {ω | X ω = N + m} ≤ f (N + m) * μ.real {ω | X ω = N + m} := fun m ↦
        mul_le_mul_of_nonneg_right
          (degenerateDescFactorial_mono_of_le lam k (hM N hN) (Nat.le_add_right N m))
          MeasureTheory.measureReal_nonneg
      exact hasSum_le hle hge hshift_fiber
  have hpartial : Filter.Tendsto
      (fun N : ℕ ↦ ∑ x ∈ Finset.range N, (f (x + 1) - f x) * μ.real {ω | x < X ω})
      Filter.atTop (𝓝 (∫ ω, f (X ω) ∂μ)) := by
    have hadd := hfiber.tendsto_sum_nat.add htail_zero
    rw [add_zero] at hadd
    refine hadd.congr fun N ↦ ?_
    exact (sum_range_diff_mul_measureReal_gt (μ := μ) hX f hf0 N).symm
  have hnonneg : ∀ x : ℕ, M ≤ x → 0 ≤ (f (x + 1) - f x) * μ.real {ω | x < X ω} := by
    intro x hx
    refine mul_nonneg ?_ MeasureTheory.measureReal_nonneg
    have hmono := degenerateDescFactorial_mono_of_le lam k (hM x hx) (Nat.le_succ x)
    linarith
  have heq : (fun x : ℕ ↦ (f (x + 1) - f x) * μ.real {ω | x < X ω}) =
      fun x : ℕ ↦
        (degenerateDescFactorial lam ((x : ℝ) + 1) k - degenerateDescFactorial lam (x : ℝ) k) *
          μ.real {ω | x < X ω} := by
    ext x
    simp [f, Nat.cast_add, Nat.cast_one]
  rw [← heq]
  exact hasSum_of_tendsto_range_of_eventually_nonneg hnonneg hpartial

/-- Tail-sum formula for the $k$-th degenerate moment (`tsum` equality form):
for $k \ge 1$ and integrable $(X)_{k,\lambda}$,
$E[(X)_{k,\lambda}] = \sum_{x=0}^{\infty} ((x + 1)_{k,\lambda} - (x)_{k,\lambda}) P\{X > x\}$. -/
theorem integral_degenerateDescFactorial_eq_tsum {X : Ω → ℕ} (hX : Measurable X) (lam : ℝ)
    {k : ℕ} (hk : 1 ≤ k)
    (hInt : Integrable (fun ω ↦ degenerateDescFactorial lam (X ω : ℝ) k) μ) :
    ∫ ω, degenerateDescFactorial lam (X ω : ℝ) k ∂μ =
      ∑' x : ℕ,
        (degenerateDescFactorial lam ((x : ℝ) + 1) k - degenerateDescFactorial lam (x : ℝ) k) *
          μ.real {ω | x < X ω} :=
  (hasSum_degenerateMoment hX lam hk hInt).tsum_eq.symm

/-- Equivalence between integrability of $(X)_{k,\lambda}$ and summability of the tail series
$\sum_{x=0}^{\infty} ((x + 1)_{k,\lambda} - (x)_{k,\lambda}) P\{X > x\}$ for $k \ge 1$. -/
theorem integrable_degenerateDescFactorial_iff_summable_tail {X : Ω → ℕ} (hX : Measurable X)
    (lam : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ degenerateDescFactorial lam (X ω : ℝ) k) μ ↔
      Summable (fun x : ℕ ↦
        (degenerateDescFactorial lam ((x : ℝ) + 1) k - degenerateDescFactorial lam (x : ℝ) k) *
          μ.real {ω | x < X ω}) := by
  constructor
  · intro hInt
    exact (hasSum_degenerateMoment hX lam hk hInt).summable
  · intro hsum
    let f : ℕ → ℝ := fun x ↦ degenerateDescFactorial lam (x : ℝ) k
    have hf0 : f 0 = 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp [f]
    let M : ℕ := Nat.ceil ((k : ℝ) * max lam 0)
    have hM : ∀ n : ℕ, M ≤ n → (k : ℝ) * max lam 0 ≤ (n : ℝ) := fun n hn ↦
      le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
    have htail_nonneg : ∀ x : ℕ, M ≤ x →
        0 ≤ (f (x + 1) - f x) * μ.real {ω | x < X ω} := by
      intro x hx
      refine mul_nonneg ?_ MeasureTheory.measureReal_nonneg
      have hmono := degenerateDescFactorial_mono_of_le lam k (hM x hx) (Nat.le_succ x)
      linarith
    have hsum' : Summable (fun x : ℕ ↦ (f (x + 1) - f x) * μ.real {ω | x < X ω}) := by
      convert hsum using 1
      ext x
      simp [f, Nat.cast_add, Nat.cast_one]
    have hsum_shift : Summable (fun n : ℕ ↦ (f (n + M + 1) - f (n + M)) *
        μ.real {ω | n + M < X ω}) :=
      (summable_nat_add_iff M).mpr hsum'
    let B : ℝ := (∑ x ∈ Finset.range M, (f (x + 1) - f x) * μ.real {ω | x < X ω}) +
      ∑' n : ℕ, (f (n + M + 1) - f (n + M)) * μ.real {ω | n + M < X ω}
    have hbound_shift : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, f (n + M) * μ.real {ω | X ω = n + M} ≤
          B - ∑ x ∈ Finset.range M, f x * μ.real {ω | X ω = x} := by
      intro N
      have habel := sum_range_diff_mul_measureReal_gt (μ := μ) hX f hf0 (M + N)
      have hbd_nn : 0 ≤ f (M + N) * μ.real {ω | M + N ≤ X ω} :=
        mul_nonneg (degenerateDescFactorial_nonneg_of_le lam k (hM (M + N) (Nat.le_add_right M N)))
          MeasureTheory.measureReal_nonneg
      have htail_le : ∑ n ∈ Finset.range N, (f (M + n + 1) - f (M + n)) *
          μ.real {ω | M + n < X ω} ≤
          ∑' n : ℕ, (f (n + M + 1) - f (n + M)) * μ.real {ω | n + M < X ω} := by
        have hre : ∑ n ∈ Finset.range N, (f (M + n + 1) - f (M + n)) *
            μ.real {ω | M + n < X ω} =
            ∑ n ∈ Finset.range N, (f (n + M + 1) - f (n + M)) *
              μ.real {ω | n + M < X ω} :=
          Finset.sum_congr rfl fun n _ ↦ by simp only [add_comm M n]
        rw [hre]
        exact hsum_shift.sum_le_tsum (Finset.range N) fun n _ ↦
          htail_nonneg (n + M) (Nat.le_add_left M n)
      have hsplit_lhs : ∑ x ∈ Finset.range (M + N), (f (x + 1) - f x) * μ.real {ω | x < X ω} =
          (∑ x ∈ Finset.range M, (f (x + 1) - f x) * μ.real {ω | x < X ω}) +
            ∑ n ∈ Finset.range N, (f (M + n + 1) - f (M + n)) * μ.real {ω | M + n < X ω} :=
        Finset.sum_range_add _ M N
      have hsplit_rhs : ∑ x ∈ Finset.range (M + N), f x * μ.real {ω | X ω = x} =
          (∑ x ∈ Finset.range M, f x * μ.real {ω | X ω = x}) +
            ∑ n ∈ Finset.range N, f (n + M) * μ.real {ω | X ω = n + M} := by
        rw [Finset.sum_range_add]
        congr 1
        exact Finset.sum_congr rfl fun n _ ↦ by simp only [add_comm M n]
      linarith
    have hfib_shift_summable : Summable (fun n : ℕ ↦ f (n + M) * μ.real {ω | X ω = n + M}) :=
      summable_of_sum_range_le
        (fun n ↦ mul_nonneg (degenerateDescFactorial_nonneg_of_le lam k
          (hM (n + M) (Nat.le_add_left M n))) MeasureTheory.measureReal_nonneg)
        hbound_shift
    have hfib_abs_summable : Summable (fun x : ℕ ↦ |f x| * μ.real {ω | X ω = x}) := by
      rw [← summable_nat_add_iff M]
      refine hfib_shift_summable.congr fun n ↦ ?_
      rw [abs_of_nonneg (degenerateDescFactorial_nonneg_of_le lam k
        (hM (n + M) (Nat.le_add_left M n)))]
    have hmeas : AEStronglyMeasurable (fun ω ↦ f (X ω)) μ :=
      (Measurable.comp (measurable_of_countable f) hX).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_norm]
    have hlint : ∫⁻ ω, ENNReal.ofReal ‖f (X ω)‖ ∂μ =
        ∑' x : ℕ, ENNReal.ofReal (|f x| * μ.real {ω | X ω = x}) := by
      calc ∫⁻ ω, ENNReal.ofReal ‖f (X ω)‖ ∂μ
          = ∫⁻ ω in ⋃ x : ℕ, X ⁻¹' ({x} : Set ℕ), ENNReal.ofReal ‖f (X ω)‖ ∂μ := by
            rw [iUnion_fiber_eq_univ, MeasureTheory.setLIntegral_univ]
        _ = ∑' x : ℕ, ∫⁻ ω in X ⁻¹' ({x} : Set ℕ), ENNReal.ofReal ‖f (X ω)‖ ∂μ :=
            MeasureTheory.lintegral_iUnion (fun x ↦ measurableSet_preimage_nat hX {x})
              (pairwise_disjoint_fiber X) _
        _ = ∑' x : ℕ, ENNReal.ofReal (|f x| * μ.real {ω | X ω = x}) := by
            refine tsum_congr fun x ↦ ?_
            have hcongr : ∫⁻ ω in X ⁻¹' ({x} : Set ℕ), ENNReal.ofReal ‖f (X ω)‖ ∂μ =
                ∫⁻ _ in X ⁻¹' ({x} : Set ℕ), ENNReal.ofReal |f x| ∂μ := by
              refine MeasureTheory.setLIntegral_congr_fun (measurableSet_preimage_nat hX {x}) ?_
              intro ω hω
              simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
              dsimp only
              rw [hω, Real.norm_eq_abs]
            rw [hcongr, MeasureTheory.setLIntegral_const, ENNReal.ofReal_mul (abs_nonneg _),
              Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
            rfl
    rw [hlint, ← ENNReal.ofReal_tsum_of_nonneg
      (fun x ↦ mul_nonneg (abs_nonneg _) MeasureTheory.measureReal_nonneg) hfib_abs_summable]
    exact ENNReal.ofReal_lt_top

/-! ### Finite-support specialization (Equation `(22)`) -/

/-- A measurable random variable $X : \Omega \to \mathbb{N}$ bounded almost surely by $n$ has
integrable degenerate falling factorial $(X)_{k,\lambda}$. -/
theorem integrable_degenerateDescFactorial_of_ae_le {X : Ω → ℕ} (hX : Measurable X)
    (lam : ℝ) (k n : ℕ) (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n) :
    Integrable (fun ω ↦ degenerateDescFactorial lam (X ω : ℝ) k) μ := by
  let C : ℝ := ∑ j ∈ Finset.range (n + 1), |degenerateDescFactorial lam (j : ℝ) k|
  refine Integrable.of_bound
    ((Measurable.comp (measurable_of_countable fun j : ℕ ↦ degenerateDescFactorial lam (j : ℝ) k)
      hX).aestronglyMeasurable) C ?_
  filter_upwards [hsupp] with ω hω
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun j : ℕ ↦ |degenerateDescFactorial lam (j : ℝ) k|)
    (fun j _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hω))

/-- For a random variable $X$ supported almost surely in $\{0, 1, \dots, n\}$, its tail
probability equals the finite sum $P\{X > x\} = \sum_{y = x + 1}^{n} P\{X = y\}$. -/
theorem measureReal_gt_eq_sum_Icc_of_ae_le {X : Ω → ℕ} (hX : Measurable X) {n : ℕ}
    (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n) (x : ℕ) :
    μ.real {ω | x < X ω} = ∑ y ∈ Finset.Icc (x + 1) n, μ.real {ω | X ω = y} := by
  have hge := hasSum_measureReal_ge (μ := μ) hX (x + 1)
  have hgt_set : {ω | x < X ω} = {ω | x + 1 ≤ X ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    omega
  rw [hgt_set]
  have htsum := hge.tsum_eq.symm
  rw [htsum, tsum_eq_sum (s := Finset.range (n - x))]
  · refine Finset.sum_bij (fun m _ ↦ x + 1 + m) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_range] at hm
      simp only [Finset.mem_Icc]
      omega
    · intro m₁ _ m₂ _ h
      omega
    · intro y hy
      simp only [Finset.mem_Icc] at hy
      exact ⟨y - (x + 1), Finset.mem_range.mpr (by omega), by omega⟩
    · intro m _
      rfl
  · intro m hm
    simp only [Finset.mem_range, not_lt] at hm
    exact measureReal_eq_zero_of_gt hsupp (by omega)

/-- Tail-sum identity for random variables supported almost surely in
$\{0, 1, \dots, n\}$: for $k \ge 1$,
$\sum_{x=0}^{n} (x)_{k,\lambda} P\{X = x\} =
\sum_{x=0}^{n} ((x + 1)_{k,\lambda} - (x)_{k,\lambda}) P\{X > x\}$. -/
theorem sum_degenerateDescFactorial_mul_prob_eq_sum_tail {X : Ω → ℕ} (hX : Measurable X)
    (lam : ℝ) {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n) :
    ∑ x ∈ Finset.range (n + 1), degenerateDescFactorial lam (x : ℝ) k * μ.real {ω | X ω = x} =
      ∑ x ∈ Finset.range (n + 1),
        (degenerateDescFactorial lam ((x : ℝ) + 1) k - degenerateDescFactorial lam (x : ℝ) k) *
          μ.real {ω | x < X ω} := by
  have hInt := integrable_degenerateDescFactorial_of_ae_le hX lam k n hsupp
  have h1 := (hasSum_degenerateDescFactorial_mul_measureReal hX lam k hInt).tsum_eq
  have h2 := (hasSum_degenerateMoment hX lam hk hInt).tsum_eq
  have h1' : ∑' x : ℕ, degenerateDescFactorial lam (x : ℝ) k * μ.real {ω | X ω = x} =
      ∑ x ∈ Finset.range (n + 1),
        degenerateDescFactorial lam (x : ℝ) k * μ.real {ω | X ω = x} := by
    refine tsum_eq_sum fun x hx ↦ ?_
    simp only [Finset.mem_range, not_lt] at hx
    rw [measureReal_eq_zero_of_gt hsupp (by omega), mul_zero]
  have h2' : ∑' x : ℕ,
      (degenerateDescFactorial lam ((x : ℝ) + 1) k - degenerateDescFactorial lam (x : ℝ) k) *
        μ.real {ω | x < X ω} =
      ∑ x ∈ Finset.range (n + 1),
        (degenerateDescFactorial lam ((x : ℝ) + 1) k - degenerateDescFactorial lam (x : ℝ) k) *
          μ.real {ω | x < X ω} := by
    refine tsum_eq_sum fun x hx ↦ ?_
    simp only [Finset.mem_range, not_lt] at hx
    rw [measureReal_gt_eq_zero_of_ge hsupp (by omega), mul_zero]
  linarith

/-- Double-sum tail identity for random variables supported almost surely in
$\{0, 1, \dots, n\}$: for $k \ge 1$,
$\sum_{x=0}^{n} (x)_{k,\lambda} P\{X = x\} =
\sum_{x=0}^{n} ((x + 1)_{k,\lambda} - (x)_{k,\lambda}) \sum_{y = x + 1}^{n} P\{X = y\}$. -/
theorem sum_degenerateDescFactorial_mul_prob_eq_double_sum {X : Ω → ℕ} (hX : Measurable X)
    (lam : ℝ) {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n) :
    ∑ x ∈ Finset.range (n + 1), degenerateDescFactorial lam (x : ℝ) k * μ.real {ω | X ω = x} =
      ∑ x ∈ Finset.range (n + 1),
        (degenerateDescFactorial lam ((x : ℝ) + 1) k - degenerateDescFactorial lam (x : ℝ) k) *
          ∑ y ∈ Finset.Icc (x + 1) n, μ.real {ω | X ω = y} := by
  rw [sum_degenerateDescFactorial_mul_prob_eq_sum_tail hX lam hk hsupp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [measureReal_gt_eq_sum_Icc_of_ae_le hX hsupp x]

end DegenerateMomentTheorem

end Papers.arxiv_2409_07742
