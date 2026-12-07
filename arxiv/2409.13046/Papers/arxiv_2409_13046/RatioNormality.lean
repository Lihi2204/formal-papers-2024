module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haim Bar, Vladimir Pozdnyakov, "High
   Dimensional Space Oddity", arXiv:2409.13046 (v2), https://arxiv.org/abs/2409.13046. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2409_13046.Defs
public import TauCeti.Probability.Distributions.Chi.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments

/-!
# Asymptotic Normality of Sample-Sum Ratios and Half-Normal Moments for `arXiv:2409.13046v2`

This module formalizes the probabilistic limit theory for the ratio $s^2 / (n t)$ where
$s = \sum_{i=1}^n X_i$ and $t = \sum_{i=1}^n X_i^2$, together with the moments and limit laws of
i.i.d. half-normal sequences, from Section 5 of Bar and Pozdnyakov, *High Dimensional Space
Oddity* (`arXiv:2409.13046v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_13046.sq_sum_range_le_mul_sum_sq`: Cauchy–Schwarz bound $s^2 \le n t$.
* `Papers.arxiv_2409_13046.exists_pos_sum_gt_mul_sum_sq`: positive counterexample to the literal
  unsquared inequality $s \le n t$ for every $n \ge 1$.
* `Papers.arxiv_2409_13046.variance_eq_one_sub_sq`,
  `Papers.arxiv_2409_13046.variance_sq_eq_sub_one`,
  `Papers.arxiv_2409_13046.covariance_self_sq_eq_sub`,
  `Papers.arxiv_2409_13046.variance_ratioLinearized_eq`: moment, variance, and covariance
  identities yielding $\sigma^2 = \mu^4 b + 4\mu^2 - 4\mu^3 a - \mu^4$.
* `Papers.arxiv_2409_13046.ratio_normality_decomposition`: exact algebraic decomposition of
  $\sqrt{n}(s^2/(nt) - \mu^2)$ into the $n^{-3/2}(s - \mu n)^2 (n/t)$ remainder and the linearized
  empirical sum.
* `Papers.arxiv_2409_13046.ae_tendsto_ratio_sum_sq`,
  `Papers.arxiv_2409_13046.tendstoInMeasure_one_sub_ratio_sum_sq`,
  `Papers.arxiv_2409_13046.tendstoInMeasure_ratio_remainder`: strong law and convergence in
  probability for $n/t$, $s^2/(nt)$, $1 - s^2/(nt)$, and the quadratic remainder.
* `Papers.arxiv_2409_13046.prop_ratio_normality`: asymptotic normality
  $\sqrt{n}(s^2/(nt) - \mu^2) \xrightarrow{d} N(0, \sigma^2)$ for positive i.i.d. sequences with
  unit second moment and finite fourth moment.
* `Papers.arxiv_2409_13046.ratio_sum_sq_div_scale_invariant`,
  `Papers.arxiv_2409_13046.rescaled_second_moment_eq_one`,
  `Papers.arxiv_2409_13046.prop_ratio_normality_unnormalized`: scale invariance under positive
  rescaling without the unit second-moment normalization.
* `Papers.arxiv_2409_13046.hasLaw_abs_stdNormal`,
  `Papers.arxiv_2409_13046.halfNormal_ratio_normality`,
  `Papers.arxiv_2409_13046.halfNormal_one_sub_ratio_tendstoInMeasure`: first four half-normal
  moments $(\sqrt{2/\pi}, 1, 2\sqrt{2/\pi}, 3)$, asymptotic variance $8/\pi - 24/\pi^2$, law of
  large numbers, and asymptotic normality for i.i.d. half-normal sequences.

## Source correspondence

* `SpaceOddity.tex` lines 310–323: `sq_sum_range_le_mul_sum_sq`,
  `ae_tendsto_ratio_sum_sq`, `tendstoInMeasure_one_sub_ratio_sum_sq`,
  `halfNormal_one_sub_ratio_tendstoInMeasure`.
* `SpaceOddity.tex` lines 327–355: `variance_eq_one_sub_sq`,
  `variance_sq_eq_sub_one`, `covariance_self_sq_eq_sub`, `variance_ratioLinearized_eq`,
  `ratio_normality_decomposition`, `tendstoInMeasure_inv_mean_sum_sq`,
  `tendstoInMeasure_ratio_remainder`, `prop_ratio_normality`.
* `SpaceOddity.tex` lines 356–365: `hasLaw_abs_stdNormal`,
  `integral_halfNormal`, `integral_sq_halfNormal`, `integral_cube_halfNormal`,
  `integral_fourth_halfNormal`, `ratioAsymptoticVar_halfNormal`,
  `halfNormal_ratio_normality`, `halfNormal_one_sub_ratio_normality`,
  `ratio_sum_sq_div_scale_invariant`, `rescaled_second_moment_eq_one`,
  `prop_ratio_normality_unnormalized`.

## Formalization Notes

* In `SpaceOddity.tex` line 312 (`arXiv:2409.13046v2`), the parenthetical remark states
  $s \le n t$ for $s = \sum_{i=1}^n X_i$ and $t = \sum_{i=1}^n X_i^2$. The universally valid
  Cauchy–Schwarz inequality used for $n - s^2/t \ge 0$ is $s^2 \le n t$
  (`sq_sum_range_le_mul_sum_sq`), whereas the unsquared inequality $s \le n t$ fails for positive
  inputs such as $x_0 = 1/2$ at $n = 1$ (`exists_pos_sum_gt_mul_sum_sq`); see
  `Papers/arxiv_2409_13046/README.md`.
-/

public section

namespace Papers.arxiv_2409_13046

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Topology

/-! ### Cauchy–Schwarz Bound and Moment/Covariance Identities -/

/-- By Cauchy–Schwarz, the square of the sum of `n` real numbers is at most `n` times the sum of
their squares. -/
theorem sq_sum_range_le_mul_sum_sq (n : ℕ) (x : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, x i) ^ 2 ≤ (n : ℝ) * ∑ i ∈ Finset.range n, x i ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ ↦ (1 : ℝ)) x

/-- For `n ≥ 1` and positive sum of squares, the normalized ratio `(∑ x_i)^2 / (n ∑ x_i^2)` lies
at most `1`. -/
theorem ratio_sum_sq_le_one {n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ}
    (ht : 0 < ∑ i ∈ Finset.range n, x i ^ 2) :
    (∑ i ∈ Finset.range n, x i) ^ 2 / ((n : ℝ) * ∑ i ∈ Finset.range n, x i ^ 2) ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  exact (div_le_one (mul_pos hn_pos ht)).mpr (sq_sum_range_le_mul_sum_sq n x)

/-- For every `n ≥ 1`, there exist strictly positive inputs `x_i = 1 / (2n)` (in particular
`x_0 = 1/2` when `n = 1`) for which the unsquared sum exceeds `n` times the sum of squares. -/
theorem exists_pos_sum_gt_mul_sum_sq {n : ℕ} (hn : 1 ≤ n) :
    ∃ x : ℕ → ℝ, (∀ i, 0 < x i) ∧
      (n : ℝ) * ∑ i ∈ Finset.range n, x i ^ 2 < ∑ i ∈ Finset.range n, x i := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  refine ⟨fun _ ↦ 1 / (2 * (n : ℝ)), fun _ ↦ by positivity, ?_⟩
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have h1 : (n : ℝ) * (1 / (2 * (n : ℝ))) = 1 / 2 := by field_simp
  have h2 : (n : ℝ) * ((n : ℝ) * (1 / (2 * (n : ℝ)) ^ 2)) = 1 / 4 := by
    field_simp
    ring
  simp only [one_div, inv_pow] at h1 h2 ⊢
  linarith

private lemma memLp_two_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → ℝ} (hLp : MemLp Z 4 P) : MemLp Z 2 P :=
  hLp.mono_exponent (by norm_num)

private lemma memLp_sq_two_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hLp : MemLp Z 4 P) : MemLp (fun ω ↦ Z ω ^ 2) 2 P := by
  have h := (memLp_norm_rpow_iff (p := 4) (q := 2) hLp.aestronglyMeasurable
    (by norm_num) (by norm_num)).mpr hLp
  have h42 : (4 : ℝ≥0∞) / 2 = 2 := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
    exact ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)
  have hto : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h42, hto] at h
  refine h.congr_norm (hLp.aestronglyMeasurable.pow 2) ?_
  filter_upwards with ω
  simp

/-- Variance of a square-integrable random variable with mean `μ` and unit second moment. -/
theorem variance_eq_one_sub_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {μ : ℝ} (hLp : MemLp Z 2 P)
    (hμ : P[Z] = μ) (h2 : P[fun ω ↦ Z ω ^ 2] = 1) :
    Var[Z; P] = 1 - μ ^ 2 := by
  rw [variance_eq_sub hLp, hμ]
  exact congrArg (· - μ ^ 2) h2

/-- Variance of `Z^2` when `Z ∈ L^4(P)` has unit second moment and fourth moment `b`. -/
theorem variance_sq_eq_sub_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {b : ℝ} (hLp : MemLp Z 4 P)
    (h2 : P[fun ω ↦ Z ω ^ 2] = 1) (hb : P[fun ω ↦ Z ω ^ 4] = b) :
    Var[fun ω ↦ Z ω ^ 2; P] = b - 1 := by
  have hLp2 : MemLp (fun ω ↦ Z ω ^ 2) 2 P := memLp_sq_two_of_memLp_four hLp
  rw [variance_eq_sub hLp2, h2]
  have hpow : (fun ω ↦ Z ω ^ 2) ^ 2 = fun ω ↦ Z ω ^ 4 := by
    ext ω
    simp [Pi.pow_apply]
    ring
  rw [hpow, hb]
  ring

/-- Covariance between `Z` and `Z^2` when `Z ∈ L^4(P)` has mean `μ`, unit second moment, and third
moment `a`. -/
theorem covariance_self_sq_eq_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {μ a : ℝ} (hLp : MemLp Z 4 P)
    (hμ : P[Z] = μ) (h2 : P[fun ω ↦ Z ω ^ 2] = 1) (ha : P[fun ω ↦ Z ω ^ 3] = a) :
    cov[Z, fun ω ↦ Z ω ^ 2; P] = a - μ := by
  have hLpZ : MemLp Z 2 P := memLp_two_of_memLp_four hLp
  have hLp2 : MemLp (fun ω ↦ Z ω ^ 2) 2 P := memLp_sq_two_of_memLp_four hLp
  rw [covariance_eq_sub hLpZ hLp2, hμ, h2, mul_one]
  have hmul : Z * (fun ω ↦ Z ω ^ 2) = fun ω ↦ Z ω ^ 3 := by
    ext ω
    simp [Pi.mul_apply]
    ring
  rw [hmul, ha]

/-- The linearized summand `2 μ (Z - μ) - μ^2 (Z^2 - 1)` belongs to `L^2(P)` when `Z ∈ L^4(P)`. -/
theorem memLp_ratioLinearized {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (μ : ℝ) (hLp : MemLp Z 4 P) :
    MemLp (fun ω ↦ 2 * μ * (Z ω - μ) - μ ^ 2 * (Z ω ^ 2 - 1)) 2 P := by
  have h1 : MemLp (fun ω ↦ 2 * μ * (Z ω - μ)) 2 P :=
    ((memLp_two_of_memLp_four hLp).sub (memLp_const μ)).const_mul (2 * μ)
  have h2 : MemLp (fun ω ↦ μ ^ 2 * (Z ω ^ 2 - 1)) 2 P :=
    ((memLp_sq_two_of_memLp_four hLp).sub (memLp_const 1)).const_mul (μ ^ 2)
  exact h1.sub h2

/-- The linearized summand `2 μ (Z - μ) - μ^2 (Z^2 - 1)` has mean zero when `E[Z] = μ` and
`E[Z^2] = 1`. -/
theorem integral_ratioLinearized_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {μ : ℝ} (hLp : MemLp Z 2 P)
    (hμ : P[Z] = μ) (h2 : P[fun ω ↦ Z ω ^ 2] = 1) :
    P[fun ω ↦ 2 * μ * (Z ω - μ) - μ ^ 2 * (Z ω ^ 2 - 1)] = 0 := by
  have hintZ : Integrable Z P := hLp.integrable one_le_two
  have hintZ2 : Integrable (fun ω ↦ Z ω ^ 2) P := hLp.integrable_sq
  have hsub1 : Integrable (fun ω ↦ 2 * μ * (Z ω - μ)) P :=
    (hintZ.sub (integrable_const μ)).const_mul (2 * μ)
  have hsub2 : Integrable (fun ω ↦ μ ^ 2 * (Z ω ^ 2 - 1)) P :=
    (hintZ2.sub (integrable_const 1)).const_mul (μ ^ 2)
  rw [integral_sub hsub1 hsub2, integral_const_mul, integral_const_mul,
    integral_sub hintZ (integrable_const μ), integral_sub hintZ2 (integrable_const 1)]
  simp [hμ, h2]

/-- The variance of `2 μ (Z - μ) - μ^2 (Z^2 - 1)` equals `ratioAsymptoticVar μ a b`. -/
theorem variance_ratioLinearized_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {μ a b : ℝ} (hLp : MemLp Z 4 P)
    (hμ : P[Z] = μ) (h2 : P[fun ω ↦ Z ω ^ 2] = 1)
    (ha : P[fun ω ↦ Z ω ^ 3] = a) (hb : P[fun ω ↦ Z ω ^ 4] = b) :
    Var[fun ω ↦ 2 * μ * (Z ω - μ) - μ ^ 2 * (Z ω ^ 2 - 1); P] = ratioAsymptoticVar μ a b := by
  have hLpZ : MemLp Z 2 P := memLp_two_of_memLp_four hLp
  have hLp2 : MemLp (fun ω ↦ Z ω ^ 2) 2 P := memLp_sq_two_of_memLp_four hLp
  have hU : MemLp (fun ω ↦ 2 * μ * (Z ω - μ)) 2 P :=
    (hLpZ.sub (memLp_const μ)).const_mul (2 * μ)
  have hV : MemLp (fun ω ↦ μ ^ 2 * (Z ω ^ 2 - 1)) 2 P :=
    (hLp2.sub (memLp_const 1)).const_mul (μ ^ 2)
  rw [variance_fun_sub hU hV]
  have hVarU : Var[fun ω ↦ 2 * μ * (Z ω - μ); P] = 4 * μ ^ 2 * (1 - μ ^ 2) := by
    rw [variance_const_mul, variance_sub_const hLpZ.aestronglyMeasurable,
      variance_eq_one_sub_sq hLpZ hμ h2]
    ring
  have hVarV : Var[fun ω ↦ μ ^ 2 * (Z ω ^ 2 - 1); P] = μ ^ 4 * (b - 1) := by
    rw [variance_const_mul, variance_sub_const hLp2.aestronglyMeasurable,
      variance_sq_eq_sub_one hLp h2 hb]
    ring
  have hCovUV :
      cov[fun ω ↦ 2 * μ * (Z ω - μ), fun ω ↦ μ ^ 2 * (Z ω ^ 2 - 1); P] =
        2 * μ ^ 3 * (a - μ) := by
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_sub_const_left (hLpZ.integrable one_le_two),
      covariance_sub_const_right hLpZ.integrable_sq,
      covariance_self_sq_eq_sub hLp hμ h2 ha]
    ring
  rw [hVarU, hVarV, hCovUV, ratioAsymptoticVar_def]
  ring

/-- For any `Z ∈ L^4(P)` with moments `(μ, 1, a, b)`, the asymptotic variance formula
`ratioAsymptoticVar μ a b` is nonnegative. -/
theorem ratioAsymptoticVar_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {μ a b : ℝ} (hLp : MemLp Z 4 P)
    (hμ : P[Z] = μ) (h2 : P[fun ω ↦ Z ω ^ 2] = 1)
    (ha : P[fun ω ↦ Z ω ^ 3] = a) (hb : P[fun ω ↦ Z ω ^ 4] = b) :
    0 ≤ ratioAsymptoticVar μ a b := by
  rw [← variance_ratioLinearized_eq hLp hμ h2 ha hb]
  exact variance_nonneg _ P

/-! ### Exact Algebraic Decomposition and Laws of Large Numbers -/

/-- Exact algebraic decomposition of `√n (s^2 / (n t) - μ^2)` into a quadratic centered remainder
and a normalized sum of centered linear-quadratic terms. -/
theorem ratio_normality_decomposition {n : ℕ} (hn : 1 ≤ n) (x : ℕ → ℝ) (μ : ℝ)
    (ht : ∑ i ∈ Finset.range n, x i ^ 2 ≠ 0) :
    Real.sqrt n * ((∑ i ∈ Finset.range n, x i) ^ 2 /
        ((n : ℝ) * ∑ i ∈ Finset.range n, x i ^ 2) - μ ^ 2) =
      ((∑ i ∈ Finset.range n, x i - μ * n) ^ 2 / ((n : ℝ) * Real.sqrt n)) *
        ((n : ℝ) / ∑ i ∈ Finset.range n, x i ^ 2) +
      ((Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n,
        (2 * μ * (x i - μ) - μ ^ 2 * (x i ^ 2 - 1))) *
        ((n : ℝ) / ∑ i ∈ Finset.range n, x i ^ 2) := by
  set s : ℝ := ∑ i ∈ Finset.range n, x i
  set t : ℝ := ∑ i ∈ Finset.range n, x i ^ 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_ne : Real.sqrt n ≠ 0 := hsqrt_pos.ne'
  have hsum :
      ∑ i ∈ Finset.range n, (2 * μ * (x i - μ) - μ ^ 2 * (x i ^ 2 - 1)) =
        2 * μ * (s - μ * n) - μ ^ 2 * (t - n) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, s, t]
    ring
  rw [hsum]
  field_simp [hn_ne, hsqrt_ne, ht]
  rw [Real.sq_sqrt hn_pos.le]
  ring

private lemma tendstoInMeasure_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f g : ℕ → Ω → ℝ} {f₀ g₀ : Ω → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) P)
    (hg_meas : ∀ n, AEStronglyMeasurable (g n) P)
    (hf : TendstoInMeasure P f atTop f₀) (hg : TendstoInMeasure P g atTop g₀) :
    TendstoInMeasure P (fun n ω ↦ f n ω * g n ω) atTop (fun ω ↦ f₀ ω * g₀ ω) := by
  rw [exists_seq_tendstoInMeasure_atTop_iff (f := fun n ω ↦ f n ω * g n ω)
    (g := fun ω ↦ f₀ ω * g₀ ω) (fun n ↦ (hf_meas n).mul (hg_meas n))]
  intro ns hns
  obtain ⟨ns₁, hns₁, hae₁⟩ := (hf.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨ns₂, hns₂, hae₂⟩ :=
    ((hg.comp hns.tendsto_atTop).comp hns₁.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ns₁ ∘ ns₂, hns₁.comp hns₂, ?_⟩
  filter_upwards [hae₁, hae₂] with ω hω₁ hω₂
  exact (hω₁.comp hns₂.tendsto_atTop).mul hω₂

/-- Strong law of large numbers for the sample mean `(∑_{i < n} X_i) / n → μ` almost surely. -/
theorem ae_tendsto_mean_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hint : Integrable (X 0) P) (hμ : P[X 0] = μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) atTop (𝓝 μ) := by
  have hpair : Pairwise ((· ⟂ᵢ[P] ·) on X) := fun _ _ hij ↦ hindep.indepFun hij
  filter_upwards [strong_law_ae X hint hpair hident] with ω hω
  simpa [div_eq_inv_mul, hμ] using hω

/-- Strong law of large numbers for the mean sum of squares `(∑_{i < n} X_i^2) / n → 1` almost
surely. -/
theorem ae_tendsto_mean_sum_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hLp : MemLp (X 0) 2 P) (h2 : P[fun ω ↦ X 0 ω ^ 2] = 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω ^ 2) / (n : ℝ)) atTop (𝓝 1) := by
  have hindep2 : iIndepFun (fun i ω ↦ X i ω ^ 2) P :=
    hindep.comp (fun _ x ↦ x ^ 2) (fun _ ↦ measurable_id.pow_const 2)
  have hident2 : ∀ i, IdentDistrib (fun ω ↦ X i ω ^ 2) (fun ω ↦ X 0 ω ^ 2) P P :=
    fun i ↦ (hident i).comp (measurable_id.pow_const 2)
  exact ae_tendsto_mean_sum hindep2 hident2 hLp.integrable_sq h2

/-- Almost-sure convergence `n / ∑_{i < n} X_i^2 → 1` under unit second moment. -/
theorem ae_tendsto_inv_mean_sum_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hLp : MemLp (X 0) 2 P) (h2 : P[fun ω ↦ X 0 ω ^ 2] = 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ) / ∑ i ∈ Finset.range n, X i ω ^ 2) atTop (𝓝 1) := by
  filter_upwards [ae_tendsto_mean_sum_sq hindep hident hLp h2] with ω hω
  simpa [inv_div] using hω.inv₀ one_ne_zero

/-- Almost-sure convergence `(∑_{i < n} X_i)^2 / (n ∑_{i < n} X_i^2) → μ^2`. -/
theorem ae_tendsto_ratio_sum_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hLp : MemLp (X 0) 2 P) (hμ : P[X 0] = μ) (h2 : P[fun ω ↦ X 0 ω ^ 2] = 1) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) ^ 2 /
        ((n : ℝ) * ∑ i ∈ Finset.range n, X i ω ^ 2))
      atTop (𝓝 (μ ^ 2)) := by
  filter_upwards [ae_tendsto_mean_sum hindep hident (hLp.integrable one_le_two) hμ,
    ae_tendsto_inv_mean_sum_sq hindep hident hLp h2] with ω hmean hinv
  have hprod : Tendsto
      (fun n : ℕ ↦ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) ^ 2 *
        ((n : ℝ) / ∑ i ∈ Finset.range n, X i ω ^ 2))
      atTop (𝓝 (μ ^ 2 * 1)) := (hmean.pow 2).mul hinv
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  by_cases ht : ∑ i ∈ Finset.range n, X i ω ^ 2 = 0
  · simp [ht]
  · field_simp [hn_ne, ht]

/-- Convergence in probability `n / ∑_{i < n} X_i^2 → 1`. -/
theorem tendstoInMeasure_inv_mean_sum_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hLp : MemLp (X 0) 2 P) (h2 : P[fun ω ↦ X 0 ω ^ 2] = 1) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ) / ∑ i ∈ Finset.range n, X i ω ^ 2)
      atTop (fun _ ↦ 1) := by
  have hX_meas : ∀ i, AEMeasurable (X i) P := fun i ↦ (hident i).aemeasurable_fst
  refine tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (by fun_prop : AEMeasurable _ P).aestronglyMeasurable)
    (ae_tendsto_inv_mean_sum_sq hindep hident hLp h2)

/-- Convergence in probability `1 - (∑_{i < n} X_i)^2 / (n ∑_{i < n} X_i^2) → 1 - μ^2`. -/
theorem tendstoInMeasure_one_sub_ratio_sum_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hLp : MemLp (X 0) 2 P) (hμ : P[X 0] = μ) (h2 : P[fun ω ↦ X 0 ω ^ 2] = 1) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ 1 - (∑ i ∈ Finset.range n, X i ω) ^ 2 /
        ((n : ℝ) * ∑ i ∈ Finset.range n, X i ω ^ 2))
      atTop (fun _ ↦ 1 - μ ^ 2) := by
  have hX_meas : ∀ i, AEMeasurable (X i) P := fun i ↦ (hident i).aemeasurable_fst
  refine tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (by fun_prop : AEMeasurable _ P).aestronglyMeasurable) ?_
  filter_upwards [ae_tendsto_ratio_sum_sq hindep hident hLp hμ h2] with ω hω
  exact tendsto_const_nhds.sub hω

private lemma tendstoInMeasure_sq_sum_sub_div_mul_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hLp : MemLp (X 0) 2 P) (hμ : P[X 0] = μ) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω - μ * (n : ℝ)) ^ 2 /
        ((n : ℝ) * Real.sqrt n))
      atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hupper : Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal (Var[X 0; P] / (ε * Real.sqrt n))) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ ↦ ε * Real.sqrt n) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hε
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hdiv : Tendsto (fun n : ℕ ↦ Var[X 0; P] / (ε * Real.sqrt n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt
    have hcont := ENNReal.continuous_ofReal.continuousAt (x := 0).tendsto.comp hdiv
    simpa [Function.comp_def] using hcont
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hden_pos : 0 < (n : ℝ) * Real.sqrt n := mul_pos hn_pos hsqrt_pos
  have hLpi : ∀ i ∈ Finset.range n, MemLp (X i) 2 P :=
    fun i _ ↦ (hident i).memLp_iff.mpr hLp
  have hLp_sum : MemLp (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) 2 P :=
    MemLp.ae_eq (Eventually.of_forall fun ω ↦ Finset.sum_apply ω (Finset.range n) X)
      (memLp_finsetSum' (Finset.range n) hLpi)
  have hmean_sum : P[fun ω ↦ ∑ i ∈ Finset.range n, X i ω] = μ * (n : ℝ) := by
    rw [integral_finsetSum (Finset.range n) fun i hi ↦ (hLpi i hi).integrable one_le_two]
    have hi_eq : ∀ i, P[X i] = μ := fun i ↦ by rw [(hident i).integral_eq, hμ]
    simp only [hi_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hvar_sum : Var[fun ω ↦ ∑ i ∈ Finset.range n, X i ω; P] = (n : ℝ) * Var[X 0; P] := by
    rw [variance_fun_sum' hLpi]
    have hdiag : ∀ i ∈ Finset.range n,
        ∑ j ∈ Finset.range n, cov[X i, X j; P] = Var[X 0; P] := by
      intro i hi
      rw [Finset.sum_eq_single i]
      · rw [covariance_self (hLpi i hi).aemeasurable, (hident i).variance_eq]
      · intro j hj hji
        exact (hindep.indepFun hji.symm).covariance_eq_zero (hLpi i hi) (hLpi j hj)
      · intro hi_abs
        exact absurd hi hi_abs
    rw [Finset.sum_congr rfl hdiag, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  set c : ℝ := Real.sqrt (ε * ((n : ℝ) * Real.sqrt n))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (mul_pos hε hden_pos)
  have hset :
      {ω | ε ≤ ‖(∑ i ∈ Finset.range n, X i ω - μ * (n : ℝ)) ^ 2 /
        ((n : ℝ) * Real.sqrt n) - 0‖} ⊆
      {ω | c ≤ |(∑ i ∈ Finset.range n, X i ω) -
        P[fun ω' ↦ ∑ i ∈ Finset.range n, X i ω']|} := by
    intro ω hω
    change ε ≤ ‖(∑ i ∈ Finset.range n, X i ω - μ * (n : ℝ)) ^ 2 /
      ((n : ℝ) * Real.sqrt n) - 0‖ at hω
    change c ≤ |(∑ i ∈ Finset.range n, X i ω) -
      P[fun ω' ↦ ∑ i ∈ Finset.range n, X i ω']|
    rw [sub_zero, Real.norm_eq_abs] at hω
    have hnonneg : 0 ≤ (∑ i ∈ Finset.range n, X i ω - μ * (n : ℝ)) ^ 2 /
        ((n : ℝ) * Real.sqrt n) := div_nonneg (sq_nonneg _) hden_pos.le
    rw [abs_of_nonneg hnonneg, le_div_iff₀ hden_pos] at hω
    rw [hmean_sum, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hω
  refine (measure_mono hset).trans ?_
  refine (meas_ge_le_variance_div_sq hLp_sum hc_pos).trans ?_
  have hc_sq : c ^ 2 = ε * ((n : ℝ) * Real.sqrt n) :=
    Real.sq_sqrt (mul_pos hε hden_pos).le
  rw [hvar_sum, hc_sq]
  have hdiv_eq :
      (n : ℝ) * Var[X 0; P] / (ε * ((n : ℝ) * Real.sqrt n)) =
        Var[X 0; P] / (ε * Real.sqrt n) := by
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp [hn_ne, hε.ne', hsqrt_pos.ne']
  rw [hdiv_eq]

/-- Convergence in probability to `0` of the quadratic remainder
`((s - μ n)^2 / (n √n)) * (n / t)`. -/
theorem tendstoInMeasure_ratio_remainder {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hLp : MemLp (X 0) 2 P) (hμ : P[X 0] = μ) (h2 : P[fun ω ↦ X 0 ω ^ 2] = 1) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ ((∑ i ∈ Finset.range n, X i ω - μ * (n : ℝ)) ^ 2 /
        ((n : ℝ) * Real.sqrt n)) *
        ((n : ℝ) / ∑ i ∈ Finset.range n, X i ω ^ 2))
      atTop (fun _ ↦ 0) := by
  have hX_meas : ∀ i, AEMeasurable (X i) P := fun i ↦ (hident i).aemeasurable_fst
  have h1 := tendstoInMeasure_sq_sum_sub_div_mul_sqrt hindep hident hLp hμ
  have h2' := tendstoInMeasure_inv_mean_sum_sq hindep hident hLp h2
  have hmul := tendstoInMeasure_mul
    (fun n ↦ (by fun_prop : AEMeasurable _ P).aestronglyMeasurable)
    (fun n ↦ (by fun_prop : AEMeasurable _ P).aestronglyMeasurable) h1 h2'
  simpa using hmul

/-! ### Asymptotic Normality of Sample-Sum Ratios and Scale Invariance -/

private lemma tendstoInDistribution_congr_eventually {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {X Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hX : TendstoInDistribution X atTop Z (fun _ ↦ P) Q)
    (hY_meas : ∀ n, AEMeasurable (Y n) P)
    (hXY : ∀ᶠ n in atTop, X n =ᵐ[P] Y n) :
    TendstoInDistribution Y atTop Z (fun _ ↦ P) Q where
  forall_aemeasurable := hY_meas
  aemeasurable_limit := hX.aemeasurable_limit
  tendsto := hX.tendsto.congr' <| by
    filter_upwards [hXY] with n hn
    exact Subtype.ext (Measure.map_congr hn)

/-- Asymptotic normality `√n (s^2 / (n t) - μ^2) →^d N(0, σ^2)` for positive i.i.d. random
variables with mean `μ`, unit second moment, third moment `a`, and fourth moment `b`. -/
theorem prop_ratio_normality {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ a b : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hpos : ∀ᵐ ω ∂P, 0 < X 0 ω) (hLp : MemLp (X 0) 4 P)
    (hμ : P[X 0] = μ) (h2 : P[fun ω ↦ X 0 ω ^ 2] = 1)
    (ha : P[fun ω ↦ X 0 ω ^ 3] = a) (hb : P[fun ω ↦ X 0 ω ^ 4] = b) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt n *
        ((∑ i ∈ Finset.range n, X i ω) ^ 2 / (n * ∑ i ∈ Finset.range n, X i ω ^ 2) - μ ^ 2))
      Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (ratioAsymptoticVar μ a b).toNNReal) := by
  have hX_meas : ∀ i, AEMeasurable (X i) P := fun i ↦ (hident i).aemeasurable_fst
  let g : ℝ → ℝ := fun x ↦ 2 * μ * (x - μ) - μ ^ 2 * (x ^ 2 - 1)
  have hg_meas : Measurable g := by fun_prop
  let W : ℕ → Ω → ℝ := fun i ω ↦ g (X i ω)
  have hindepW : iIndepFun W P := hindep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hidentW : ∀ i, IdentDistrib (W i) (W 0) P P := fun i ↦ (hident i).comp hg_meas
  have hLp2 : MemLp (X 0) 2 P := memLp_two_of_memLp_four hLp
  have hWLp : MemLp (W 0) 2 P := memLp_ratioLinearized μ hLp
  have hWmean : P[W 0] = 0 := integral_ratioLinearized_eq_zero hLp2 hμ h2
  have hWvar : Var[W 0; P] = ratioAsymptoticVar μ a b :=
    variance_ratioLinearized_eq hLp hμ h2 ha hb
  have hclt_raw := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (HasLaw.id (μ := gaussianReal 0 Var[W 0; P].toNNReal)) hWLp hindepW hidentW
  rw [hWvar] at hclt_raw
  have hclt : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, W i ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (ratioAsymptoticVar μ a b).toNNReal) := by
    simpa [hWmean] using hclt_raw
  have hinv := tendstoInMeasure_inv_mean_sum_sq hindep hident hLp2 h2
  have hinv_meas : ∀ n : ℕ, AEMeasurable (fun ω ↦ (n : ℝ) / ∑ i ∈ Finset.range n, X i ω ^ 2) P :=
    fun n ↦ by fun_prop
  have hslutsky1 := hclt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ ↦ p.1 * p.2) continuous_mul hinv hinv_meas
  have hid_mul : (fun x : ℝ ↦ id x * 1) = (id : ℝ → ℝ) := by
    ext x
    simp
  rw [hid_mul] at hslutsky1
  have hrem := tendstoInMeasure_ratio_remainder hindep hident hLp2 hμ h2
  have hrem_meas : ∀ n : ℕ, AEMeasurable
      (fun ω ↦ ((∑ i ∈ Finset.range n, X i ω - μ * (n : ℝ)) ^ 2 /
        ((n : ℝ) * Real.sqrt n)) *
        ((n : ℝ) / ∑ i ∈ Finset.range n, X i ω ^ 2)) P := fun n ↦ by fun_prop
  have hslutsky2 := hslutsky1.add_of_tendstoInMeasure_const hrem hrem_meas
  have hid_add : (fun x : ℝ ↦ id x + 0) = (id : ℝ → ℝ) := by
    ext x
    simp
  rw [hid_add] at hslutsky2
  have htarget_meas : ∀ n : ℕ, AEMeasurable
      (fun ω ↦ Real.sqrt n *
        ((∑ i ∈ Finset.range n, X i ω) ^ 2 / (n * ∑ i ∈ Finset.range n, X i ω ^ 2) - μ ^ 2)) P :=
    fun n ↦ by fun_prop
  refine tendstoInDistribution_congr_eventually hslutsky2 htarget_meas ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  filter_upwards [hpos] with ω hω0
  have ht_pos : 0 < ∑ i ∈ Finset.range n, X i ω ^ 2 := by
    have h0_mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (Nat.succ_le_iff.mp hn)
    exact lt_of_lt_of_le (sq_pos_of_pos hω0)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (X i ω)) h0_mem)
  have hdecomp := ratio_normality_decomposition hn (fun i ↦ X i ω) μ ht_pos.ne'
  simp only [Pi.add_apply, W, g]
  linarith

/-- Strict positivity of the second moment of an almost surely positive random variable in
`L^2(P)`. -/
theorem second_moment_pos_of_ae_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hpos : ∀ᵐ ω ∂P, 0 < Z ω) (hLp : MemLp Z 2 P) :
    0 < P[fun ω ↦ Z ω ^ 2] := by
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun ω ↦ sq_nonneg (Z ω))
    hLp.integrable_sq]
  have hsub : {ω | 0 < Z ω} ⊆ Function.support (fun ω ↦ Z ω ^ 2) := by
    intro ω hω
    exact (sq_pos_of_pos hω).ne'
  have hprob : P {ω | 0 < Z ω} = 1 := by
    rw [measure_congr (ae_eq_univ.mpr hpos), measure_univ]
  exact lt_of_lt_of_le (by simp [hprob]) (measure_mono hsub)

/-- Rescaling a sequence by any nonzero constant leaves the sample ratio `(∑ x_i)^2 / (n ∑ x_i^2)`
unchanged. -/
theorem ratio_sum_sq_div_scale_invariant {c : ℝ} (hc : c ≠ 0) (n : ℕ) (x : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, x i / c) ^ 2 /
      ((n : ℝ) * ∑ i ∈ Finset.range n, (x i / c) ^ 2) =
    (∑ i ∈ Finset.range n, x i) ^ 2 /
      ((n : ℝ) * ∑ i ∈ Finset.range n, x i ^ 2) := by
  simp only [div_eq_mul_inv (a := x _) (b := c), ← Finset.sum_mul, mul_pow, inv_pow]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hc2_inv : (c ^ 2)⁻¹ ≠ 0 := inv_ne_zero hc2
  rw [← mul_assoc (n : ℝ), mul_div_mul_right _ _ hc2_inv]

/-- Rescaling an almost surely positive `L^2(P)` random variable by `√(E[Z^2])` normalizes its
second moment to `1`. -/
theorem rescaled_second_moment_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hpos : ∀ᵐ ω ∂P, 0 < Z ω) (hLp : MemLp Z 2 P) :
    P[fun ω ↦ (Z ω / Real.sqrt (P[fun ω' ↦ Z ω' ^ 2])) ^ 2] = 1 := by
  have hm2 : 0 < P[fun ω ↦ Z ω ^ 2] := second_moment_pos_of_ae_pos hpos hLp
  simp_rw [div_pow, Real.sq_sqrt hm2.le]
  rw [integral_div, div_self hm2.ne']

/-- Scale-free asymptotic normality of `√n (s^2 / (n t) - μ^2 / m₂)` for any positive i.i.d.
sequence in `L^4(P)` with moments `(μ, m₂, a, b)`, obtained by rescaling by `√m₂`. -/
theorem prop_ratio_normality_unnormalized {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ m₂ a b : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hpos : ∀ᵐ ω ∂P, 0 < X 0 ω) (hLp : MemLp (X 0) 4 P)
    (hμ : P[X 0] = μ) (hm₂ : P[fun ω ↦ X 0 ω ^ 2] = m₂)
    (ha : P[fun ω ↦ X 0 ω ^ 3] = a) (hb : P[fun ω ↦ X 0 ω ^ 4] = b) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt n *
        ((∑ i ∈ Finset.range n, X i ω) ^ 2 /
          (n * ∑ i ∈ Finset.range n, X i ω ^ 2) - μ ^ 2 / m₂))
      Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0
        (ratioAsymptoticVar (μ / Real.sqrt m₂) (a / Real.sqrt m₂ ^ 3)
          (b / m₂ ^ 2)).toNNReal) := by
  have hLp2 : MemLp (X 0) 2 P := memLp_two_of_memLp_four hLp
  have hm₂_pos : 0 < m₂ := hm₂ ▸ second_moment_pos_of_ae_pos hpos hLp2
  set c : ℝ := Real.sqrt m₂
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hm₂_pos
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hc_sq : c ^ 2 = m₂ := Real.sq_sqrt hm₂_pos.le
  let Y : ℕ → Ω → ℝ := fun i ω ↦ X i ω / c
  have hindepY : iIndepFun Y P := hindep.comp (fun _ x ↦ x / c) (fun _ ↦ by fun_prop)
  have hidentY : ∀ i, IdentDistrib (Y i) (Y 0) P P :=
    fun i ↦ (hident i).comp (u := fun x ↦ x / c) (by fun_prop)
  have hposY : ∀ᵐ ω ∂P, 0 < Y 0 ω := by
    filter_upwards [hpos] with ω hω
    exact div_pos hω hc_pos
  have hLpY : MemLp (Y 0) 4 P :=
    MemLp.ae_eq (Eventually.of_forall fun ω ↦ by simp [Y, div_eq_inv_mul])
      (hLp.const_mul c⁻¹)
  have hμY : P[Y 0] = μ / c := by simp [Y, integral_div, hμ]
  have h2Y : P[fun ω ↦ Y 0 ω ^ 2] = 1 := by
    simp [Y, div_pow, integral_div, hm₂, hc_sq, hm₂_pos.ne']
  have haY : P[fun ω ↦ Y 0 ω ^ 3] = a / c ^ 3 := by
    simp [Y, div_pow, integral_div, ha]
  have hbY : P[fun ω ↦ Y 0 ω ^ 4] = b / m₂ ^ 2 := by
    have hc4 : c ^ 4 = m₂ ^ 2 := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc_sq]
    simp [Y, div_pow, integral_div, hb, hc4]
  have hnorm := prop_ratio_normality hindepY hidentY hposY hLpY hμY h2Y haY hbY
  refine hnorm.congr (fun n ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
  simp only [Y]
  rw [ratio_sum_sq_div_scale_invariant hc_ne n (fun i ↦ X i ω), div_pow, hc_sq]

/-! ### Half-Normal Moments, Law of Large Numbers, and Asymptotic Normality -/

/-- If `Z` has the standard normal law `N(0, 1)`, then `|Z|` has the standard half-normal law
`chiMeasure 1 1`. -/
theorem hasLaw_abs_stdNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ |Z ω|) (TauCeti.Probability.chiMeasure 1 1) P := by
  simpa using hZ.abs_gaussianReal (v := 1) one_ne_zero

/-- A random variable with the half-normal law `chiMeasure 1 1` is almost surely strictly
positive. -/
theorem ae_pos_of_hasLaw_halfNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    (hY : HasLaw Y (TauCeti.Probability.chiMeasure 1 1) P) :
    ∀ᵐ ω ∂P, 0 < Y ω :=
  ae_of_ae_map hY.aemeasurable
    (hY.map_eq.symm ▸ TauCeti.Probability.ae_pos_chiMeasure zero_lt_one)

/-- A random variable with the half-normal law `chiMeasure 1 1` belongs to `L^4(P)`. -/
theorem memLp_four_of_hasLaw_halfNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : HasLaw Y (TauCeti.Probability.chiMeasure 1 1) P) :
    MemLp Y 4 P := by
  have hid : MemLp (id : ℝ → ℝ) 4 (TauCeti.Probability.chiMeasure 1 1) := by
    refine (memLp_norm_rpow_iff (p := 4) (q := 4) aestronglyMeasurable_id
      (by norm_num) (by norm_num)).mp ?_
    have h44 : (4 : ℝ≥0∞) / 4 = 1 := ENNReal.div_self (by norm_num) (by norm_num)
    have hto : (4 : ℝ≥0∞).toReal = 4 := by norm_num
    rw [h44, hto, memLp_one_iff_integrable]
    have hint := TauCeti.Probability.integrable_pow_chiMeasure 1 1 4
    refine hint.congr ?_
    filter_upwards with x
    have hpow : ‖x‖ ^ (4 : ℝ) = ‖x‖ ^ (4 : ℕ) := Real.rpow_natCast ‖x‖ 4
    rw [id_eq, hpow]
    have h4 : ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 := by ring
    rw [h4, Real.norm_eq_abs, sq_abs]
    ring
  exact hY.memLp hid

/-- First moment `E[Y] = √(2 / π)` of a standard half-normal random variable `Y`. -/
theorem integral_halfNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    (hY : HasLaw Y (TauCeti.Probability.chiMeasure 1 1) P) :
    P[Y] = Real.sqrt (2 / Real.pi) := by
  rw [hY.integral_eq, TauCeti.Probability.integral_id_chiMeasure zero_le_one zero_lt_one]
  have h1 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  rw [h1, Real.Gamma_one, Real.Gamma_one_half_eq, one_mul, mul_one,
    Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2)]

/-- Second moment `E[Y^2] = 1` of a standard half-normal random variable `Y`. -/
theorem integral_sq_halfNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    (hY : HasLaw Y (TauCeti.Probability.chiMeasure 1 1) P) :
    P[fun ω ↦ Y ω ^ 2] = 1 := by
  have hcomp := hY.integral_comp (f := fun x : ℝ ↦ x ^ 2)
    ((measurable_id.pow_const 2).aestronglyMeasurable)
  simpa [Function.comp_def, TauCeti.Probability.integral_sq_chiMeasure zero_le_one zero_lt_one]
    using hcomp

/-- Third moment `E[Y^3] = 2 √(2 / π)` of a standard half-normal random variable `Y`. -/
theorem integral_cube_halfNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    (hY : HasLaw Y (TauCeti.Probability.chiMeasure 1 1) P) :
    P[fun ω ↦ Y ω ^ 3] = 2 * Real.sqrt (2 / Real.pi) := by
  have hcomp := hY.integral_comp (f := fun x : ℝ ↦ x ^ 3)
    ((measurable_id.pow_const 3).aestronglyMeasurable)
  change P[fun ω ↦ Y ω ^ 3] = ∫ x, x ^ 3 ∂TauCeti.Probability.chiMeasure 1 1 at hcomp
  rw [hcomp, TauCeti.Probability.integral_pow_chiMeasure zero_lt_one zero_lt_one 3]
  have h2 : ((1 : ℝ) + (3 : ℕ)) / 2 = 1 + 1 := by norm_num
  have hrpow : (2 : ℝ) ^ ((3 : ℕ) / (2 : ℝ)) = 2 * Real.sqrt 2 := by
    have hsplit : ((3 : ℕ) : ℝ) / 2 = 1 + 1 / 2 := by norm_num
    rw [hsplit, Real.rpow_add two_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [h2, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, Real.Gamma_one_half_eq, hrpow,
    Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2)]
  ring

/-- Fourth moment `E[Y^4] = 3` of a standard half-normal random variable `Y`. -/
theorem integral_fourth_halfNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    (hY : HasLaw Y (TauCeti.Probability.chiMeasure 1 1) P) :
    P[fun ω ↦ Y ω ^ 4] = 3 := by
  have hcomp := hY.integral_comp (f := fun x : ℝ ↦ x ^ 4)
    ((measurable_id.pow_const 4).aestronglyMeasurable)
  change P[fun ω ↦ Y ω ^ 4] = ∫ x, x ^ 4 ∂TauCeti.Probability.chiMeasure 1 1 at hcomp
  rw [hcomp, TauCeti.Probability.integral_pow_chiMeasure zero_lt_one zero_lt_one 4]
  have h52 : ((1 : ℝ) + (4 : ℕ)) / 2 = 3 / 2 + 1 := by norm_num
  have h32 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
  have hrpow : (2 : ℝ) ^ (((4 : ℕ) : ℝ) / 2) = 4 := by
    have h42 : ((4 : ℕ) : ℝ) / 2 = (2 : ℕ) := by norm_num
    rw [h42, Real.rpow_natCast]
    norm_num
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [h52, Real.Gamma_add_one (by norm_num), h32, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, hrpow]
  field_simp [hpi_ne]
  ring

/-- For `Z ~ N(0, 1)`, the absolute value `|Z|` belongs to `L^4(P)`. -/
theorem memLp_four_abs_stdNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) :
    MemLp (fun ω ↦ |Z ω|) 4 P :=
  memLp_four_of_hasLaw_halfNormal (hasLaw_abs_stdNormal hZ)

/-- First absolute moment `E[|Z|] = √(2 / π)` for `Z ~ N(0, 1)`. -/
theorem integral_abs_stdNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) :
    P[fun ω ↦ |Z ω|] = Real.sqrt (2 / Real.pi) :=
  integral_halfNormal (hasLaw_abs_stdNormal hZ)

/-- For `Z ~ N(0, 1)`, the expected length `E[|Z|] = √(2 / π)` is strictly less than `1` (and
not equal to `1`). -/
theorem integral_abs_stdNormal_ne_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) :
    P[fun ω ↦ |Z ω|] ≠ 1 := by
  rw [integral_abs_stdNormal hZ]
  have hlt : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  exact ne_of_lt ((Real.sqrt_lt' one_pos).mpr (by simpa using hlt))

/-- Second absolute moment `E[|Z|^2] = 1` for `Z ~ N(0, 1)`. -/
theorem integral_abs_sq_stdNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) :
    P[fun ω ↦ |Z ω| ^ 2] = 1 :=
  integral_sq_halfNormal (hasLaw_abs_stdNormal hZ)

/-- Third absolute moment `E[|Z|^3] = 2 √(2 / π)` for `Z ~ N(0, 1)`. -/
theorem integral_abs_cube_stdNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) :
    P[fun ω ↦ |Z ω| ^ 3] = 2 * Real.sqrt (2 / Real.pi) :=
  integral_cube_halfNormal (hasLaw_abs_stdNormal hZ)

/-- Fourth absolute moment `E[|Z|^4] = 3` for `Z ~ N(0, 1)`. -/
theorem integral_abs_fourth_stdNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) :
    P[fun ω ↦ |Z ω| ^ 4] = 3 :=
  integral_fourth_halfNormal (hasLaw_abs_stdNormal hZ)

/-- Explicit value `8 / π - 24 / π^2` of `ratioAsymptoticVar` at the standard half-normal moments
`(√(2/π), 2√(2/π), 3)`. -/
theorem ratioAsymptoticVar_halfNormal :
    ratioAsymptoticVar (Real.sqrt (2 / Real.pi)) (2 * Real.sqrt (2 / Real.pi)) 3 =
      8 / Real.pi - 24 / Real.pi ^ 2 := by
  rw [ratioAsymptoticVar_def]
  have hsq : Real.sqrt (2 / Real.pi) ^ 2 = 2 / Real.pi :=
    Real.sq_sqrt (div_nonneg zero_le_two Real.pi_pos.le)
  have h4 : Real.sqrt (2 / Real.pi) ^ 4 = (2 / Real.pi) ^ 2 := by
    calc Real.sqrt (2 / Real.pi) ^ 4 = (Real.sqrt (2 / Real.pi) ^ 2) ^ 2 := by ring
    _ = (2 / Real.pi) ^ 2 := by rw [hsq]
  have h3 : Real.sqrt (2 / Real.pi) ^ 3 * (2 * Real.sqrt (2 / Real.pi)) =
      2 * (2 / Real.pi) ^ 2 := by
    calc Real.sqrt (2 / Real.pi) ^ 3 * (2 * Real.sqrt (2 / Real.pi))
        = 2 * (Real.sqrt (2 / Real.pi) ^ 2) ^ 2 := by ring
      _ = 2 * (2 / Real.pi) ^ 2 := by rw [hsq]
  rw [h4, mul_assoc 4, h3, hsq]
  ring

/-- The half-normal ratio asymptotic variance `8 / π - 24 / π^2` is strictly positive. -/
theorem ratioAsymptoticVar_halfNormal_pos : 0 < 8 / Real.pi - 24 / Real.pi ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hgt : 3 < Real.pi := Real.pi_gt_three
  have hrew : 8 / Real.pi - 24 / Real.pi ^ 2 = 8 * (Real.pi - 3) / Real.pi ^ 2 := by
    field_simp [hpi.ne']
    ring
  rw [hrew]
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hgt)) (sq_pos_of_pos hpi)

/-- Convergence in probability `1 - s^2 / (n t) → 1 - 2 / π` for an i.i.d. sequence of standard
half-normal random variables. -/
theorem halfNormal_one_sub_ratio_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.chiMeasure 1 1) P) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ 1 - (∑ i ∈ Finset.range n, X i ω) ^ 2 /
        (n * ∑ i ∈ Finset.range n, X i ω ^ 2))
      Filter.atTop (fun _ ↦ 1 - 2 / Real.pi) := by
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦ (hlaw i).identDistrib (hlaw 0)
  have hLp2 : MemLp (X 0) 2 P :=
    memLp_two_of_memLp_four (memLp_four_of_hasLaw_halfNormal (hlaw 0))
  have hsq : Real.sqrt (2 / Real.pi) ^ 2 = 2 / Real.pi :=
    Real.sq_sqrt (div_nonneg zero_le_two Real.pi_pos.le)
  rw [← hsq]
  exact tendstoInMeasure_one_sub_ratio_sum_sq hindep hident hLp2
    (integral_halfNormal (hlaw 0)) (integral_sq_halfNormal (hlaw 0))

/-- Almost-sure convergence `1 - s^2 / (n t) → 1 - 2 / π` for an i.i.d. sequence of standard
half-normal random variables. -/
theorem halfNormal_one_sub_ratio_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.chiMeasure 1 1) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ 1 - (∑ i ∈ Finset.range n, X i ω) ^ 2 /
        ((n : ℝ) * ∑ i ∈ Finset.range n, X i ω ^ 2))
      Filter.atTop (𝓝 (1 - 2 / Real.pi)) := by
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦ (hlaw i).identDistrib (hlaw 0)
  have hLp2 : MemLp (X 0) 2 P :=
    memLp_two_of_memLp_four (memLp_four_of_hasLaw_halfNormal (hlaw 0))
  have hsq : Real.sqrt (2 / Real.pi) ^ 2 = 2 / Real.pi :=
    Real.sq_sqrt (div_nonneg zero_le_two Real.pi_pos.le)
  filter_upwards [ae_tendsto_ratio_sum_sq hindep hident hLp2
    (integral_halfNormal (hlaw 0)) (integral_sq_halfNormal (hlaw 0))] with ω hω
  rw [← hsq]
  exact tendsto_const_nhds.sub hω

/-- Asymptotic normality `√n (s^2 / (n t) - 2 / π) →^d N(0, 8 / π - 24 / π^2)` for an i.i.d.
sequence of standard half-normal random variables. -/
theorem halfNormal_ratio_normality {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.chiMeasure 1 1) P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt n *
        ((∑ i ∈ Finset.range n, X i ω) ^ 2 /
          (n * ∑ i ∈ Finset.range n, X i ω ^ 2) - 2 / Real.pi))
      Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (8 / Real.pi - 24 / Real.pi ^ 2).toNNReal) := by
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦ (hlaw i).identDistrib (hlaw 0)
  have hpos : ∀ᵐ ω ∂P, 0 < X 0 ω := ae_pos_of_hasLaw_halfNormal (hlaw 0)
  have hLp : MemLp (X 0) 4 P := memLp_four_of_hasLaw_halfNormal (hlaw 0)
  have hsq : Real.sqrt (2 / Real.pi) ^ 2 = 2 / Real.pi :=
    Real.sq_sqrt (div_nonneg zero_le_two Real.pi_pos.le)
  have h := prop_ratio_normality hindep hident hpos hLp
    (integral_halfNormal (hlaw 0)) (integral_sq_halfNormal (hlaw 0))
    (integral_cube_halfNormal (hlaw 0)) (integral_fourth_halfNormal (hlaw 0))
  rwa [hsq, ratioAsymptoticVar_halfNormal] at h

/-- Asymptotic normality `√n ((1 - s^2 / (n t)) - (1 - 2 / π)) →^d N(0, 8 / π - 24 / π^2)` for the
normalized squared distance `d^2 / n = 1 - s^2 / (n t)` of an i.i.d. half-normal sequence. -/
theorem halfNormal_one_sub_ratio_normality {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.chiMeasure 1 1) P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt n *
        ((1 - (∑ i ∈ Finset.range n, X i ω) ^ 2 /
          (n * ∑ i ∈ Finset.range n, X i ω ^ 2)) - (1 - 2 / Real.pi)))
      Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (8 / Real.pi - 24 / Real.pi ^ 2).toNNReal) := by
  set v : ℝ≥0 := (8 / Real.pi - 24 / Real.pi ^ 2).toNNReal
  have hneg : TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt n *
        ((1 - (∑ i ∈ Finset.range n, X i ω) ^ 2 /
          (n * ∑ i ∈ Finset.range n, X i ω ^ 2)) - (1 - 2 / Real.pi)))
      Filter.atTop (-(id : ℝ → ℝ)) (fun _ ↦ P) (gaussianReal 0 v) :=
    ((halfNormal_ratio_normality hindep hlaw).continuous_comp (g := fun x : ℝ ↦ -x)
      continuous_neg).congr
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        simp only [Function.comp_apply]
        ring)
      EventuallyEq.rfl
  have hlaw_neg : HasLaw (-(id : ℝ → ℝ)) (gaussianReal 0 v) (gaussianReal 0 v) := by
    simpa using gaussianReal_neg (HasLaw.id (μ := gaussianReal 0 v))
  refine ⟨hneg.forall_aemeasurable, measurable_id.aemeasurable, ?_⟩
  convert hneg.tendsto using 2
  congr 1
  apply ProbabilityMeasure.toMeasure_injective
  change (gaussianReal 0 v).map (id : ℝ → ℝ) = (gaussianReal 0 v).map (-(id : ℝ → ℝ))
  rw [Measure.map_id, hlaw_neg.map_eq]

end Papers.arxiv_2409_13046
