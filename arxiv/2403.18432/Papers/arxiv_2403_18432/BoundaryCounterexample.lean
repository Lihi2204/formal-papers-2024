module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torsten Reuter, Rainer Schwabe, "Poisson
   Regression in one Covariate on Massive Data", arXiv:2403.18432,
   https://arxiv.org/abs/2403.18432. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18432.PositiveSlope

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Strict-vs-Nonstrict Boundary Counterexample for Theorem 3.1(ii) and Corollary 3.3(ii)

This module constructs an explicit genuine continuous covariate density $f_X$ with compact
support $[-6, 1]$, unique $(1/2)$-quantile $q_{1/2} = 0$, subsampling proportion $\alpha = 1/2$,
slope $\beta_1 = -1 < 0$, and locally $D$-optimal design $f_{\xi^*} = f_X \mathbf{1}_{(-\infty, 0]}$
whose sensitivity function $\psi(x, \xi^*, -1)$ attains a two-root tangency at $x = 1 > 0$
with $\psi(1, \xi^*, -1) = \psi(0, \xi^*, -1)$.

This witnesses that replacing the preprint's strict threshold inequalities (`>` / `<` in
`ManuskriptPoisson.tex` lines 292–295 and 390–393) by non-strict inequalities (`≥` / `≤` in
`isLocallyDOptimalSubsampling_iff_negSlope_general`, `isLocallyDOptimalSubsampling_iff_negSlope`,
`isLocallyDOptimalSubsampling_iff_posSlope_general`, and
`isLocallyDOptimalSubsampling_iff_posSlope_repaired`) is mathematically necessary for the forward
implication of Theorem 3.1(ii) and Corollary 3.3(ii) at the two-root tangency boundary.

## Main declarations

* `Papers.arxiv_2403_18432.strict_negSlope_boundary_counterexample_witness`: explicit witness
  showing that `f_ξ_star = f_X * 1_{(-∞, q_{1/2}]}` is locally $D$-optimal for $\beta_1 = -1$
  with unique $(1/2)$-quantile $q_{1/2} = 0$, while $\psi(1, \xi^*, -1) = \psi(0, \xi^*, -1)$
  and no two-interval representation exists.
* `Papers.arxiv_2403_18432.not_theo_support_strict_threshold`: refutation of the literal
  strict-inequality version of Theorem 3.1 (`ManuskriptPoisson.tex`, lines 292–295).
* `Papers.arxiv_2403_18432.not_cor_support_positiveslope_strict_threshold`: refutation of the
  literal strict-inequality version of Corollary 3.3 (`ManuskriptPoisson.tex`, lines 390–393,
  even with $q_{1-\alpha}$ repaired).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2403_18432

/-! ### 1. Exact Exponential-Moment Integrals on Fixed Intervals -/

private noncomputable def antiderivExpNeg : ℕ → ℝ → ℝ
  | 0 => fun x ↦ -Real.exp (-x)
  | 1 => fun x ↦ -(x + 1) * Real.exp (-x)
  | _ + 2 => fun x ↦ -(x ^ 2 + 2 * x + 2) * Real.exp (-x)

private lemma hasDerivAt_antiderivExpNeg (k : ℕ) (hk : k ≤ 2) (x : ℝ) :
    HasDerivAt (antiderivExpNeg k) (x ^ k * Real.exp (-x)) x := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  interval_cases k
  · have h0 : antiderivExpNeg 0 = fun t : ℝ ↦ -Real.exp (-t) := rfl
    rw [h0]
    convert hexp.fun_neg using 1
    simp
  · have h1 : antiderivExpNeg 1 = fun t : ℝ ↦ -(t + 1) * Real.exp (-t) := rfl
    have hlin : HasDerivAt (fun t : ℝ ↦ -(t + 1)) (-1) x := by
      convert ((hasDerivAt_id' x).add_const (1 : ℝ)).fun_neg using 1
    rw [h1]
    convert hlin.fun_mul hexp using 1
    ring
  · have h2 : antiderivExpNeg 2 = fun t : ℝ ↦ -(t ^ 2 + 2 * t + 2) * Real.exp (-t) := rfl
    have hquad : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 + 2 * t + 2)) (-(2 * x + 2)) x := by
      have ha := (hasDerivAt_pow 2 x).fun_add ((hasDerivAt_id' x).const_mul 2)
      convert (ha.add_const (2 : ℝ)).fun_neg using 1
      ring
    rw [h2]
    convert hquad.fun_mul hexp using 1
    ring

private lemma intervalIntegral_pow_mul_exp_neg (a b : ℝ) {k : ℕ} (hk : k ≤ 2) :
    ∫ x in a..b, x ^ k * Real.exp (-x) = antiderivExpNeg k b - antiderivExpNeg k a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_antiderivExpNeg k hk x)
    (((continuous_pow k).mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable a b)

private noncomputable def segMomA (k : ℕ) : ℝ :=
  antiderivExpNeg k (-2) - antiderivExpNeg k (-6)

private noncomputable def segMomB (k : ℕ) : ℝ :=
  antiderivExpNeg k (-1 / 4) - antiderivExpNeg k (-2)

private noncomputable def segMomC (k : ℕ) : ℝ :=
  antiderivExpNeg k 0 - antiderivExpNeg k (-1 / 4)

private lemma setIntegral_Ico_pow_exp_neg {a b : ℝ} (hab : a ≤ b) {k : ℕ} (hk : k ≤ 2) :
    ∫ x in Set.Ico a b, x ^ k * Real.exp (-x) =
      antiderivExpNeg k b - antiderivExpNeg k a := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral_pow_mul_exp_neg a b hk

private lemma setIntegral_Icc_pow_exp_neg {a b : ℝ} (hab : a ≤ b) {k : ℕ} (hk : k ≤ 2) :
    ∫ x in Set.Icc a b, x ^ k * Real.exp (-x) =
      antiderivExpNeg k b - antiderivExpNeg k a := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral_pow_mul_exp_neg a b hk

private lemma segMomA_zero : segMomA 0 = Real.exp 6 - Real.exp 2 := by
  simp only [segMomA, antiderivExpNeg, neg_neg]; ring

private lemma segMomA_one : segMomA 1 = Real.exp 2 - 5 * Real.exp 6 := by
  simp only [segMomA, antiderivExpNeg, neg_neg]; ring

private lemma segMomA_two : segMomA 2 = 26 * Real.exp 6 - 2 * Real.exp 2 := by
  simp only [segMomA, antiderivExpNeg, neg_neg]; ring

private lemma segMomB_zero : segMomB 0 = Real.exp 2 - Real.exp (1 / 4) := by
  simp only [segMomB, antiderivExpNeg, neg_div, neg_neg]; ring

private lemma segMomB_one : segMomB 1 = -(Real.exp 2 + (3 / 4) * Real.exp (1 / 4)) := by
  simp only [segMomB, antiderivExpNeg, neg_div, neg_neg]; ring

private lemma segMomB_two : segMomB 2 = 2 * Real.exp 2 - (25 / 16) * Real.exp (1 / 4) := by
  simp only [segMomB, antiderivExpNeg, neg_div, neg_neg]; ring

private lemma segMomC_zero : segMomC 0 = Real.exp (1 / 4) - 1 := by
  simp only [segMomC, antiderivExpNeg, neg_div, neg_neg, neg_zero, Real.exp_zero]; ring

private lemma segMomC_one : segMomC 1 = (3 / 4) * Real.exp (1 / 4) - 1 := by
  simp only [segMomC, antiderivExpNeg, neg_div, neg_neg, neg_zero, Real.exp_zero]; ring

private lemma segMomC_two : segMomC 2 = (25 / 16) * Real.exp (1 / 4) - 2 := by
  simp only [segMomC, antiderivExpNeg, neg_div, neg_neg, neg_zero, Real.exp_zero]; ring

/-! ### 2. Numerical Bounds and IVT Weight Selection -/

private lemma exp_one_bounds :
    (2718 : ℝ) / 1000 < Real.exp 1 ∧ Real.exp 1 < 2719 / 1000 := by
  have hlo := Real.sum_le_exp_of_nonneg zero_le_one 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    one_pow] at hlo
  norm_num at hlo
  have hhi := Real.exp_bound (by norm_num : |(1 : ℝ)| ≤ 1) (by decide : 0 < 7)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    one_pow, abs_one] at hhi
  norm_num at hhi
  rw [abs_le] at hhi
  exact ⟨by linarith, by linarith [hhi.2]⟩

private lemma exp_quarter_bounds :
    (1281 / 1000 : ℝ) < Real.exp (1 / 4) ∧ Real.exp (1 / 4) < 1285 / 1000 := by
  have hpow : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  obtain ⟨h1, h2⟩ := exp_one_bounds
  constructor
  · rw [← pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by norm_num : 4 ≠ 0), hpow]
    linarith [show ((1281 / 1000 : ℝ) ^ 4) < 2718 / 1000 by norm_num]
  · rw [← pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : 4 ≠ 0), hpow]
    linarith [show (2719 / 1000 : ℝ) < (1285 / 1000 : ℝ) ^ 4 by norm_num]

private lemma exp_two_bounds :
    (7387 : ℝ) / 1000 < Real.exp 2 ∧ Real.exp 2 < 7393 / 1000 := by
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  obtain ⟨hlo, hhi⟩ := exp_one_bounds
  rw [h2]
  constructor <;> nlinarith

private lemma exp_six_bounds :
    (403 : ℝ) < Real.exp 6 ∧ Real.exp 6 < 405 := by
  have h6 : Real.exp 6 = Real.exp 2 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  obtain ⟨hlo, hhi⟩ := exp_two_bounds
  rw [h6]
  have hlo2 : (54567 : ℝ) / 1000 < Real.exp 2 ^ 2 := by nlinarith
  have hhi2 : Real.exp 2 ^ 2 < 54657 / 1000 := by nlinarith
  constructor <;> nlinarith

private lemma segMomC_zero_sub_two_pos : 0 < segMomC 0 - segMomC 2 := by
  rw [segMomC_zero, segMomC_two]
  linarith [exp_quarter_bounds.2]

private lemma segMomA_two_sub_zero_pos : 0 < segMomA 2 - segMomA 0 := by
  rw [segMomA_two, segMomA_zero]
  linarith [exp_six_bounds.1, exp_two_bounds.2]

private lemma segMomB_two_sub_zero_pos : 0 < segMomB 2 - segMomB 0 := by
  rw [segMomB_two, segMomB_zero]
  linarith [exp_two_bounds.1, exp_quarter_bounds.2]

private noncomputable def weightC (t : ℝ) : ℝ :=
  ((1 - t) * (segMomA 2 - segMomA 0) + t * (segMomB 2 - segMomB 0)) / (segMomC 0 - segMomC 2)

private lemma weightC_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 < weightC t := by
  unfold weightC
  refine div_pos ?_ segMomC_zero_sub_two_pos
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simpa using segMomA_two_sub_zero_pos
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) segMomA_two_sub_zero_pos.le)
      (mul_pos ht0' segMomB_two_sub_zero_pos)

private noncomputable def mixMom (t : ℝ) (k : ℕ) : ℝ :=
  (1 - t) * segMomA k + t * segMomB k + weightC t * segMomC k

private lemma mixMom_two_eq_zero (t : ℝ) : mixMom t 2 = mixMom t 0 := by
  have hden : segMomC 0 - segMomC 2 ≠ 0 := segMomC_zero_sub_two_pos.ne'
  simp only [mixMom, weightC]
  field_simp [hden]
  ring

private noncomputable def balanceFn (t : ℝ) : ℝ :=
  -mixMom t 1 - ((Real.exp 1 - 2) / 2) * mixMom t 2

private lemma continuous_balanceFn : Continuous balanceFn := by
  unfold balanceFn mixMom weightC
  fun_prop

private lemma balanceFn_zero_neg : balanceFn 0 < 0 := by
  have hden : 0 < segMomC 0 - segMomC 2 := segMomC_zero_sub_two_pos
  have heq : (segMomC 0 - segMomC 2) * (-mixMom 0 1 - ((Real.exp 1 - 2) / 2) * mixMom 0 2) =
      ((-segMomA 1) * (segMomC 0 - segMomC 2) + (segMomA 2 - segMomA 0) * (-segMomC 1)) -
        ((Real.exp 1 - 2) / 2) *
          (segMomA 2 * (segMomC 0 - segMomC 2) + (segMomA 2 - segMomA 0) * segMomC 2) := by
    simp only [mixMom, weightC, sub_zero, one_mul, zero_mul, add_zero]
    field_simp [hden.ne']
    ring
  obtain ⟨hq_lo, hq_hi⟩ := exp_quarter_bounds
  obtain ⟨he1_lo, he1_hi⟩ := exp_one_bounds
  obtain ⟨he2_lo, he2_hi⟩ := exp_two_bounds
  obtain ⟨he6_lo, he6_hi⟩ := exp_six_bounds
  have hC02_lo : (277 : ℝ) / 1000 < segMomC 0 - segMomC 2 := by
    rw [segMomC_zero, segMomC_two]; linarith
  have hC02_hi : segMomC 0 - segMomC 2 < 280 / 1000 := by
    rw [segMomC_zero, segMomC_two]; linarith
  have hnC1_hi : -segMomC 1 < 40 / 1000 := by rw [segMomC_one]; linarith
  have hC2_lo : (1 / 1000 : ℝ) < segMomC 2 := by rw [segMomC_two]; linarith
  have hA1_hi : -segMomA 1 < 2018 := by rw [segMomA_one]; linarith
  have hA2_lo : (10463 : ℝ) < segMomA 2 := by rw [segMomA_two]; linarith
  have hA2_hi : segMomA 2 < 10516 := by rw [segMomA_two]; linarith
  have hA20_lo : (10065 : ℝ) < segMomA 2 - segMomA 0 := by
    rw [segMomA_two, segMomA_zero]; linarith
  have hA20_hi : segMomA 2 - segMomA 0 < 10119 := by
    rw [segMomA_two, segMomA_zero]; linarith
  have h1 : (-segMomA 1) * (segMomC 0 - segMomC 2) < 2018 * (280 / 1000) := by nlinarith
  have h2 : (segMomA 2 - segMomA 0) * (-segMomC 1) < 10119 * (40 / 1000) := by nlinarith
  have h3 : 10463 * (277 / 1000) < segMomA 2 * (segMomC 0 - segMomC 2) := by nlinarith
  have h4 : 10065 * (1 / 1000) < (segMomA 2 - segMomA 0) * segMomC 2 := by nlinarith
  have h5 : (359 / 1000 : ℝ) < (Real.exp 1 - 2) / 2 := by linarith
  have h6 : (359 / 1000 : ℝ) * (10463 * (277 / 1000) + 10065 * (1 / 1000)) <
      ((Real.exp 1 - 2) / 2) *
        (segMomA 2 * (segMomC 0 - segMomC 2) + (segMomA 2 - segMomA 0) * segMomC 2) := by
    nlinarith
  have hprod : (segMomC 0 - segMomC 2) * balanceFn 0 < 0 := by
    rw [balanceFn, heq]; linarith
  nlinarith

private lemma balanceFn_one_pos : 0 < balanceFn 1 := by
  have hden : 0 < segMomC 0 - segMomC 2 := segMomC_zero_sub_two_pos
  have heq : (segMomC 0 - segMomC 2) * (-mixMom 1 1 - ((Real.exp 1 - 2) / 2) * mixMom 1 2) =
      ((-segMomB 1) * (segMomC 0 - segMomC 2) + (segMomB 2 - segMomB 0) * (-segMomC 1)) -
        ((Real.exp 1 - 2) / 2) *
          (segMomB 2 * (segMomC 0 - segMomC 2) + (segMomB 2 - segMomB 0) * segMomC 2) := by
    simp only [mixMom, weightC, sub_self, zero_mul, zero_add, one_mul]
    field_simp [hden.ne']
    ring
  obtain ⟨hq_lo, hq_hi⟩ := exp_quarter_bounds
  obtain ⟨he1_lo, he1_hi⟩ := exp_one_bounds
  obtain ⟨he2_lo, he2_hi⟩ := exp_two_bounds
  have hC02_lo : (277 : ℝ) / 1000 < segMomC 0 - segMomC 2 := by
    rw [segMomC_zero, segMomC_two]; linarith
  have hC02_hi : segMomC 0 - segMomC 2 < 280 / 1000 := by
    rw [segMomC_zero, segMomC_two]; linarith
  have hnC1_lo : (36 / 1000 : ℝ) < -segMomC 1 := by rw [segMomC_one]; linarith
  have hC2_hi : segMomC 2 < 8 / 1000 := by rw [segMomC_two]; linarith
  have hB1_lo : (8347 / 1000 : ℝ) < -segMomB 1 := by rw [segMomB_one]; linarith
  have hB2_hi : segMomB 2 < 12785 / 1000 := by rw [segMomB_two]; linarith
  have hB20_lo : (6660 / 1000 : ℝ) < segMomB 2 - segMomB 0 := by
    rw [segMomB_two, segMomB_zero]; linarith
  have hB20_hi : segMomB 2 - segMomB 0 < 6674 / 1000 := by
    rw [segMomB_two, segMomB_zero]; linarith
  have h1 : (8347 / 1000 : ℝ) * (277 / 1000) < (-segMomB 1) * (segMomC 0 - segMomC 2) := by
    nlinarith
  have h2 : (6660 / 1000 : ℝ) * (36 / 1000) < (segMomB 2 - segMomB 0) * (-segMomC 1) := by
    nlinarith
  have h3 : segMomB 2 * (segMomC 0 - segMomC 2) < (12785 / 1000) * (280 / 1000) := by nlinarith
  have h4 : (segMomB 2 - segMomB 0) * segMomC 2 < (6674 / 1000) * (8 / 1000) := by nlinarith
  have h5 : (Real.exp 1 - 2) / 2 < 360 / 1000 := by linarith
  have h6 : 0 < segMomB 2 * (segMomC 0 - segMomC 2) + (segMomB 2 - segMomB 0) * segMomC 2 := by
    have hB2_pos : 0 < segMomB 2 := by rw [segMomB_two]; linarith
    have hC2_pos : 0 < segMomC 2 := by rw [segMomC_two]; linarith
    nlinarith
  have h7 : ((Real.exp 1 - 2) / 2) *
      (segMomB 2 * (segMomC 0 - segMomC 2) + (segMomB 2 - segMomB 0) * segMomC 2) <
      (360 / 1000 : ℝ) * ((12785 / 1000) * (280 / 1000) + (6674 / 1000) * (8 / 1000)) := by
    nlinarith
  have hprod : 0 < (segMomC 0 - segMomC 2) * balanceFn 1 := by
    rw [balanceFn, heq]; linarith
  nlinarith

private lemma exists_balanced_weight :
    ∃ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧ balanceFn t = 0 := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc h01 continuous_balanceFn.continuousOn
    ⟨balanceFn_zero_neg.le, balanceFn_one_pos.le⟩
  refine ⟨t, ⟨lt_of_le_of_ne ht_mem.1 fun h ↦ ?_, lt_of_le_of_ne ht_mem.2 fun h ↦ ?_⟩, ht_eq⟩
  · subst h; linarith [balanceFn_zero_neg]
  · subst h; linarith [balanceFn_one_pos]

/-! ### 3. Construction of the Covariate Density and Subsampling Design -/

private noncomputable def tStar : ℝ := exists_balanced_weight.choose

private lemma tStar_mem : tStar ∈ Set.Ioo (0 : ℝ) 1 := exists_balanced_weight.choose_spec.1

private lemma balanceFn_tStar : balanceFn tStar = 0 := exists_balanced_weight.choose_spec.2

private noncomputable def rawDensity : ℝ → ℝ :=
  fun x ↦
    (Set.Ico (-6 : ℝ) (-2)).indicator (fun _ ↦ 1 - tStar) x +
      (Set.Ico (-2 : ℝ) (-1 / 4)).indicator (fun _ ↦ tStar) x +
      (Set.Icc (-1 / 4 : ℝ) 0).indicator (fun _ ↦ weightC tStar) x

private lemma measurable_rawDensity : Measurable rawDensity := by
  unfold rawDensity
  exact ((measurable_const.indicator measurableSet_Ico).add
    (measurable_const.indicator measurableSet_Ico)).add
    (measurable_const.indicator measurableSet_Icc)

private lemma rawDensity_nonneg (x : ℝ) : 0 ≤ rawDensity x := by
  have ht := tStar_mem
  have hw := weightC_pos ht.1.le ht.2.le
  unfold rawDensity
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact Set.indicator_nonneg (fun _ _ ↦ sub_nonneg.mpr ht.2.le) _
  · exact Set.indicator_nonneg (fun _ _ ↦ ht.1.le) _
  · exact Set.indicator_nonneg (fun _ _ ↦ hw.le) _

private noncomputable def rawMinWeight : ℝ := min (1 - tStar) (min tStar (weightC tStar))

private lemma rawMinWeight_pos : 0 < rawMinWeight := by
  have ht := tStar_mem
  have hw := weightC_pos ht.1.le ht.2.le
  exact lt_min (sub_pos.mpr ht.2) (lt_min ht.1 hw)

private lemma rawMinWeight_le_rawDensity {x : ℝ} (hx : x ∈ Set.Icc (-6 : ℝ) 0) :
    rawMinWeight ≤ rawDensity x := by
  unfold rawDensity rawMinWeight
  rcases lt_or_ge x (-2) with hx2 | hx2
  · have hA : x ∈ Set.Ico (-6 : ℝ) (-2) := ⟨hx.1, hx2⟩
    have hB : x ∉ Set.Ico (-2 : ℝ) (-1 / 4) := fun h ↦ not_le.mpr hx2 h.1
    have hC : x ∉ Set.Icc (-1 / 4 : ℝ) 0 := fun h ↦ by linarith [h.1]
    simp only [Set.indicator_of_mem hA, Set.indicator_of_notMem hB, Set.indicator_of_notMem hC,
      add_zero]
    exact min_le_left _ _
  · rcases lt_or_ge x (-1 / 4) with hx4 | hx4
    · have hA : x ∉ Set.Ico (-6 : ℝ) (-2) := fun h ↦ not_le.mpr h.2 hx2
      have hB : x ∈ Set.Ico (-2 : ℝ) (-1 / 4) := ⟨hx2, hx4⟩
      have hC : x ∉ Set.Icc (-1 / 4 : ℝ) 0 := fun h ↦ not_le.mpr hx4 h.1
      simp only [Set.indicator_of_notMem hA, Set.indicator_of_mem hB, Set.indicator_of_notMem hC,
        zero_add, add_zero]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · have hA : x ∉ Set.Ico (-6 : ℝ) (-2) := fun h ↦ by linarith [h.2]
      have hB : x ∉ Set.Ico (-2 : ℝ) (-1 / 4) := fun h ↦ not_le.mpr h.2 hx4
      have hC : x ∈ Set.Icc (-1 / 4 : ℝ) 0 := ⟨hx4, hx.2⟩
      simp only [Set.indicator_of_notMem hA, Set.indicator_of_notMem hB, Set.indicator_of_mem hC,
        zero_add]
      exact (min_le_right _ _).trans (min_le_right _ _)

private lemma rawDensity_eq_zero_of_not_mem {x : ℝ} (hx : x ∉ Set.Icc (-6 : ℝ) 0) :
    rawDensity x = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  unfold rawDensity
  have hA : x ∉ Set.Ico (-6 : ℝ) (-2) := fun h ↦ by rcases hx with h' | h' <;> linarith [h.1, h.2]
  have hB : x ∉ Set.Ico (-2 : ℝ) (-1 / 4) := fun h ↦ by
    rcases hx with h' | h' <;> linarith [h.1, h.2]
  have hC : x ∉ Set.Icc (-1 / 4 : ℝ) 0 := fun h ↦ by rcases hx with h' | h' <;> linarith [h.1, h.2]
  simp [hA, hB, hC]

private lemma integrable_rawDensity : Integrable rawDensity := by
  unfold rawDensity
  have h1 : Integrable ((Set.Ico (-6 : ℝ) (-2)).indicator (fun _ ↦ 1 - tStar)) :=
    ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ 1 - tStar) (Set.Icc (-6) (-2)))
      |>.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  have h2 : Integrable ((Set.Ico (-2 : ℝ) (-1 / 4)).indicator (fun _ ↦ tStar)) :=
    ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ tStar) (Set.Icc (-2) (-1 / 4)))
      |>.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  have h3 : Integrable ((Set.Icc (-1 / 4 : ℝ) 0).indicator (fun _ ↦ weightC tStar)) :=
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ weightC tStar) (Set.Icc (-1 / 4) 0))
      |>.integrableOn_Icc.integrable_indicator measurableSet_Icc
  exact (h1.add h2).add h3

private noncomputable def rawMass : ℝ := ∫ x : ℝ, rawDensity x

private lemma rawMass_pos : 0 < rawMass := by
  have hA : ∫ x : ℝ, (Set.Ico (-6 : ℝ) (-2)).indicator (fun _ ↦ 1 - tStar) x =
      (1 - tStar) * 4 := by
    rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, Measure.real_def,
      Real.volume_Ico, ENNReal.toReal_ofReal (by norm_num)]
    ring
  have hB : ∫ x : ℝ, (Set.Ico (-2 : ℝ) (-1 / 4)).indicator (fun _ ↦ tStar) x =
      tStar * (7 / 4) := by
    rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, Measure.real_def,
      Real.volume_Ico, ENNReal.toReal_ofReal (by norm_num)]
    ring
  have hC : ∫ x : ℝ, (Set.Icc (-1 / 4 : ℝ) 0).indicator (fun _ ↦ weightC tStar) x =
      weightC tStar * (1 / 4) := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    ring
  have h1 : Integrable ((Set.Ico (-6 : ℝ) (-2)).indicator (fun _ ↦ 1 - tStar)) :=
    ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ 1 - tStar) (Set.Icc (-6) (-2)))
      |>.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  have h2 : Integrable ((Set.Ico (-2 : ℝ) (-1 / 4)).indicator (fun _ ↦ tStar)) :=
    ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ tStar) (Set.Icc (-2) (-1 / 4)))
      |>.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  have h3 : Integrable ((Set.Icc (-1 / 4 : ℝ) 0).indicator (fun _ ↦ weightC tStar)) :=
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ weightC tStar) (Set.Icc (-1 / 4) 0))
      |>.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hsum : rawMass = (1 - tStar) * 4 + tStar * (7 / 4) + weightC tStar * (1 / 4) := by
    unfold rawMass rawDensity
    rw [integral_add (h1.fun_add h2) h3, integral_add h1 h2, hA, hB, hC]
  have ht := tStar_mem
  have hw := weightC_pos ht.1.le ht.2.le
  nlinarith [ht.1, ht.2, hw]

/-- Explicit compactly supported covariate density on $[-6, 1]$ exhibiting a two-root tangency
at $x = 1$ for the optimal half-sample design on $(-\infty, 0]$. -/
def boundaryDensity : ℝ → ℝ :=
  fun x ↦ (1 / (2 * rawMass)) * rawDensity x +
    (1 / 2) * (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ 1) x

/-- Optimal half-sample design $f_{\xi^*} = f_X \mathbf{1}_{(-\infty, 0]}$ for
`boundaryDensity`. -/
def boundarySubsample : ℝ → ℝ :=
  fun x ↦ (1 / (2 * rawMass)) * rawDensity x

private lemma boundarySubsample_eq_indicator :
    boundarySubsample = indicatorDesign boundaryDensity (Set.Iic 0) := by
  ext x
  rw [indicatorDesign_apply]
  unfold boundarySubsample boundaryDensity
  by_cases hx0 : x ≤ 0
  · have hnot : x ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ not_le.mpr h.1 hx0
    simp [Set.mem_Iic.mpr hx0, hnot]
  · have hnot : x ∉ Set.Icc (-6 : ℝ) 0 := fun h ↦ hx0 h.2
    simp [Set.mem_Iic, hx0, rawDensity_eq_zero_of_not_mem hnot]

private lemma boundaryDensity_pos_of_mem {x : ℝ} (hx : x ∈ Set.Icc (-6 : ℝ) 1) :
    0 < boundaryDensity x := by
  unfold boundaryDensity
  rcases le_or_gt x 0 with hx0 | hx0
  · have h1 : 0 < (1 / (2 * rawMass)) * rawDensity x :=
      mul_pos (div_pos one_pos (mul_pos two_pos rawMass_pos))
        (rawMinWeight_pos.trans_le (rawMinWeight_le_rawDensity ⟨hx.1, hx0⟩))
    have h2 : 0 ≤ (1 / 2 : ℝ) * (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ 1) x :=
      mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    linarith
  · have h1 : 0 ≤ (1 / (2 * rawMass)) * rawDensity x :=
      mul_nonneg (div_nonneg zero_le_one (mul_nonneg two_pos.le rawMass_pos.le))
        (rawDensity_nonneg x)
    have hmem : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx0, hx.2⟩
    have h2 : (0 : ℝ) < (1 / 2) * (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ 1) x := by
      simp [hmem]
    linarith

private lemma isCovariateDensity_boundaryDensity : IsCovariateDensity boundaryDensity := by
  rw [isCovariateDensity_def]
  refine ⟨?_, ?_, ?_⟩
  · unfold boundaryDensity
    exact (measurable_const.mul measurable_rawDensity).add
      (measurable_const.mul (measurable_const.indicator measurableSet_Ioc))
  · intro x
    unfold boundaryDensity
    exact add_nonneg
      (mul_nonneg (div_nonneg zero_le_one (mul_nonneg two_pos.le rawMass_pos.le))
        (rawDensity_nonneg x))
      (mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
  · unfold boundaryDensity
    have hi1 : Integrable (fun x : ℝ ↦ (1 / (2 * rawMass)) * rawDensity x) :=
      integrable_rawDensity.const_mul _
    have hi2_ind : Integrable ((Set.Ioc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ))) :=
      ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 1))
        |>.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        |>.integrable_indicator measurableSet_Ioc
    have hi2 : Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ 1) x) :=
      hi2_ind.const_mul _
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
      integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]
    change (1 / (2 * rawMass)) * rawMass + (1 / 2) * (1 - 0) = 1
    have hrm : rawMass ≠ 0 := rawMass_pos.ne'
    field_simp [hrm]
    ring

private lemma hasFiniteTiltMoment_boundaryDensity :
    HasFiniteTiltMoment boundaryDensity (-1) := by
  rw [hasFiniteTiltMoment_def]
  have hsupp : ∀ x ∉ Set.Icc (-6 : ℝ) 1,
      x ^ 2 * Real.exp (-1 * x) * boundaryDensity x = 0 := by
    intro x hx
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    have hx1 : x ∉ Set.Icc (-6 : ℝ) 0 := fun h ↦ by rcases hx with h' | h' <;> linarith [h.1, h.2]
    have hx2 : x ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ by rcases hx with h' | h' <;> linarith [h.1, h.2]
    simp [boundaryDensity, rawDensity_eq_zero_of_not_mem hx1, hx2]
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ 2 * Real.exp (-1 * x)) (Set.Icc (-6 : ℝ) 1) :=
    ((continuous_pow 2).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      |>.continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine (isCovariateDensity_boundaryDensity.integrable.const_mul C).mono ?_ ?_
  · exact ((measurable_id.pow_const 2).mul (measurable_const.mul measurable_id).exp).mul
      isCovariateDensity_boundaryDensity.measurable |>.aestronglyMeasurable
  · filter_upwards with x
    by_cases hx : x ∈ Set.Icc (-6 : ℝ) 1
    · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg x) (Real.exp_nonneg _))
          (isCovariateDensity_boundaryDensity.nonneg x)),
        Real.norm_of_nonneg (mul_nonneg ((norm_nonneg _).trans (hC x hx))
          (isCovariateDensity_boundaryDensity.nonneg x))]
      have hbd : x ^ 2 * Real.exp (-1 * x) ≤ C := by
        simpa [Real.norm_of_nonneg (mul_nonneg (sq_nonneg x) (Real.exp_nonneg _))] using hC x hx
      exact mul_le_mul_of_nonneg_right hbd (isCovariateDensity_boundaryDensity.nonneg x)
    · rw [hsupp x hx, norm_zero]
      exact norm_nonneg _

private lemma isSubsamplingDesign_boundarySubsample :
    IsSubsamplingDesign boundaryDensity (1 / 2) boundarySubsample := by
  rw [boundarySubsample_eq_indicator]
  refine isSubsamplingDesign_indicator isCovariateDensity_boundaryDensity measurableSet_Iic ?_
  have heq : (Set.Iic (0 : ℝ)).indicator boundaryDensity =
      fun x ↦ (1 / (2 * rawMass)) * rawDensity x := by
    ext x
    by_cases hx : x ≤ 0
    · have hnot : x ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ not_le.mpr h.1 hx
      simp [boundaryDensity, Set.mem_Iic.mpr hx, hnot]
    · have hnot : x ∉ Set.Icc (-6 : ℝ) 0 := fun h ↦ hx h.2
      simp [Set.mem_Iic, hx, rawDensity_eq_zero_of_not_mem hnot]
  rw [← integral_indicator measurableSet_Iic, heq, integral_const_mul]
  change (1 / (2 * rawMass)) * rawMass = 1 / 2
  have hrm : rawMass ≠ 0 := rawMass_pos.ne'
  field_simp [hrm]

private lemma covariateCdf_boundaryDensity_zero :
    covariateCdf boundaryDensity 0 = 1 / 2 := by
  rw [isCovariateDensity_boundaryDensity.covariateCdf_eq_setIntegral 0,
    ← integral_indicator measurableSet_Iic]
  have h_ind : (Set.Iic (0 : ℝ)).indicator boundaryDensity =
      indicatorDesign boundaryDensity (Set.Iic 0) := by
    funext x; rw [indicatorDesign_apply]
  rw [h_ind, ← boundarySubsample_eq_indicator]
  exact isSubsamplingDesign_boundarySubsample.integral_eq

private lemma covariateCdf_boundaryDensity_of_pos {x : ℝ} (hx : 0 < x) :
    1 / 2 < covariateCdf boundaryDensity x := by
  rw [isCovariateDensity_boundaryDensity.covariateCdf_eq_setIntegral x]
  have hsplit : Set.Iic x = Set.Iic 0 ∪ Set.Ioc 0 x := (Set.Iic_union_Ioc_eq_Iic hx.le).symm
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 x) :=
    Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_le.mpr hz2.1 hz1
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
    isCovariateDensity_boundaryDensity.integrable.integrableOn
    isCovariateDensity_boundaryDensity.integrable.integrableOn,
    ← isCovariateDensity_boundaryDensity.covariateCdf_eq_setIntegral 0,
    covariateCdf_boundaryDensity_zero]
  have hpos : 0 < ∫ z in Set.Ioc (0 : ℝ) x, boundaryDensity z := by
    have hsub : Set.Ioc (0 : ℝ) (min x 1) ⊆ Set.Ioc 0 x :=
      Set.Ioc_subset_Ioc_right (min_le_left x 1)
    have hle : ∫ z in Set.Ioc (0 : ℝ) (min x 1), boundaryDensity z ≤
        ∫ z in Set.Ioc (0 : ℝ) x, boundaryDensity z :=
      setIntegral_mono_set isCovariateDensity_boundaryDensity.integrable.integrableOn
        (Eventually.of_forall fun z ↦ isCovariateDensity_boundaryDensity.nonneg z)
        (Eventually.of_forall hsub)
    have heval : ∫ z in Set.Ioc (0 : ℝ) (min x 1), boundaryDensity z = (1 / 2) * min x 1 := by
      have hcon : ∫ z in Set.Ioc (0 : ℝ) (min x 1), boundaryDensity z =
          ∫ _ in Set.Ioc (0 : ℝ) (min x 1), (1 / 2 : ℝ) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
        have hnot : z ∉ Set.Icc (-6 : ℝ) 0 := fun h ↦ not_le.mpr hz.1 h.2
        have hmem : z ∈ Set.Ioc (0 : ℝ) 1 := ⟨hz.1, hz.2.trans (min_le_right x 1)⟩
        simp [boundaryDensity, rawDensity_eq_zero_of_not_mem hnot, hmem]
      rw [hcon, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith [lt_min hx zero_lt_one])]
      ring
    have hm_pos : 0 < min x 1 := lt_min hx zero_lt_one
    linarith
  linarith

private lemma covariateQuantile_boundaryDensity_half :
    covariateQuantile boundaryDensity (1 / 2) = 0 := by
  have := isCovariateDensity_boundaryDensity.isProbabilityMeasure
  have hle : covariateQuantile boundaryDensity (1 / 2) ≤ 0 := by
    rw [covariateQuantile_def,
      Measure.quantile_le_iff (designOfDensity boundaryDensity) (by norm_num) (by norm_num),
      ← covariateCdf_def, covariateCdf_boundaryDensity_zero]
  refine le_antisymm hle ?_
  by_contra! hlt
  have hc := isCovariateDensity_boundaryDensity.covariateCdf_covariateQuantile
    (t := (1 / 2 : ℝ)) (by norm_num)
  have hsplit : Set.Iic (0 : ℝ) =
      Set.Iic (covariateQuantile boundaryDensity (1 / 2)) ∪
        Set.Ioc (covariateQuantile boundaryDensity (1 / 2)) 0 :=
    (Set.Iic_union_Ioc_eq_Iic hlt.le).symm
  have hdisj : Disjoint (Set.Iic (covariateQuantile boundaryDensity (1 / 2)))
      (Set.Ioc (covariateQuantile boundaryDensity (1 / 2)) 0) :=
    Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_le.mpr hz2.1 hz1
  have heq := setIntegral_union hdisj measurableSet_Ioc
    isCovariateDensity_boundaryDensity.integrable.integrableOn
    isCovariateDensity_boundaryDensity.integrable.integrableOn
  rw [← hsplit, ← isCovariateDensity_boundaryDensity.covariateCdf_eq_setIntegral 0,
    ← isCovariateDensity_boundaryDensity.covariateCdf_eq_setIntegral _,
    covariateCdf_boundaryDensity_zero, hc] at heq
  set a := max (covariateQuantile boundaryDensity (1 / 2)) (-6)
  have ha_lt : a < 0 := max_lt hlt (by norm_num)
  have hsub : Set.Ioc a 0 ⊆ Set.Ioc (covariateQuantile boundaryDensity (1 / 2)) 0 :=
    Set.Ioc_subset_Ioc_left (le_max_left _ _)
  have hle_int : ∫ z in Set.Ioc a 0, boundaryDensity z ≤
      ∫ z in Set.Ioc (covariateQuantile boundaryDensity (1 / 2)) 0, boundaryDensity z :=
    setIntegral_mono_set isCovariateDensity_boundaryDensity.integrable.integrableOn
      (Eventually.of_forall fun z ↦ isCovariateDensity_boundaryDensity.nonneg z)
      (Eventually.of_forall hsub)
  let c : ℝ := (1 / (2 * rawMass)) * rawMinWeight
  have hc_pos : 0 < c := mul_pos (div_pos one_pos (mul_pos two_pos rawMass_pos)) rawMinWeight_pos
  have hconst_le : ∫ _ in Set.Ioc a 0, c ≤ ∫ z in Set.Ioc a 0, boundaryDensity z := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      isCovariateDensity_boundaryDensity.integrable.integrableOn measurableSet_Ioc fun z hz ↦ ?_
    have hz_mem : z ∈ Set.Icc (-6 : ℝ) 0 := ⟨(le_max_right _ _).trans hz.1.le, hz.2⟩
    have h1 : c ≤ (1 / (2 * rawMass)) * rawDensity z :=
      mul_le_mul_of_nonneg_left (rawMinWeight_le_rawDensity hz_mem)
        (div_nonneg zero_le_one (mul_nonneg two_pos.le rawMass_pos.le))
    have h2 : 0 ≤ (1 / 2 : ℝ) * (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ 1) z :=
      mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    dsimp [boundaryDensity]
    linarith
  have hconst_eval : ∫ _ in Set.Ioc a 0, c = c * (-a) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hpos_int : 0 < ∫ z in Set.Ioc a 0, boundaryDensity z := by
    have : 0 < c * (-a) := mul_pos hc_pos (neg_pos.mpr ha_lt)
    linarith
  linarith

/-! ### 4. Moment Identities and Tangency of the Sensitivity Function -/

private lemma designMoment_boundarySubsample_eq {k : ℕ} (hk : k ≤ 2) :
    designMoment boundarySubsample (-1) k = (1 / (2 * rawMass)) * mixMom tStar k := by
  rw [designMoment_def]
  let fA : ℝ → ℝ :=
    (Set.Ico (-6 : ℝ) (-2)).indicator (fun y ↦ (1 - tStar) * (y ^ k * Real.exp (-y)))
  let fB : ℝ → ℝ :=
    (Set.Ico (-2 : ℝ) (-1 / 4)).indicator (fun y ↦ tStar * (y ^ k * Real.exp (-y)))
  let fC : ℝ → ℝ :=
    (Set.Icc (-1 / 4 : ℝ) 0).indicator (fun y ↦ weightC tStar * (y ^ k * Real.exp (-y)))
  have heq : (fun x : ℝ ↦ x ^ k * Real.exp (-1 * x) * boundarySubsample x) =
      fun x : ℝ ↦ (1 / (2 * rawMass)) * (fA x + fB x + fC x) := by
    ext x
    unfold boundarySubsample rawDensity
    dsimp only [fA, fB, fC]
    by_cases hA : x ∈ Set.Ico (-6 : ℝ) (-2) <;>
      by_cases hB : x ∈ Set.Ico (-2 : ℝ) (-1 / 4) <;>
      by_cases hC : x ∈ Set.Icc (-1 / 4 : ℝ) 0 <;>
      simp [hA, hB, hC] <;> ring
  have hcont : Continuous (fun y : ℝ ↦ y ^ k * Real.exp (-y)) :=
    (continuous_pow k).mul (Real.continuous_exp.comp continuous_neg)
  have hiA : Integrable fA :=
    ((hcont.const_mul _).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
      |>.integrable_indicator measurableSet_Ico
  have hiB : Integrable fB :=
    ((hcont.const_mul _).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
      |>.integrable_indicator measurableSet_Ico
  have hiC : Integrable fC :=
    (hcont.const_mul _).continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
  rw [heq, integral_const_mul, integral_add (hiA.fun_add hiB) hiC, integral_add hiA hiB]
  dsimp only [fA, fB, fC]
  rw [integral_indicator measurableSet_Ico, integral_indicator measurableSet_Ico,
    integral_indicator measurableSet_Icc, integral_const_mul, integral_const_mul,
    integral_const_mul, setIntegral_Ico_pow_exp_neg (by norm_num) hk,
    setIntegral_Ico_pow_exp_neg (by norm_num) hk,
    setIntegral_Icc_pow_exp_neg (by norm_num) hk]
  rfl

private lemma boundarySubsample_moment_zero_eq_two :
    designMoment boundarySubsample (-1) 0 = designMoment boundarySubsample (-1) 2 := by
  rw [designMoment_boundarySubsample_eq (by decide), designMoment_boundarySubsample_eq (by decide),
    mixMom_two_eq_zero]

private lemma boundarySubsample_moment_one_eq :
    designMoment boundarySubsample (-1) 1 =
      -((Real.exp 1 - 2) / 2) * designMoment boundarySubsample (-1) 2 := by
  rw [designMoment_boundarySubsample_eq (by decide), designMoment_boundarySubsample_eq (by decide)]
  have hb := balanceFn_tStar
  unfold balanceFn at hb
  have hm1 : mixMom tStar 1 = -((Real.exp 1 - 2) / 2) * mixMom tStar 2 := by linarith
  rw [hm1]
  ring

private noncomputable def tangentProfile (x : ℝ) : ℝ :=
  Real.exp (-x) * (x ^ 2 + (Real.exp 1 - 2) * x + 1)

private lemma sensitivity_boundarySubsample_eq (x : ℝ) :
    sensitivity boundarySubsample (-1) x =
      (stdDet boundarySubsample (-1))⁻¹ * designMoment boundarySubsample (-1) 2 *
        tangentProfile x := by
  rw [sensitivity_def, sensitivityQuad_def, ← boundarySubsample_moment_zero_eq_two,
    boundarySubsample_moment_one_eq, ← boundarySubsample_moment_zero_eq_two]
  unfold tangentProfile
  simp only [neg_one_mul]
  ring

private lemma tangentProfile_zero : tangentProfile 0 = 1 := by
  simp [tangentProfile]

private lemma tangentProfile_one : tangentProfile 1 = 1 := by
  simp only [tangentProfile, one_pow, mul_one]
  have h : (1 : ℝ) + (Real.exp 1 - 2) + 1 = Real.exp 1 := by ring
  rw [h, ← Real.exp_add]
  simp

private lemma hasDerivAt_tangentProfile (x : ℝ) :
    HasDerivAt tangentProfile
      (-Real.exp (-x) * (x - 1) * (x - (3 - Real.exp 1))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + (Real.exp 1 - 2) * t + 1)
      (2 * x + (Real.exp 1 - 2)) x := by
    have ha := (hasDerivAt_pow 2 x).fun_add ((hasDerivAt_id' x).const_mul (Real.exp 1 - 2))
    convert ha.add_const (1 : ℝ) using 1
    ring
  change HasDerivAt (fun t ↦ Real.exp (-t) * (t ^ 2 + (Real.exp 1 - 2) * t + 1)) _ x
  convert h1.fun_mul h2 using 1
  ring

private lemma three_sub_exp_one_bounds :
    (0 : ℝ) < 3 - Real.exp 1 ∧ 3 - Real.exp 1 < 1 := by
  obtain ⟨hlo, hhi⟩ := exp_one_bounds
  constructor <;> linarith

private lemma strictAntiOn_tangentProfile_Iic_zero :
    StrictAntiOn tangentProfile (Set.Iic 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic 0)
    (fun x _ ↦ (hasDerivAt_tangentProfile x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  simp only [interior_Iic, Set.mem_Iio] at hx
  rw [(hasDerivAt_tangentProfile x).deriv]
  have h3e := three_sub_exp_one_bounds
  have hneg1 : x - 1 < 0 := by linarith
  have hneg2 : x - (3 - Real.exp 1) < 0 := by linarith
  have hprod : 0 < (x - 1) * (x - (3 - Real.exp 1)) := mul_pos_of_neg_of_neg hneg1 hneg2
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  nlinarith

private lemma antitoneOn_tangentProfile_Icc_zero_crit :
    AntitoneOn tangentProfile (Set.Icc 0 (3 - Real.exp 1)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun x _ ↦ (hasDerivAt_tangentProfile x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hasDerivAt_tangentProfile x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
  simp only [interior_Icc, Set.mem_Ioo] at hx
  rw [(hasDerivAt_tangentProfile x).deriv]
  have h3e := three_sub_exp_one_bounds
  have hneg1 : x - 1 < 0 := by linarith [hx.2, h3e.2]
  have hneg2 : x - (3 - Real.exp 1) < 0 := by linarith [hx.2]
  have hprod : 0 < (x - 1) * (x - (3 - Real.exp 1)) := mul_pos_of_neg_of_neg hneg1 hneg2
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  nlinarith

private lemma monotoneOn_tangentProfile_Icc_crit_one :
    MonotoneOn tangentProfile (Set.Icc (3 - Real.exp 1) 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x _ ↦ (hasDerivAt_tangentProfile x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hasDerivAt_tangentProfile x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
  simp only [interior_Icc, Set.mem_Ioo] at hx
  rw [(hasDerivAt_tangentProfile x).deriv]
  have hneg1 : x - 1 < 0 := by linarith [hx.2]
  have hpos2 : 0 < x - (3 - Real.exp 1) := by linarith [hx.1]
  have hprod : (x - 1) * (x - (3 - Real.exp 1)) < 0 := mul_neg_of_neg_of_pos hneg1 hpos2
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  nlinarith

private lemma strictAntiOn_tangentProfile_Ici_one :
    StrictAntiOn tangentProfile (Set.Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 1)
    (fun x _ ↦ (hasDerivAt_tangentProfile x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  simp only [interior_Ici, Set.mem_Ioi] at hx
  rw [(hasDerivAt_tangentProfile x).deriv]
  have h3e := three_sub_exp_one_bounds
  have hpos1 : 0 < x - 1 := by linarith
  have hpos2 : 0 < x - (3 - Real.exp 1) := by linarith
  have hprod : 0 < (x - 1) * (x - (3 - Real.exp 1)) := mul_pos hpos1 hpos2
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  nlinarith

private lemma tangentProfile_gt_one_of_neg {x : ℝ} (hx : x < 0) :
    1 < tangentProfile x := by
  rw [← tangentProfile_zero]
  exact strictAntiOn_tangentProfile_Iic_zero hx.le le_rfl hx

private lemma tangentProfile_le_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    tangentProfile x ≤ 1 := by
  have h3e := three_sub_exp_one_bounds
  rcases le_or_gt x (3 - Real.exp 1) with hx1 | hx1
  · calc tangentProfile x ≤ tangentProfile 0 :=
        antitoneOn_tangentProfile_Icc_zero_crit ⟨le_rfl, h3e.1.le⟩ ⟨hx, hx1⟩ hx
      _ = 1 := tangentProfile_zero
  · rcases le_or_gt x 1 with hx2 | hx2
    · calc tangentProfile x ≤ tangentProfile 1 :=
          monotoneOn_tangentProfile_Icc_crit_one ⟨hx1.le, hx2⟩ ⟨h3e.2.le, le_rfl⟩ hx2
        _ = 1 := tangentProfile_one
    · calc tangentProfile x ≤ tangentProfile 1 :=
          (strictAntiOn_tangentProfile_Ici_one le_rfl hx2.le hx2).le
        _ = 1 := tangentProfile_one

private lemma boundarySubsample_scale_pos :
    0 < (stdDet boundarySubsample (-1))⁻¹ * designMoment boundarySubsample (-1) 2 := by
  have hm0 : 0 < designMoment boundarySubsample (-1) 0 :=
    designMoment_zero_pos isCovariateDensity_boundaryDensity hasFiniteTiltMoment_boundaryDensity
      isSubsamplingDesign_boundarySubsample (by norm_num)
  have hd : 0 < stdDet boundarySubsample (-1) :=
    stdDet_pos isCovariateDensity_boundaryDensity hasFiniteTiltMoment_boundaryDensity
      isSubsamplingDesign_boundarySubsample (by norm_num)
  rw [boundarySubsample_moment_zero_eq_two] at hm0
  exact mul_pos (inv_pos.mpr hd) hm0

/-! ### 5. Counterexample Witnesses and Strict-Inequality Refutations -/

/-- **Counterexample witness for Theorem 3.1(ii) strict inequalities**: for `boundaryDensity`
(compactly supported on $[-6, 1]$), $\alpha = 1/2$, $\boldsymbol{\beta} = (0, -1)^\top$, and
$f_{\xi^*} = f_X \mathbf{1}_{(-\infty, 0]}$, $q_{1/2} = 0$ is the unique $(1/2)$-quantile,
$f_{\xi^*}$ is locally $D$-optimal, no two-interval representation (scenario (i)) holds, and yet
$\psi(1, \xi^*, -1) = \psi(0, \xi^*, -1)$, refuting the strict inequality
$\psi(x, \xi^*, \beta_1) < \psi(q_\alpha, \xi^*, \beta_1)$ for $x > q_\alpha$. -/
theorem strict_negSlope_boundary_counterexample_witness :
    let f_X : ℝ → ℝ := boundaryDensity
    let α : ℝ := 1 / 2
    let β : Fin 2 → ℝ := ![0, -1]
    let f_ξ_star : ℝ → ℝ := boundarySubsample
    IsCovariateDensity f_X ∧
      HasFiniteTiltMoment f_X (β 1) ∧
      0 < α ∧ α < 1 ∧ β 1 < 0 ∧
      IsSubsamplingDesign f_X α f_ξ_star ∧
      covariateQuantile f_X α = 0 ∧
      (∀ x > covariateQuantile f_X α, α < covariateCdf f_X x) ∧
      IsLocallyDOptimalSubsampling f_X α β f_ξ_star ∧
      sensitivity f_ξ_star (β 1) 1 = sensitivity f_ξ_star (β 1) 0 ∧
      ¬ (∃ 𝒳_star : Set ℝ,
          (f_ξ_star =ᵐ[volume] indicatorDesign f_X 𝒳_star) ∧
          ((∃ a₁ a₂ a₃ : ℝ, a₁ < a₂ ∧ a₂ < a₃ ∧
              𝒳_star = Set.Iic a₁ ∪ Set.Icc a₂ a₃ ∧
              covariateCdf f_X a₁ + covariateCdf f_X a₃ - covariateCdf f_X a₂ = α ∧
              sensitivity f_ξ_star (β 1) a₁ = sensitivity f_ξ_star (β 1) a₂ ∧
              sensitivity f_ξ_star (β 1) a₂ = sensitivity f_ξ_star (β 1) a₃) ∨
           (𝒳_star = Set.Iic (covariateQuantile f_X α) ∧
              (∀ x < covariateQuantile f_X α,
                sensitivity f_ξ_star (β 1) (covariateQuantile f_X α) <
                  sensitivity f_ξ_star (β 1) x) ∧
              (∀ x > covariateQuantile f_X α,
                sensitivity f_ξ_star (β 1) x <
                  sensitivity f_ξ_star (β 1) (covariateQuantile f_X α))))) := by
  intro f_X α β f_ξ_star
  have hf : IsCovariateDensity f_X := isCovariateDensity_boundaryDensity
  have hm : HasFiniteTiltMoment f_X (β 1) := hasFiniteTiltMoment_boundaryDensity
  have hstar : IsSubsamplingDesign f_X α f_ξ_star := isSubsamplingDesign_boundarySubsample
  have hq : covariateQuantile f_X α = 0 := covariateQuantile_boundaryDensity_half
  have huniq : ∀ x > covariateQuantile f_X α, α < covariateCdf f_X x := by
    rw [hq]; exact fun x hx ↦ covariateCdf_boundaryDensity_of_pos hx
  have hsc := boundarySubsample_scale_pos
  have hopt : IsLocallyDOptimalSubsampling f_X α β f_ξ_star := by
    refine (isLocallyDOptimalSubsampling_iff_negSlope β hf hm (by norm_num) (by norm_num)
      (by dsimp [β]; norm_num) huniq hstar).mpr ⟨Set.Iic 0, ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
    · exact EventuallyEq.of_eq boundarySubsample_eq_indicator
    · rw [hq]
    · rw [hq]
      intro x hx
      change sensitivity boundarySubsample (-1) 0 ≤ sensitivity boundarySubsample (-1) x
      rw [sensitivity_boundarySubsample_eq, sensitivity_boundarySubsample_eq, tangentProfile_zero]
      exact mul_le_mul_of_nonneg_left (tangentProfile_gt_one_of_neg hx).le hsc.le
    · rw [hq]
      intro x hx
      change sensitivity boundarySubsample (-1) x ≤ sensitivity boundarySubsample (-1) 0
      rw [sensitivity_boundarySubsample_eq, sensitivity_boundarySubsample_eq, tangentProfile_zero]
      exact mul_le_mul_of_nonneg_left (tangentProfile_le_one_of_nonneg hx.le) hsc.le
  have htang : sensitivity f_ξ_star (β 1) 1 = sensitivity f_ξ_star (β 1) 0 := by
    change sensitivity boundarySubsample (-1) 1 = sensitivity boundarySubsample (-1) 0
    rw [sensitivity_boundarySubsample_eq, sensitivity_boundarySubsample_eq, tangentProfile_one,
      tangentProfile_zero]
  refine ⟨hf, hm, by norm_num, by norm_num, by dsimp [β]; norm_num, hstar, hq, huniq, hopt,
    htang, ?_⟩
  rintro ⟨𝒳_star, hae, hcases⟩
  have hae_sets : ∀ᵐ x : ℝ,
      indicatorDesign f_X (Set.Iic 0) x = indicatorDesign f_X 𝒳_star x := by
    have h1 : f_ξ_star = indicatorDesign f_X (Set.Iic 0) := boundarySubsample_eq_indicator
    rwa [← h1]
  rcases hcases with ⟨a₁, a₂, a₃, h12, h23, h𝒳, _, heq12, heq23⟩ | ⟨h𝒳, _, hlt_hi⟩
  · rcases le_or_gt a₂ 0 with ha2_le | ha2_pos
    · have hlt_tang : tangentProfile a₂ < tangentProfile a₁ :=
        strictAntiOn_tangentProfile_Iic_zero (h12.le.trans ha2_le) ha2_le h12
      have hlt_sens : sensitivity boundarySubsample (-1) a₂ <
          sensitivity boundarySubsample (-1) a₁ := by
        rw [sensitivity_boundarySubsample_eq, sensitivity_boundarySubsample_eq]
        exact mul_lt_mul_of_pos_left hlt_tang hsc
      change sensitivity boundarySubsample (-1) a₁ = sensitivity boundarySubsample (-1) a₂ at heq12
      linarith
    · have ha2_ge : 1 ≤ a₂ := by
        by_contra! ha2_lt
        have hlo : 0 < min a₃ 1 := lt_min (by linarith) zero_lt_one
        have hsub : Set.Ioo a₂ (min a₃ 1) ⊆
            {x : ℝ | indicatorDesign f_X (Set.Iic 0) x ≠ indicatorDesign f_X 𝒳_star x} := by
          intro x hx
          rw [Set.mem_Ioo, lt_min_iff] at hx
          rw [Set.mem_ofPred_eq, indicatorDesign_apply, indicatorDesign_apply, h𝒳]
          have hx0_lt : 0 < x := lt_trans ha2_pos hx.1
          have hx_pos : f_X x ≠ 0 :=
            (boundaryDensity_pos_of_mem ⟨by linarith, hx.2.2.le⟩).ne'
          have hx_nmem : x ∉ Set.Iic (0 : ℝ) := not_le.mpr hx0_lt
          have hx_mem : x ∈ Set.Iic a₁ ∪ Set.Icc a₂ a₃ := Or.inr ⟨hx.1.le, hx.2.1.le⟩
          rw [Set.indicator_of_notMem hx_nmem, Set.indicator_of_mem hx_mem]
          exact hx_pos.symm
        have hvol0 : volume (Set.Ioo a₂ (min a₃ 1)) = 0 :=
          measure_mono_null hsub (ae_iff.mp hae_sets)
        rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos, min_le_iff] at hvol0
        rcases hvol0 with h | h <;> linarith
      have hlt_tang : tangentProfile a₃ < tangentProfile a₂ :=
        strictAntiOn_tangentProfile_Ici_one ha2_ge (ha2_ge.trans h23.le) h23
      have hlt_sens : sensitivity boundarySubsample (-1) a₃ <
          sensitivity boundarySubsample (-1) a₂ := by
        rw [sensitivity_boundarySubsample_eq, sensitivity_boundarySubsample_eq]
        exact mul_lt_mul_of_pos_left hlt_tang hsc
      change sensitivity boundarySubsample (-1) a₂ = sensitivity boundarySubsample (-1) a₃ at heq23
      linarith
  · have hlt := hlt_hi 1 (by rw [hq]; norm_num)
    rw [hq] at hlt
    linarith

/-- **Refutation of the literal strict-inequality version of Theorem 3.1
(`ManuskriptPoisson.tex`, lines 292–295)**: even with the unique $\alpha$-quantile hypothesis `hq`
and all standing hypotheses, replacing `≤` by `<` in scenario (ii) makes the equivalence false at
a two-root tangency boundary. -/
theorem not_theo_support_strict_threshold :
    ∃ (f_X : ℝ → ℝ) (α : ℝ) (β : Fin 2 → ℝ) (f_ξ_star : ℝ → ℝ),
      IsCovariateDensity f_X ∧
      HasFiniteTiltMoment f_X (β 1) ∧
      0 < α ∧ α < 1 ∧ β 1 < 0 ∧
      IsSubsamplingDesign f_X α f_ξ_star ∧
      (∀ x > covariateQuantile f_X α, α < covariateCdf f_X x) ∧
      ¬ (IsLocallyDOptimalSubsampling f_X α β f_ξ_star ↔
          ∃ 𝒳_star : Set ℝ,
            (f_ξ_star =ᵐ[volume] indicatorDesign f_X 𝒳_star) ∧
            ((∃ a₁ a₂ a₃ : ℝ, a₁ < a₂ ∧ a₂ < a₃ ∧
                𝒳_star = Set.Iic a₁ ∪ Set.Icc a₂ a₃ ∧
                covariateCdf f_X a₁ + covariateCdf f_X a₃ - covariateCdf f_X a₂ = α ∧
                sensitivity f_ξ_star (β 1) a₁ = sensitivity f_ξ_star (β 1) a₂ ∧
                sensitivity f_ξ_star (β 1) a₂ = sensitivity f_ξ_star (β 1) a₃) ∨
             (𝒳_star = Set.Iic (covariateQuantile f_X α) ∧
                (∀ x < covariateQuantile f_X α,
                  sensitivity f_ξ_star (β 1) (covariateQuantile f_X α) <
                    sensitivity f_ξ_star (β 1) x) ∧
                (∀ x > covariateQuantile f_X α,
                  sensitivity f_ξ_star (β 1) x <
                    sensitivity f_ξ_star (β 1) (covariateQuantile f_X α))))) := by
  obtain ⟨hf, hm, hα0, hα1, hβ₁, hstar, _, huniq, hopt, _, hnot⟩ :=
    strict_negSlope_boundary_counterexample_witness
  exact ⟨_, _, _, _, hf, hm, hα0, hα1, hβ₁, hstar, huniq, fun hiff ↦ hnot (hiff.mp hopt)⟩

private lemma ae_eq_indicatorDesign_neg_iff (f_X f_ξ : ℝ → ℝ) (𝒴 : Set ℝ) :
    affineDensity (-1) 0 f_ξ =ᵐ[volume] indicatorDesign (affineDensity (-1) 0 f_X) 𝒴 ↔
      f_ξ =ᵐ[volume] indicatorDesign f_X (Neg.neg ⁻¹' 𝒴) := by
  have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hpt : ∀ x : ℝ,
      affineDensity (-1) 0 f_ξ (-x) = indicatorDesign (affineDensity (-1) 0 f_X) 𝒴 (-x) ↔
        f_ξ x = indicatorDesign f_X (Neg.neg ⁻¹' 𝒴) x := by
    intro x
    simp only [affineDensity_apply, indicatorDesign_apply, abs_neg, abs_one, inv_one, one_mul,
      sub_zero, div_neg, div_one, neg_neg]
    by_cases hx : -x ∈ 𝒴 <;> simp [hx]
  simp only [EventuallyEq, ae_iff]
  have hpre :
      Neg.neg ⁻¹'
          {z : ℝ | affineDensity (-1) 0 f_ξ z ≠ indicatorDesign (affineDensity (-1) 0 f_X) 𝒴 z} =
        {x : ℝ | f_ξ x ≠ indicatorDesign f_X (Neg.neg ⁻¹' 𝒴) x} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ne_eq, not_iff_not]
    exact hpt x
  rw [← hpre, hmp.measure_preimage_emb hemb]

/-- **Refutation of the literal strict-inequality version of Corollary 3.3
(`ManuskriptPoisson.tex`, lines 390–393)**: under sign reflection $z = -x$, even with
$q_{1 - \alpha}$ repaired and the unique $(1 - \alpha)$-quantile hypothesis `hq`, replacing `≤` by
`<` in scenario (ii) makes the equivalence false at a two-root tangency boundary. -/
theorem not_cor_support_positiveslope_strict_threshold :
    ∃ (f_X : ℝ → ℝ) (α : ℝ) (β : Fin 2 → ℝ) (f_ξ_star : ℝ → ℝ),
      IsCovariateDensity f_X ∧
      HasFiniteTiltMoment f_X (β 1) ∧
      0 < α ∧ α < 1 ∧ 0 < β 1 ∧
      IsSubsamplingDesign f_X α f_ξ_star ∧
      (∀ x > covariateQuantile f_X (1 - α), 1 - α < covariateCdf f_X x) ∧
      ¬ (IsLocallyDOptimalSubsampling f_X α β f_ξ_star ↔
          ∃ 𝒳_star : Set ℝ,
            (f_ξ_star =ᵐ[volume] indicatorDesign f_X 𝒳_star) ∧
            ((∃ a₁ a₂ a₃ : ℝ, a₁ < a₂ ∧ a₂ < a₃ ∧
                𝒳_star = Set.Icc a₁ a₂ ∪ Set.Ici a₃ ∧
                covariateCdf f_X a₁ + covariateCdf f_X a₃ - covariateCdf f_X a₂ = 1 - α ∧
                sensitivity f_ξ_star (β 1) a₁ = sensitivity f_ξ_star (β 1) a₂ ∧
                sensitivity f_ξ_star (β 1) a₂ = sensitivity f_ξ_star (β 1) a₃) ∨
             (𝒳_star = Set.Ici (covariateQuantile f_X (1 - α)) ∧
                (∀ x < covariateQuantile f_X (1 - α),
                  sensitivity f_ξ_star (β 1) x <
                    sensitivity f_ξ_star (β 1) (covariateQuantile f_X (1 - α))) ∧
                (∀ x > covariateQuantile f_X (1 - α),
                  sensitivity f_ξ_star (β 1) (covariateQuantile f_X (1 - α)) <
                    sensitivity f_ξ_star (β 1) x)))) := by
  obtain ⟨hf, hm, hα0, hα1, hβ₁, hstar, hq0, huniq, hopt, htang, _⟩ :=
    strict_negSlope_boundary_counterexample_witness
  have ha : (-1 : ℝ) ≠ 0 := by norm_num
  let f_Z := affineDensity (-1) 0 boundaryDensity
  let β_tilde := affineParam (-1) 0 ![0, -1]
  let f_ζ_star := affineDensity (-1) 0 boundarySubsample
  have hf_Z : IsCovariateDensity f_Z := isCovariateDensity_affineDensity 0 ha hf
  have hm_Z : HasFiniteTiltMoment f_Z (β_tilde 1) := hasFiniteTiltMoment_affineDensity 0 ha hf hm
  have hζ_star : IsSubsamplingDesign f_Z (1 / 2) f_ζ_star :=
    isSubsamplingDesign_affineDensity 0 ha hstar
  have hβ_pos : 0 < β_tilde 1 := by
    simp only [β_tilde, affineParam_one, Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num
  have hopt_Z : IsLocallyDOptimalSubsampling f_Z (1 / 2) β_tilde f_ζ_star :=
    (isLocallyDOptimalSubsampling_affine 0 ha ![0, -1] hf hm hα0 boundarySubsample).mp hopt
  have hq_Z : covariateQuantile f_Z (1 - (1 / 2 : ℝ)) = 0 := by
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1]
    have hq_refl := covariateQuantile_affineDensity_neg_one (f_X := boundaryDensity)
      (α := 1 / 2) hf (by norm_num) (by norm_num) (by rw [h1]; exact huniq)
    change covariateQuantile (affineDensity (-1) 0 boundaryDensity) (1 / 2) = 0
    rw [hq_refl, h1, hq0, neg_zero]
  have huniq_Z : ∀ x > covariateQuantile f_Z (1 - (1 / 2 : ℝ)),
      1 - (1 / 2 : ℝ) < covariateCdf f_Z x := by
    rw [hq_Z]
    intro x hx
    dsimp [f_Z]
    rw [covariateCdf_affineDensity_neg_one hf]
    have hle : covariateCdf boundaryDensity (-x) < 1 / 2 := by
      have hsplit : Set.Iic (0 : ℝ) = Set.Iic (-x) ∪ Set.Ioc (-x) 0 :=
        (Set.Iic_union_Ioc_eq_Iic (by linarith)).symm
      have hdisj : Disjoint (Set.Iic (-x)) (Set.Ioc (-x) 0) :=
        Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_le.mpr hz2.1 hz1
      have heq := setIntegral_union hdisj measurableSet_Ioc hf.integrable.integrableOn
        hf.integrable.integrableOn
      rw [← hsplit, ← hf.covariateCdf_eq_setIntegral 0, ← hf.covariateCdf_eq_setIntegral (-x),
        covariateCdf_boundaryDensity_zero] at heq
      set a := max (-x) (-6)
      have ha_lt : a < 0 := max_lt (by linarith) (by norm_num)
      have hsub : Set.Ioc a 0 ⊆ Set.Ioc (-x) 0 := Set.Ioc_subset_Ioc_left (le_max_left _ _)
      have hle_int : ∫ z in Set.Ioc a 0, boundaryDensity z ≤
          ∫ z in Set.Ioc (-x) 0, boundaryDensity z :=
        setIntegral_mono_set hf.integrable.integrableOn
          (Eventually.of_forall fun z ↦ hf.nonneg z) (Eventually.of_forall hsub)
      let c : ℝ := (1 / (2 * rawMass)) * rawMinWeight
      have hc_pos : 0 < c :=
        mul_pos (div_pos one_pos (mul_pos two_pos rawMass_pos)) rawMinWeight_pos
      have hconst_le : ∫ _ in Set.Ioc a 0, c ≤ ∫ z in Set.Ioc a 0, boundaryDensity z := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          hf.integrable.integrableOn measurableSet_Ioc fun z hz ↦ ?_
        have hz_mem : z ∈ Set.Icc (-6 : ℝ) 0 := ⟨(le_max_right _ _).trans hz.1.le, hz.2⟩
        have h1 : c ≤ (1 / (2 * rawMass)) * rawDensity z :=
          mul_le_mul_of_nonneg_left (rawMinWeight_le_rawDensity hz_mem)
            (div_nonneg zero_le_one (mul_nonneg two_pos.le rawMass_pos.le))
        have h2 : 0 ≤ (1 / 2 : ℝ) * (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ 1) z :=
          mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        dsimp [boundaryDensity]
        linarith
      have hconst_eval : ∫ _ in Set.Ioc a 0, c = c * (-a) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith)]
        ring
      have hpos_int : 0 < ∫ z in Set.Ioc a 0, boundaryDensity z := by
        have : 0 < c * (-a) := mul_pos hc_pos (neg_pos.mpr ha_lt)
        linarith
      linarith
    linarith
  refine ⟨f_Z, 1 / 2, β_tilde, f_ζ_star, hf_Z, hm_Z, by norm_num, by norm_num, hβ_pos,
    hζ_star, huniq_Z, fun hiff ↦ ?_⟩
  obtain ⟨𝒳_star, hae_Z, hcases_Z⟩ := hiff.mp hopt_Z
  have hsc := boundarySubsample_scale_pos
  have hβt_eq : β_tilde 1 = 1 := by
    simp only [β_tilde, affineParam_one, Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num
  have hsens_eq : ∀ y : ℝ,
      sensitivity f_ζ_star (β_tilde 1) y = sensitivity boundarySubsample (-1) (-y) := by
    intro y
    rw [hβt_eq]
    have h := sensitivity_affine_neg_one boundarySubsample (-1) (-y)
    simpa [f_ζ_star] using h
  rcases hcases_Z with ⟨a₁, a₂, a₃, h12, h23, h𝒳, _, heq12, heq23⟩ | ⟨_, hlo_Z, _⟩
  · have hae_X :
        boundarySubsample =ᵐ[volume] indicatorDesign boundaryDensity (Neg.neg ⁻¹' 𝒳_star) := by
      have hae_inv : affineDensity (-1) 0 boundarySubsample =ᵐ[volume]
          indicatorDesign (affineDensity (-1) 0 boundaryDensity) 𝒳_star := hae_Z
      rwa [ae_eq_indicatorDesign_neg_iff] at hae_inv
    have hpre : Neg.neg ⁻¹' 𝒳_star = Set.Iic (-a₃) ∪ Set.Icc (-a₂) (-a₁) := by
      rw [h𝒳]; ext x; simp only [Set.mem_preimage, Set.mem_union, Set.mem_Icc, Set.mem_Ici,
        Set.mem_Iic]
      constructor <;> intro h <;> rcases h with h | h
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
      · exact Or.inl ⟨by linarith, by linarith⟩
    have hae_sets : ∀ᵐ x : ℝ,
        indicatorDesign boundaryDensity (Set.Iic 0) x =
          indicatorDesign boundaryDensity (Set.Iic (-a₃) ∪ Set.Icc (-a₂) (-a₁)) x := by
      rw [← boundarySubsample_eq_indicator, ← hpre]; exact hae_X
    rcases le_or_gt (-a₂) 0 with hb2_le | hb2_pos
    · have hlt_tang : tangentProfile (-a₂) < tangentProfile (-a₃) :=
        strictAntiOn_tangentProfile_Iic_zero (Set.mem_Iic.mpr (by linarith))
          (Set.mem_Iic.mpr hb2_le) (by linarith)
      have hlt_sens : sensitivity boundarySubsample (-1) (-a₂) <
          sensitivity boundarySubsample (-1) (-a₃) := by
        rw [sensitivity_boundarySubsample_eq, sensitivity_boundarySubsample_eq]
        exact mul_lt_mul_of_pos_left hlt_tang hsc
      rw [hsens_eq a₂, hsens_eq a₃] at heq23
      linarith
    · have hb2_ge : 1 ≤ -a₂ := by
        by_contra! hb2_lt
        have hlo : 0 < min (-a₁) 1 := lt_min (by linarith) zero_lt_one
        have hsub : Set.Ioo (-a₂) (min (-a₁) 1) ⊆
            {x : ℝ | indicatorDesign boundaryDensity (Set.Iic 0) x ≠
              indicatorDesign boundaryDensity (Set.Iic (-a₃) ∪ Set.Icc (-a₂) (-a₁)) x} := by
          intro x hx
          rw [Set.mem_Ioo, lt_min_iff] at hx
          rw [Set.mem_ofPred_eq, indicatorDesign_apply, indicatorDesign_apply]
          have hx0_lt : 0 < x := lt_trans hb2_pos hx.1
          have hx_pos : boundaryDensity x ≠ 0 :=
            (boundaryDensity_pos_of_mem ⟨by linarith, hx.2.2.le⟩).ne'
          have hx_nmem : x ∉ Set.Iic (0 : ℝ) := not_le.mpr hx0_lt
          have hx_mem : x ∈ Set.Iic (-a₃) ∪ Set.Icc (-a₂) (-a₁) := Or.inr ⟨hx.1.le, hx.2.1.le⟩
          rw [Set.indicator_of_notMem hx_nmem, Set.indicator_of_mem hx_mem]
          exact hx_pos.symm
        have hvol0 : volume (Set.Ioo (-a₂) (min (-a₁) 1)) = 0 :=
          measure_mono_null hsub (ae_iff.mp hae_sets)
        rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos, min_le_iff] at hvol0
        rcases hvol0 with h | h <;> linarith
      have hlt_tang : tangentProfile (-a₁) < tangentProfile (-a₂) :=
        strictAntiOn_tangentProfile_Ici_one hb2_ge (hb2_ge.trans (by linarith)) (by linarith)
      have hlt_sens : sensitivity boundarySubsample (-1) (-a₁) <
          sensitivity boundarySubsample (-1) (-a₂) := by
        rw [sensitivity_boundarySubsample_eq, sensitivity_boundarySubsample_eq]
        exact mul_lt_mul_of_pos_left hlt_tang hsc
      rw [hsens_eq a₁, hsens_eq a₂] at heq12
      linarith
  · have hlt := hlo_Z (-1) (by rw [hq_Z]; norm_num)
    rw [hq_Z, hsens_eq (-1), hsens_eq 0, neg_neg, neg_zero] at hlt
    have h10 : sensitivity boundarySubsample (-1) 1 = sensitivity boundarySubsample (-1) 0 := by
      simpa using htang
    linarith

end Papers.arxiv_2403_18432
