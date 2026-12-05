module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safak Alpay, Svetlana Gorokhova, "On
   limited and almost limited operators between Banach lattices", arXiv:2402.09123,
   https://arxiv.org/abs/2402.09123. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.Operators.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
public import TauCeti.MeasureTheory.Function.Lp.Order

import PaperLib.Analysis.Normed.BanachLattice.Operators.Duality
import PaperLib.Analysis.Normed.BanachLattice.Operators.GelfandPhillips
import PaperLib.Analysis.Normed.BanachLattice.Operators.PropertyD
import PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Papers.arxiv_2402_09123.ContinuousUnitInterval

/-!
# Fourier and `L²([0, 1])` Operator Counterexamples on `C([0, 1], ℝ)`

This module constructs genuine-carrier operator counterexamples on `C(Set.Icc (0 : ℝ) 1, ℝ)`,
`MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)`, and
`MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))`, disproving the unguarded
statements in `arXiv:2402.09123` (Theorem 3.2(ii), Lemma 3.6, and Proposition 4.3(vi)), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_09123.trigFourierOp`
- `Papers.arxiv_2402_09123.trigFourierOp_apply`
- `Papers.arxiv_2402_09123.trigFourierOp_isMWeaklyCompactOperator`
- `Papers.arxiv_2402_09123.trigFourierOp_isLimitedlyLWeaklyCompactOperator`
- `Papers.arxiv_2402_09123.not_isAlmostLimitedOperator_trigFourierOp`
- `Papers.arxiv_2402_09123.not_isPositivelyLimitedOperator_trigFourierOp`
- `Papers.arxiv_2402_09123.exists_counterexample_prop_3_2_ii`
- `Papers.arxiv_2402_09123.exists_counterexample_lemma_3_6`
- `Papers.arxiv_2402_09123.unitIntervalToL2`
- `Papers.arxiv_2402_09123.coeFn_unitIntervalToL2`
- `Papers.arxiv_2402_09123.unitIntervalToL2_isLWeaklyCompactOperator`
- `Papers.arxiv_2402_09123.not_isCompactOperator_unitIntervalToL2`
- `Papers.arxiv_2402_09123.exists_counterexample_prop_4_3_vi`

## Source correspondence

- `Limited_aLimited_13feb2025_arX.tex`, Theorem 3.2(ii):
  `exists_counterexample_prop_3_2_ii`.
- `Limited_aLimited_13feb2025_arX.tex`, Lemma 3.6:
  `exists_counterexample_lemma_3_6`.
- `Limited_aLimited_13feb2025_arX.tex`, Proposition 4.3(vi):
  `exists_counterexample_prop_4_3_vi`.
-/

public section

namespace Papers.arxiv_2402_09123

open BanachLattice Bornology Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise

/-! ### Continuous Extension and Integral Helpers -/

private noncomputable def extIcc (h : C(Set.Icc (0 : ℝ) 1, ℝ)) : C(ℝ, ℝ) :=
  ContinuousMap.IccExtend (zero_le_one : (0 : ℝ) ≤ 1) h

private lemma extIcc_apply_of_mem (h : C(Set.Icc (0 : ℝ) 1, ℝ)) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : extIcc h t = h ⟨t, ht⟩ :=
  Set.IccExtend_of_mem zero_le_one h ht

private lemma norm_extIcc_le_norm (h : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : ℝ) :
    ‖extIcc h t‖ ≤ ‖h‖ :=
  h.norm_coe_le_norm (Set.projIcc (0 : ℝ) 1 zero_le_one t)

private lemma integral_le_of_norm_le_const {a b C : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc a b, ‖f t‖ ≤ C) :
    |∫ t in a..b, f t| ≤ C * (b - a) := by
  have h1 : ‖∫ t in a..b, f t‖ ≤ C * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
      rw [Set.uIoc_of_le hab] at ht; exact hf t ⟨ht.1.le, ht.2⟩
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h1

private lemma continuous_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    have hadd : Continuous (fun x ↦ f a x + ∑ i ∈ t, f i x) :=
      (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert hat] using hadd

private lemma intervalIntegrable_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    simp only [Finset.sum_insert hjt]
    exact (hf j (Finset.mem_insert_self j t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    have hsum_int := intervalIntegrable_sum_fun t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hjt]
    rw [intervalIntegral.integral_add (hf j (Finset.mem_insert_self j t)) hsum_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Trigonometric Fourier Operator `C([0, 1], ℝ) →L[ℝ] L²(ℕ)` and Counterexamples -/

private noncomputable def trigWaveFun (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t)

private noncomputable def sinUnitC (n : ℕ) : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun x := Real.sin (2 * Real.pi * ((n : ℝ) + 1) * x.1)
  continuous_toFun := Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)

private lemma norm_sinUnitC_le_one (n : ℕ) : ‖sinUnitC n‖ ≤ 1 :=
  (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ by
    rw [Real.norm_eq_abs]
    change |Real.sin _| ≤ 1
    exact Real.abs_sin_le_one _

private lemma integral_cos_two_pi_int (k : ℤ) :
    (∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * t)) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hkc : (2 * Real.pi * (k : ℝ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ?_
      exact Int.cast_ne_zero.mpr hk
    let F : ℝ → ℝ := fun t ↦ Real.sin (2 * Real.pi * (k : ℝ) * t) / (2 * Real.pi * (k : ℝ))
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (Real.cos (2 * Real.pi * (k : ℝ) * x)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t ↦ 2 * Real.pi * (k : ℝ) * t) (2 * Real.pi * (k : ℝ)) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * (k : ℝ))
      have h2 := ((Real.hasDerivAt_sin _).comp x h1).div_const (2 * Real.pi * (k : ℝ))
      refine h2.congr_deriv ?_
      change Real.cos (2 * Real.pi * (k : ℝ) * x) * (2 * Real.pi * (k : ℝ)) /
          (2 * Real.pi * (k : ℝ)) = Real.cos (2 * Real.pi * (k : ℝ) * x)
      exact mul_div_cancel_right₀ _ hkc
    have hint : IntervalIntegrable (fun t ↦ Real.cos (2 * Real.pi * (k : ℝ) * t)) volume 0 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsin1 : Real.sin (2 * Real.pi * (k : ℝ) * 1) = 0 := by
      rw [mul_one, show 2 * Real.pi * (k : ℝ) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi (2 * k)
    dsimp [F]
    rw [hsin1, mul_zero, Real.sin_zero, zero_div, sub_self]

private lemma integral_trigWaveFun_mul (n m : ℕ) :
    (∫ t in (0 : ℝ)..1, trigWaveFun n t * trigWaveFun m t) = if n = m then 1 else 0 := by
  have hprod : ∀ t : ℝ, trigWaveFun n t * trigWaveFun m t =
      Real.cos (2 * Real.pi * (((n : ℤ) - (m : ℤ)) : ℝ) * t) -
        Real.cos (2 * Real.pi * (((n : ℤ) + (m : ℤ) + 2 : ℤ) : ℝ) * t) := fun t ↦ by
    dsimp [trigWaveFun]
    have hsub_arg : 2 * Real.pi * ((n : ℝ) + 1) * t - 2 * Real.pi * ((m : ℝ) + 1) * t =
        2 * Real.pi * (((n : ℤ) - (m : ℤ)) : ℝ) * t := by push_cast; ring
    have hadd_arg : 2 * Real.pi * ((n : ℝ) + 1) * t + 2 * Real.pi * ((m : ℝ) + 1) * t =
        2 * Real.pi * (((n : ℤ) + (m : ℤ) + 2 : ℤ) : ℝ) * t := by push_cast; ring
    have hcs : Real.cos (2 * Real.pi * (((n : ℤ) - (m : ℤ)) : ℝ) * t) =
        Real.cos (2 * Real.pi * ((n : ℝ) + 1) * t) *
          Real.cos (2 * Real.pi * ((m : ℝ) + 1) * t) +
        Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t) *
          Real.sin (2 * Real.pi * ((m : ℝ) + 1) * t) := by
      rw [← hsub_arg]
      exact Real.cos_sub _ _
    have hca : Real.cos (2 * Real.pi * (((n : ℤ) + (m : ℤ) + 2 : ℤ) : ℝ) * t) =
        Real.cos (2 * Real.pi * ((n : ℝ) + 1) * t) *
          Real.cos (2 * Real.pi * ((m : ℝ) + 1) * t) -
        Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t) *
          Real.sin (2 * Real.pi * ((m : ℝ) + 1) * t) := by
      rw [← hadd_arg]
      exact Real.cos_add _ _
    calc Real.sqrt 2 * Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t) *
          (Real.sqrt 2 * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * t))
        = (Real.sqrt 2 * Real.sqrt 2) *
            (Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t) *
              Real.sin (2 * Real.pi * ((m : ℝ) + 1) * t)) := by ring
      _ = 2 * ((Real.cos (2 * Real.pi * (((n : ℤ) - (m : ℤ)) : ℝ) * t) -
            Real.cos (2 * Real.pi * (((n : ℤ) + (m : ℤ) + 2 : ℤ) : ℝ) * t)) / 2) := by
          rw [Real.mul_self_sqrt (by positivity)]; linarith
      _ = _ := by ring
  have hint1 : IntervalIntegrable
      (fun t ↦ Real.cos (2 * Real.pi * (((n : ℤ) - (m : ℤ)) : ℝ) * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun t ↦ Real.cos (2 * Real.pi * (((n : ℤ) + (m : ℤ) + 2 : ℤ) : ℝ) * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  simp_rw [hprod]
  rw [intervalIntegral.integral_sub hint1 hint2]
  have hI1 : (∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * (((n : ℤ) - (m : ℤ)) : ℝ) * t)) =
      if ((n : ℤ) - (m : ℤ)) = 0 then 1 else 0 := by
    simpa [Int.cast_sub] using integral_cos_two_pi_int ((n : ℤ) - (m : ℤ))
  have hI2 :
      (∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * (((n : ℤ) + (m : ℤ) + 2 : ℤ) : ℝ) * t)) =
        0 := by
    have h := integral_cos_two_pi_int ((n : ℤ) + (m : ℤ) + 2)
    have hne : (n : ℤ) + (m : ℤ) + 2 ≠ 0 := by omega
    simpa [hne, Int.cast_add, Int.cast_ofNat] using h
  rw [hI1, hI2, sub_zero]
  by_cases hnm : n = m
  · subst hnm; simp
  · have hsub : ((n : ℤ) - (m : ℤ)) ≠ 0 := by omega
    simp [hnm, hsub]

private noncomputable def trigCoeff (h : C(Set.Icc (0 : ℝ) 1, ℝ)) (n : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, extIcc h t * trigWaveFun n t

private lemma intervalIntegrable_extIcc_mul_trigWave (h : C(Set.Icc (0 : ℝ) 1, ℝ)) (n : ℕ) :
    IntervalIntegrable (fun t ↦ extIcc h t * trigWaveFun n t) volume 0 1 :=
  ((extIcc h).continuous.mul
    (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id)))).intervalIntegrable 0 1

private lemma trigCoeff_bessel (h : C(Set.Icc (0 : ℝ) 1, ℝ)) (s : Finset ℕ) :
    ∑ n ∈ s, (trigCoeff h n) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (extIcc h t) ^ 2 := by
  let S : ℝ → ℝ := fun t ↦ ∑ n ∈ s, trigCoeff h n * trigWaveFun n t
  have hS_cont : Continuous S := continuous_sum_fun s fun n _ ↦
    continuous_const.mul (continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (extIcc h t - S t) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ sq_nonneg _
  have hsq_cont : IntervalIntegrable (fun t ↦ (extIcc h t) ^ 2) volume 0 1 :=
    ((extIcc h).continuous.pow 2).intervalIntegrable 0 1
  have hcross_int : IntervalIntegrable (fun t ↦ 2 * (extIcc h t * S t)) volume 0 1 :=
    (continuous_const.mul ((extIcc h).continuous.mul hS_cont)).intervalIntegrable 0 1
  have hS2_int : IntervalIntegrable (fun t ↦ (S t) ^ 2) volume 0 1 :=
    (hS_cont.pow 2).intervalIntegrable 0 1
  have hexp : (fun t ↦ (extIcc h t - S t) ^ 2) =
      fun t ↦ ((extIcc h t) ^ 2 - 2 * (extIcc h t * S t)) + (S t) ^ 2 := by
    ext t; ring
  have hcross_eval : (∫ t in (0 : ℝ)..1, 2 * (extIcc h t * S t)) =
      2 * ∑ n ∈ s, (trigCoeff h n) ^ 2 := by
    have hfun : (fun t ↦ 2 * (extIcc h t * S t)) =
        fun t ↦ 2 * ∑ n ∈ s, trigCoeff h n * (extIcc h t * trigWaveFun n t) := by
      ext t; dsimp [S]; rw [Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_; ring
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral_sum_fun]
    · simp_rw [intervalIntegral.integral_const_mul]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp [trigCoeff]; ring
    · intro n _; exact ((intervalIntegrable_extIcc_mul_trigWave h n).const_mul _)
  have hS2_eval : (∫ t in (0 : ℝ)..1, (S t) ^ 2) = ∑ n ∈ s, (trigCoeff h n) ^ 2 := by
    have hprod_int : ∀ n m : ℕ, IntervalIntegrable
        (fun t ↦ trigCoeff h n * trigCoeff h m * (trigWaveFun n t * trigWaveFun m t))
        volume 0 1 := fun n m ↦
      (continuous_const.mul ((continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).mul (continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))))).intervalIntegrable 0 1
    have hfun : (fun t ↦ (S t) ^ 2) = fun t ↦ ∑ n ∈ s, ∑ m ∈ s,
        trigCoeff h n * trigCoeff h m * (trigWaveFun n t * trigWaveFun m t) := by
      ext t; dsimp [S]; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hfun, intervalIntegral_sum_fun]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [intervalIntegral_sum_fun]
      · simp_rw [intervalIntegral.integral_const_mul, integral_trigWaveFun_mul]
        rw [Finset.sum_eq_single n]
        · simp [sq]
        · intro m _ hmn; simp [hmn.symm]
        · intro hn'; exact absurd hn hn'
      · intro m _; exact hprod_int n m
    · intro n _; exact intervalIntegrable_sum_fun s fun m _ ↦ hprod_int n m
  rw [hexp, intervalIntegral.integral_add (hsq_cont.sub hcross_int) hS2_int,
    intervalIntegral.integral_sub hsq_cont hcross_int, hcross_eval, hS2_eval] at hnonneg
  linarith

private lemma memLp_and_norm_le_of_sum_sq_le {c : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hsum : ∀ s : Finset ℕ, ∑ n ∈ s, (c n) ^ 2 ≤ B ^ 2) :
    MemLp c 2 (Measure.count : Measure ℕ) ∧
      ∃ hmem : MemLp c 2 (Measure.count : Measure ℕ), ‖hmem.toLp c‖ ≤ B := by
  have hc_meas : AEStronglyMeasurable c (Measure.count : Measure ℕ) :=
    (measurable_of_countable c).aestronglyMeasurable
  have heLp_le : eLpNorm c 2 (Measure.count : Measure ℕ) ≤ ENNReal.ofReal B := by
    have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2t : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h20 h2t hc_meas, lintegral_count]
    have h2r : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2r]
    have htsum_le : (∑' n : ℕ, ‖c n‖ₑ ^ (2 : ℝ)) ≤ ENNReal.ofReal (B ^ 2) := by
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun s ↦ ?_
      have hterm : ∀ n : ℕ, ‖c n‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((c n) ^ 2) := fun n ↦ by
        rw [Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
          show |c n| ^ (2 : ℝ) = (c n) ^ 2 by norm_cast; exact sq_abs (c n)]
      simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ sq_nonneg (c n)]
      exact ENNReal.ofReal_le_ofReal (hsum s)
    calc (∑' n : ℕ, ‖c n‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        ≤ (ENNReal.ofReal (B ^ 2)) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow htsum_le (by norm_num)
      _ = ENNReal.ofReal ((B ^ 2) ^ (1 / (2 : ℝ))) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg B) (by norm_num)]
      _ = ENNReal.ofReal B := by
          congr 1
          rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hB]
  have hmem : MemLp c 2 (Measure.count : Measure ℕ) :=
    lt_of_le_of_lt heLp_le ENNReal.ofReal_lt_top
  refine ⟨hmem, hmem, ?_⟩
  rw [Lp.norm_toLp]
  exact (ENNReal.toReal_le_of_le_ofReal hB heLp_le)

private lemma integral_extIcc_sq_le (h : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ∫ t in (0 : ℝ)..1, (extIcc h t) ^ 2 ≤ ‖h‖ ^ 2 := by
  have h1 := integral_le_of_norm_le_const (f := fun t ↦ (extIcc h t) ^ 2)
    (a := (0 : ℝ)) (b := 1) zero_le_one (C := ‖h‖ ^ 2) fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using norm_extIcc_le_norm h t) 2
  exact (le_abs_self _).trans (h1.trans_eq (by ring))

private lemma trigCoeff_memLp (h : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    MemLp (trigCoeff h) 2 (Measure.count : Measure ℕ) :=
  (memLp_and_norm_le_of_sum_sq_le (norm_nonneg h) fun s ↦
    (trigCoeff_bessel h s).trans (integral_extIcc_sq_le h)).1

/-- The trigonometric Fourier coefficient operator from `C([0, 1], ℝ)` into `L²(ℕ, count)`,
mapping `h` to `n ↦ ∫ t in 0..1, h(t) √2 sin(2π (n + 1) t) dt`. -/
noncomputable def trigFourierOp :
    C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ (trigCoeff_memLp h).toLp (trigCoeff h)
      map_add' := fun h₁ h₂ ↦ by
        refine Lp.ext ?_
        filter_upwards [(trigCoeff_memLp (h₁ + h₂)).coeFn_toLp,
          Lp.coeFn_add ((trigCoeff_memLp h₁).toLp (trigCoeff h₁))
            ((trigCoeff_memLp h₂).toLp (trigCoeff h₂)),
          (trigCoeff_memLp h₁).coeFn_toLp, (trigCoeff_memLp h₂).coeFn_toLp]
          with n hn hadd hn₁ hn₂
        rw [hadd, Pi.add_apply, hn, hn₁, hn₂]
        dsimp [trigCoeff]
        have hcongr : (fun t ↦ extIcc (h₁ + h₂) t * trigWaveFun n t) =
            fun t ↦ extIcc h₁ t * trigWaveFun n t + extIcc h₂ t * trigWaveFun n t := by
          ext t; change (extIcc h₁ t + extIcc h₂ t) * _ = _; ring
        rw [hcongr, intervalIntegral.integral_add (intervalIntegrable_extIcc_mul_trigWave h₁ n)
          (intervalIntegrable_extIcc_mul_trigWave h₂ n)]
      map_smul' := fun c h ↦ by
        refine Lp.ext ?_
        filter_upwards [(trigCoeff_memLp (c • h)).coeFn_toLp,
          Lp.coeFn_smul c ((trigCoeff_memLp h).toLp (trigCoeff h)),
          (trigCoeff_memLp h).coeFn_toLp] with n hsmul hcoe hn
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at hcoe ⊢
        rw [hcoe, hsmul, hn]
        dsimp [trigCoeff]
        have hcongr : (fun t ↦ extIcc (c • h) t * trigWaveFun n t) =
            fun t ↦ c * (extIcc h t * trigWaveFun n t) := by
          ext t; change (c * extIcc h t) * _ = _; ring
        rw [hcongr, intervalIntegral.integral_const_mul] }
    1
    fun h ↦ by
      obtain ⟨_, hmem, hnorm⟩ := memLp_and_norm_le_of_sum_sq_le (norm_nonneg h) fun s ↦
        (trigCoeff_bessel h s).trans (integral_extIcc_sq_le h)
      simpa only [one_mul, LinearMap.coe_mk, AddHom.coe_mk] using hnorm

/-- Pointwise coordinate evaluation of `trigFourierOp h` on `n : ℕ`. -/
@[simp]
theorem trigFourierOp_apply (h : C(Set.Icc (0 : ℝ) 1, ℝ)) (n : ℕ) :
    ((trigFourierOp h : ℕ → ℝ) n) =
      ∫ t in (0 : ℝ)..1, ContinuousMap.IccExtend zero_le_one h t *
        (Real.sqrt 2 * Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t)) := by
  have hae := ((trigCoeff_memLp h).coeFn_toLp)
  rw [Filter.EventuallyEq, Measure.ae_count_iff] at hae
  exact hae n

private lemma norm_trigFourierOp_le_sqrt_integral_sq (h : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ‖trigFourierOp h‖ ≤ Real.sqrt (∫ t in (0 : ℝ)..1, (extIcc h t) ^ 2) := by
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (extIcc h t) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ sq_nonneg _
  obtain ⟨_, _, hnorm⟩ := memLp_and_norm_le_of_sum_sq_le (Real.sqrt_nonneg _) fun s ↦ by
    rw [Real.sq_sqrt hint_nonneg]; exact trigCoeff_bessel h s
  exact hnorm

/-- `trigFourierOp` is M-weakly compact: disjoint bounded sequences in `C([0, 1], ℝ)` have
pointwise disjoint supports, so `∑_{k ∈ s} ∫ (x_k)^2 ≤ M^2` and `‖trigFourierOp (x_k)‖ → 0`. -/
theorem trigFourierOp_isMWeaklyCompactOperator :
    trigFourierOp.IsMWeaklyCompactOperator := by
  rw [ContinuousLinearMap.isMWeaklyCompactOperator_iff]
  intro x hx_disj hx_bdd
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hx_norm : ∀ k : ℕ, ‖x k‖ ≤ M := fun k ↦ (hM₀ (x k) ⟨k, rfl⟩).trans (le_max_left M₀ 0)
  have hdisj_pt : ∀ {j k : ℕ}, j ≠ k → ∀ t : ℝ, extIcc (x j) t = 0 ∨ extIcc (x k) t = 0 := by
    intro j k hjk t
    let p := Set.projIcc (0 : ℝ) 1 zero_le_one t
    have hinf : (|x j| ⊓ |x k|) p = 0 := by
      rw [hx_disj hjk]; rfl
    have hmin : min |x j p| |x k p| = 0 := hinf
    rcases min_eq_iff.mp hmin with ⟨h0, _⟩ | ⟨h0, _⟩
    · exact Or.inl (abs_eq_zero.mp h0)
    · exact Or.inr (abs_eq_zero.mp h0)
  have hsum_pt : ∀ (s : Finset ℕ) (t : ℝ), ∑ k ∈ s, (extIcc (x k) t) ^ 2 ≤ M ^ 2 := fun s t ↦ by
    by_cases hne : ∃ k₀ ∈ s, extIcc (x k₀) t ≠ 0
    · obtain ⟨k₀, hk₀_mem, hk₀_ne⟩ := hne
      have hsingle : (∑ k ∈ s, (extIcc (x k) t) ^ 2) = (extIcc (x k₀) t) ^ 2 := by
        rw [Finset.sum_eq_single k₀]
        · intro k _ hkk₀
          rcases hdisj_pt hkk₀ t with h0 | h0
          · simp [h0]
          · exact absurd h0 hk₀_ne
        · intro hk₀; exact absurd hk₀_mem hk₀
      rw [hsingle, ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [← Real.norm_eq_abs]
      exact (norm_extIcc_le_norm (x k₀) t).trans (hx_norm k₀)
    · push Not at hne
      rw [Finset.sum_eq_zero fun k hk ↦ by simp [hne k hk]]
      exact sq_nonneg M
  have hsum_int : ∀ s : Finset ℕ,
      ∑ k ∈ s, (∫ t in (0 : ℝ)..1, (extIcc (x k) t) ^ 2) ≤ M ^ 2 := fun s ↦ by
    have h1 : (∑ k ∈ s, ∫ t in (0 : ℝ)..1, (extIcc (x k) t) ^ 2) =
        ∫ t in (0 : ℝ)..1, ∑ k ∈ s, (extIcc (x k) t) ^ 2 :=
      (intervalIntegral_sum_fun s fun k _ ↦
        ((extIcc (x k)).continuous.pow 2).intervalIntegrable 0 1).symm
    rw [h1]
    have h2 := integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) zero_le_one
      (C := M ^ 2) fun t _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)]
        exact hsum_pt s t
    exact (le_abs_self _).trans (h2.trans_eq (by ring))
  have hsumm : Summable (fun k : ℕ ↦ ∫ t in (0 : ℝ)..1, (extIcc (x k) t) ^ 2) :=
    summable_of_sum_le
      (fun k ↦ intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ sq_nonneg _) hsum_int
  have hsqrt_lim : Tendsto (fun k : ℕ ↦ Real.sqrt (∫ t in (0 : ℝ)..1, (extIcc (x k) t) ^ 2))
      atTop (𝓝 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hsumm.tendsto_atTop_zero
    rw [Real.sqrt_zero] at hcomp
    exact hcomp
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_trigFourierOp_le_sqrt_integral_sq (x k)) hsqrt_lim

/-- `trigFourierOp` is limitedly L-weakly compact because its codomain `L²(ℕ)` has
order-continuous norm, so disjoint bounded sequences in `L²(ℕ)*` are weak*-null. -/
theorem trigFourierOp_isLimitedlyLWeaklyCompactOperator :
    trigFourierOp.IsLimitedlyLWeaklyCompactOperator := by
  have : HasOrderContinuousNorm (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)) :=
    MeasureTheory.Lp.hasOrderContinuousNorm (by norm_num)
  rw [ContinuousLinearMap.isLimitedlyLWeaklyCompactOperator_iff_dualMap_weakStarNull]
  intro f hf_disj hf_bdd h
  have hf_ws : OrderedDual.IsWeakStarNullSeq f :=
    isWeakStarNullSeq_of_isDisjointSeq_isBounded_of_hasOrderContinuousNorm hf_disj hf_bdd
  simpa only [OrderedDual.dualMap_apply] using hf_ws (trigFourierOp h)

private noncomputable def l2CoordDual (n : ℕ) :
    OrderedDual (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)) :=
  OrderedDual.toOrderedDual <|
    LinearMap.mkContinuous
      { toFun := fun y ↦ (y : ℕ → ℝ) n
        map_add' := fun y₁ y₂ ↦ by
          have hae := Lp.coeFn_add y₁ y₂
          rw [Filter.EventuallyEq, Measure.ae_count_iff] at hae
          exact hae n
        map_smul' := fun c y ↦ by
          have hae := Lp.coeFn_smul c y
          rw [Filter.EventuallyEq, Measure.ae_count_iff] at hae
          exact hae n }
      1
      fun y ↦ by
        change |(y : ℕ → ℝ) n| ≤ 1 * ‖y‖
        rw [one_mul, Lp.norm_def]
        have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
        have h2t : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
        have heLp := eLpNorm_eq_lintegral_rpow_eNorm_toReal h20 h2t (Lp.aestronglyMeasurable y)
        have h2r : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        have hle_enn : ENNReal.ofReal |(y : ℕ → ℝ) n| ≤
            eLpNorm (y : ℕ → ℝ) 2 (Measure.count : Measure ℕ) := by
          rw [heLp, lintegral_count, h2r]
          have hsingle : ‖(y : ℕ → ℝ) n‖ₑ ^ (2 : ℝ) ≤ ∑' k : ℕ, ‖(y : ℕ → ℝ) k‖ₑ ^ (2 : ℝ) :=
            le_tsum (fun k ↦ ‖(y : ℕ → ℝ) k‖ₑ ^ (2 : ℝ)) n
          calc ENNReal.ofReal |(y : ℕ → ℝ) n|
              = (ENNReal.ofReal |(y : ℕ → ℝ) n| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
                rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
            _ = (‖(y : ℕ → ℝ) n‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
                rw [Real.eNorm_eq_ofReal_abs]
            _ ≤ (∑' k : ℕ, ‖(y : ℕ → ℝ) k‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
                ENNReal.rpow_le_rpow hsingle (by norm_num)
        exact (ENNReal.ofReal_le_iff_le_toReal (Lp.eLpNorm_ne_top y)).mp hle_enn

private lemma l2CoordDual_apply (n : ℕ)
    (y : MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)) :
    OrderedDual.ofOrderedDual (l2CoordDual n) y = (y : ℕ → ℝ) n := by
  change (y : ℕ → ℝ) n = (y : ℕ → ℝ) n; rfl

private lemma l2CoordDual_nonneg (n : ℕ) : 0 ≤ l2CoordDual n := by
  rw [OrderedDual.nonneg_iff]
  intro y hy
  rw [l2CoordDual_apply]
  have hae := (Lp.coeFn_nonneg (f := y)).mpr hy
  rw [Filter.EventuallyLE, Measure.ae_count_iff] at hae
  exact hae n

private lemma norm_l2CoordDual_le_one (n : ℕ) : ‖l2CoordDual n‖ ≤ 1 := by
  rw [l2CoordDual, OrderedDual.norm_toOrderedDual]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma isDisjointSeq_l2CoordDual : IsDisjointSeq l2CoordDual := by
  rw [isDisjointSeq_iff]
  intro m n hmn
  rw [abs_of_nonneg (l2CoordDual_nonneg m), abs_of_nonneg (l2CoordDual_nonneg n)]
  refine le_antisymm (fun u hu ↦ ?_) (le_inf (l2CoordDual_nonneg m) (l2CoordDual_nonneg n))
  simp only [map_zero, zero_apply]
  have hu_ae := (Lp.coeFn_nonneg (f := u)).mpr hu
  rw [Filter.EventuallyLE, Measure.ae_count_iff] at hu_ae
  let ym_fun : ℕ → ℝ := fun k ↦ if k = m then (u : ℕ → ℝ) m else 0
  have hym_mem : MemLp ym_fun 2 (Measure.count : Measure ℕ) :=
    (memLp_and_norm_le_of_sum_sq_le (hu_ae m) fun s ↦ by
      by_cases hm : m ∈ s
      · rw [Finset.sum_eq_single m (fun k _ hkm ↦ by simp [ym_fun, hkm])
          (fun hm' ↦ absurd hm hm')]
        simp [ym_fun]
      · rw [Finset.sum_eq_zero fun k hk ↦ by simp [ym_fun, ne_of_mem_of_not_mem hk hm]]
        exact sq_nonneg _).1
  let y : MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ) := hym_mem.toLp ym_fun
  have hy_coe : ∀ k : ℕ, (y : ℕ → ℝ) k = ym_fun k := by
    have hae := hym_mem.coeFn_toLp
    rw [Filter.EventuallyEq, Measure.ae_count_iff] at hae
    exact hae
  have hy0 : 0 ≤ y := by
    rw [← Lp.coeFn_nonneg, Filter.EventuallyLE, Measure.ae_count_iff]
    intro k; rw [hy_coe k]; dsimp [ym_fun]; split_ifs with hkm
    · exact hu_ae m
    · exact le_rfl
  have huy0 : 0 ≤ u - y := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [Lp.coeFn_sub u y] with k hsub
    rw [hsub, Pi.sub_apply, hy_coe k]; dsimp [ym_fun]
    split_ifs with hkm
    · subst hkm; simp
    · rw [sub_zero]; exact hu_ae k
  have hΦ_y := (inf_le_right : l2CoordDual m ⊓ l2CoordDual n ≤ l2CoordDual n) y hy0
  have hΦ_uy := (inf_le_left : l2CoordDual m ⊓ l2CoordDual n ≤ l2CoordDual m) (u - y) huy0
  rw [l2CoordDual_apply, hy_coe n] at hΦ_y
  have hyn0 : ym_fun n = 0 := by dsimp [ym_fun]; simp [hmn.symm]
  rw [hyn0] at hΦ_y
  rw [l2CoordDual_apply] at hΦ_uy
  have huy_m0 : ((u - y : MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)) : ℕ → ℝ) m = 0 := by
    have hae := Lp.coeFn_sub u y
    rw [Filter.EventuallyEq, Measure.ae_count_iff] at hae
    rw [hae m, Pi.sub_apply, hy_coe m]; simp [ym_fun]
  rw [huy_m0] at hΦ_uy
  have hsplit : OrderedDual.ofOrderedDual (l2CoordDual m ⊓ l2CoordDual n) u =
      OrderedDual.ofOrderedDual (l2CoordDual m ⊓ l2CoordDual n) y +
        OrderedDual.ofOrderedDual (l2CoordDual m ⊓ l2CoordDual n) (u - y) := by
    rw [← map_add, add_sub_cancel]
  linarith

private lemma isWeakStarNullSeq_l2CoordDual : OrderedDual.IsWeakStarNullSeq l2CoordDual := by
  have : HasOrderContinuousNorm (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)) :=
    MeasureTheory.Lp.hasOrderContinuousNorm (by norm_num)
  refine isWeakStarNullSeq_of_isDisjointSeq_isBounded_of_hasOrderContinuousNorm
    isDisjointSeq_l2CoordDual (isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩)
  rintro _ ⟨n, rfl⟩; exact norm_l2CoordDual_le_one n

private lemma trigFourierOp_apply_sinUnitC_diag (n : ℕ) :
    ((trigFourierOp (sinUnitC n) : ℕ → ℝ) n) = (Real.sqrt 2)⁻¹ := by
  rw [trigFourierOp_apply]
  have hcongr : (∫ t in (0 : ℝ)..1,
      ContinuousMap.IccExtend zero_le_one (sinUnitC n) t *
        (Real.sqrt 2 * Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t))) =
      ∫ t in (0 : ℝ)..1, (Real.sqrt 2)⁻¹ * (trigWaveFun n t * trigWaveFun n t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h1 : ContinuousMap.IccExtend zero_le_one (sinUnitC n) t =
        Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t) :=
      Set.IccExtend_of_mem zero_le_one (sinUnitC n) ht
    rw [h1]; dsimp [trigWaveFun]
    have hsq : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hsq]
  rw [hcongr, intervalIntegral.integral_const_mul, integral_trigWaveFun_mul]
  simp

/-- `trigFourierOp` is not almost limited: testing the positive disjoint weak*-null coordinate
functionals `l2CoordDual n` on `trigFourierOp (sinUnitC n) ∈ trigFourierOp(B_{C[0, 1]})` yields the
constant positive value `1 / √2`. -/
theorem not_isAlmostLimitedOperator_trigFourierOp :
    ¬ trigFourierOp.IsAlmostLimitedOperator := by
  rw [ContinuousLinearMap.isAlmostLimitedOperator_iff, isAlmostLimitedSet_iff]
  rintro ⟨_, huni⟩
  have hpos : (0 : ℝ) < (2 * Real.sqrt 2)⁻¹ := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (huni l2CoordDual isDisjointSeq_l2CoordDual isWeakStarNullSeq_l2CoordDual _ hpos)
  have hmem : trigFourierOp (sinUnitC N) ∈
      (trigFourierOp : C(Set.Icc (0 : ℝ) 1, ℝ) → _) '' Metric.closedBall 0 1 :=
    ⟨sinUnitC N, mem_closedBall_zero_iff.mpr (norm_sinUnitC_le_one N), rfl⟩
  have hle := hN N le_rfl _ hmem
  rw [l2CoordDual_apply, trigFourierOp_apply_sinUnitC_diag N,
    abs_of_pos (by positivity)] at hle
  have hlt : (2 * Real.sqrt 2)⁻¹ < (Real.sqrt 2)⁻¹ :=
    inv_strictAnti₀ (by positivity) (by linarith [Real.sqrt_pos.mpr (zero_lt_two' ℝ)])
  linarith

/-- `trigFourierOp` is not positively limited. -/
theorem not_isPositivelyLimitedOperator_trigFourierOp :
    ¬ trigFourierOp.IsPositivelyLimitedOperator := by
  rw [ContinuousLinearMap.isPositivelyLimitedOperator_iff]
  intro hpLim
  have hlim := hpLim l2CoordDual l2CoordDual_nonneg isWeakStarNullSeq_l2CoordDual
  have hge : ∀ n : ℕ, (Real.sqrt 2)⁻¹ ≤
      ‖(OrderedDual.ofOrderedDual (l2CoordDual n)).comp trigFourierOp‖ := fun n ↦ by
    calc (Real.sqrt 2)⁻¹
        = |((OrderedDual.ofOrderedDual (l2CoordDual n)).comp trigFourierOp) (sinUnitC n)| := by
          simp only [ContinuousLinearMap.comp_apply, l2CoordDual_apply,
            trigFourierOp_apply_sinUnitC_diag]
          exact (abs_of_pos (by positivity)).symm
      _ ≤ ‖(OrderedDual.ofOrderedDual (l2CoordDual n)).comp trigFourierOp‖ * ‖sinUnitC n‖ :=
          ((OrderedDual.ofOrderedDual (l2CoordDual n)).comp trigFourierOp).le_opNorm _
      _ ≤ ‖(OrderedDual.ofOrderedDual (l2CoordDual n)).comp trigFourierOp‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_sinUnitC_le_one n)
            (norm_nonneg ((OrderedDual.ofOrderedDual (l2CoordDual n)).comp trigFourierOp))
      _ = ‖(OrderedDual.ofOrderedDual (l2CoordDual n)).comp trigFourierOp‖ := mul_one _
  have hle0 : (Real.sqrt 2)⁻¹ ≤ 0 := ge_of_tendsto' hlim hge
  have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  linarith

/-- Genuine-carrier counterexample showing that a continuous linear operator `T : E →L[ℝ] F`
into a Banach lattice `F` with order-continuous norm (hence property `(d)`) can be both limitedly
L-weakly compact and M-weakly compact while failing to be almost limited (because `T` is not
order-bounded). -/
theorem exists_counterexample_prop_3_2_ii :
    ∃ (E F : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : Lattice E)
      (_ : IsOrderedAddMonoid E) (_ : PosSMulMono ℝ E) (_ : HasSolidNorm E) (_ : CompleteSpace E)
      (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : Lattice F) (_ : IsOrderedAddMonoid F)
      (_ : PosSMulMono ℝ F) (_ : HasSolidNorm F) (_ : CompleteSpace F)
      (_ : HasOrderContinuousNorm F) (_ : HasPropertyD F) (T : E →L[ℝ] F),
      T.IsLimitedlyLWeaklyCompactOperator ∧ T.IsMWeaklyCompactOperator ∧
        ¬ T.IsAlmostLimitedOperator := by
  have hOC : HasOrderContinuousNorm (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)) :=
    MeasureTheory.Lp.hasOrderContinuousNorm (by norm_num)
  exact ⟨C(Set.Icc (0 : ℝ) 1, ℝ), MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hOC, inferInstance, trigFourierOp,
    trigFourierOp_isLimitedlyLWeaklyCompactOperator, trigFourierOp_isMWeaklyCompactOperator,
    not_isAlmostLimitedOperator_trigFourierOp⟩

/-- Genuine-carrier counterexample showing that an operator `T : E →L[ℝ] F` between Banach
lattices can satisfy `(T* f_n)(x_n) → 0` for every disjoint bounded nonnegative sequence `(x_n)` in
`E` and every nonnegative weak*-null sequence `(f_n)` in `F*` without being positively limited
(when `T` is not order-bounded). -/
theorem exists_counterexample_lemma_3_6 :
    ∃ (E F : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : Lattice E)
      (_ : IsOrderedAddMonoid E) (_ : PosSMulMono ℝ E) (_ : HasSolidNorm E) (_ : CompleteSpace E)
      (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : Lattice F) (_ : IsOrderedAddMonoid F)
      (_ : PosSMulMono ℝ F) (_ : HasSolidNorm F) (_ : CompleteSpace F) (T : E →L[ℝ] F),
      (∀ (x : ℕ → E) (f : ℕ → OrderedDual F),
        (∀ n, 0 ≤ x n) → Bornology.IsBounded (Set.range x) → IsDisjointSeq x →
        (∀ n, 0 ≤ f n) → OrderedDual.IsWeakStarNullSeq f →
        Tendsto (fun n ↦ OrderedDual.ofOrderedDual (OrderedDual.dualMap T (f n)) (x n))
          atTop (𝓝 0)) ∧
      ¬ T.IsPositivelyLimitedOperator := by
  refine ⟨C(Set.Icc (0 : ℝ) 1, ℝ), MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, trigFourierOp, ?_, not_isPositivelyLimitedOperator_trigFourierOp⟩
  intro x f _ hx_bdd hx_disj _ hf_ws
  obtain ⟨M, hM0, hM⟩ := hf_ws.exists_norm_le
  have hTx : Tendsto (fun n ↦ ‖trigFourierOp (x n)‖) atTop (𝓝 0) :=
    trigFourierOp_isMWeaklyCompactOperator hx_disj hx_bdd
  refine squeeze_zero_norm (fun n ↦ ?_) (by simpa only [mul_zero] using hTx.const_mul M)
  rw [Real.norm_eq_abs, OrderedDual.dualMap_apply]
  calc |OrderedDual.ofOrderedDual (f n) (trigFourierOp (x n))|
      ≤ ‖OrderedDual.ofOrderedDual (f n)‖ * ‖trigFourierOp (x n)‖ :=
        (OrderedDual.ofOrderedDual (f n)).le_opNorm _
    _ = ‖f n‖ * ‖trigFourierOp (x n)‖ := by rw [OrderedDual.norm_ofOrderedDual]
    _ ≤ M * ‖trigFourierOp (x n)‖ := mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _)

/-! ### Counterexample to Norm-Compactness in Collective Semi-Compact Composition -/

private lemma extIcc_memLp_restrict (h : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    MemLp (extIcc h) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  MemLp.of_bound (extIcc h).continuous.aestronglyMeasurable ‖h‖
    (Filter.Eventually.of_forall fun t ↦ norm_extIcc_le_norm h t)

/-- The canonical continuous linear inclusion `C([0, 1], ℝ) →L[ℝ] L²([0, 1], volume.restrict)`. -/
noncomputable def unitIntervalToL2 :
    C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ (extIcc_memLp_restrict h).toLp (extIcc h)
      map_add' := fun h₁ h₂ ↦
        (extIcc_memLp_restrict h₁).toLp_add (extIcc_memLp_restrict h₂)
      map_smul' := fun c h ↦ by
        refine Lp.ext ?_
        filter_upwards [(extIcc_memLp_restrict (c • h)).coeFn_toLp,
          Lp.coeFn_smul c ((extIcc_memLp_restrict h).toLp (extIcc h)),
          (extIcc_memLp_restrict h).coeFn_toLp] with t hsmul hcoe ht
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at hcoe ⊢
        rw [hcoe, hsmul, ht]
        rfl }
    1
    fun h ↦ by
      change ‖(extIcc_memLp_restrict h).toLp (extIcc h)‖ ≤ 1 * ‖h‖
      rw [one_mul, Lp.norm_toLp]
      have heLp := eLpNorm_le_of_ae_bound (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) (p := 2)
        (extIcc h).continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun t ↦ norm_extIcc_le_norm h t)
      have huniv : (volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ = 1 := by
        rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
      rw [huniv, ENNReal.one_rpow, one_mul] at heLp
      exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg h) heLp

/-- Almost-everywhere evaluation of `unitIntervalToL2 h` on `[0, 1]`. -/
theorem coeFn_unitIntervalToL2 (h : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    (unitIntervalToL2 h : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      ContinuousMap.IccExtend zero_le_one h :=
  (extIcc_memLp_restrict h).coeFn_toLp

private lemma unitIntervalToL2_mono {h₁ h₂ : C(Set.Icc (0 : ℝ) 1, ℝ)} (hle : h₁ ≤ h₂) :
    unitIntervalToL2 h₁ ≤ unitIntervalToL2 h₂ := by
  rw [← Lp.coeFn_le]
  filter_upwards [coeFn_unitIntervalToL2 h₁, coeFn_unitIntervalToL2 h₂] with t ht₁ ht₂
  rw [ht₁, ht₂]
  exact hle (Set.projIcc (0 : ℝ) 1 zero_le_one t)

private lemma norm_sq_unitIntervalToL2_sub_sinUnitC {n m : ℕ} (hnm : n ≠ m) :
    ‖unitIntervalToL2 (sinUnitC n) - unitIntervalToL2 (sinUnitC m)‖ ^ 2 = 1 := by
  let d : C(Set.Icc (0 : ℝ) 1, ℝ) := sinUnitC n - sinUnitC m
  have hmap : unitIntervalToL2 (sinUnitC n) - unitIntervalToL2 (sinUnitC m) =
      unitIntervalToL2 d := (map_sub unitIntervalToL2 _ _).symm
  rw [hmap, ← real_inner_self_eq_norm_sq, L2.inner_def]
  have hcongr : (∫ t, inner ℝ ((unitIntervalToL2 d : ℝ → ℝ) t)
      ((unitIntervalToL2 d : ℝ → ℝ) t) ∂volume.restrict (Set.Icc (0 : ℝ) 1)) =
      ∫ t in Set.Icc (0 : ℝ) 1, (extIcc d t) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_unitIntervalToL2 d] with t ht
    rw [ht, RCLike.inner_apply, conj_trivial, sq]
    rfl
  rw [hcongr, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hd_eq : (∫ t in (0 : ℝ)..1, (extIcc d t) ^ 2) =
      (2 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (trigWaveFun n t - trigWaveFun m t) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hd_val : extIcc d t =
        Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t) -
          Real.sin (2 * Real.pi * ((m : ℝ) + 1) * t) := by
      rw [extIcc_apply_of_mem d ht]; rfl
    rw [hd_val]; dsimp [trigWaveFun]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
    calc (Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t) -
            Real.sin (2 * Real.pi * ((m : ℝ) + 1) * t)) ^ 2
        = 2⁻¹ * ((Real.sqrt 2 * Real.sqrt 2) *
            (Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t) -
              Real.sin (2 * Real.pi * ((m : ℝ) + 1) * t)) ^ 2) := by
          rw [hsq2]; ring
      _ = 2⁻¹ * (Real.sqrt 2 * Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t) -
            Real.sqrt 2 * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * t)) ^ 2 := by
          congr 1
          calc (Real.sqrt 2 * Real.sqrt 2) *
                (Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t) -
                  Real.sin (2 * Real.pi * ((m : ℝ) + 1) * t)) ^ 2
              = (Real.sqrt 2 * (Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t) -
                  Real.sin (2 * Real.pi * ((m : ℝ) + 1) * t))) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by positivity), hsq2]
            _ = _ := by ring
  have hint_nn : IntervalIntegrable (fun t ↦ trigWaveFun n t * trigWaveFun n t) volume 0 1 :=
    ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
      (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
  have hint_nm : IntervalIntegrable (fun t ↦ 2 * (trigWaveFun n t * trigWaveFun m t)) volume 0 1 :=
    (continuous_const.mul ((continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).mul (continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))))).intervalIntegrable 0 1
  have hint_mm : IntervalIntegrable (fun t ↦ trigWaveFun m t * trigWaveFun m t) volume 0 1 :=
    ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
      (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
  have hexp : (fun t ↦ (trigWaveFun n t - trigWaveFun m t) ^ 2) =
      fun t ↦ (trigWaveFun n t * trigWaveFun n t - 2 * (trigWaveFun n t * trigWaveFun m t)) +
        trigWaveFun m t * trigWaveFun m t := by ext t; ring
  rw [hd_eq, hexp, intervalIntegral.integral_add (hint_nn.sub hint_nm) hint_mm,
    intervalIntegral.integral_sub hint_nn hint_nm, intervalIntegral.integral_const_mul,
    integral_trigWaveFun_mul n n, integral_trigWaveFun_mul n m, integral_trigWaveFun_mul m m]
  simp [hnm]
  norm_num

/-- `unitIntervalToL2` is L-weakly compact (`C([0, 1], ℝ)` maps its closed unit ball into the
order interval `[-1, 1]` of `L²([0, 1])`, which has order-continuous norm). -/
theorem unitIntervalToL2_isLWeaklyCompactOperator :
    unitIntervalToL2.IsLWeaklyCompactOperator := by
  have : HasOrderContinuousNorm (MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
    MeasureTheory.Lp.hasOrderContinuousNorm (by norm_num)
  rw [← ContinuousLinearMap.isSemiCompactOperator_iff_isLWeaklyCompactOperator,
    ContinuousLinearMap.isSemiCompactOperator_iff]
  refine (isAlmostOrderBoundedSet_Icc (-unitIntervalToL2 1) (unitIntervalToL2 1)).subset ?_
  rintro _ ⟨h, hh, rfl⟩
  have hh1 : ‖h‖ ≤ 1 := mem_closedBall_zero_iff.mp hh
  refine ⟨?_, unitIntervalToL2_mono fun x ↦ (h.apply_le_norm x).trans hh1⟩
  rw [← map_neg]
  exact unitIntervalToL2_mono fun x ↦ (neg_le_neg hh1).trans (h.neg_norm_le_apply x)

/-- `unitIntervalToL2` is not a compact operator, since the bounded sequence `(sinUnitC n)` has
pairwise `L²`-distance `1`. -/
theorem not_isCompactOperator_unitIntervalToL2 :
    ¬ IsCompactOperator unitIntervalToL2 := by
  intro hcpt
  have htb : TotallyBounded (unitIntervalToL2 '' Metric.closedBall 0 1) :=
    (isCompactOperator_iff_totallyBounded_image_closedBall
      unitIntervalToL2.toLinearMap one_pos).mp hcpt
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp htb (1 / 2) (by positivity)
  have hmem : ∀ n : ℕ, ∃ y ∈ t,
      unitIntervalToL2 (sinUnitC n) ∈ Metric.ball y (1 / 2) := fun n ↦ by
    have hin : unitIntervalToL2 (sinUnitC n) ∈ unitIntervalToL2 '' Metric.closedBall 0 1 :=
      ⟨sinUnitC n, mem_closedBall_zero_iff.mpr (norm_sinUnitC_le_one n), rfl⟩
    simpa only [mem_iUnion, exists_prop] using ht_cov hin
  choose c hc_mem hc_ball using hmem
  have : Finite ↥t := ht_fin
  obtain ⟨n, m, hnm, hce⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (⟨c k, hc_mem k⟩ : ↥t))
  have hc_eq : c n = c m := congrArg Subtype.val hce
  have hdist_lt : ‖unitIntervalToL2 (sinUnitC n) - unitIntervalToL2 (sinUnitC m)‖ < 1 := by
    rw [← dist_eq_norm]
    have hd1 : dist (unitIntervalToL2 (sinUnitC n)) (c n) < 1 / 2 := mem_ball.mp (hc_ball n)
    have hd2 : dist (c n) (unitIntervalToL2 (sinUnitC m)) < 1 / 2 := by
      rw [hc_eq, dist_comm]; exact mem_ball.mp (hc_ball m)
    linarith [dist_triangle (unitIntervalToL2 (sinUnitC n)) (c n) (unitIntervalToL2 (sinUnitC m))]
  have hsq_eq := norm_sq_unitIntervalToL2_sub_sinUnitC hnm
  have hsq_lt : ‖unitIntervalToL2 (sinUnitC n) - unitIntervalToL2 (sinUnitC m)‖ ^ 2 < 1 ^ 2 :=
    sq_lt_sq' (by linarith [norm_nonneg (unitIntervalToL2 (sinUnitC n) -
      unitIntervalToL2 (sinUnitC m))]) hdist_lt
  linarith

/-- Genuine-carrier counterexample refuting the collective compactness claim for the composition of
a norm-bounded collectively semi-compact family `ℱ : Set (E →L[ℝ] F)` with an L-weakly compact
operator `S : F →L[ℝ] G`. -/
theorem exists_counterexample_prop_4_3_vi :
    ∃ (E F G : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : Lattice E)
      (_ : IsOrderedAddMonoid E) (_ : PosSMulMono ℝ E) (_ : HasSolidNorm E) (_ : CompleteSpace E)
      (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : Lattice F) (_ : IsOrderedAddMonoid F)
      (_ : PosSMulMono ℝ F) (_ : HasSolidNorm F) (_ : CompleteSpace F)
      (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G) (_ : Lattice G) (_ : IsOrderedAddMonoid G)
      (_ : PosSMulMono ℝ G) (_ : HasSolidNorm G) (_ : CompleteSpace G)
      (ℱ : Set (E →L[ℝ] F)) (S : F →L[ℝ] G),
      Bornology.IsBounded ℱ ∧ ContinuousLinearMap.IsCollectivelySemiCompact ℱ ∧
        S.IsLWeaklyCompactOperator ∧
        ¬ ContinuousLinearMap.IsCollectivelyCompact ((fun T ↦ S.comp T) '' ℱ) := by
  let E := C(Set.Icc (0 : ℝ) 1, ℝ)
  let G := MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))
  let ℱ : Set (E →L[ℝ] E) := {ContinuousLinearMap.id ℝ E}
  refine ⟨E, E, G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ℱ, unitIntervalToL2,
    isBounded_singleton, ?_, unitIntervalToL2_isLWeaklyCompactOperator, ?_⟩
  · rw [ContinuousLinearMap.isCollectivelySemiCompact_singleton_iff,
      ContinuousLinearMap.isSemiCompactOperator_iff]
    refine (isAlmostOrderBoundedSet_Icc (-1 : E) 1).subset ?_
    rintro _ ⟨h, hh, rfl⟩
    have hh1 : ‖h‖ ≤ 1 := mem_closedBall_zero_iff.mp hh
    exact ⟨fun x ↦ (neg_le_neg hh1).trans (h.neg_norm_le_apply x),
      fun x ↦ (h.apply_le_norm x).trans hh1⟩
  · have himg : (fun T : E →L[ℝ] E ↦ unitIntervalToL2.comp T) '' ℱ = {unitIntervalToL2} := by
      simp [ℱ]
    rw [himg, ContinuousLinearMap.isCollectivelyCompact_singleton_iff]
    exact not_isCompactOperator_unitIntervalToL2

end Papers.arxiv_2402_09123

end
