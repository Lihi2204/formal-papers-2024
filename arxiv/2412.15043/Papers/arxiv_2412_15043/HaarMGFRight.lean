/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ion Grama, Michael Nussbaum, "A functional
   Hungarian construction for sums of independent random variables", arXiv:2412.15043,
   https://arxiv.org/abs/2412.15043. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_15043/README.md.
-/

public import Papers.arxiv_2412_15043.ExpBasicBound
public import Papers.arxiv_2412_15043.HaarMGFLeft

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Truncated Haar Level MGF Bounds (`Proposition M2`)

Formalization of the second half of Section 6.2 (`\label{sec:ProofT2}`, lines 1901–2128) of
Grama and Nussbaum: unweighted dyadic child differences `T^{*,m}_{k,j}`
(`mainCoupledUnweightedDiff`), `V^{*,m}_{k,j}` (`mainGaussUnweightedDiff`), and their coupling
errors `S^m_{k,j}` (`mainCoupledUnweightedErr`), the Haar-basis representation
`haarTruncErrorSum_eq`, the approximation residual identity
`mainCoupledUnweightedErr_sub_diffErr`, and the uniform sub-Gaussian exponential moment bound
`prop_P_M2`.

## Main declarations

* `Papers.arxiv_2412_15043.mainCoupledUnweightedDiff`,
  `Papers.arxiv_2412_15043.mainGaussUnweightedDiff`,
  `Papers.arxiv_2412_15043.mainCoupledUnweightedErr`: unweighted dyadic differences and errors,
  with `*_def` unfolding lemmas and measurability (`measurable_mainCoupledUnweightedDiff`,
  `measurable_mainGaussUnweightedDiff`, `measurable_mainCoupledUnweightedErr`).
* `Papers.arxiv_2412_15043.haarTruncErrorSum_eq`: Haar-coefficient expansion of
  `haarTruncErrorSum` at every level `m ≤ M`.
* `Papers.arxiv_2412_15043.mainCoupledUnweightedErr_sub_diffErr`: residual identity comparing
  unweighted differences `S^m_{k,j}` with variance-balanced differences `\widetilde{S}^m_{k,j}`.
* `Papers.arxiv_2412_15043.prop_P_M2`: uniform sub-Gaussian MGF bound
  `E exp (t * u_n * S_2^m) ≤ exp (c₁ * t^2)` for all `m ≤ M` and `|t| ≤ c₀`.

## Source correspondence

* `main.tex`: Section 6.2 (lines 1901–2128), Proposition
  `\label{P M2}` and equations `\eqref{X.8-1}`–`\eqref{XX.10}`.

## Source notes

* `main.tex:1902`: states `m = 1, ..., M`; `prop_P_M2` holds uniformly for all
  `m ≤ M` (including `m = 0`).
* `main.tex:2033–2108`: prints `c_{k,j}` in `U_k^3` and `U_k^4` with slight sign and factor-of-2
  slips (`T̃ - T^*` vs `T^* - T̃`, and `2^{1/2}` / `2^{-k/2}` vs `2^{-k}`); the proof here keeps
  exact algebraic signs and factors via Jensen, Cauchy–Schwarz, Sakhanenko, and Gaussian bounds.
-/

public section

namespace Papers.arxiv_2412_15043

open ProbabilityTheory Filter Function MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal

/-! ### Private Helpers -/

section Helpers

private lemma three_le_of_gt_two_mul_div {nMin : ℕ} {Cmin Cmax : ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) : 3 ≤ nMin := by
  have h2 : (2 : ℝ) ≤ 2 * Cmax / Cmin := (le_div_iff₀ hCmin).mpr (by linarith)
  exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast h2.trans_lt hnMin : 2 < nMin)

private lemma integrable_mul_and_integral_le_of_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {F G : Ω → ℝ} {M : ℝ} (hF_m : Measurable F) (hG_m : Measurable G)
    (hF_nn : ∀ ω, 0 ≤ F ω) (hG_nn : ∀ ω, 0 ≤ G ω) (hF_int : Integrable (fun ω ↦ F ω ^ 2) P)
    (hG_int : Integrable (fun ω ↦ G ω ^ 2) P) (hF_le : ∫ ω, F ω ^ 2 ∂P ≤ M)
    (hG_le : ∫ ω, G ω ^ 2 ∂P ≤ M) :
    Integrable (fun ω ↦ F ω * G ω) P ∧ ∫ ω, F ω * G ω ∂P ≤ M := by
  have hpt : ∀ ω, F ω * G ω ≤ (F ω ^ 2 + G ω ^ 2) / 2 := fun ω ↦ by
    nlinarith [sq_nonneg (F ω - G ω)]
  have hrhs : Integrable (fun ω ↦ (F ω ^ 2 + G ω ^ 2) / 2) P := (hF_int.add hG_int).div_const 2
  have hint : Integrable (fun ω ↦ F ω * G ω) P := hrhs.mono'
    (hF_m.mul hG_m).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hF_nn ω) (hG_nn ω))]; exact hpt ω)
  have hmono := integral_mono hint hrhs hpt
  exact ⟨hint, by rw [integral_div, integral_add hF_int hG_int] at hmono; linarith⟩

private lemma integrable_and_integral_exp_avg_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y S : Ω → ℝ} {M : ℝ} (hX_m : Measurable X) (hY_m : Measurable Y)
    (hX_int : Integrable (fun ω ↦ Real.exp (X ω)) P)
    (hY_int : Integrable (fun ω ↦ Real.exp (Y ω)) P)
    (hX_le : ∫ ω, Real.exp (X ω) ∂P ≤ Real.exp M) (hY_le : ∫ ω, Real.exp (Y ω) ∂P ≤ Real.exp M)
    (hS : ∀ ω, (1 / 2 : ℝ) * X ω + (1 / 2 : ℝ) * Y ω = S ω) :
    Integrable (fun ω ↦ Real.exp (S ω)) P ∧ Measurable S ∧
      ∫ ω, Real.exp (S ω) ∂P ≤ Real.exp M := by
  have h2 (Z : Ω → ℝ) :
      (fun ω ↦ Real.exp ((1 / 2 : ℝ) * Z ω) ^ 2) = fun ω ↦ Real.exp (Z ω) := funext fun ω ↦ by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hFG : (fun ω ↦ Real.exp ((1 / 2 : ℝ) * X ω) * Real.exp ((1 / 2 : ℝ) * Y ω)) =
      fun ω ↦ Real.exp (S ω) := funext fun ω ↦ by rw [← Real.exp_add, hS ω]
  have hcs := integrable_mul_and_integral_le_of_sq_le
    (Real.measurable_exp.comp (measurable_const.mul hX_m))
    (Real.measurable_exp.comp (measurable_const.mul hY_m)) (fun _ ↦ (Real.exp_pos _).le)
    (fun _ ↦ (Real.exp_pos _).le) (h2 X ▸ hX_int) (h2 Y ▸ hY_int) (h2 X ▸ hX_le) (h2 Y ▸ hY_le)
  exact ⟨hFG ▸ hcs.1, (funext hS) ▸ (measurable_const.mul hX_m).add (measurable_const.mul hY_m),
    hFG ▸ hcs.2⟩

private lemma integrable_and_integral_exp_fintypeSum {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {a : ι → ℝ}
    (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P)
    (hstep : ∀ i, Integrable (fun ω ↦ Real.exp (a i * ξ i ω)) P) :
    Integrable (fun ω ↦ Real.exp (∑ i : ι, a i * ξ i ω)) P ∧
      ∫ ω, Real.exp (∑ i : ι, a i * ξ i ω) ∂P = ∏ i : ι, ∫ ω, Real.exp (a i * ξ i ω) ∂P := by
  have hprod : (fun ω ↦ Real.exp (∑ i : ι, a i * ξ i ω)) =
      fun ω ↦ ∏ i : ι, Real.exp (a i * ξ i ω) := funext fun ω ↦ Real.exp_sum _ _
  have _ (i : ι) : IsProbabilityMeasure (P.map (ξ i)) :=
    (Measure.isProbabilityMeasure_map_iff (hξ i).aemeasurable).mpr inferInstance
  have hint_coord (i : ι) : Integrable (fun x : ℝ ↦ Real.exp (a i * x)) (P.map (ξ i)) :=
    (integrable_map_measure (by fun_prop) (hξ i).aemeasurable).mpr (hstep i)
  have hint_map : Integrable (fun z : ι → ℝ ↦ ∏ i : ι, Real.exp (a i * z i))
      (P.map fun ω i ↦ ξ i ω) := by
    rw [hind.map_fun_eq_pi_map fun i ↦ (hξ i).aemeasurable]
    exact Integrable.fintype_prod hint_coord
  have hint : Integrable (fun ω ↦ Real.exp (∑ i : ι, a i * ξ i ω)) P :=
    hprod ▸ (integrable_map_measure (g := fun z : ι → ℝ ↦ ∏ i : ι, Real.exp (a i * z i))
      (Finset.measurable_prod _ fun i _ ↦
        (measurable_const.mul (measurable_pi_apply i)).exp).aestronglyMeasurable
      (measurable_pi_iff.mpr hξ).aemeasurable).mp hint_map
  have hind_exp : iIndepFun (fun (i : ι) ω ↦ Real.exp (a i * ξ i ω)) P :=
    hind.comp (fun (i : ι) u ↦ Real.exp (a i * u)) fun _ ↦ by fun_prop
  exact ⟨hint, by rw [hprod, hind_exp.integral_fun_prod_eq_prod_integral
    fun i ↦ (hstep i).aestronglyMeasurable]⟩

private lemma integrable_and_integral_exp_finsetSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Finset ℕ} {ξ : ℕ → Ω → ℝ} {a : ℕ → ℝ}
    (hξ : ∀ i ∈ s, Measurable (ξ i)) (hind : iIndepFun (fun i : ↥s ↦ ξ i.1) P)
    (hstep : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (a i * ξ i ω)) P) :
    Integrable (fun ω ↦ Real.exp (∑ i ∈ s, a i * ξ i ω)) P ∧
      ∫ ω, Real.exp (∑ i ∈ s, a i * ξ i ω) ∂P = ∏ i ∈ s, ∫ ω, Real.exp (a i * ξ i ω) ∂P := by
  have h := integrable_and_integral_exp_fintypeSum (ξ := fun i : ↥s ↦ ξ i.1)
    (a := fun i : ↥s ↦ a i.1) (fun i ↦ hξ i.1 i.2) hind (fun i ↦ hstep i.1 i.2)
  rwa [show (fun ω ↦ Real.exp (∑ i : ↥s, a i.1 * ξ i.1 ω)) =
      fun ω ↦ Real.exp (∑ i ∈ s, a i * ξ i ω) from
    funext fun ω ↦ congrArg Real.exp (Finset.sum_coe_sort s fun i ↦ a i * ξ i ω),
    Finset.prod_coe_sort s fun i ↦ ∫ ω, Real.exp (a i * ξ i ω) ∂P] at h

private lemma mgf_finsetSum_mul_le_exp_of_hasSakhanenkoCond {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Finset ℕ} {ξ : ℕ → Ω → ℝ} {a : ℕ → ℝ}
    {lam : ℝ} (hξ : ∀ i ∈ s, Measurable (ξ i)) (hind : iIndepFun (fun i : ↥s ↦ ξ i.1) P)
    (hsak : ∀ i ∈ s, HasSakhanenkoCond (P.map (ξ i)) lam) (ha : ∀ i ∈ s, |a i| ≤ lam) :
    Integrable (fun ω ↦ Real.exp (∑ i ∈ s, a i * ξ i ω)) P ∧
      ∫ ω, Real.exp (∑ i ∈ s, a i * ξ i ω) ∂P ≤
        Real.exp (∑ i ∈ s, a i ^ 2 * ∫ ω, ξ i ω ^ 2 ∂P) := by
  have hterm (i : ℕ) (hi : i ∈ s) :=
    mgf_le_exp_of_hasSakhanenkoCond (hξ i hi) (hsak i hi) (ha i hi)
  have hmain := integrable_and_integral_exp_finsetSum hξ hind fun i hi ↦ (hterm i hi).1
  exact ⟨hmain.1, hmain.2.symm ▸ (Real.exp_sum s _).symm ▸
    Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      fun i hi ↦ (hterm i hi).2⟩

private lemma mgf_finsetSum_mul_le_exp_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Finset ℕ} {ξ : ℕ → Ω → ℝ} {a v : ℕ → ℝ}
    (hξ : ∀ i ∈ s, Measurable (ξ i)) (hind : iIndepFun (fun i : ↥s ↦ ξ i.1) P)
    (hv_nn : ∀ i ∈ s, 0 ≤ v i)
    (hlaw : ∀ i ∈ s, HasLaw (ξ i) (gaussianReal 0 (v i).toNNReal) P) :
    Integrable (fun ω ↦ Real.exp (∑ i ∈ s, a i * ξ i ω)) P ∧
      ∫ ω, Real.exp (∑ i ∈ s, a i * ξ i ω) ∂P ≤ Real.exp (∑ i ∈ s, a i ^ 2 * v i) := by
  have hterm (i : ℕ) (hi : i ∈ s) : Integrable (fun ω ↦ Real.exp (a i * ξ i ω)) P ∧
      ∫ ω, Real.exp (a i * ξ i ω) ∂P ≤ Real.exp (a i ^ 2 * v i) := by
    have hL := hlaw i hi
    refine ⟨(integrable_map_measure (g := fun x : ℝ ↦ Real.exp (a i * x)) (by fun_prop)
      hL.aemeasurable).mp (hL.map_eq ▸ integrable_exp_mul_gaussianReal (a i)), ?_⟩
    rw [← integral_map (f := fun x : ℝ ↦ Real.exp (a i * x)) hL.aemeasurable (by fun_prop),
      hL.map_eq]
    have hmgf := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (v i).toNNReal)) (a i)
    simp only [mgf, id_eq, zero_mul, zero_add] at hmgf
    rw [hmgf, Real.coe_toNNReal _ (hv_nn i hi)]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (a i), hv_nn i hi])
  have hmain := integrable_and_integral_exp_finsetSum hξ hind fun i hi ↦ (hterm i hi).1
  exact ⟨hmain.1, hmain.2.symm ▸ (Real.exp_sum s _).symm ▸
    Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      fun i hi ↦ (hterm i hi).2⟩

private lemma integral_sq_gaussianReal_eq (v₀ : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v₀ = (v₀ : ℝ) := by
  have hvar := variance_eq_sub (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := v₀) 2)
  simp only [variance_id_gaussianReal, id_eq, Pi.pow_apply, integral_id_gaussianReal] at hvar
  linarith

section ElemProps
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P] {n nMin M m i : ℕ}
  {Cmin Cmax r : ℝ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ}
  (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r) (hnMin : 2 * Cmax / Cmin < (nMin : ℝ))
  (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
  (hvl : ∀ k ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v k)
  (hvu : ∀ k ∈ Finset.Icc 1 n, v k ≤ r ^ 2 * Cmax)
  (hX_indep : iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ X k.1) P')
  (hX_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (X k))
  (hN_indep : iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ N k.1) P)
  (hN_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (N k))
  (hN_law : ∀ k ∈ Finset.Icc 1 n, HasLaw (N k) (gaussianReal 0 (v k).toNNReal) P)
  (hm : m ≤ M) (hi : i ∈ blockIndices n M m)
include hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas hN_law hm hi

private lemma hasSakhanenkoCond_mainCoupledElem {lam : ℝ} (hr1 : r ≤ 1) (hlam : 0 < lam)
    (hX_sak : ∀ k ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X k)) lam) :
    HasSakhanenkoCond (P.map (mainCoupledElem P' P n M v X N m i))
      (min lam (1 / (8 * Real.sqrt Cmax))) := by
  have hsCmax : 0 < Real.sqrt Cmax := Real.sqrt_pos.mpr (hCmin.trans_le hC)
  have hlam' : 0 < min lam (1 / (8 * Real.sqrt Cmax)) := lt_min hlam (by positivity)
  have hlaw := ((lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas
    hN_law hm).2.2.2.1 i hi).2
  have hi_Icc : i * 2 ^ (M - m) ∈ Finset.Icc 1 n := mem_Icc_of_mem_blockIndices hi
  rw [hlaw.map_eq]
  by_cases hodd : i ∈ blockOddIndices n M m
  · simp only [hodd, ↓reduceIte]; exact (hX_sak _ hi_Icc).mono hlam' (min_le_left _ _)
  · simp only [hodd, ↓reduceIte]
    have hv_pos : 0 < v (i * 2 ^ (M - m)) :=
      (mul_pos (sq_pos_of_pos hr) hCmin).trans_le (hvl _ hi_Icc)
    refine hasSakhanenkoCond_gaussianReal
      (by rw [Real.coe_toNNReal _ hv_pos.le]; exact hv_pos) hlam' ?_
    rw [Real.coe_toNNReal _ hv_pos.le]
    have hsq_le : Real.sqrt (v (i * 2 ^ (M - m))) ≤ Real.sqrt Cmax :=
      (Real.sqrt_le_sqrt (hvu _ hi_Icc)).trans (by
        rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
        exact (mul_le_mul_of_nonneg_right hr1 hsCmax.le).trans_eq (one_mul _))
    exact (mul_le_mul (min_le_right _ _) hsq_le (Real.sqrt_nonneg _)
      (by positivity)).trans_eq (by field_simp [hsCmax.ne'])

private lemma integral_sq_mainCoupledElem
    (hv_eq : ∀ k ∈ Finset.Icc 1 n, v k = ∫ ω', X k ω' ^ 2 ∂P') :
    ∫ ω, mainCoupledElem P' P n M v X N m i ω ^ 2 ∂P = v (i * 2 ^ (M - m)) := by
  have hlaw := ((lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas
    hN_law hm).2.2.2.1 i hi).2
  have hi_Icc : i * 2 ^ (M - m) ∈ Finset.Icc 1 n := mem_Icc_of_mem_blockIndices hi
  rw [integral_sq_eq_of_hasLaw hlaw]
  by_cases hodd : i ∈ blockOddIndices n M m
  · simp only [hodd, ↓reduceIte]
    rw [integral_map (hX_meas _ hi_Icc).aemeasurable (by fun_prop), hv_eq _ hi_Icc]
  · simp only [hodd, ↓reduceIte, integral_sq_gaussianReal_eq]
    exact Real.coe_toNNReal _ ((mul_pos (sq_pos_of_pos hr) hCmin).trans_le (hvl _ hi_Icc)).le

end ElemProps

private lemma sum_range_two_mul (f : ℕ → ℝ) :
    ∀ m : ℕ, ∑ l ∈ Finset.range (2 * m), f l = ∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1))
  | 0 => by simp
  | m + 1 => by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, sum_range_two_mul f m]; ring

private lemma two_pow_mul_const_mul_two_inv_pow (k : ℕ) (c : ℝ) :
    (2 : ℝ) ^ k * (c * (2 : ℝ)⁻¹ ^ k) = c := by
  rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]

private lemma one_sub_sqrt_div_sq_mul_le {a b M : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hab : |a - b| ≤ M) : (1 - Real.sqrt (b / a)) ^ 2 * a ≤ M := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  rw [show 1 - Real.sqrt (b / a) = (Real.sqrt a - Real.sqrt b) / Real.sqrt a by
    rw [Real.sqrt_div hb, sub_div, div_self hsa.ne'], div_pow, Real.sq_sqrt ha.le,
    div_mul_cancel₀ _ ha.ne', sub_sq, Real.sq_sqrt ha.le, Real.sq_sqrt hb]
  rcases le_total a b with h | h
  · have : a ≤ Real.sqrt a * Real.sqrt b := (Real.mul_self_sqrt ha.le).symm.trans_le (by gcongr)
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at hab; linarith
  · have : b ≤ Real.sqrt a * Real.sqrt b := (Real.mul_self_sqrt hb).symm.trans_le (by gcongr)
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hab; linarith

end Helpers

/-! ### Unweighted Dyadic Differences and Measurability -/

section DefsAndMeasurability

/-- Unweighted coupled child difference `T_{k,j}^{*,m} = Ỹ_{k+1, 2j}^m - Ỹ_{k+1, 2j+1}^m`. -/
noncomputable def mainCoupledUnweightedDiff {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P']
    [IsFiniteMeasure P] (n M : ℕ) (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (m k j : ℕ)
    (ω : Ω) : ℝ :=
  mainCoupledBlock P' P n M v X N m (k + 1) (2 * j) ω -
    mainCoupledBlock P' P n M v X N m (k + 1) (2 * j + 1) ω

/-- Unfolding identity for `mainCoupledUnweightedDiff`. -/
lemma mainCoupledUnweightedDiff_def {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P] (n M : ℕ)
    (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (m k j : ℕ) (ω : Ω) :
    mainCoupledUnweightedDiff P' P n M v X N m k j ω =
      mainCoupledBlock P' P n M v X N m (k + 1) (2 * j) ω -
        mainCoupledBlock P' P n M v X N m (k + 1) (2 * j + 1) ω := by rfl

/-- Unweighted Gaussian child difference `V_{k,j}^{*,m} = W_{k+1, 2j}^m - W_{k+1, 2j+1}^m`. -/
noncomputable def mainGaussUnweightedDiff {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P']
    [IsFiniteMeasure P] (n M : ℕ) (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (m k j : ℕ)
    (ω : Ω) : ℝ :=
  mainGaussBlock P' P n M v X N m (k + 1) (2 * j) ω -
    mainGaussBlock P' P n M v X N m (k + 1) (2 * j + 1) ω

/-- Unfolding identity for `mainGaussUnweightedDiff`. -/
lemma mainGaussUnweightedDiff_def {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P] (n M : ℕ)
    (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (m k j : ℕ) (ω : Ω) :
    mainGaussUnweightedDiff P' P n M v X N m k j ω =
      mainGaussBlock P' P n M v X N m (k + 1) (2 * j) ω -
        mainGaussBlock P' P n M v X N m (k + 1) (2 * j + 1) ω := by rfl

/-- Unweighted dyadic child coupling error `S_{k,j}^m = T_{k,j}^{*,m} - V_{k,j}^{*,m}`. -/
noncomputable def mainCoupledUnweightedErr {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P']
    [IsFiniteMeasure P] (n M : ℕ) (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (m k j : ℕ)
    (ω : Ω) : ℝ :=
  mainCoupledUnweightedDiff P' P n M v X N m k j ω -
    mainGaussUnweightedDiff P' P n M v X N m k j ω

/-- Unfolding identity for `mainCoupledUnweightedErr`. -/
lemma mainCoupledUnweightedErr_def {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P] (n M : ℕ)
    (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (m k j : ℕ) (ω : Ω) :
    mainCoupledUnweightedErr P' P n M v X N m k j ω =
      mainCoupledUnweightedDiff P' P n M v X N m k j ω -
        mainGaussUnweightedDiff P' P n M v X N m k j ω := by rfl

section Measurability
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P] {n nMin M : ℕ}
  {Cmin Cmax r : ℝ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ}
  (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r) (hnMin : 2 * Cmax / Cmin < (nMin : ℝ))
  (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
  (hvl : ∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i)
  (hvu : ∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax)
  (hX_indep : iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ X k.1) P')
  (hX_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (X k))
  (hN_indep : iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ N k.1) P)
  (hN_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (N k))
  (hN_law : ∀ k ∈ Finset.Icc 1 n, HasLaw (N k) (gaussianReal 0 (v k).toNNReal) P)
include hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas hN_law

/-- Measurability of the unweighted coupled difference `mainCoupledUnweightedDiff` for
`k < m ≤ M`. -/
lemma measurable_mainCoupledUnweightedDiff {m k j : ℕ} (hm : m ≤ M) (hk : k < m) :
    Measurable (mainCoupledUnweightedDiff P' P n M v X N m k j) := by
  have hW := (lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas
    hN_law hm).1.1
  have hv := mainLeafVar_pos hCmin hC hr hnMin hn hM hm hvl hvu
  have hblk (l : ℕ) : Measurable (mainCoupledBlock P' P n M v X N m (k + 1) l) :=
    (funext (mainCoupledBlock_def P' P n M v X N m (k + 1) l)).symm ▸
      measurable_mainStepBlock P' P hv hW (Nat.succ_le_of_lt hk)
  exact (funext (mainCoupledUnweightedDiff_def P' P n M v X N m k j)).symm ▸
    (hblk (2 * j)).sub (hblk (2 * j + 1))

/-- Measurability of the unweighted Gaussian difference `mainGaussUnweightedDiff` for `m ≤ M`. -/
lemma measurable_mainGaussUnweightedDiff {m k j : ℕ} (hm : m ≤ M) :
    Measurable (mainGaussUnweightedDiff P' P n M v X N m k j) := by
  have hW := (lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas
    hN_law hm).1.1
  have hblk (l : ℕ) : Measurable (mainGaussBlock P' P n M v X N m (k + 1) l) := by
    rw [show mainGaussBlock P' P n M v X N m (k + 1) l = fun ω ↦
        ∑ i ∈ dyadicBlockIdx n M m (k + 1) l v, mainGaussElem P' P n M v X N m i ω from
      funext fun ω ↦ by rw [mainGaussBlock_def, mainGaussBlockSum_def]]
    exact Finset.measurable_sum _ fun _ hi ↦
      hW _ (dyadicBlockIdx_subset_blockIndices _ _ _ _ _ _ hi)
  exact (funext (mainGaussUnweightedDiff_def P' P n M v X N m k j)).symm ▸
    (hblk (2 * j)).sub (hblk (2 * j + 1))

/-- Measurability of the unweighted dyadic coupling error `mainCoupledUnweightedErr` for
`k < m ≤ M`. -/
lemma measurable_mainCoupledUnweightedErr {m k j : ℕ} (hm : m ≤ M) (hk : k < m) :
    Measurable (mainCoupledUnweightedErr P' P n M v X N m k j) :=
  (funext (mainCoupledUnweightedErr_def P' P n M v X N m k j)).symm ▸
    (measurable_mainCoupledUnweightedDiff hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas
      hN_indep hN_meas hN_law hm hk).sub
      (measurable_mainGaussUnweightedDiff hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas
        hN_indep hN_meas hN_law hm)

end Measurability

end DefsAndMeasurability

/-! ### Haar Expansion Identity and Residual Comparison -/

section Identities

private lemma sum_indicator_mul_eq_sum_dyadicBlockIdx (n M m k l : ℕ) (v : ℕ → ℝ) (Δ : ℕ → ℝ) :
    ∑ i ∈ blockIndices n M m,
        (dyadicInterval k l).indicator (fun _ ↦ (1 : ℝ))
          (blockTimeScale n M m v (blockDesignPoint n M m i)) * Δ i =
      ∑ i ∈ dyadicBlockIdx n M m k l v, Δ i := by
  rw [← Finset.sum_subset (dyadicBlockIdx_subset_blockIndices n M m k l v) fun _ hi hnot ↦ by
    rw [Set.indicator_of_notMem fun h ↦ hnot (mem_dyadicBlockIdx_iff.mpr ⟨hi, h⟩), zero_mul]]
  exact Finset.sum_congr rfl fun _ hi ↦ by
    rw [Set.indicator_of_mem (mem_dyadicBlockIdx_iff.mp hi).2, one_mul]

private lemma sum_dyadicBlockIdx_diff_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P]
    {n M m k l : ℕ} {v : ℕ → ℝ} (hv : ∀ q : Fin (2 ^ m), 0 < mainLeafVar n M m v q)
    (hc : ∀ q : Fin (2 ^ m), 0 < mainLeafCard n M m v q) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ)
    (hk : k ≤ m) (hl : l < 2 ^ k) (ω : Ω) :
    ∑ i ∈ dyadicBlockIdx n M m k l v,
        (mainCoupledElem P' P n M v X N m i ω - mainGaussElem P' P n M v X N m i ω) =
      mainCoupledBlock P' P n M v X N m k l ω - mainGaussBlock P' P n M v X N m k l ω := by
  rw [Finset.sum_sub_distrib, ← mainCoupledBlock_eq_sum_elems P' P hv hc X N hk hl ω,
    mainGaussBlock_def, mainGaussBlockSum_def]

/-- Exact Haar-coefficient expansion of `haarTruncErrorSum` into the root coupling error and
unweighted dyadic child errors at every level `m ≤ M`. -/
theorem haarTruncErrorSum_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P]
    {n nMin M m : ℕ} {Cmin Cmax r : ℝ} {v : ℕ → ℝ} (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax)
    (hr : 0 < r) (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) (hn : nMin ≤ n)
    (hM : M = blockMaxLevel n nMin) (hm : m ≤ M)
    (hvl : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m)))
    (hvu : ∀ i ∈ blockIndices n M m, v (i * 2 ^ (M - m)) ≤ r ^ 2 * Cmax)
    (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (f : ℝ → ℝ) (ω : Ω) :
    let g := f ∘ blockTimeInv n M m v
    haarTruncErrorSum P' P n M v X N f m ω =
      haarCoeffZero g * mainCoupledBlockErr P' P n M v X N m ω +
        ∑ k ∈ Finset.range m, (2 : ℝ) ^ ((k : ℝ) / 2) *
          ∑ j ∈ Finset.range (2 ^ k), haarCoeff g k j *
            mainCoupledUnweightedErr P' P n M v X N m k j ω := by
  have hnm : 2 ^ (M - m) ≤ n := two_pow_sub_le_of_hyp hCmin hC hnMin hn hM
  have hv_leaf : ∀ q : Fin (2 ^ m), 0 < mainLeafVar n M m v q := fun q ↦
    (mainLeafVar_def n M m v q).symm ▸
      blockVarSum_pos hCmin hC hr hnMin hn hM hm le_rfl q.2 hvl hvu
  have hc : ∀ q : Fin (2 ^ m), 0 < mainLeafCard n M m v q := fun q ↦
    (mainLeafCard_def n M m v q).symm ▸
      lt_of_lt_of_le (by norm_num) (prop_IMKJ hCmin hC hr hnMin hn hM hm le_rfl q.2 hvl hvu)
  have hv_nn : ∀ i ∈ blockIndices n M m, 0 ≤ v (i * 2 ^ (M - m)) :=
    fun i hi ↦ (by positivity : 0 ≤ r ^ 2 * Cmin).trans (hvl i hi)
  let g := f ∘ blockTimeInv n M m v
  let s (i : ℕ) : ℝ := blockTimeScale n M m v (blockDesignPoint n M m i)
  let Δ (i : ℕ) : ℝ :=
    mainCoupledElem P' P n M v X N m i ω - mainGaussElem P' P n M v X N m i ω
  have hzero : ∑ i ∈ blockIndices n M m, (haarCoeffZero g * haarZero (s i)) * Δ i =
      haarCoeffZero g * mainCoupledBlockErr P' P n M v X N m ω := by
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [haarZero_eq_one_of_mem (blockTimeScale_mapsTo hnm
        hv_nn (blockDesignPoint_mem_Icc (mem_blockIndices_iff.mp hi).2)), mul_one],
      ← Finset.mul_sum, ← dyadicBlockIdx_zero hnm hv_nn,
      sum_dyadicBlockIdx_diff_eq P' P hv_leaf hc X N (Nat.zero_le m) (by norm_num) ω,
      ← mainCoupledBlockErr_def]
  have hwavelet :
      ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range (2 ^ k),
          ∑ i ∈ blockIndices n M m, (haarCoeff g k j * haarFun k j (s i)) * Δ i =
        ∑ k ∈ Finset.range m, (2 : ℝ) ^ ((k : ℝ) / 2) *
          ∑ j ∈ Finset.range (2 ^ k), haarCoeff g k j *
            mainCoupledUnweightedErr P' P n M v X N m k j ω := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < m := Finset.mem_range.mp hk
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < 2 ^ k := Finset.mem_range.mp hj
    rw [Finset.sum_congr rfl fun i _ ↦ show (haarCoeff g k j * haarFun k j (s i)) * Δ i =
        ((2 : ℝ) ^ ((k : ℝ) / 2) * haarCoeff g k j) *
          ((dyadicInterval (k + 1) (2 * j)).indicator (fun _ ↦ (1 : ℝ)) (s i) * Δ i -
            (dyadicInterval (k + 1) (2 * j + 1)).indicator (fun _ ↦ (1 : ℝ)) (s i) * Δ i) by
      rw [haarFun_def]; ring, ← Finset.mul_sum, Finset.sum_sub_distrib]
    dsimp only [s, Δ]
    rw [sum_indicator_mul_eq_sum_dyadicBlockIdx, sum_indicator_mul_eq_sum_dyadicBlockIdx,
      sum_dyadicBlockIdx_diff_eq P' P hv_leaf hc X N (Nat.succ_le_of_lt hk_lt)
        (by rw [pow_succ']; omega) ω,
      sum_dyadicBlockIdx_diff_eq P' P hv_leaf hc X N (Nat.succ_le_of_lt hk_lt)
        (by rw [pow_succ']; omega) ω,
      mainCoupledUnweightedErr_def, mainCoupledUnweightedDiff_def, mainGaussUnweightedDiff_def]
    ring
  rw [haarTruncErrorSum_def]; dsimp only
  simp_rw [truncHaar_def, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
  rw [hzero, Finset.sum_comm]
  exact congrArg _ ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans hwavelet)

/-- Residual comparison identity expressing `S_{k,j}^m - S̃_{k,j}^m` via `(1 - α)` weights on
the coupled and Gaussian child block sums. -/
theorem mainCoupledUnweightedErr_sub_diffErr {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P']
    [IsFiniteMeasure P] {n M m k j : ℕ} {v : ℕ → ℝ}
    (hv : ∀ q : Fin (2 ^ m), 0 < mainLeafVar n M m v q)
    (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (hk : k < m) (hj : j < 2 ^ k) (ω : Ω) :
    let α₁ := dyadicAlphaLeft m (mainLeafVar n M m v) k j
    let α₂ := dyadicAlphaRight m (mainLeafVar n M m v) k j
    mainCoupledUnweightedErr P' P n M v X N m k j ω -
        mainCoupledDiffErr P' P n M v X N m k j ω =
      ((1 - α₂) * mainCoupledBlock P' P n M v X N m (k + 1) (2 * j) ω -
          (1 - α₁) * mainCoupledBlock P' P n M v X N m (k + 1) (2 * j + 1) ω) -
        ((1 - α₂) * mainGaussBlock P' P n M v X N m (k + 1) (2 * j) ω -
          (1 - α₁) * mainGaussBlock P' P n M v X N m (k + 1) (2 * j + 1) ω) := by
  have hW_eq (l : ℕ) (hl : l < 2 ^ (k + 1)) :
      dyadicGaussSum m (mainLeafGauss n M m (mainGaussElem P' P n M v X N m) v) (k + 1) l ω =
        mainGaussBlock P' P n M v X N m (k + 1) l ω := by
    rw [dyadicGaussSum_def, mainGaussBlock_def, mainGaussBlockSum_def,
      sum_dyadicBlockIdx_eq_dyadicSourceSum v (mainGaussElem P' P n M v X N m)
        (Nat.succ_le_of_lt hk) hl ω, dyadicSourceSum_def]
    simp_rw [mainLeafGauss_def]
  rw [mainCoupledUnweightedErr_def, mainCoupledUnweightedDiff_def, mainGaussUnweightedDiff_def,
    mainCoupledDiffErr_def, ← mainCoupledBlock_children_weightedDiff P' P hv X N hk hj ω,
    mainGaussDiff_def, mainStepGaussDiff_def, dyadicGaussDiff_def,
    hW_eq (2 * j) (by rw [pow_succ']; omega), hW_eq (2 * j + 1) (by rw [pow_succ']; omega)]
  ring

end Identities

/-! ### Branch MGF Helpers and Proposition M2 -/

section HaarMGFRight

private lemma haarTruncBranch_U1_mgf_le {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsFiniteMeasure P'] {P : Measure Ω}
    [IsProbabilityMeasure P] {n M m k : ℕ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ}
    {q : ℕ → ℝ} {t L₀ b₁ : ℝ} (hb₁ : 0 ≤ b₁)
    (hind : iIndepFun (fun (j : Fin (2 ^ k)) (ω : Ω) ↦
      mainCoupledDiffErr P' P n M v X N m k j.1 ω) P)
    (hm_err : ∀ j < 2 ^ k, Measurable (mainCoupledDiffErr P' P n M v X N m k j))
    (hq_sq : ∀ j < 2 ^ k, q j ^ 2 ≤ 9 * L₀ ^ 2 * (2 : ℝ)⁻¹ ^ k)
    (hstep : ∀ j < 2 ^ k,
      Integrable (fun ω ↦ Real.exp ((t * q j) * mainCoupledDiffErr P' P n M v X N m k j ω)) P ∧
        ∫ ω, Real.exp ((t * q j) * mainCoupledDiffErr P' P n M v X N m k j ω) ∂P ≤
          Real.exp (b₁ * (t * q j) ^ 2)) :
    let A₁ := fun ω ↦
      ∑ j ∈ Finset.range (2 ^ k), (t * q j) * mainCoupledDiffErr P' P n M v X N m k j ω
    Integrable (fun ω ↦ Real.exp (A₁ ω)) P ∧ Measurable A₁ ∧
      ∫ ω, Real.exp (A₁ ω) ∂P ≤ Real.exp ((9 * b₁ * L₀ ^ 2) * t ^ 2) := by
  have hfin := integrable_and_integral_exp_fintypeSum
    (ξ := fun j : Fin (2 ^ k) ↦ mainCoupledDiffErr P' P n M v X N m k j.1)
    (a := fun j : Fin (2 ^ k) ↦ t * q j.1) (fun j ↦ hm_err j.1 j.2) hind
    fun j ↦ (hstep j.1 j.2).1
  have hsum_eq : (fun ω ↦ ∑ j ∈ Finset.range (2 ^ k),
        (t * q j) * mainCoupledDiffErr P' P n M v X N m k j ω) =
      fun ω ↦ ∑ j : Fin (2 ^ k), (t * q j.1) * mainCoupledDiffErr P' P n M v X N m k j.1 ω :=
    funext fun ω ↦ (Fin.sum_univ_eq_sum_range _ (2 ^ k)).symm
  refine ⟨hsum_eq ▸ hfin.1, Finset.measurable_sum _ fun j hj ↦
    measurable_const.mul (hm_err j (Finset.mem_range.mp hj)), ?_⟩
  rw [hsum_eq, hfin.2]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    fun j _ ↦ (hstep j.1 j.2).2).trans ?_
  rw [← Real.exp_sum]; refine Real.exp_le_exp.mpr ((Finset.sum_le_card_nsmul _ _
    (9 * b₁ * L₀ ^ 2 * t ^ 2 * (2 : ℝ)⁻¹ ^ k) fun j _ ↦ ?_).trans_eq ?_)
  · rw [show b₁ * (t * q j.1) ^ 2 = b₁ * t ^ 2 * q j.1 ^ 2 by ring]
    exact (mul_le_mul_of_nonneg_left (hq_sq j.1 j.2) (mul_nonneg hb₁ (sq_nonneg t))).trans_eq
      (by ring)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      two_pow_mul_const_mul_two_inv_pow]

private lemma haarTruncBranch_U3_U4_mgf_le {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω}
    [IsProbabilityMeasure P] {n nMin M m k : ℕ} {Cmin Cmax r lam L₀ t : ℝ} {v : ℕ → ℝ}
    {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ} {q : ℕ → ℝ} (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax)
    (hr : 0 < r) (hr1 : r ≤ 1) (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) (hn : nMin ≤ n)
    (hM : M = blockMaxLevel n nMin) (hvl : ∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i)
    (hvu : ∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax)
    (hv_eq : ∀ i ∈ Finset.Icc 1 n, v i = ∫ ω', X i ω' ^ 2 ∂P')
    (hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P')
    (hX_meas : ∀ i ∈ Finset.Icc 1 n, Measurable (X i)) (hlam : 0 < lam)
    (hX_sak : ∀ i ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X i)) lam)
    (hN_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ N i.1) P)
    (hN_meas : ∀ i ∈ Finset.Icc 1 n, Measurable (N i))
    (hN_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (N i) (gaussianReal 0 (v i).toNNReal) P)
    (hm : m ≤ M) (hk : k < m) (hL₀ : 0 ≤ L₀) (hq_bd : ∀ j < 2 ^ k, |q j| ≤ 3 * L₀)
    (hq_sq : ∀ j < 2 ^ k, q j ^ 2 ≤ 9 * L₀ ^ 2 * (2 : ℝ)⁻¹ ^ k)
    (ht : |t| ≤ min lam (1 / (8 * Real.sqrt Cmax)) / (6 * (L₀ + 1))) :
    let α₁ := fun j ↦ dyadicAlphaLeft m (mainLeafVar n M m v) k j
    let α₂ := fun j ↦ dyadicAlphaRight m (mainLeafVar n M m v) k j
    let A₂ := fun ω ↦ ∑ j ∈ Finset.range (2 ^ k), (t * q j) *
      (((1 - α₂ j) * mainCoupledBlock P' P n M v X N m (k + 1) (2 * j) ω -
          (1 - α₁ j) * mainCoupledBlock P' P n M v X N m (k + 1) (2 * j + 1) ω) -
        ((1 - α₂ j) * mainGaussBlock P' P n M v X N m (k + 1) (2 * j) ω -
          (1 - α₁ j) * mainGaussBlock P' P n M v X N m (k + 1) (2 * j + 1) ω))
    Integrable (fun ω ↦ Real.exp (A₂ ω)) P ∧ Measurable A₂ ∧
      ∫ ω, Real.exp (A₂ ω) ∂P ≤ Real.exp ((216 * L₀ ^ 2 * Cmax) * t ^ 2) := by
  have hCmax : 0 < Cmax := hCmin.trans_le hC
  have hnm : 2 ^ (M - m) ≤ n := two_pow_sub_le_of_hyp hCmin hC hnMin hn hM
  have hvl_m : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m)) :=
    fun _ hi ↦ hvl _ (mem_Icc_of_mem_blockIndices hi)
  have hvu_m : ∀ i ∈ blockIndices n M m, v (i * 2 ^ (M - m)) ≤ r ^ 2 * Cmax :=
    fun _ hi ↦ hvu _ (mem_Icc_of_mem_blockIndices hi)
  have hv_nn : ∀ i ∈ blockIndices n M m, 0 ≤ v (i * 2 ^ (M - m)) :=
    fun i hi ↦ (by positivity : 0 ≤ r ^ 2 * Cmin).trans (hvl_m i hi)
  have hv_leaf := mainLeafVar_pos hCmin hC hr hnMin hn hM hm hvl hvu
  have hc := mainLeafCard_pos hCmin hC hr hnMin hn hM hm hvl hvu
  have h2j {j : ℕ} (hj : j < 2 ^ k) : 2 * j < 2 ^ (k + 1) ∧ 2 * j + 1 < 2 ^ (k + 1) := by
    rw [pow_succ']; omega
  let α₁ (j : ℕ) := dyadicAlphaLeft m (mainLeafVar n M m v) k j
  let α₂ (j : ℕ) := dyadicAlphaRight m (mainLeafVar n M m v) k j
  let B₁ (j : ℕ) := blockVarSum n M m (k + 1) (2 * j) v
  let B₂ (j : ℕ) := blockVarSum n M m (k + 1) (2 * j + 1) v
  let coeff (l : ℕ) : ℝ := if l % 2 = 0 then (2 * t * q (l / 2)) * (1 - α₂ (l / 2))
    else -(2 * t * q (l / 2)) * (1 - α₁ (l / 2))
  let w (i : ℕ) : ℝ := ∑ l ∈ Finset.range (2 ^ (k + 1)),
    if i ∈ dyadicBlockIdx n M m (k + 1) l v then coeff l else 0
  have hB_eq {l : ℕ} (hl : l < 2 ^ (k + 1)) :
      dyadicBlockVar m (mainLeafVar n M m v) (k + 1) l = blockVarSum n M m (k + 1) l v :=
    (blockVarSum_eq_dyadicBlockVar v (Nat.succ_le_of_lt hk) hl).symm ▸
      congrArg (dyadicBlockVar m · (k + 1) l) (funext fun q0 ↦ mainLeafVar_def n M m v q0)
  have hα₁_eq {j : ℕ} (hj : j < 2 ^ k) : α₁ j = Real.sqrt (B₁ j / B₂ j) := by
    dsimp only [α₁, B₁, B₂]; rw [dyadicAlphaLeft_def, hB_eq (h2j hj).1, hB_eq (h2j hj).2]
  have hα₂_eq {j : ℕ} (hj : j < 2 ^ k) : α₂ j = Real.sqrt (B₂ j / B₁ j) := by
    dsimp only [α₂, B₁, B₂]; rw [dyadicAlphaRight_def, hB_eq (h2j hj).2, hB_eq (h2j hj).1]
  have hα_bd {j : ℕ} (hj : j < 2 ^ k) : |1 - α₁ j| ≤ 1 ∧ |1 - α₂ j| ≤ 1 := by
    have hpos := blockVarSum_children_pos hCmin hC hr hnMin hn hM hm hk hj hvl_m hvu_m
    have hratio := prop_P_B2 hCmin hC hr hnMin hn hM hm hk hj hvl_m hvu_m
    have hsqrt4 (x : ℝ) (hx : x ≤ 4) : Real.sqrt x ≤ 2 := (Real.sqrt_le_sqrt hx).trans_eq
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    have h1 : α₁ j ≤ 2 := (hα₁_eq hj).symm ▸ hsqrt4 (B₁ j / B₂ j) (by linarith [hratio.2])
    have h2 : α₂ j ≤ 2 := (hα₂_eq hj).symm ▸ hsqrt4 (B₂ j / B₁ j)
      ((div_le_iff₀ hpos.1).mpr (by linarith [(le_div_iff₀ hpos.2).mp hratio.1]))
    exact ⟨abs_le.mpr ⟨by linarith, by linarith [Real.sqrt_nonneg (B₁ j / B₂ j), hα₁_eq hj]⟩,
      abs_le.mpr ⟨by linarith, by linarith [Real.sqrt_nonneg (B₂ j / B₁ j), hα₂_eq hj]⟩⟩
  have hw_eq_coeff (l i : ℕ) (hi : i ∈ dyadicBlockIdx n M m (k + 1) l v)
      (hl : l < 2 ^ (k + 1)) : w i = coeff l := by
    dsimp only [w]; rw [Finset.sum_eq_single l (fun _ _ hne ↦ by
      simp only [Finset.disjoint_left.mp (dyadicBlockIdx_disjoint v hne.symm) hi, ↓reduceIte])
      fun hnot ↦ absurd (Finset.mem_range.mpr hl) hnot]; simp only [hi, ↓reduceIte]
  have hsum_elem (ξ : ℕ → ℝ) :
      ∑ l ∈ Finset.range (2 ^ (k + 1)), coeff l * ∑ i ∈ dyadicBlockIdx n M m (k + 1) l v, ξ i =
        ∑ i ∈ blockIndices n M m, w i * ξ i := by
    rw [← biUnion_dyadicBlockIdx (k + 1) hnm hv_nn,
      Finset.sum_biUnion fun _ _ _ _ hne ↦ dyadicBlockIdx_disjoint v hne]
    refine Finset.sum_congr rfl fun l hl ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hw_eq_coeff l i hi (Finset.mem_range.mp hl)]
  have hcoeff_even (j : ℕ) : coeff (2 * j) = (2 * t * q j) * (1 - α₂ j) := by
    simp only [coeff, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right j two_pos]
  have hcoeff_odd (j : ℕ) : coeff (2 * j + 1) = -(2 * t * q j) * (1 - α₁ j) := by
    simp only [coeff, show (2 * j + 1) % 2 ≠ 0 by omega, ↓reduceIte,
      show (2 * j + 1) / 2 = j by omega]
  let A₃ (ω : Ω) := ∑ i ∈ blockIndices n M m, w i * mainCoupledElem P' P n M v X N m i ω
  let A₄ (ω : Ω) := ∑ i ∈ blockIndices n M m, (-w i) * mainGaussElem P' P n M v X N m i ω
  have hA₃_eq (ω : Ω) : A₃ ω = ∑ j ∈ Finset.range (2 ^ k), (2 * t * q j) *
      ((1 - α₂ j) * mainCoupledBlock P' P n M v X N m (k + 1) (2 * j) ω -
        (1 - α₁ j) * mainCoupledBlock P' P n M v X N m (k + 1) (2 * j + 1) ω) := by
    dsimp only [A₃]; rw [← hsum_elem (fun i ↦ mainCoupledElem P' P n M v X N m i ω),
      pow_succ', sum_range_two_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hblk {l : ℕ} (hl : l < 2 ^ (k + 1)) :=
      (mainCoupledBlock_eq_sum_elems P' P hv_leaf hc X N (Nat.succ_le_of_lt hk) hl ω).symm
    have hj' := h2j (Finset.mem_range.mp hj)
    rw [hblk hj'.1, hblk hj'.2, hcoeff_even, hcoeff_odd]; ring
  have hA₄_eq (ω : Ω) : A₄ ω = ∑ j ∈ Finset.range (2 ^ k), -(2 * t * q j) *
      ((1 - α₂ j) * mainGaussBlock P' P n M v X N m (k + 1) (2 * j) ω -
        (1 - α₁ j) * mainGaussBlock P' P n M v X N m (k + 1) (2 * j + 1) ω) := by
    rw [show A₄ ω = -(∑ i ∈ blockIndices n M m, w i * mainGaussElem P' P n M v X N m i ω) by
        simp only [A₄, neg_mul, Finset.sum_neg_distrib],
      ← hsum_elem (fun i ↦ mainGaussElem P' P n M v X N m i ω), pow_succ',
      sum_range_two_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [mainGaussBlock_def, mainGaussBlockSum_def, mainGaussBlock_def, mainGaussBlockSum_def,
      hcoeff_even, hcoeff_odd]; ring
  let lam' : ℝ := min lam (1 / (8 * Real.sqrt Cmax))
  have hlam'_pos : 0 < lam' := lt_min hlam (by positivity)
  have hw_le (i : ℕ) (hi : i ∈ blockIndices n M m) : |w i| ≤ lam' := by
    rcases Finset.mem_biUnion.mp (biUnion_dyadicBlockIdx (k + 1) hnm hv_nn ▸ hi) with
      ⟨l, hl, hi_blk⟩
    have hl_lt : l < 2 ^ (k + 1) := Finset.mem_range.mp hl
    have hl2_lt : l / 2 < 2 ^ k := by rw [pow_succ'] at hl_lt; omega
    rw [hw_eq_coeff l i hi_blk hl_lt]
    have hα_l := hα_bd hl2_lt; have hL1 : 0 < L₀ + 1 := by linarith
    have h2tq : |2 * t * q (l / 2)| ≤ lam' := calc
        |2 * t * q (l / 2)| = 2 * |t| * |q (l / 2)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
      _ ≤ 2 * (lam' / (6 * (L₀ + 1))) * (3 * L₀) := by gcongr; exact hq_bd _ hl2_lt
      _ = lam' * (L₀ / (L₀ + 1)) := by field_simp [hL1.ne']; ring
      _ ≤ lam' := mul_le_of_le_one_right hlam'_pos.le ((div_le_one hL1).mpr (by linarith))
    have hmul1 {x : ℝ} (hx : |x| ≤ 1) : |2 * t * q (l / 2) * x| ≤ lam' := by
      rw [abs_mul]; exact (mul_le_mul h2tq hx (abs_nonneg _) hlam'_pos.le).trans_eq (mul_one _)
    by_cases hmod : l % 2 = 0
    · simpa only [coeff, hmod, ↓reduceIte] using hmul1 hα_l.2
    · simpa only [coeff, hmod, ↓reduceIte, neg_mul, abs_neg] using hmul1 hα_l.1
  have hvar_sum : ∑ i ∈ blockIndices n M m, w i ^ 2 * v (i * 2 ^ (M - m)) ≤
      (216 * L₀ ^ 2 * Cmax) * t ^ 2 := by
    have hsq_eq : ∑ i ∈ blockIndices n M m, w i ^ 2 * v (i * 2 ^ (M - m)) =
        ∑ l ∈ Finset.range (2 ^ (k + 1)), coeff l ^ 2 * blockVarSum n M m (k + 1) l v := by
      rw [← biUnion_dyadicBlockIdx (k + 1) hnm hv_nn,
        Finset.sum_biUnion fun _ _ _ _ hne ↦ dyadicBlockIdx_disjoint v hne]
      refine Finset.sum_congr rfl fun l hl ↦ ?_; rw [blockVarSum_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hw_eq_coeff l i hi (Finset.mem_range.mp hl)]
    rw [hsq_eq, pow_succ', sum_range_two_mul]
    refine (Finset.sum_le_card_nsmul _ _ (216 * L₀ ^ 2 * Cmax * t ^ 2 * (2 : ℝ)⁻¹ ^ k)
        fun j hj ↦ ?_).trans_eq ?_
    · have hj_lt : j < 2 ^ k := Finset.mem_range.mp hj
      have hpos := blockVarSum_children_pos hCmin hC hr hnMin hn hM hm hk hj_lt hvl_m hvu_m
      have hB12 : |B₁ j - B₂ j| ≤ 3 * Cmax :=
        (prop_P_B1 hCmin hC hr hnMin hn hM hm hk hj_lt hvl_m hvu_m).trans
          (mul_le_of_le_one_right (by positivity : 0 ≤ 3 * Cmax) (by nlinarith : r ^ 2 ≤ 1))
      rw [show coeff (2 * j) ^ 2 * B₁ j + coeff (2 * j + 1) ^ 2 * B₂ j =
          4 * t ^ 2 * q j ^ 2 * ((1 - α₂ j) ^ 2 * B₁ j + (1 - α₁ j) ^ 2 * B₂ j) by
        rw [hcoeff_even, hcoeff_odd]; ring]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hq_sq j hj_lt) (by positivity))
        (add_le_add (hα₂_eq hj_lt ▸ one_sub_sqrt_div_sq_mul_le hpos.1 hpos.2.le hB12)
          (hα₁_eq hj_lt ▸ one_sub_sqrt_div_sq_mul_le hpos.2 hpos.1.le
            (abs_sub_comm (B₂ j) (B₁ j) ▸ hB12)))
        (add_nonneg (mul_nonneg (sq_nonneg _) hpos.1.le) (mul_nonneg (sq_nonneg _) hpos.2.le))
        (by positivity)).trans_eq (by ring)
    · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
        two_pow_mul_const_mul_two_inv_pow]
  have hCN := lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas
    hN_law hm
  have hY_mgf := mgf_finsetSum_mul_le_exp_of_hasSakhanenkoCond hCN.2.1 hCN.2.2.1
    (fun i hi ↦ hasSakhanenkoCond_mainCoupledElem hCmin hC hr hnMin hn hM hvl hvu hX_indep
      hX_meas hN_indep hN_meas hN_law hm hi hr1 hlam hX_sak) hw_le
  have hW_mgf := mgf_finsetSum_mul_le_exp_gaussianReal (a := fun i ↦ -w i) hCN.1.1 hCN.1.2.1
    hv_nn hCN.1.2.2
  refine integrable_and_integral_exp_avg_le (X := A₃) (Y := A₄)
    (Finset.measurable_sum _ fun i hi ↦ measurable_const.mul (hCN.2.1 i hi))
    (Finset.measurable_sum _ fun i hi ↦ measurable_const.mul (hCN.1.1 i hi))
    hY_mgf.1 hW_mgf.1 (hY_mgf.2.trans (Real.exp_le_exp.mpr ((Finset.sum_congr rfl fun i hi ↦
      congrArg (w i ^ 2 * ·) (integral_sq_mainCoupledElem hCmin hC hr hnMin hn hM hvl hvu
        hX_indep hX_meas hN_indep hN_meas hN_law hm hi hv_eq)).symm ▸ hvar_sum)))
    (hW_mgf.2.trans (Real.exp_le_exp.mpr (by simp_rw [neg_sq]; exact hvar_sum))) fun ω ↦ ?_
  dsimp only; rw [hA₃_eq, hA₄_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Uniform sub-Gaussian exponential moment bound for the truncated Haar error sum `S_2^m`:
`E exp (t * u_n * S_2^m) ≤ exp (c₁ * t^2)` uniformly in `m ≤ M`, `|t| ≤ c₀`, and `r ≤ 1`. -/
theorem prop_P_M2 :
    ∀ {Cmin Cmax lam L : ℝ}, 0 < Cmin → Cmin ≤ Cmax → 0 < lam → 0 ≤ L →
      ∀ {nMin : ℕ}, 2 * Cmax / Cmin < (nMin : ℝ) →
      ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
        ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
          {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
          {n M : ℕ} {r : ℝ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ},
          0 < r → r ≤ 1 → nMin ≤ n → M = blockMaxLevel n nMin →
          (∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i) →
          (∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax) →
          (∀ i ∈ Finset.Icc 1 n, v i = ∫ ω', X i ω' ^ 2 ∂P') →
          iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ X k.1) P' →
          (∀ k ∈ Finset.Icc 1 n, Measurable (X k)) →
          (∀ i ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X i)) lam) →
          iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ N k.1) P →
          (∀ k ∈ Finset.Icc 1 n, Measurable (N k)) →
          (∀ k ∈ Finset.Icc 1 n, HasLaw (N k) (gaussianReal 0 (v k).toNNReal) P) →
          ∀ {m : ℕ}, m ≤ M → ∀ {f : ℝ → ℝ}, f ∈ holderHalfBall L → ∀ {t : ℝ}, |t| ≤ c₀ →
            Integrable (fun ω ↦
              Real.exp (t * mgfScale n M * haarTruncErrorSum P' P n M v X N f m ω)) P ∧
              ∫ ω, Real.exp (t * mgfScale n M * haarTruncErrorSum P' P n M v X N f m ω) ∂P ≤
                Real.exp (c₁ * t ^ 2) := by
  intro Cmin Cmax lam L hCmin hC hlam hL nMin hnMin
  have hCmax_pos : 0 < Cmax := hCmin.trans_le hC
  obtain ⟨b₀, b₁, hb₀, hb₁, hbasic⟩ := lemma_basic hCmin hC hlam hnMin
  let L₀ : ℝ := L * Real.sqrt (Cmax / Cmin)
  let lam' : ℝ := min lam (1 / (8 * Real.sqrt Cmax))
  have hL₀_nn : 0 ≤ L₀ := by positivity
  have hL1 : 0 < L₀ + 1 := by linarith
  have hlam'_pos : 0 < lam' := lt_min hlam (by positivity)
  let c₀ : ℝ := min (b₀ / (3 * (L₀ + 1))) (lam' / (6 * (L₀ + 1)))
  let c₁ : ℝ := max (4 * b₁ * L₀ ^ 2 + 1) (9 * b₁ * L₀ ^ 2 + 216 * L₀ ^ 2 * Cmax + 1)
  refine ⟨c₀, c₁, lt_min (by positivity) (by positivity), by positivity, ?_⟩
  intro Ω Ω' _ _ P' _ P _ n M r v X N hr hr1 hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak
    hN_indep hN_meas hN_law m hm f hf t ht
  have h3 : 3 ≤ nMin := three_le_of_gt_two_mul_div hCmin hC hnMin
  have humn_pos : 0 < ((m : ℝ) + 1) * mgfScale n M := mul_pos (by positivity) (mgfScale_pos h3 hn)
  have humn_le : ((m : ℝ) + 1) * mgfScale n M ≤ 9 / 4 := mul_mgfScale_le h3 hn hM hm
  have hnm : 2 ^ (M - m) ≤ n := two_pow_sub_le_of_hyp hCmin hC hnMin hn hM
  have hvl_m : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m)) :=
    fun _ hi ↦ hvl _ (mem_Icc_of_mem_blockIndices hi)
  have hvu_m : ∀ i ∈ blockIndices n M m, v (i * 2 ^ (M - m)) ≤ r ^ 2 * Cmax :=
    fun _ hi ↦ hvu _ (mem_Icc_of_mem_blockIndices hi)
  have hv_leaf := mainLeafVar_pos hCmin hC hr hnMin hn hM hm hvl hvu
  let g : ℝ → ℝ := f ∘ blockTimeInv n M m v
  have hhe1 :=
    prop_P_HE1 hL₀_nn (holderHalfBall_comp_blockTimeInv hnm hCmin hC hr hvl_m hvu_m hL hf)
  let u_mn : ℝ := ((m : ℝ) + 1) * mgfScale n M
  let q (k j : ℕ) : ℝ := 2 * u_mn * (2 : ℝ) ^ ((k : ℝ) / 2) * haarCoeff g k j
  have hq_decay (k j : ℕ) (hj : j < 2 ^ k) : |q k j| ≤ 3 * L₀ * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
    have hpow_eq : (2 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ)⁻¹ ^ k = (2 : ℝ) ^ (-(k : ℝ) / 2) := by
      rw [inv_pow, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_neg (by norm_num),
        ← Real.rpow_add two_pos]; congr 1; ring
    have h2neg : (2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 2 := (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : -(3 / 2 : ℝ) ≤ -1)).trans_eq (by norm_num)
    calc |q k j| = 2 * u_mn * (2 : ℝ) ^ ((k : ℝ) / 2) * |haarCoeff g k j| := by
          dsimp only [q]
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_pos humn_pos, abs_of_nonneg (Real.rpow_nonneg (by norm_num) _)]
      _ ≤ 2 * (9 / 4) * (2 : ℝ) ^ ((k : ℝ) / 2) *
            ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * L₀ * (2 : ℝ)⁻¹ ^ k) := by gcongr; exact hhe1.2 k j hj
      _ = 2 * (9 / 4) * (2 : ℝ) ^ (-(3 / 2 : ℝ)) * L₀ * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
          rw [← hpow_eq]; ring
      _ ≤ 3 * L₀ * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
          nlinarith [h2neg, show 0 ≤ L₀ * (2 : ℝ) ^ (-(k : ℝ) / 2) by positivity]
  have hq_bd (k j : ℕ) (hj : j < 2 ^ k) : |q k j| ≤ 3 * L₀ := (hq_decay k j hj).trans
    (mul_le_of_le_one_right (by positivity : 0 ≤ 3 * L₀) (Real.rpow_le_one_of_one_le_of_nonpos
      (by norm_num) (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr k.cast_nonneg) (by norm_num))))
  have hq_sq (k j : ℕ) (hj : j < 2 ^ k) : q k j ^ 2 ≤ 9 * L₀ ^ 2 * (2 : ℝ)⁻¹ ^ k := by
    have hpow2 : ((2 : ℝ) ^ (-(k : ℝ) / 2)) ^ 2 = (2 : ℝ)⁻¹ ^ k := by
      rw [sq, ← Real.rpow_add two_pos, show -(k : ℝ) / 2 + -(k : ℝ) / 2 = -(k : ℝ) by ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
    exact ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hq_decay k j hj)
      2)).trans_eq (by rw [mul_pow, mul_pow, hpow2]; ring)
  have h3L_b₀ {u : ℝ} (hu : u ≤ 3 * L₀ * |t|) : u ≤ b₀ := hu.trans (calc
      3 * L₀ * |t| ≤ 3 * L₀ * (b₀ / (3 * (L₀ + 1))) := by
        gcongr; exact ht.trans (min_le_left _ _)
    _ = b₀ * (L₀ / (L₀ + 1)) := by field_simp [hL1.ne']
    _ ≤ b₀ := mul_le_of_le_one_right hb₀.le ((div_le_one hL1).mpr (by linarith)))
  have hZ0_bd : let α₀ := t * u_mn * haarCoeffZero g
      Integrable (fun ω ↦ Real.exp (α₀ * mainCoupledBlockErr P' P n M v X N m ω)) P ∧
        ∫ ω, Real.exp (α₀ * mainCoupledBlockErr P' P n M v X N m ω) ∂P ≤
          Real.exp (c₁ * t ^ 2) := by
    let α₀ := t * u_mn * haarCoeffZero g
    have hα₀_bd : |α₀| ≤ 2 * L₀ * |t| := calc
        |α₀| = |t| * u_mn * |haarCoeffZero g| := by
          dsimp only [α₀]; rw [abs_mul, abs_mul, abs_of_pos humn_pos]
      _ ≤ |t| * (9 / 4) * (L₀ / 2) := by gcongr; exact hhe1.1
      _ ≤ 2 * L₀ * |t| := by nlinarith [abs_nonneg t]
    have hres := (hbasic hr hr1 hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak hN_indep hN_meas
      hN_law hm (h3L_b₀ (by nlinarith [abs_nonneg t]))).1
    refine ⟨hres.1, hres.2.trans (Real.exp_le_exp.mpr ?_)⟩
    have hα₀_sq : α₀ ^ 2 ≤ 4 * L₀ ^ 2 * t ^ 2 := ((sq_abs α₀).symm ▸ pow_le_pow_left₀
      (abs_nonneg _) hα₀_bd 2).trans_eq (by rw [mul_pow, mul_pow, sq_abs]; ring)
    have hc₁L : b₁ * (4 * L₀ ^ 2) ≤ c₁ :=
      (by linarith : b₁ * (4 * L₀ ^ 2) ≤ 4 * b₁ * L₀ ^ 2 + 1).trans (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_left hα₀_sq hb₁.le).trans
      ((mul_le_mul_of_nonneg_right hc₁L (sq_nonneg t)).trans_eq' (by ring))
  let Z : ℕ → Ω → ℝ
    | 0, ω => t * u_mn * haarCoeffZero g * mainCoupledBlockErr P' P n M v X N m ω
    | k + 1, ω => t * u_mn * ((2 : ℝ) ^ ((k : ℝ) / 2) * ∑ j ∈ Finset.range (2 ^ k),
        haarCoeff g k j * mainCoupledUnweightedErr P' P n M v X N m k j ω)
  have hZ_bound (i : ℕ) (hi : i ∈ Finset.range (m + 1)) :
      Integrable (fun ω ↦ Real.exp (Z i ω)) P ∧
        ∫ ω, Real.exp (Z i ω) ∂P ≤ Real.exp (c₁ * t ^ 2) := by
    rcases i with _ | k
    · exact hZ0_bd
    · have hk : k < m := Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hi)
      have hind_k : iIndepFun (fun (j : Fin (2 ^ k)) (ω : Ω) ↦
          mainCoupledDiffErr P' P n M v X N m k j.1 ω) P := by
        simp_rw [mainCoupledDiffErr_def]
        exact mainCoupledDiff_sub_gaussDiff_iIndepFun hCmin hC hr hnMin hn hM hm hvl hvu
          hX_indep hX_meas hN_indep hN_meas hN_law hk
      have hstep_k (j : ℕ) (hj : j < 2 ^ k) := (hbasic hr hr1 hn hM hvl hvu hv_eq hX_indep
        hX_meas hX_sak hN_indep hN_meas hN_law hm (h3L_b₀ (by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left (hq_bd k j hj) (abs_nonneg _)).trans_eq
            (by ring)))).2 hk hj
      have hU1 := haarTruncBranch_U1_mgf_le hb₁.le hind_k
        (fun j hj ↦ measurable_mainCoupledDiffErr hCmin hC hr hnMin hn hM hvl hvu hX_indep
          hX_meas hN_indep hN_meas hN_law hm hk hj) (hq_sq k) hstep_k
      have hU2 := haarTruncBranch_U3_U4_mgf_le hCmin hC hr hr1 hnMin hn hM hvl hvu hv_eq
        hX_indep hX_meas hlam hX_sak hN_indep hN_meas hN_law hm hk hL₀_nn (hq_bd k) (hq_sq k)
        (ht.trans (min_le_right _ _))
      have hU1_c₁ : 9 * b₁ * L₀ ^ 2 ≤ c₁ :=
        (by linarith [show (0 : ℝ) ≤ 216 * L₀ ^ 2 * Cmax by positivity] :
          9 * b₁ * L₀ ^ 2 ≤ 9 * b₁ * L₀ ^ 2 + 216 * L₀ ^ 2 * Cmax + 1).trans (le_max_right _ _)
      have hU2_c₁ : 216 * L₀ ^ 2 * Cmax ≤ c₁ :=
        (by linarith [show (0 : ℝ) ≤ 9 * b₁ * L₀ ^ 2 by positivity] :
          216 * L₀ ^ 2 * Cmax ≤ 9 * b₁ * L₀ ^ 2 + 216 * L₀ ^ 2 * Cmax + 1).trans
        (le_max_right _ _)
      have hcs := integrable_and_integral_exp_avg_le (S := Z (k + 1)) hU1.2.1 hU2.2.1 hU1.1 hU2.1
        (hU1.2.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hU1_c₁ (sq_nonneg t))))
        (hU2.2.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hU2_c₁ (sq_nonneg t))))
        (fun ω ↦ by
          dsimp only [Z]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hsub := mainCoupledUnweightedErr_sub_diffErr P' P hv_leaf X N hk
            (Finset.mem_range.mp hj) ω
          dsimp only at hsub ⊢; rw [← hsub]; dsimp only [q]; ring)
      exact ⟨hcs.1, hcs.2.2⟩
  let w₀ : ℕ → ℝ := fun _ ↦ ((m : ℝ) + 1)⁻¹
  have hw₀_nn : ∀ i ∈ Finset.range (m + 1), 0 ≤ w₀ i := fun _ _ ↦ by positivity
  have hw₀_sum : ∑ i ∈ Finset.range (m + 1), w₀ i = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast
    exact mul_inv_cancel₀ (by positivity)
  have hsum_Z (ω : Ω) : t * mgfScale n M * haarTruncErrorSum P' P n M v X N f m ω =
      ∑ i ∈ Finset.range (m + 1), w₀ i • Z i ω := by
    have hS2 := haarTruncErrorSum_eq P' P hCmin hC hr hnMin hn hM hm hvl_m hvu_m X N f ω
    dsimp only at hS2
    rw [hS2, mul_add, Finset.mul_sum, Finset.sum_range_succ',
      add_comm (∑ x ∈ Finset.range m, w₀ (x + 1) • Z (x + 1) ω)]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    exact congrArg₂ (· + ·)
      (by simp only [w₀, smul_eq_mul, Z, u_mn, g]; field_simp [hm1])
      (Finset.sum_congr rfl fun k _ ↦ by
        simp only [w₀, smul_eq_mul, Z, u_mn, g]; field_simp [hm1])
  have hpt (ω : Ω) : Real.exp (t * mgfScale n M * haarTruncErrorSum P' P n M v X N f m ω) ≤
      ∑ i ∈ Finset.range (m + 1), w₀ i * Real.exp (Z i ω) := by
    rw [hsum_Z ω]; simpa only [smul_eq_mul] using
      convexOn_exp.map_sum_le hw₀_nn hw₀_sum fun _ _ ↦ Set.mem_univ _
  have hrhs_int : Integrable (fun ω ↦ ∑ i ∈ Finset.range (m + 1), w₀ i * Real.exp (Z i ω)) P :=
    integrable_finsetSum _ fun i hi ↦ (hZ_bound i hi).1.const_mul (w₀ i)
  have hlhs_m : Measurable (fun ω ↦
      Real.exp (t * mgfScale n M * haarTruncErrorSum P' P n M v X N f m ω)) :=
    Real.measurable_exp.comp <| measurable_const.mul <| measurable_haarTruncErrorSum hCmin hC hr
      hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas hN_law hm f
  have hlhs_int := hrhs_int.mono' hlhs_m.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt ω)
  refine ⟨hlhs_int, (integral_mono hlhs_int hrhs_int hpt).trans ?_⟩
  rw [integral_finsetSum _ fun i hi ↦ (hZ_bound i hi).1.const_mul (w₀ i)]
  refine (Finset.sum_le_sum fun i hi ↦ ?_).trans_eq (by rw [← Finset.sum_mul, hw₀_sum, one_mul])
  rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hZ_bound i hi).2 (hw₀_nn i hi)

end HaarMGFRight

end Papers.arxiv_2412_15043
