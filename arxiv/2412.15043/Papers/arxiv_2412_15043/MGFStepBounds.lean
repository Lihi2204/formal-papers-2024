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

public import Papers.arxiv_2412_15043.HaarMGFRight

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Error-Sum MGF Bounds and Theorem T3-2

Formalization of equations `\eqref{Z.6}`, `\eqref{Z.4}`, and `\eqref{Z.1}` in Section 6.2
(`\label{sec:ProofT2}`, lines 1732–1840) and Theorem `\label{T3-2}` in Section 2 (lines
426–460) of Grama and Nussbaum, including the direct finite-`n` quantile coupling when
`2 ≤ n < minBlockSize Cmin Cmax`.

## Main declarations

* `Papers.arxiv_2412_15043.levelErrorSum_mgf_le`: uniform levelwise sub-Gaussian MGF bound
  for all levels `0 ≤ m ≤ M`.
* `Papers.arxiv_2412_15043.errorSum_mgf_le_of_nMin_le`: uniform sub-Gaussian MGF bound for the
  weighted coupling error sum `errorSum` when `nMin ≤ n`.
* `Papers.arxiv_2412_15043.errorSum_finite_mgf_le`: direct 1D quantile coupling and MGF bound
  for `2 ≤ n < nMin`.
* `Papers.arxiv_2412_15043.theorem_T3_2`: rescaled functional KMT coupling under Sakhanenko's
  condition.

## Source correspondence

* `main.tex`: Section 6.2 (`\eqref{Z.1}`, `\eqref{Z.4}`,
  `\eqref{Z.6}`, `\eqref{Y.4}`, lines 1732–1840) and Section 2 (Theorem `\label{T3-2}`, lines
  426–460).
-/

public section

namespace Papers.arxiv_2412_15043

open ProbabilityTheory Filter Function MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal

/-! ### Private Helpers -/

section Helpers

private lemma integrable_mul_and_integral_le_of_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {F G : Ω → ℝ} {M : ℝ} (hF_m : Measurable F) (hG_m : Measurable G)
    (hF_nn : ∀ ω, 0 ≤ F ω) (hG_nn : ∀ ω, 0 ≤ G ω)
    (hF_int : Integrable (fun ω ↦ F ω ^ 2) P) (hG_int : Integrable (fun ω ↦ G ω ^ 2) P)
    (hF_le : ∫ ω, F ω ^ 2 ∂P ≤ M) (hG_le : ∫ ω, G ω ^ 2 ∂P ≤ M) :
    Integrable (fun ω ↦ F ω * G ω) P ∧ ∫ ω, F ω * G ω ∂P ≤ M := by
  have hpt : ∀ ω, F ω * G ω ≤ (F ω ^ 2 + G ω ^ 2) / 2 := fun ω ↦ by
    nlinarith [sq_nonneg (F ω - G ω)]
  have hrhs_int : Integrable (fun ω ↦ (F ω ^ 2 + G ω ^ 2) / 2) P :=
    (hF_int.add hG_int).div_const 2
  have hint : Integrable (fun ω ↦ F ω * G ω) P :=
    hrhs_int.mono' (hF_m.mul hG_m).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hF_nn ω) (hG_nn ω))]
      exact hpt ω)
  have hmono := integral_mono hint hrhs_int hpt
  rw [integral_div, integral_add hF_int hG_int] at hmono
  exact ⟨hint, by linarith⟩

private lemma integrable_and_integral_exp_finsetSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Finset ℕ} {ξ : ℕ → Ω → ℝ} {a : ℕ → ℝ}
    (hξ : ∀ i ∈ s, Measurable (ξ i)) (hind : iIndepFun (fun i : ↥s ↦ ξ i.1) P)
    (hstep : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (a i * ξ i ω)) P) :
    Integrable (fun ω ↦ Real.exp (∑ i ∈ s, a i * ξ i ω)) P ∧
      ∫ ω, Real.exp (∑ i ∈ s, a i * ξ i ω) ∂P = ∏ i ∈ s, ∫ ω, Real.exp (a i * ξ i ω) ∂P := by
  have hprod : (fun ω ↦ Real.exp (∑ i ∈ s, a i * ξ i ω)) =
      fun ω ↦ ∏ i : ↥s, Real.exp (a i.1 * ξ i.1 ω) := by
    ext ω; rw [Real.exp_sum]
    exact (Finset.prod_coe_sort s fun i ↦ Real.exp (a i * ξ i ω)).symm
  have hint : Integrable (fun ω ↦ Real.exp (∑ i ∈ s, a i * ξ i ω)) P := by
    have hξ' : ∀ i : ↥s, Measurable (ξ i.1) := fun i ↦ hξ i.1 i.2
    have hpi : P.map (fun ω (i : ↥s) ↦ ξ i.1 ω) = Measure.pi (fun i : ↥s ↦ P.map (ξ i.1)) :=
      hind.map_fun_eq_pi_map fun i ↦ (hξ' i).aemeasurable
    have hvec : Measurable (fun ω (i : ↥s) ↦ ξ i.1 ω) := measurable_pi_iff.mpr hξ'
    have _ (i : ↥s) : IsProbabilityMeasure (P.map (ξ i.1)) :=
      (Measure.isProbabilityMeasure_map_iff (hξ' i).aemeasurable).mpr inferInstance
    have hint_coord (i : ↥s) : Integrable (fun x : ℝ ↦ Real.exp (a i.1 * x)) (P.map (ξ i.1)) :=
      (integrable_map_measure (by fun_prop) (hξ' i).aemeasurable).mpr (hstep i.1 i.2)
    have hint_pi : Integrable (fun z : ↥s → ℝ ↦ ∏ i : ↥s, Real.exp (a i.1 * z i))
        (Measure.pi fun i : ↥s ↦ P.map (ξ i.1)) :=
      Integrable.fintype_prod hint_coord
    have hm_prod : Measurable (fun z : ↥s → ℝ ↦ ∏ i : ↥s, Real.exp (a i.1 * z i)) :=
      Finset.measurable_prod _ fun i _ ↦
        Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply i))
    rw [← hpi, integrable_map_measure hm_prod.aestronglyMeasurable hvec.aemeasurable] at hint_pi
    simpa only [Function.comp_def, ← hprod] using hint_pi
  refine ⟨hint, ?_⟩
  have hind_exp : iIndepFun (fun (i : ↥s) ω ↦ Real.exp (a i.1 * ξ i.1 ω)) P :=
    hind.comp (fun (i : ↥s) u ↦ Real.exp (a i.1 * u)) fun _ ↦ by fun_prop
  rw [hprod, hind_exp.integral_fun_prod_eq_prod_integral fun i ↦
    (hstep i.1 i.2).aestronglyMeasurable]
  exact Finset.prod_coe_sort s fun i ↦ ∫ ω, Real.exp (a i * ξ i ω) ∂P

private lemma mgf_finsetSum_mul_le_exp_of_hasSakhanenkoCond {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Finset ℕ} {ξ : ℕ → Ω → ℝ} {a : ℕ → ℝ}
    {lam : ℝ} (hξ : ∀ i ∈ s, Measurable (ξ i)) (hind : iIndepFun (fun i : ↥s ↦ ξ i.1) P)
    (hsak : ∀ i ∈ s, HasSakhanenkoCond (P.map (ξ i)) lam) (ha : ∀ i ∈ s, |a i| ≤ lam) :
    Integrable (fun ω ↦ Real.exp (∑ i ∈ s, a i * ξ i ω)) P ∧
      ∫ ω, Real.exp (∑ i ∈ s, a i * ξ i ω) ∂P ≤
        Real.exp (∑ i ∈ s, a i ^ 2 * ∫ ω, ξ i ω ^ 2 ∂P) := by
  have hterm (i : ℕ) (hi : i ∈ s) := mgf_le_exp_of_hasSakhanenkoCond (hξ i hi) (hsak i hi)
    (ha i hi)
  have hmain := integrable_and_integral_exp_finsetSum hξ hind fun i hi ↦ (hterm i hi).1
  refine ⟨hmain.1, ?_⟩
  rw [hmain.2]
  calc ∏ i ∈ s, ∫ ω, Real.exp (a i * ξ i ω) ∂P
      ≤ ∏ i ∈ s, Real.exp (a i ^ 2 * ∫ ω, ξ i ω ^ 2 ∂P) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
          fun i hi ↦ (hterm i hi).2
    _ = Real.exp (∑ i ∈ s, a i ^ 2 * ∫ ω, ξ i ω ^ 2 ∂P) := (Real.exp_sum _ _).symm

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
    have hint : Integrable (fun ω ↦ Real.exp (a i * ξ i ω)) P :=
      (integrable_map_measure (g := fun x : ℝ ↦ Real.exp (a i * x)) (by fun_prop)
        hL.aemeasurable).mp (hL.map_eq ▸ integrable_exp_mul_gaussianReal (a i))
    refine ⟨hint, ?_⟩
    rw [← integral_map (f := fun x : ℝ ↦ Real.exp (a i * x)) hL.aemeasurable (by fun_prop),
      hL.map_eq]
    have hmgf := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (v i).toNNReal)) (a i)
    simp only [mgf, id_eq, zero_mul, zero_add] at hmgf
    rw [hmgf, Real.coe_toNNReal _ (hv_nn i hi)]
    refine Real.exp_le_exp.mpr ?_
    have hnn : 0 ≤ a i ^ 2 * v i := mul_nonneg (sq_nonneg _) (hv_nn i hi)
    linarith
  have hmain := integrable_and_integral_exp_finsetSum hξ hind fun i hi ↦ (hterm i hi).1
  refine ⟨hmain.1, ?_⟩
  rw [hmain.2]
  calc ∏ i ∈ s, ∫ ω, Real.exp (a i * ξ i ω) ∂P
      ≤ ∏ i ∈ s, Real.exp (a i ^ 2 * v i) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
          fun i hi ↦ (hterm i hi).2
    _ = Real.exp (∑ i ∈ s, a i ^ 2 * v i) := (Real.exp_sum _ _).symm

end Helpers

/-! ### Levelwise and Total Error-Sum MGF Bounds (`nMin ≤ n`) -/

section LargeNBounds

/-- Uniform sub-Gaussian exponential moment bound for the level-`m` error sum `S^m` across all
dyadic levels `0 ≤ m ≤ M`. -/
theorem levelErrorSum_mgf_le :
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
              Real.exp (t * mgfScale n M * levelErrorSum P' P n M v X N f m ω)) P ∧
              ∫ ω, Real.exp (t * mgfScale n M * levelErrorSum P' P n M v X N f m ω) ∂P ≤
                Real.exp (c₁ * t ^ 2) := by
  intro Cmin Cmax lam L hCmin hC hlam hL nMin hnMin
  obtain ⟨c₀₀, c₁₀, hc₀₀, hc₁₀, hzero⟩ := mgf_m_zero hCmin hC hlam hL hnMin
  obtain ⟨c₀₁, c₁₁, hc₀₁, hc₁₁, hm1⟩ := prop_P_M1 hCmin hC hlam hL hnMin
  obtain ⟨c₀₂, c₁₂, hc₀₂, hc₁₂, hm2⟩ := prop_P_M2 hCmin hC hlam hL hnMin
  let c₀ : ℝ := min c₀₀ (min (c₀₁ / 2) (c₀₂ / 2))
  let c₁ : ℝ := max c₁₀ (max (4 * c₁₁) (4 * c₁₂))
  refine ⟨c₀, c₁, lt_min hc₀₀ (lt_min (half_pos hc₀₁) (half_pos hc₀₂)),
    lt_max_of_lt_left hc₁₀, ?_⟩
  intro Ω Ω' _ _ P' _ P _ n M r v X N hr hr1 hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak
    hN_indep hN_meas hN_law m hm f hf t ht
  rcases m with _ | m
  · have hres := hzero hr hr1 hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak hN_indep hN_meas hN_law
      hf (ht.trans (min_le_left _ _))
    refine ⟨hres.1, hres.2.trans (Real.exp_le_exp.mpr ?_)⟩
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg t)
  · have h2t_abs : |2 * t| = 2 * |t| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h2t_1 : |2 * t| ≤ c₀₁ := by
      rw [h2t_abs]
      linarith [ht.trans ((min_le_right _ _).trans (min_le_left _ _))]
    have h2t_2 : |2 * t| ≤ c₀₂ := by
      rw [h2t_abs]
      linarith [ht.trans ((min_le_right _ _).trans (min_le_right _ _))]
    have hrem := hm1 hr hr1 hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak hN_indep hN_meas hN_law hm
      hf h2t_1
    have htrunc := hm2 hr hr1 hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak hN_indep hN_meas hN_law
      hm hf h2t_2
    let F (ω : Ω) : ℝ := Real.exp (t * mgfScale n M * haarRemErrorSum P' P n M v X N f (m + 1) ω)
    let G (ω : Ω) : ℝ :=
      Real.exp (t * mgfScale n M * haarTruncErrorSum P' P n M v X N f (m + 1) ω)
    have hF_m : Measurable F := Real.measurable_exp.comp (measurable_const.mul
      (measurable_haarRemErrorSum hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep
        hN_meas hN_law hm f))
    have hG_m : Measurable G := Real.measurable_exp.comp (measurable_const.mul
      (measurable_haarTruncErrorSum hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep
        hN_meas hN_law hm f))
    have hF_sq : (fun ω ↦ F ω ^ 2) = fun ω ↦
        Real.exp (2 * t * mgfScale n M * haarRemErrorSum P' P n M v X N f (m + 1) ω) := by
      ext ω; dsimp only [F]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hG_sq : (fun ω ↦ G ω ^ 2) = fun ω ↦
        Real.exp (2 * t * mgfScale n M * haarTruncErrorSum P' P n M v X N f (m + 1) ω) := by
      ext ω; dsimp only [G]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hF_le : ∫ ω, F ω ^ 2 ∂P ≤ Real.exp (c₁ * t ^ 2) := by
      rw [hF_sq]
      refine hrem.2.trans (Real.exp_le_exp.mpr ?_)
      have hc₁₁ : 4 * c₁₁ ≤ c₁ := (le_max_left _ _).trans (le_max_right _ _)
      calc c₁₁ * (2 * t) ^ 2 = (4 * c₁₁) * t ^ 2 := by ring
        _ ≤ c₁ * t ^ 2 := mul_le_mul_of_nonneg_right hc₁₁ (sq_nonneg t)
    have hG_le : ∫ ω, G ω ^ 2 ∂P ≤ Real.exp (c₁ * t ^ 2) := by
      rw [hG_sq]
      refine htrunc.2.trans (Real.exp_le_exp.mpr ?_)
      have hc₁₂ : 4 * c₁₂ ≤ c₁ := (le_max_right _ _).trans (le_max_right _ _)
      calc c₁₂ * (2 * t) ^ 2 = (4 * c₁₂) * t ^ 2 := by ring
        _ ≤ c₁ * t ^ 2 := mul_le_mul_of_nonneg_right hc₁₂ (sq_nonneg t)
    have hnm : 2 ^ (M - (m + 1)) ≤ n := two_pow_sub_le_of_hyp hCmin hC hnMin hn hM
    have hvl_m : ∀ i ∈ blockIndices n M (m + 1), r ^ 2 * Cmin ≤ v (i * 2 ^ (M - (m + 1))) :=
      fun _ hi ↦ hvl _ (mem_Icc_of_mem_blockIndices hi)
    have hFG : (fun ω ↦ F ω * G ω) = fun ω ↦
        Real.exp (t * mgfScale n M * levelErrorSum P' P n M v X N f (m + 1) ω) := by
      ext ω; dsimp only [F, G]
      rw [← Real.exp_add, ← mul_add,
        ← levelErrorSum_eq_haarRem_add_haarTrunc P' P hnm hCmin hr hvl_m X N f ω]
    simpa only [hFG] using integrable_mul_and_integral_le_of_sq_le hF_m hG_m
      (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
      (hF_sq ▸ hrem.1) (hG_sq ▸ htrunc.1) hF_le hG_le

/-- Uniform sub-Gaussian exponential moment bound for the weighted coupling error sum `S_n(f)`
whenever `nMin ≤ n` and `M = blockMaxLevel n nMin`. -/
theorem errorSum_mgf_le_of_nMin_le :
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
          ∀ {f : ℝ → ℝ}, f ∈ holderHalfBall L → ∀ {t : ℝ}, |t| ≤ c₀ →
            Integrable (fun ω ↦
              Real.exp ((t / (Real.log (n : ℝ)) ^ 2) * errorSum P' P n M v X N f ω)) P ∧
              ∫ ω, Real.exp ((t / (Real.log (n : ℝ)) ^ 2) * errorSum P' P n M v X N f ω) ∂P ≤
                Real.exp (c₁ * t ^ 2) := by
  intro Cmin Cmax lam L hCmin hC hlam hL nMin hnMin
  obtain ⟨c₀, c₁, hc₀, hc₁, hlevel⟩ := levelErrorSum_mgf_le hCmin hC hlam hL hnMin
  refine ⟨c₀, c₁, hc₀, hc₁, ?_⟩
  intro Ω Ω' _ _ P' _ P _ n M r v X N hr hr1 hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak
    hN_indep hN_meas hN_law f hf t ht
  let w₀ : ℕ → ℝ := fun _ ↦ ((M : ℝ) + 1)⁻¹
  have hw₀_nn : ∀ m ∈ Finset.range (M + 1), 0 ≤ w₀ m := fun _ _ ↦ by positivity
  have hw₀_sum : ∑ m ∈ Finset.range (M + 1), w₀ m = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast
    exact mul_inv_cancel₀ (by positivity)
  have hsum_eq (ω : Ω) : (t / (Real.log (n : ℝ)) ^ 2) * errorSum P' P n M v X N f ω =
      ∑ m ∈ Finset.range (M + 1),
        w₀ m • (t * mgfScale n M * levelErrorSum P' P n M v X N f m ω) := by
    rw [errorSum_eq_sum_levelErrorSum, Finset.mul_sum]
    have hM1 : (M : ℝ) + 1 ≠ 0 := by positivity
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [w₀, smul_eq_mul, mgfScale_def]
    field_simp [hM1]
  have hpt (ω : Ω) : Real.exp ((t / (Real.log (n : ℝ)) ^ 2) * errorSum P' P n M v X N f ω) ≤
      ∑ m ∈ Finset.range (M + 1),
        w₀ m * Real.exp (t * mgfScale n M * levelErrorSum P' P n M v X N f m ω) := by
    rw [hsum_eq ω]
    simpa only [smul_eq_mul] using
      convexOn_exp.map_sum_le hw₀_nn hw₀_sum fun _ _ ↦ Set.mem_univ _
  have hstep (m : ℕ) (hm : m ∈ Finset.range (M + 1)) :=
    hlevel hr hr1 hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak hN_indep hN_meas hN_law
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hf ht
  have hrhs_int : Integrable (fun ω ↦ ∑ m ∈ Finset.range (M + 1),
      w₀ m * Real.exp (t * mgfScale n M * levelErrorSum P' P n M v X N f m ω)) P :=
    integrable_finsetSum _ fun m hm ↦ (hstep m hm).1.const_mul (w₀ m)
  have hlhs_m : Measurable (fun ω ↦
      Real.exp ((t / (Real.log (n : ℝ)) ^ 2) * errorSum P' P n M v X N f ω)) :=
    Real.measurable_exp.comp (measurable_const.mul (measurable_errorSum hCmin hC hr hnMin hn hM hvl
      hvu hX_indep hX_meas hN_indep hN_meas hN_law f))
  have hlhs_int := hrhs_int.mono' hlhs_m.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt ω)
  refine ⟨hlhs_int, (integral_mono hlhs_int hrhs_int hpt).trans ?_⟩
  rw [integral_finsetSum _ fun m hm ↦ (hstep m hm).1.const_mul (w₀ m)]
  refine (Finset.sum_le_sum fun m hm ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, hw₀_sum, one_mul])
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hstep m hm).2 (hw₀_nn m hm)

end LargeNBounds

/-! ### Finite-Size Coupling (`2 ≤ n < nMin`) and Theorem T3-2 -/

section TheoremT32

/-- Direct quantile coupling and uniform sub-Gaussian MGF bound in the finite regime
`2 ≤ n < nMin`. -/
theorem errorSum_finite_mgf_le :
    ∀ {Cmin Cmax lam L : ℝ}, 0 < Cmin → 0 < Cmax → 0 < lam → 0 ≤ L →
      ∀ (nMin : ℕ),
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
          {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
          {n : ℕ} {r : ℝ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ},
          2 ≤ n → n < nMin → 0 < r → r ≤ 1 →
          (∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i) →
          (∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax) →
          (∀ i ∈ Finset.Icc 1 n, v i = ∫ ω', X i ω' ^ 2 ∂P') →
          (∀ k ∈ Finset.Icc 1 n, Measurable (X k)) →
          (∀ i ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X i)) lam) →
          iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ N k.1) P →
          (∀ k ∈ Finset.Icc 1 n, Measurable (N k)) →
          (∀ k ∈ Finset.Icc 1 n, HasLaw (N k) (gaussianReal 0 (v k).toNNReal) P) →
          ∃ Xtilde : ℕ → Ω → ℝ,
            (∀ k ∈ Finset.Icc 1 n, Measurable (Xtilde k)) ∧
            iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ Xtilde k.1) P ∧
            (∀ k ∈ Finset.Icc 1 n, HasLaw (Xtilde k) (P'.map (X k)) P) ∧
            (∃ Φ : (↥(Finset.Icc 1 n) → ℝ) → (↥(Finset.Icc 1 n) → ℝ), Measurable Φ ∧
              ∀ (ω : Ω) (k : ↥(Finset.Icc 1 n)), Xtilde k.1 ω = Φ (fun j ↦ N j.1 ω) k) ∧
            ∀ {f : ℝ → ℝ}, f ∈ holderHalfBall L → ∀ {t : ℝ}, |t| ≤ c₁ →
              Integrable (fun ω ↦ Real.exp ((t / (Real.log (n : ℝ)) ^ 2) *
                ∑ i ∈ Finset.Icc 1 n, f (designPoint n i) * (Xtilde i ω - N i ω))) P ∧
              ∫ ω, Real.exp ((t / (Real.log (n : ℝ)) ^ 2) *
                ∑ i ∈ Finset.Icc 1 n, f (designPoint n i) * (Xtilde i ω - N i ω)) ∂P ≤
                Real.exp (c₂ * t ^ 2) := by
  intro Cmin Cmax lam L hCmin hCmax hlam hL nMin
  let c₁ : ℝ := lam / (3 * (L + 1))
  let c₂ : ℝ := 6 * (nMin : ℝ) * L ^ 2 * Cmax + 1
  refine ⟨c₁, c₂, by positivity, by positivity, ?_⟩
  intro Ω Ω' _ _ P' _ P _ n r v X N hn2 hn_lt hr hr1 hvl hvu hv_eq hX_meas hX_sak hN_indep
    hN_meas hN_law
  let s := Finset.Icc 1 n
  let Xtilde (k : ℕ) (ω : Ω) : ℝ :=
    if k ∈ s then quantileCoupling P' (X k) (N k) (v k) ω else 0
  have hv_pos (k : ℕ) (hk : k ∈ s) : 0 < v k :=
    (mul_pos (sq_pos_of_pos hr) hCmin).trans_le (hvl k hk)
  have hXtilde_meas (k : ℕ) (hk : k ∈ s) : Measurable (Xtilde k) := by
    rw [show Xtilde k = quantileCoupling P' (X k) (N k) (v k) from
      funext fun ω ↦ by simp only [Xtilde, hk, ↓reduceIte]]
    exact measurable_quantileCoupling P' (X k) (hN_meas k hk) (v k)
  let g (k : ↥s) (y : ℝ) : ℝ :=
    (P'.map (X k.1)).quantile (cdf (gaussianReal 0 (v k.1).toNNReal) y)
  have hg_meas (k : ↥s) : Measurable (g k) :=
    (Measure.measurable_quantile _).comp (cdf (gaussianReal 0 (v k.1).toNNReal)).mono.measurable
  have hXtilde_indep : iIndepFun (fun k : ↥s ↦ Xtilde k.1) P := by
    have heq : (fun (k : ↥s) (ω : Ω) ↦ g k (N k.1 ω)) = fun k ω ↦ Xtilde k.1 ω := by
      ext k ω; simp only [Xtilde, k.2, ↓reduceIte, quantileCoupling_def, g]
    exact heq ▸ hN_indep.comp g hg_meas
  have hXtilde_law (k : ℕ) (hk : k ∈ s) : HasLaw (Xtilde k) (P'.map (X k)) P := by
    rw [show Xtilde k = quantileCoupling P' (X k) (N k) (v k) from
      funext fun ω ↦ by simp only [Xtilde, hk, ↓reduceIte]]
    exact hasLaw_quantileCoupling_of_pos (hX_meas k hk).aemeasurable (hv_pos k hk) (hN_law k hk)
  let Φ (w : ↥s → ℝ) (k : ↥s) : ℝ := g k (w k)
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun k ↦ (hg_meas k).comp (measurable_pi_apply k)
  have hΦ_eq (ω : Ω) (k : ↥s) : Xtilde k.1 ω = Φ (fun j ↦ N j.1 ω) k := by
    simp only [Xtilde, k.2, ↓reduceIte, quantileCoupling_def, Φ, g]
  refine ⟨Xtilde, hXtilde_meas, hXtilde_indep, hXtilde_law, ⟨Φ, hΦ_meas, hΦ_eq⟩, ?_⟩
  intro f hf t ht
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn : (2 / 3 : ℝ) < Real.log (n : ℝ) :=
    hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hlog_sq : (4 / 9 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
  have hinv_log : 1 / (Real.log (n : ℝ)) ^ 2 ≤ 9 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  let a (i : ℕ) : ℝ := 2 * (t / (Real.log (n : ℝ)) ^ 2) * f (designPoint n i)
  have hf_bd (i : ℕ) (hi : i ∈ s) : |f (designPoint n i)| ≤ L / 2 :=
    (mem_holderHalfBall_iff.mp hf).2 _ (designPoint_mem_Icc (Finset.mem_Icc.mp hi).2)
  have ha_le (i : ℕ) (hi : i ∈ s) : |a i| ≤ lam := by
    have ha_eq : |a i| = 2 * |t| * (1 / (Real.log (n : ℝ)) ^ 2) * |f (designPoint n i)| := by
      dsimp only [a]
      rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_pos (sq_pos_of_pos (by linarith : 0 < Real.log (n : ℝ)))]
      ring
    have hmul : 2 * |t| * (1 / (Real.log (n : ℝ)) ^ 2) * |f (designPoint n i)| ≤
        2 * c₁ * (9 / 4) * (L / 2) := by
      have h1 : 2 * |t| * (1 / (Real.log (n : ℝ)) ^ 2) ≤ 2 * c₁ * (9 / 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) hinv_log (by positivity)
          (by positivity)
      exact mul_le_mul h1 (hf_bd i hi) (abs_nonneg _) (by positivity)
    have hfrac : 2 * c₁ * (9 / 4) * (L / 2) ≤ lam := by
      have hL1 : 0 < L + 1 := by linarith
      rw [show 2 * c₁ * (9 / 4) * (L / 2) = lam * (3 / 4 * (L / (L + 1))) by
        dsimp only [c₁]; field_simp [hL1.ne']; ring]
      exact mul_le_of_le_one_right hlam.le
        (by nlinarith [show L / (L + 1) ≤ 1 from (div_le_one hL1).mpr (by linarith),
          show 0 ≤ L / (L + 1) by positivity])
    exact ha_eq ▸ hmul.trans hfrac
  have hsak_Xtilde (i : ℕ) (hi : i ∈ s) : HasSakhanenkoCond (P.map (Xtilde i)) lam :=
    (hXtilde_law i hi).map_eq ▸ hX_sak i hi
  have hX_mgf := mgf_finsetSum_mul_le_exp_of_hasSakhanenkoCond hXtilde_meas hXtilde_indep
    hsak_Xtilde ha_le
  have hN_mgf := mgf_finsetSum_mul_le_exp_gaussianReal (a := fun i ↦ -a i) hN_meas hN_indep
    (fun i hi ↦ (hv_pos i hi).le) hN_law
  have hsum_le : ∑ i ∈ s, a i ^ 2 * v i ≤ c₂ * t ^ 2 := by
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have hterm_le (i : ℕ) (hi : i ∈ s) : a i ^ 2 * v i ≤ 6 * L ^ 2 * Cmax * t ^ 2 := by
      have hf2 : (f (designPoint n i)) ^ 2 ≤ (L / 2) ^ 2 := by
        rw [← sq_abs (f (designPoint n i))]
        exact pow_le_pow_left₀ (abs_nonneg _) (hf_bd i hi) 2
      have hinv2 : (1 / (Real.log (n : ℝ)) ^ 2) ^ 2 ≤ (9 / 4) ^ 2 := by
        have hnn : 0 ≤ 1 / (Real.log (n : ℝ)) ^ 2 := by positivity
        exact pow_le_pow_left₀ hnn hinv_log 2
      have ha2 : a i ^ 2 ≤ 4 * (9 / 4) ^ 2 * (L / 2) ^ 2 * t ^ 2 := by
        dsimp only [a]
        rw [show (2 * (t / (Real.log (n : ℝ)) ^ 2) * f (designPoint n i)) ^ 2 =
            4 * (1 / (Real.log (n : ℝ)) ^ 2) ^ 2 * (f (designPoint n i)) ^ 2 * t ^ 2 by ring]
        gcongr
      have hv_ub : v i ≤ Cmax := (hvu i hi).trans (by nlinarith)
      calc a i ^ 2 * v i
          ≤ (4 * (9 / 4) ^ 2 * (L / 2) ^ 2 * t ^ 2) * Cmax :=
            mul_le_mul ha2 hv_ub (hv_pos i hi).le (by positivity)
        _ = (81 / 16 : ℝ) * L ^ 2 * Cmax * t ^ 2 := by ring
        _ ≤ 6 * L ^ 2 * Cmax * t ^ 2 := by
            nlinarith [show 0 ≤ L ^ 2 * Cmax * t ^ 2 by positivity]
    have hcard : s.card ≤ nMin := by
      rw [show s.card = n from by simp [s]]
      exact hn_lt.le
    calc ∑ i ∈ s, a i ^ 2 * v i
        ≤ ∑ _ ∈ s, (6 * L ^ 2 * Cmax * t ^ 2) := Finset.sum_le_sum hterm_le
      _ = (s.card : ℝ) * (6 * L ^ 2 * Cmax * t ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (nMin : ℝ) * (6 * L ^ 2 * Cmax * t ^ 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = (6 * (nMin : ℝ) * L ^ 2 * Cmax) * t ^ 2 := by ring
      _ ≤ (6 * (nMin : ℝ) * L ^ 2 * Cmax + 1) * t ^ 2 := by nlinarith [sq_nonneg t]
  have hX_bound : ∫ ω, Real.exp (∑ i ∈ s, a i * Xtilde i ω) ∂P ≤ Real.exp (c₂ * t ^ 2) := by
    have heq_int : (∑ i ∈ s, a i ^ 2 * ∫ ω, Xtilde i ω ^ 2 ∂P) = ∑ i ∈ s, a i ^ 2 * v i :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [(integral_sq_eq_of_hasLaw (hXtilde_law i hi)).trans
          (integral_sq_eq_of_hasLaw ⟨(hX_meas i hi).aemeasurable, rfl⟩).symm, ← hv_eq i hi]
    exact hX_mgf.2.trans (Real.exp_le_exp.mpr (heq_int ▸ hsum_le))
  have hN_bound : ∫ ω, Real.exp (∑ i ∈ s, -a i * N i ω) ∂P ≤ Real.exp (c₂ * t ^ 2) :=
    hN_mgf.2.trans (Real.exp_le_exp.mpr (by simp_rw [neg_sq]; exact hsum_le))
  let F (ω : Ω) : ℝ := Real.exp (∑ i ∈ s, (a i / 2) * Xtilde i ω)
  let G (ω : Ω) : ℝ := Real.exp (∑ i ∈ s, -(a i / 2) * N i ω)
  have hF_m : Measurable F :=
    Real.measurable_exp.comp (Finset.measurable_sum _ fun i hi ↦
      measurable_const.mul (hXtilde_meas i hi))
  have hG_m : Measurable G :=
    Real.measurable_exp.comp (Finset.measurable_sum _ fun i hi ↦
      measurable_const.mul (hN_meas i hi))
  have hF_sq : (fun ω ↦ F ω ^ 2) = fun ω ↦ Real.exp (∑ i ∈ s, a i * Xtilde i ω) := by
    ext ω; dsimp only [F]; rw [← Real.exp_nat_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  have hG_sq : (fun ω ↦ G ω ^ 2) = fun ω ↦ Real.exp (∑ i ∈ s, -a i * N i ω) := by
    ext ω; dsimp only [G]; rw [← Real.exp_nat_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  have hFG : (fun ω ↦ F ω * G ω) = fun ω ↦ Real.exp ((t / (Real.log (n : ℝ)) ^ 2) *
      ∑ i ∈ s, f (designPoint n i) * (Xtilde i ω - N i ω)) := by
    ext ω; dsimp only [F, G]
    rw [← Real.exp_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [a]; ring
  simpa only [hFG] using integrable_mul_and_integral_le_of_sq_le hF_m hG_m
    (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
    (hF_sq ▸ hX_mgf.1) (hG_sq ▸ hN_mgf.1) (hF_sq ▸ hX_bound) (hG_sq ▸ hN_bound)

/-- Rescaled functional Hungarian coupling for independent Sakhanenko random variables satisfying
`lam_n^2 * Cmin ≤ E' X_i^2 ≤ lam_n^2 * Cmax` and Sakhanenko's condition with constant `lam`. -/
theorem theorem_T3_2 :
    ∀ {Cmin Cmax lam L : ℝ}, 0 < Cmin → Cmin ≤ Cmax → 0 < lam → 0 ≤ L →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
          {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
          {n : ℕ} {lam_n : ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ},
          2 ≤ n → 0 < lam_n → lam_n ≤ 1 →
          iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ X k.1) P' →
          (∀ k ∈ Finset.Icc 1 n, Measurable (X k)) →
          (∀ i ∈ Finset.Icc 1 n, lam_n ^ 2 * Cmin ≤ ∫ ω', X i ω' ^ 2 ∂P') →
          (∀ i ∈ Finset.Icc 1 n, ∫ ω', X i ω' ^ 2 ∂P' ≤ lam_n ^ 2 * Cmax) →
          (∀ i ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X i)) lam) →
          iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ N k.1) P →
          (∀ k ∈ Finset.Icc 1 n, Measurable (N k)) →
          (∀ k ∈ Finset.Icc 1 n,
            HasLaw (N k) (gaussianReal 0 (∫ ω', X k ω' ^ 2 ∂P').toNNReal) P) →
          ∃ Xtilde : ℕ → Ω → ℝ,
            (∀ k ∈ Finset.Icc 1 n, Measurable (Xtilde k)) ∧
            iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ Xtilde k.1) P ∧
            (∀ k ∈ Finset.Icc 1 n, HasLaw (Xtilde k) (P'.map (X k)) P) ∧
            (∃ Φ : (↥(Finset.Icc 1 n) → ℝ) → (↥(Finset.Icc 1 n) → ℝ), Measurable Φ ∧
              ∀ (ω : Ω) (k : ↥(Finset.Icc 1 n)), Xtilde k.1 ω = Φ (fun j ↦ N j.1 ω) k) ∧
            ∀ {f : ℝ → ℝ}, f ∈ holderHalfBall L → ∀ {t : ℝ}, |t| ≤ c₁ →
              Integrable (fun ω ↦ Real.exp ((t / (Real.log (n : ℝ)) ^ 2) *
                ∑ i ∈ Finset.Icc 1 n, f (designPoint n i) * (Xtilde i ω - N i ω))) P ∧
              ∫ ω, Real.exp ((t / (Real.log (n : ℝ)) ^ 2) *
                ∑ i ∈ Finset.Icc 1 n, f (designPoint n i) * (Xtilde i ω - N i ω)) ∂P ≤
                Real.exp (c₂ * t ^ 2) := by
  intro Cmin Cmax lam L hCmin hC hlam hL
  let nMin : ℕ := minBlockSize Cmin Cmax
  have hnMin : 2 * Cmax / Cmin < (nMin : ℝ) := n_min_gt_two_mul_div Cmin Cmax
  obtain ⟨c₁_hi, c₂_hi, hc₁_hi, hc₂_hi, hhi⟩ :=
    errorSum_mgf_le_of_nMin_le hCmin hC hlam hL hnMin
  obtain ⟨c₁_lo, c₂_lo, hc₁_lo, hc₂_lo, hlo⟩ :=
    errorSum_finite_mgf_le hCmin (hCmin.trans_le hC) hlam hL nMin
  refine ⟨min c₁_hi c₁_lo, max c₂_hi c₂_lo, lt_min hc₁_hi hc₁_lo,
    lt_max_of_lt_left hc₂_hi, ?_⟩
  intro Ω Ω' _ _ P' _ P _ n lam_n X N hn2 hlamn hlamn1 hX_indep hX_meas hvl hvu hX_sak
    hN_indep hN_meas hN_law
  let v (k : ℕ) : ℝ := ∫ ω', X k ω' ^ 2 ∂P'
  by_cases hn_ge : nMin ≤ n
  · let M : ℕ := blockMaxLevel n nMin
    have hXtilde_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (mainConstructed P' P n M v X N k) :=
      fun k _ ↦ measurable_mainConstructed hCmin hC hlamn hnMin hn_ge rfl hvl hvu hX_indep hX_meas
        hN_indep hN_meas hN_law k
    have hBC := prop_P_BC1 hCmin hC hlamn hnMin hn_ge rfl hvl hvu hX_indep hX_meas hN_indep
      hN_meas hN_law
    have hmap := mainConstructed_eq_map_gauss hCmin hC hlamn hnMin hn_ge rfl hvl hvu hX_indep
      hX_meas hN_indep hN_meas hN_law
    refine ⟨mainConstructed P' P n M v X N, hXtilde_meas, hBC.1, hBC.2, hmap, ?_⟩
    intro f hf t ht
    have hres := hhi hlamn hlamn1 hn_ge rfl hvl hvu (fun _ _ ↦ rfl) hX_indep hX_meas hX_sak
      hN_indep hN_meas hN_law hf (ht.trans (min_le_left _ _))
    simp_rw [errorSum_def] at hres
    refine ⟨hres.1, hres.2.trans (Real.exp_le_exp.mpr ?_)⟩
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg t)
  · obtain ⟨Xtilde, hm, hind, hlaw, hmap, hmgf⟩ :=
      hlo hn2 (Nat.lt_of_not_le hn_ge) hlamn hlamn1 hvl hvu (fun _ _ ↦ rfl) hX_meas hX_sak
        hN_indep hN_meas hN_law
    refine ⟨Xtilde, hm, hind, hlaw, hmap, ?_⟩
    intro f hf t ht
    have hres := hmgf hf (ht.trans (min_le_right _ _))
    refine ⟨hres.1, hres.2.trans (Real.exp_le_exp.mpr ?_)⟩
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg t)

end TheoremT32

end Papers.arxiv_2412_15043
