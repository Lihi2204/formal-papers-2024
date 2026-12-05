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

public import Papers.arxiv_2412_15043.ExpMoments
public import Papers.arxiv_2412_15043.QuantileInequalities

import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Uniform Subexponential Coupling Error Bounds

Formalization of zero-mean integrability of the coupled error processes
(`mainCoupledBlockErr_integral_zero`, `mainCoupledDiffErr_integral_zero`) and the uniform
subexponential bounds of Section 6.1: Lemma `\label{L P2}` (`Papers.arxiv_2412_15043.lemma_L_P2`),
Lemma `\label{L P3}` (`Papers.arxiv_2412_15043.lemma_L_P3`), Lemma `\label{Lemma-exp-bound}`
(`Papers.arxiv_2412_15043.lemma_exp_bound`, together with its root companion
`Papers.arxiv_2412_15043.lemma_exp_bound_blockErr`), and Lemma `\label{lemma-basic}`
(`Papers.arxiv_2412_15043.lemma_basic`).

## Main declarations

* `Papers.arxiv_2412_15043.mainCoupledBlock_integrable_and_integral_zero`,
  `Papers.arxiv_2412_15043.mainCoupledBlockErr_integral_zero`,
  `Papers.arxiv_2412_15043.mainCoupledDiffErr_integral_zero`: zero-mean and first-moment
  integrability for coupled dyadic blocks and both error processes.
* `Papers.arxiv_2412_15043.lemma_L_P2`: uniform exponential moment bound on
  `|\widetilde{S}_{k,j}^m|` for `k < m ≤ M`, `j < 2 ^ k`.
* `Papers.arxiv_2412_15043.lemma_L_P3`: uniform exponential moment bound on
  `|\widetilde{S}_0^m|` for `m ≤ M`.
* `Papers.arxiv_2412_15043.lemma_exp_bound`,
  `Papers.arxiv_2412_15043.lemma_exp_bound_blockErr`: uniform sub-Gaussian exponential moment
  bounds with exact `exp(t ^ 2 * blockVarSum ...)` exponent for `\widetilde{S}_{k,j}^m` and
  `\widetilde{S}_0^m`.
* `Papers.arxiv_2412_15043.lemma_basic`: uniform quadratic MGF bound for both
  `\widetilde{S}_0^m` and `\widetilde{S}_{k,j}^m` on `|t| ≤ c₀`.

## Source correspondence

* `main.tex`: Section 6.1 (lines 1490–1723: Lemma
  `\label{lemma-basic}`, Lemma `\label{Lemma-exp-bound}`, Lemma `\label{L P2}`, and Lemma
  `\label{L P3}`).
-/

public section

namespace Papers.arxiv_2412_15043

open ProbabilityTheory Filter Function MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal

/-! ### Private Cauchy–Schwarz, Gaussian Zero-Mean, and Truncated-Square Helpers -/

section Helpers

private lemma l2_am_gm_mul_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf_m : AEStronglyMeasurable f P) (hg_m : AEStronglyMeasurable g P)
    (hf_nn : ∀ ω, 0 ≤ f ω) (hg_nn : ∀ ω, 0 ≤ g ω) {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hf_int : Integrable (fun ω ↦ f ω ^ 2) P) (hg_int : Integrable (fun ω ↦ g ω ^ 2) P)
    (hf_bd : ∫ ω, f ω ^ 2 ∂P ≤ M₁) (hg_bd : ∫ ω, g ω ^ 2 ∂P ≤ M₂) :
    Integrable (fun ω ↦ f ω * g ω) P ∧
      ∫ ω, f ω * g ω ∂P ≤ Real.sqrt M₁ * Real.sqrt M₂ := by
  have hs₁_pos : 0 < Real.sqrt M₁ := Real.sqrt_pos.mpr hM₁
  have hs₂_pos : 0 < Real.sqrt M₂ := Real.sqrt_pos.mpr hM₂
  have hpt : ∀ ω, f ω * g ω ≤
      (Real.sqrt M₁ * Real.sqrt M₂ / 2) * (f ω ^ 2 / M₁ + g ω ^ 2 / M₂) := fun ω ↦ by
    have hsq : 0 ≤ (f ω / Real.sqrt M₁ - g ω / Real.sqrt M₂) ^ 2 := sq_nonneg _
    have hdiv : (f ω / Real.sqrt M₁ - g ω / Real.sqrt M₂) ^ 2 =
        f ω ^ 2 / M₁ + g ω ^ 2 / M₂ - 2 * (f ω * g ω) / (Real.sqrt M₁ * Real.sqrt M₂) := by
      rw [sub_sq, div_pow, div_pow, Real.sq_sqrt hM₁.le, Real.sq_sqrt hM₂.le]
      ring
    rw [hdiv, sub_nonneg, div_le_iff₀ (mul_pos hs₁_pos hs₂_pos)] at hsq
    linarith
  have hrhs_int : Integrable (fun ω ↦
      (Real.sqrt M₁ * Real.sqrt M₂ / 2) * (f ω ^ 2 / M₁ + g ω ^ 2 / M₂)) P :=
    ((hf_int.div_const M₁).add (hg_int.div_const M₂)).const_mul _
  have hint : Integrable (fun ω ↦ f ω * g ω) P :=
    hrhs_int.mono' (hf_m.mul hg_m) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_nn ω) (hg_nn ω))]
      exact hpt ω)
  have hmono := integral_mono hint hrhs_int hpt
  rw [integral_const_mul, integral_add (hf_int.div_const M₁) (hg_int.div_const M₂),
    integral_div, integral_div] at hmono
  have h1 : (∫ ω, f ω ^ 2 ∂P) / M₁ ≤ 1 := (div_le_one hM₁).mpr hf_bd
  have h2 : (∫ ω, g ω ^ 2 ∂P) / M₂ ≤ 1 := (div_le_one hM₂).mpr hg_bd
  have hprod_nn : 0 ≤ Real.sqrt M₁ * Real.sqrt M₂ / 2 := by positivity
  refine ⟨hint, hmono.trans ?_⟩
  calc (Real.sqrt M₁ * Real.sqrt M₂ / 2) *
        ((∫ ω, f ω ^ 2 ∂P) / M₁ + (∫ ω, g ω ^ 2 ∂P) / M₂)
      ≤ (Real.sqrt M₁ * Real.sqrt M₂ / 2) * (1 + 1) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hprod_nn
    _ = Real.sqrt M₁ * Real.sqrt M₂ := by ring

private lemma integrable_and_integral_eq_zero_of_hasLaw_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ} {v₀ : ℝ≥0}
    (hZ : HasLaw Z (gaussianReal 0 v₀) P) :
    Integrable Z P ∧ ∫ ω, Z ω ∂P = 0 := by
  have hint_id : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 v₀) :=
    (TauCeti.Probability.integrable_abs_gaussianReal 0 v₀).mono'
      measurable_id.aestronglyMeasurable (ae_of_all _ fun x ↦ by simp)
  have hint : Integrable Z P :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hZ.aemeasurable).mp
      (hZ.map_eq ▸ hint_id)
  have hzero : ∫ ω, Z ω ∂P = 0 := by
    have hm_id : AEStronglyMeasurable (fun x : ℝ ↦ x) (P.map Z) :=
      measurable_id.aestronglyMeasurable
    calc ∫ ω, Z ω ∂P
        = ∫ x, x ∂(P.map Z) := (integral_map hZ.aemeasurable hm_id).symm
      _ = ∫ x, x ∂gaussianReal 0 v₀ := by rw [hZ.map_eq]
      _ = 0 := integral_id_gaussianReal
  exact ⟨hint, hzero⟩

private lemma measurable_mainCoupledBlock
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
    {n nMin M m k j : ℕ} {Cmin Cmax r : ℝ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r) (hnMin : 2 * Cmax / Cmin < (nMin : ℝ))
    (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
    (hvl : ∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i)
    (hvu : ∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax)
    (hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P')
    (hX_meas : ∀ i ∈ Finset.Icc 1 n, Measurable (X i))
    (hN_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ N i.1) P)
    (hN_meas : ∀ i ∈ Finset.Icc 1 n, Measurable (N i))
    (hN_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (N i) (gaussianReal 0 (v i).toNNReal) P)
    (hm : m ≤ M) (hk : k ≤ m) :
    Measurable (mainCoupledBlock P' P n M v X N m k j) := by
  have hW := (lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas
    hN_law hm).1.1
  have hv := mainLeafVar_pos hCmin hC hr hnMin hn hM hm hvl hvu
  rw [show mainCoupledBlock P' P n M v X N m k j =
      mainStepBlock P' P n M m v X (mainGaussElem P' P n M v X N m) k j from
    funext fun ω ↦ mainCoupledBlock_def P' P n M v X N m k j ω]
  exact measurable_mainStepBlock P' P hv hW hk

private lemma measurable_mainCoupledDiff
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
    {n nMin M m k j : ℕ} {Cmin Cmax r : ℝ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r) (hnMin : 2 * Cmax / Cmin < (nMin : ℝ))
    (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
    (hvl : ∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i)
    (hvu : ∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax)
    (hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P')
    (hX_meas : ∀ i ∈ Finset.Icc 1 n, Measurable (X i))
    (hN_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ N i.1) P)
    (hN_meas : ∀ i ∈ Finset.Icc 1 n, Measurable (N i))
    (hN_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (N i) (gaussianReal 0 (v i).toNNReal) P)
    (hm : m ≤ M) (hk : k < m) (hj : j < 2 ^ k) :
    Measurable (mainCoupledDiff P' P n M v X N m k j) := by
  have hW := (lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas
    hN_law hm).1.1
  have hv := mainLeafVar_pos hCmin hC hr hnMin hn hM hm hvl hvu
  rw [show mainCoupledDiff P' P n M v X N m k j =
      mainStepDiff P' P n M m v X (mainGaussElem P' P n M v X N m) k j from
    funext fun ω ↦ mainCoupledDiff_def P' P n M v X N m k j ω]
  exact measurable_mainStepDiff P' P hv hW hk hj

private lemma measurable_mainGaussDiff
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
    {n nMin M m k j : ℕ} {Cmin Cmax r : ℝ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r) (hnMin : 2 * Cmax / Cmin < (nMin : ℝ))
    (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
    (hvl : ∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i)
    (hvu : ∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax)
    (hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P')
    (hX_meas : ∀ i ∈ Finset.Icc 1 n, Measurable (X i))
    (hN_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ N i.1) P)
    (hN_meas : ∀ i ∈ Finset.Icc 1 n, Measurable (N i))
    (hN_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (N i) (gaussianReal 0 (v i).toNNReal) P)
    (hm : m ≤ M) :
    Measurable (mainGaussDiff P' P n M v X N m k j) := by
  have hW := (lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas
    hN_law hm).1.1
  rw [show mainGaussDiff P' P n M v X N m k j =
      mainStepGaussDiff n M m v (mainGaussElem P' P n M v X N m) k j from
    funext fun ω ↦ mainGaussDiff_def P' P n M v X N m k j ω]
  exact measurable_mainStepGaussDiff hW

private lemma mainCoupledBlock_truncSq_exp_moment_le
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
    {Cmin Cmax r lam : ℝ} {n nMin M m k j : ℕ}
    {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r) (hr1 : r ≤ 1) (hlam : 0 < lam)
    (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
    (hm : m ≤ M) (hk : k ≤ m) (hj : j < 2 ^ k)
    (hvl : ∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i)
    (hvu : ∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax)
    (hv_eq : ∀ i ∈ Finset.Icc 1 n, v i = ∫ ω', X i ω' ^ 2 ∂P')
    (hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P')
    (hX_meas : ∀ i ∈ Finset.Icc 1 n, Measurable (X i))
    (hX_sak : ∀ i ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X i)) lam)
    (hN_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ N i.1) P)
    (hN_meas : ∀ i ∈ Finset.Icc 1 n, Measurable (N i))
    (hN_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (N i) (gaussianReal 0 (v i).toNNReal) P) :
    let lam' : ℝ := min lam (1 / (8 * Real.sqrt Cmax))
    let a₁ : ℝ := (1 / 4 : ℝ) * min (lam' / 3) (1 / 2)
    let Y := mainCoupledBlock P' P n M v X N m k j
    let Bsq : ℝ := blockVarSum n M m k j v
    let Ystar : Ω → ℝ := fun ω ↦ if |Y ω| ≤ Bsq then Y ω else 0
    Integrable (fun ω ↦ Real.exp (a₁ * (Ystar ω ^ 2 / Bsq))) P ∧
      ∫ ω, Real.exp (a₁ * (Ystar ω ^ 2 / Bsq)) ∂P ≤ 1 + 2 / a₁ := by
  intro lam' a₁ Y Bsq Ystar
  let S := dyadicBlockIdx n M m k j v
  let e := S.orderIsoOfFin rfl
  let μ_blk : Fin S.card → Measure ℝ :=
    fun s ↦ (P'.prod P).map (mainSmoothedElem P' P n M v X N m (e s).1)
  have hsakh := lemma_L_B3_sakhanenko hCmin hC hr hr1 hlam hnMin hn hM hm hk hj hvl hvu
    hX_indep hX_meas hX_sak hN_indep hN_meas hN_law
  dsimp only at hsakh
  have _ : ∀ s, IsProbabilityMeasure (μ_blk s) := hsakh.isProbabilityMeasure_coord
  let Q : Measure (Fin S.card → ℝ) := Measure.pi μ_blk
  let Z : Fin S.card → (Fin S.card → ℝ) → ℝ := fun s x ↦ x s
  have hZ_m : ∀ s, Measurable (Z s) := measurable_pi_apply
  have hZ_ind : iIndepFun Z Q := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hZ_sak : ∀ s, HasSakhanenkoCond (Q.map (Z s)) lam' := fun s ↦
    (measurePreserving_eval μ_blk s).map_eq.symm ▸ hsakh.cond s
  have hA3 := lemma_L_A3 hsakh.n_pos hZ_m hZ_ind hZ_sak
  dsimp only at hA3
  have hS_fn_m : Measurable (fun x : Fin S.card → ℝ ↦ ∑ s : Fin S.card, x s) :=
    Finset.measurable_sum _ fun s _ ↦ measurable_pi_apply s
  have hBsq_eq : (∫ x : Fin S.card → ℝ, (∑ s : Fin S.card, x s) ^ 2 ∂Q) = Bsq := by
    change (∫ x : Fin S.card → ℝ, ((fun y : ℝ ↦ y ^ 2) (∑ s : Fin S.card, x s)) ∂Q) = Bsq
    rw [← integral_map hS_fn_m.aemeasurable (continuous_pow 2).aestronglyMeasurable,
      ← finsetSumLaw_def]
    exact (blockSourceMeasure_secondMoment hCmin hC hr hlam hnMin hn hM hm hk hj hvl hvu hv_eq
      hX_indep hX_meas hX_sak hN_indep hN_meas hN_law).2
  have hY_m : Measurable Y := measurable_mainCoupledBlock hCmin hC hr hnMin hn hM hvl hvu
    hX_indep hX_meas hN_indep hN_meas hN_law hm hk
  have hlaw_cb := mainCoupledBlock_hasLaw hCmin hC hr hnMin hn hM hm hvl hvu hX_indep hX_meas
    hN_indep hN_meas hN_law hk hj
  have hlaw_src := mainSourceBlock_hasLaw_finsetSumLaw hCmin hC hr hnMin hn hM hm hvl hvu
    hX_indep hX_meas hN_indep hN_meas hN_law k j
  have hmap_eq : P.map Y = Q.map (fun x : Fin S.card → ℝ ↦ ∑ s : Fin S.card, x s) :=
    hlaw_cb.map_eq.trans (hlaw_src.map_eq.trans (finsetSumLaw_def _))
  let φ : ℝ → ℝ := fun y ↦ Real.exp (a₁ * ((if |y| ≤ Bsq then y else 0) ^ 2 / Bsq))
  have htrunc_m : Measurable (fun y : ℝ ↦ if |y| ≤ Bsq then y else 0) :=
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_id measurable_const
  have hφ_m : Measurable φ :=
    Real.measurable_exp.comp (measurable_const.mul ((htrunc_m.pow_const 2).div_const Bsq))
  rw [hBsq_eq] at hA3
  have hint_map : Integrable φ (P.map Y) := by
    rw [hmap_eq]
    exact (integrable_map_measure hφ_m.aestronglyMeasurable hS_fn_m.aemeasurable).mpr hA3.1
  refine ⟨(integrable_map_measure hφ_m.aestronglyMeasurable hY_m.aemeasurable).mp hint_map, ?_⟩
  change ∫ ω, φ (Y ω) ∂P ≤ 1 + 2 / a₁
  rw [← integral_map hY_m.aemeasurable hφ_m.aestronglyMeasurable, hmap_eq,
    integral_map hS_fn_m.aemeasurable hφ_m.aestronglyMeasurable]
  exact hA3.2

private lemma exp_bound_blockErr_scaled {Cmin Cmax lam : ℝ} (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax)
    (hlam : 0 < lam) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
        {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
        {n nMin M : ℕ} {r : ℝ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ},
        0 < r → r ≤ 1 → 2 * Cmax / Cmin < (nMin : ℝ) → nMin ≤ n → M = blockMaxLevel n nMin →
        (∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i) →
        (∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax) →
        (∀ i ∈ Finset.Icc 1 n, v i = ∫ ω', X i ω' ^ 2 ∂P') →
        iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ X k.1) P' →
        (∀ k ∈ Finset.Icc 1 n, Measurable (X k)) →
        (∀ i ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X i)) lam) →
        iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ N k.1) P →
        (∀ k ∈ Finset.Icc 1 n, Measurable (N k)) →
        (∀ k ∈ Finset.Icc 1 n, HasLaw (N k) (gaussianReal 0 (v k).toNNReal) P) →
        ∀ {m : ℕ}, m ≤ M → ∀ {t : ℝ}, t ∈ Set.Icc 0 c₁ →
          Integrable (fun ω ↦ Real.exp (t * |mainCoupledBlockErr P' P n M v X N m ω|)) P ∧
            ∫ ω, Real.exp (t * |mainCoupledBlockErr P' P n M v X N m ω|) ∂P ≤
              c₂ * Real.exp (c₃ * t ^ 2 * blockVarSum n M m 0 0 v) := by
  let lam' : ℝ := min lam (1 / (8 * Real.sqrt Cmax))
  have hsCmax_pos : 0 < Real.sqrt Cmax := Real.sqrt_pos.mpr (lt_of_lt_of_le hCmin hC)
  have hlam'_pos : 0 < lam' := lt_min hlam (div_pos one_pos (mul_pos (by norm_num) hsCmax_pos))
  refine ⟨lam' / 2, 2, 4, by positivity, by norm_num, by norm_num, ?_⟩
  intro Ω Ω' _ _ P' _ P _ n nMin M r v X N hr hr1 hnMin hn hM hvl hvu hv_eq hX_indep
    hX_meas hX_sak hN_indep hN_meas hN_law m hm t ht
  set Y0 := mainCoupledBlock P' P n M v X N m 0 0
  set W0 := mainGaussBlock P' P n M v X N m 0 0
  set B : ℝ := blockVarSum n M m 0 0 v
  have hB_pos : 0 < B := blockVarSum_pos hCmin hC hr hnMin hn hM hm (Nat.zero_le m) (by simp)
    (fun _ hi ↦ hvl _ (mem_Icc_of_mem_blockIndices hi))
    (fun _ hi ↦ hvu _ (mem_Icc_of_mem_blockIndices hi))
  have h2t_nn : 0 ≤ 2 * t := by linarith [ht.1]
  have h2t_le : 2 * t ≤ min lam (1 / (8 * Real.sqrt Cmax)) := by
    have ht2 : t ≤ lam' / 2 := ht.2
    dsimp only [lam'] at ht2
    linarith
  have hY0_mgf := mainCoupledBlock_abs_exp_moment_le hCmin hC hr hr1 hnMin hn hM hvl hvu hv_eq
    hX_indep hX_meas hlam hX_sak hN_indep hN_meas hN_law hm (Nat.zero_le m) (j := 0) (by simp)
    (t := 2 * t) h2t_nn h2t_le
  have hW0_law := mainGaussBlock_hasLaw hCmin hC hr hnMin hn hM hm hvl hvu hX_indep hX_meas
    hN_indep hN_meas hN_law (Nat.zero_le m) (j := 0) (by simp)
  have hW0_mgf := gaussianReal_abs_exp_moment_le hW0_law (2 * t)
  have hY0_bd : ∫ ω, Real.exp (2 * t * |Y0 ω|) ∂P ≤ 2 * Real.exp (4 * t ^ 2 * B) := by
    dsimp only [Y0, B]
    refine hY0_mgf.2.trans_eq ?_
    congr 2; ring
  have hW0_bd : ∫ ω, Real.exp (2 * t * |W0 ω|) ∂P ≤ 2 * Real.exp (4 * t ^ 2 * B) := by
    have hB_nn : ((B.toNNReal : ℝ)) = B := Real.coe_toNNReal _ hB_pos.le
    have hexp_le : (2 * t) ^ 2 * B / 2 ≤ 4 * t ^ 2 * B := by nlinarith [sq_nonneg t, hB_pos]
    calc ∫ ω, Real.exp (2 * t * |W0 ω|) ∂P
        ≤ 2 * Real.exp ((2 * t) ^ 2 * (B.toNNReal : ℝ) / 2) := hW0_mgf.2
      _ = 2 * Real.exp ((2 * t) ^ 2 * B / 2) := by rw [hB_nn]
      _ ≤ 2 * Real.exp (4 * t ^ 2 * B) := by gcongr
  let f : Ω → ℝ := fun ω ↦ Real.exp (t * |Y0 ω|)
  let g : Ω → ℝ := fun ω ↦ Real.exp (t * |W0 ω|)
  have hf_sq : (fun ω ↦ f ω ^ 2) = fun ω ↦ Real.exp (2 * t * |Y0 ω|) := by
    ext ω; dsimp only [f]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hg_sq : (fun ω ↦ g ω ^ 2) = fun ω ↦ Real.exp (2 * t * |W0 ω|) := by
    ext ω; dsimp only [g]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hY0_m : Measurable Y0 := measurable_mainCoupledBlock hCmin hC hr hnMin hn hM hvl hvu
    hX_indep hX_meas hN_indep hN_meas hN_law hm (Nat.zero_le m)
  have hf_m : AEStronglyMeasurable f P :=
    (Real.measurable_exp.comp (measurable_const.mul continuous_abs.measurable)
      |>.comp hY0_m).aestronglyMeasurable
  have hg_m : AEStronglyMeasurable g P :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).measurable.comp_aemeasurable
      hW0_law.aemeasurable).aestronglyMeasurable
  let M₀ : ℝ := 2 * Real.exp (4 * t ^ 2 * B)
  have hM₀_pos : 0 < M₀ := by positivity
  have hcs := l2_am_gm_mul_bound hf_m hg_m (fun ω ↦ (Real.exp_pos _).le)
    (fun ω ↦ (Real.exp_pos _).le) hM₀_pos hM₀_pos (hf_sq ▸ hY0_mgf.1) (hg_sq ▸ hW0_mgf.1)
    (hf_sq ▸ hY0_bd) (hg_sq ▸ hW0_bd)
  have hS_pt : ∀ ω, Real.exp (t * |mainCoupledBlockErr P' P n M v X N m ω|) ≤ f ω * g ω :=
    fun ω ↦ by
      dsimp only [f, g]; rw [← Real.exp_add, mainCoupledBlockErr_def]
      refine Real.exp_le_exp.mpr ?_
      calc t * |Y0 ω - W0 ω| ≤ t * (|Y0 ω| + |W0 ω|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) ht.1
        _ = t * |Y0 ω| + t * |W0 ω| := by ring
  have hS_m : Measurable (mainCoupledBlockErr P' P n M v X N m) :=
    measurable_mainCoupledBlockErr hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep
      hN_meas hN_law hm
  have hS_int : Integrable (fun ω ↦ Real.exp (t * |mainCoupledBlockErr P' P n M v X N m ω|)) P :=
    hcs.1.mono' (by fun_prop) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hS_pt ω)
  refine ⟨hS_int, ?_⟩
  have hmono := integral_mono hS_int hcs.1 hS_pt
  have hM₀_sq : Real.sqrt M₀ * Real.sqrt M₀ = M₀ := Real.mul_self_sqrt hM₀_pos.le
  exact hmono.trans (hcs.2.trans_eq hM₀_sq)

private lemma exp_bound_diffErr_scaled {Cmin Cmax lam : ℝ} (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax)
    (hlam : 0 < lam) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
        {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
        {n nMin M : ℕ} {r : ℝ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ},
        0 < r → r ≤ 1 → 2 * Cmax / Cmin < (nMin : ℝ) → nMin ≤ n → M = blockMaxLevel n nMin →
        (∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i) →
        (∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax) →
        (∀ i ∈ Finset.Icc 1 n, v i = ∫ ω', X i ω' ^ 2 ∂P') →
        iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ X k.1) P' →
        (∀ k ∈ Finset.Icc 1 n, Measurable (X k)) →
        (∀ i ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X i)) lam) →
        iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ N k.1) P →
        (∀ k ∈ Finset.Icc 1 n, Measurable (N k)) →
        (∀ k ∈ Finset.Icc 1 n, HasLaw (N k) (gaussianReal 0 (v k).toNNReal) P) →
        ∀ {m k j : ℕ}, m ≤ M → k < m → j < 2 ^ k → ∀ {t : ℝ}, t ∈ Set.Icc 0 c₁ →
          Integrable (fun ω ↦ Real.exp (t * |mainCoupledDiffErr P' P n M v X N m k j ω|)) P ∧
            ∫ ω, Real.exp (t * |mainCoupledDiffErr P' P n M v X N m k j ω|) ∂P ≤
              c₂ * Real.exp (c₃ * t ^ 2 * blockVarSum n M m k j v) := by
  let lam' : ℝ := min lam (1 / (8 * Real.sqrt Cmax))
  have hsCmax_pos : 0 < Real.sqrt Cmax := Real.sqrt_pos.mpr (lt_of_lt_of_le hCmin hC)
  have hlam'_pos : 0 < lam' := lt_min hlam (div_pos one_pos (mul_pos (by norm_num) hsCmax_pos))
  refine ⟨lam' / 4, 4, 4, by positivity, by norm_num, by norm_num, ?_⟩
  intro Ω Ω' _ _ P' _ P _ n nMin M r v X N hr hr1 hnMin hn hM hvl hvu hv_eq hX_indep hX_meas
    hX_sak hN_indep hN_meas hN_law m k j hm hk hj t ht
  set B : ℝ := blockVarSum n M m k j v
  set B₁ : ℝ := blockVarSum n M m (k + 1) (2 * j) v
  set B₂ : ℝ := blockVarSum n M m (k + 1) (2 * j + 1) v
  have hjL : 2 * j < 2 ^ (k + 1) := by rw [pow_succ']; omega
  have hjR : 2 * j + 1 < 2 ^ (k + 1) := by rw [pow_succ']; omega
  have hvl' : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m)) :=
    fun _ hi ↦ hvl _ (mem_Icc_of_mem_blockIndices hi)
  have hvu' : ∀ i ∈ blockIndices n M m, v (i * 2 ^ (M - m)) ≤ r ^ 2 * Cmax :=
    fun _ hi ↦ hvu _ (mem_Icc_of_mem_blockIndices hi)
  have hB₁_pos : 0 < B₁ := blockVarSum_pos hCmin hC hr hnMin hn hM hm hk hjL hvl' hvu'
  have hB₂_pos : 0 < B₂ := blockVarSum_pos hCmin hC hr hnMin hn hM hm hk hjR hvl' hvu'
  have hB_pos : 0 < B := blockVarSum_pos hCmin hC hr hnMin hn hM hm hk.le hj hvl' hvu'
  have hB_split : B = B₁ + B₂ := blockVarSum_split n M m k j v
  have hratio := prop_P_B2 hCmin hC hr hnMin hn hM hm hk hj hvl' hvu'
  let α₁ : ℝ := dyadicAlphaLeft m (mainLeafVar n M m v) k j
  let α₂ : ℝ := dyadicAlphaRight m (mainLeafVar n M m v) k j
  have hleaf : mainLeafVar n M m v = fun q ↦ blockVarSum n M m m q.1 v :=
    funext (mainLeafVar_def n M m v)
  have hB₁_eq : dyadicBlockVar m (mainLeafVar n M m v) (k + 1) (2 * j) = B₁ := by
    rw [hleaf, ← blockVarSum_eq_dyadicBlockVar v hk hjL]
  have hB₂_eq : dyadicBlockVar m (mainLeafVar n M m v) (k + 1) (2 * j + 1) = B₂ := by
    rw [hleaf, ← blockVarSum_eq_dyadicBlockVar v hk hjR]
  have hα₁_eq : α₁ = Real.sqrt (B₁ / B₂) := by
    dsimp only [α₁]; rw [dyadicAlphaLeft_def, hB₁_eq, hB₂_eq]
  have hα₂_eq : α₂ = Real.sqrt (B₂ / B₁) := by
    dsimp only [α₂]; rw [dyadicAlphaRight_def, hB₁_eq, hB₂_eq]
  have hα₁_nn : 0 ≤ α₁ := hα₁_eq ▸ Real.sqrt_nonneg _
  have hα₂_nn : 0 ≤ α₂ := hα₂_eq ▸ Real.sqrt_nonneg _
  have hsqrt4 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hα₁_le : α₁ ≤ 2 := by
    rw [hα₁_eq, hsqrt4]
    exact Real.sqrt_le_sqrt (by linarith [hratio.2])
  have hα₂_le : α₂ ≤ 2 := by
    rw [hα₂_eq, hsqrt4]
    refine Real.sqrt_le_sqrt ?_
    have hdiv_le : B₂ / B₁ ≤ 3 := by
      rw [div_le_iff₀ hB₁_pos]
      have h13 := (le_div_iff₀ hB₂_pos).mp hratio.1
      linarith
    linarith
  have ht2α₂_le : 2 * t * α₂ ≤ lam' := by
    calc 2 * t * α₂ ≤ 2 * (lam' / 4) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht.2 (by norm_num))
            hα₂_le hα₂_nn (by linarith [hlam'_pos])
      _ = lam' := by ring
  have ht2α₁_le : 2 * t * α₁ ≤ lam' := by
    calc 2 * t * α₁ ≤ 2 * (lam' / 4) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht.2 (by norm_num))
            hα₁_le hα₁_nn (by linarith [hlam'_pos])
      _ = lam' := by ring
  let Ttilde := mainCoupledDiff P' P n M v X N m k j
  let V := mainGaussDiff P' P n M v X N m k j
  let Y₁ := mainCoupledBlock P' P n M v X N m (k + 1) (2 * j)
  let Y₂ := mainCoupledBlock P' P n M v X N m (k + 1) (2 * j + 1)
  have hT_eq : ∀ ω, Ttilde ω = α₂ * Y₁ ω - α₁ * Y₂ ω := fun ω ↦
    (mainCoupledBlock_children_weightedDiff P' P
      (mainLeafVar_pos hCmin hC hr hnMin hn hM hm hvl hvu) X N hk hj ω).symm
  have hM1 := mainCoupledBlock_abs_exp_moment_le hCmin hC hr hr1 hnMin hn hM hvl hvu hv_eq
    hX_indep hX_meas hlam hX_sak hN_indep hN_meas hN_law hm hk hjL
    (mul_nonneg (mul_nonneg (by norm_num) ht.1) hα₂_nn) ht2α₂_le
  have hM2 := mainCoupledBlock_abs_exp_moment_le hCmin hC hr hr1 hnMin hn hM hvl hvu hv_eq
    hX_indep hX_meas hlam hX_sak hN_indep hN_meas hN_law hm hk hjR
    (mul_nonneg (mul_nonneg (by norm_num) ht.1) hα₁_nn) ht2α₁_le
  have hind_Y : IndepFun Y₁ Y₂ P := by
    have hind_all := mainCoupledBlock_iIndepFun hCmin hC hr hnMin hn hM hm hvl hvu hX_indep
      hX_meas hN_indep hN_meas hN_law hk
    have hne : (⟨2 * j, hjL⟩ : Fin (2 ^ (k + 1))) ≠ ⟨2 * j + 1, hjR⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    exact hind_all.indepFun hne
  have hind_exp : IndepFun (fun ω ↦ Real.exp (2 * t * α₂ * |Y₁ ω|))
      (fun ω ↦ Real.exp (2 * t * α₁ * |Y₂ ω|)) P :=
    hind_Y.comp (Real.measurable_exp.comp (measurable_const.mul continuous_abs.measurable))
      (Real.measurable_exp.comp (measurable_const.mul continuous_abs.measurable))
  have hprod_int : Integrable (fun ω ↦ Real.exp (2 * t * α₂ * |Y₁ ω|) *
      Real.exp (2 * t * α₁ * |Y₂ ω|)) P := hind_exp.integrable_mul hM1.1 hM2.1
  have hT_pt : ∀ ω, Real.exp (2 * t * |Ttilde ω|) ≤
      Real.exp (2 * t * α₂ * |Y₁ ω|) * Real.exp (2 * t * α₁ * |Y₂ ω|) := fun ω ↦ by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have habs : |Ttilde ω| ≤ α₂ * |Y₁ ω| + α₁ * |Y₂ ω| := by
      rw [hT_eq ω]
      calc |α₂ * Y₁ ω - α₁ * Y₂ ω| ≤ |α₂ * Y₁ ω| + |α₁ * Y₂ ω| := abs_sub _ _
        _ = α₂ * |Y₁ ω| + α₁ * |Y₂ ω| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hα₂_nn, abs_of_nonneg hα₁_nn]
    calc 2 * t * |Ttilde ω| ≤ 2 * t * (α₂ * |Y₁ ω| + α₁ * |Y₂ ω|) :=
          mul_le_mul_of_nonneg_left habs (by linarith [ht.1])
      _ = 2 * t * α₂ * |Y₁ ω| + 2 * t * α₁ * |Y₂ ω| := by ring
  have hT_m : Measurable Ttilde := measurable_mainCoupledDiff hCmin hC hr hnMin hn hM hvl hvu
    hX_indep hX_meas hN_indep hN_meas hN_law hm hk hj
  have hT_int : Integrable (fun ω ↦ Real.exp (2 * t * |Ttilde ω|)) P :=
    hprod_int.mono' (by fun_prop) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hT_pt ω)
  have hα_var : α₂ ^ 2 * B₁ + α₁ ^ 2 * B₂ = B := by
    rw [hα₂_eq, hα₁_eq, Real.sq_sqrt (div_nonneg hB₂_pos.le hB₁_pos.le),
      Real.sq_sqrt (div_nonneg hB₁_pos.le hB₂_pos.le),
      div_mul_cancel₀ _ hB₁_pos.ne', div_mul_cancel₀ _ hB₂_pos.ne', hB_split, add_comm]
  have hT_bound : ∫ ω, Real.exp (2 * t * |Ttilde ω|) ∂P ≤ 4 * Real.exp (4 * t ^ 2 * B) := by
    have h1 := integral_mono hT_int hprod_int hT_pt
    have hmul := hind_exp.integral_fun_mul_eq_mul_integral hM1.1.aestronglyMeasurable
      hM2.1.aestronglyMeasurable
    change ∫ ω, Real.exp (2 * t * α₂ * |Y₁ ω|) * Real.exp (2 * t * α₁ * |Y₂ ω|) ∂P =
      (∫ ω, Real.exp (2 * t * α₂ * |Y₁ ω|) ∂P) * ∫ ω, Real.exp (2 * t * α₁ * |Y₂ ω|) ∂P at hmul
    rw [hmul] at h1
    have h2 : (∫ ω, Real.exp (2 * t * α₂ * |Y₁ ω|) ∂P) *
        (∫ ω, Real.exp (2 * t * α₁ * |Y₂ ω|) ∂P) ≤
        (2 * Real.exp ((2 * t * α₂) ^ 2 * B₁)) * (2 * Real.exp ((2 * t * α₁) ^ 2 * B₂)) :=
      mul_le_mul hM1.2 hM2.2 (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (by positivity)
    refine (h1.trans h2).trans_eq ?_
    calc (2 * Real.exp ((2 * t * α₂) ^ 2 * B₁)) * (2 * Real.exp ((2 * t * α₁) ^ 2 * B₂))
        = 4 * (Real.exp ((2 * t * α₂) ^ 2 * B₁) * Real.exp ((2 * t * α₁) ^ 2 * B₂)) := by ring
      _ = 4 * Real.exp ((2 * t * α₂) ^ 2 * B₁ + (2 * t * α₁) ^ 2 * B₂) := by rw [← Real.exp_add]
      _ = 4 * Real.exp (4 * t ^ 2 * (α₂ ^ 2 * B₁ + α₁ ^ 2 * B₂)) := by congr 2; ring
      _ = 4 * Real.exp (4 * t ^ 2 * B) := by rw [hα_var]
  have hV_law := mainGaussDiff_hasLaw hCmin hC hr hnMin hn hM hm hvl hvu hX_indep hX_meas hN_indep
    hN_meas hN_law hk hj
  have hV_mgf := gaussianReal_abs_exp_moment_le hV_law (2 * t)
  have hV_bound : ∫ ω, Real.exp (2 * t * |V ω|) ∂P ≤ 4 * Real.exp (4 * t ^ 2 * B) := by
    have hB_nn : ((B.toNNReal : ℝ)) = B := Real.coe_toNNReal _ hB_pos.le
    have hexp_le : (2 * t) ^ 2 * B / 2 ≤ 4 * t ^ 2 * B := by nlinarith [sq_nonneg t, hB_pos]
    calc ∫ ω, Real.exp (2 * t * |V ω|) ∂P
        ≤ 2 * Real.exp ((2 * t) ^ 2 * (B.toNNReal : ℝ) / 2) := hV_mgf.2
      _ = 2 * Real.exp ((2 * t) ^ 2 * B / 2) := by rw [hB_nn]
      _ ≤ 4 * Real.exp (4 * t ^ 2 * B) := by
          have hre := Real.exp_le_exp.mpr hexp_le
          linarith [Real.exp_pos (4 * t ^ 2 * B)]
  let f : Ω → ℝ := fun ω ↦ Real.exp (t * |Ttilde ω|)
  let g : Ω → ℝ := fun ω ↦ Real.exp (t * |V ω|)
  have hf_sq : (fun ω ↦ f ω ^ 2) = fun ω ↦ Real.exp (2 * t * |Ttilde ω|) := by
    ext ω; dsimp only [f]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hg_sq : (fun ω ↦ g ω ^ 2) = fun ω ↦ Real.exp (2 * t * |V ω|) := by
    ext ω; dsimp only [g]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hV_m : Measurable V := measurable_mainGaussDiff hCmin hC hr hnMin hn hM hvl hvu
    hX_indep hX_meas hN_indep hN_meas hN_law hm
  have hf_m : AEStronglyMeasurable f P :=
    (Real.measurable_exp.comp (measurable_const.mul continuous_abs.measurable)
      |>.comp hT_m).aestronglyMeasurable
  have hg_m : AEStronglyMeasurable g P :=
    (Real.measurable_exp.comp (measurable_const.mul continuous_abs.measurable)
      |>.comp hV_m).aestronglyMeasurable
  let M₀ : ℝ := 4 * Real.exp (4 * t ^ 2 * B)
  have hM₀_pos : 0 < M₀ := by positivity
  have hcs := l2_am_gm_mul_bound hf_m hg_m (fun ω ↦ (Real.exp_pos _).le)
    (fun ω ↦ (Real.exp_pos _).le) hM₀_pos hM₀_pos (hf_sq ▸ hT_int) (hg_sq ▸ hV_mgf.1)
    (hf_sq ▸ hT_bound) (hg_sq ▸ hV_bound)
  have hS_pt : ∀ ω, Real.exp (t * |mainCoupledDiffErr P' P n M v X N m k j ω|) ≤ f ω * g ω :=
    fun ω ↦ by
      dsimp only [f, g]; rw [← Real.exp_add, mainCoupledDiffErr_def]
      refine Real.exp_le_exp.mpr ?_
      calc t * |Ttilde ω - V ω| ≤ t * (|Ttilde ω| + |V ω|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) ht.1
        _ = t * |Ttilde ω| + t * |V ω| := by ring
  have hS_m : Measurable (mainCoupledDiffErr P' P n M v X N m k j) :=
    measurable_mainCoupledDiffErr hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep
      hN_meas hN_law hm hk hj
  have hS_int : Integrable (fun ω ↦ Real.exp (t * |mainCoupledDiffErr P' P n M v X N m k j ω|))
      P :=
    hcs.1.mono' (by fun_prop) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hS_pt ω)
  refine ⟨hS_int, ?_⟩
  have hmono := integral_mono hS_int hcs.1 hS_pt
  have hM₀_sq : Real.sqrt M₀ * Real.sqrt M₀ = M₀ := Real.mul_self_sqrt hM₀_pos.le
  exact hmono.trans (hcs.2.trans_eq hM₀_sq)

end Helpers

/-! ### Zero-Mean Lemmas for Coupled Error Processes -/

section RootAndZeroMean

/-- First-moment integrability and zero mean for every coupled dyadic block
`mainCoupledBlock P' P n M v X N m k j`. -/
lemma mainCoupledBlock_integrable_and_integral_zero
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
    {Cmin Cmax r lam : ℝ} {n nMin M m k j : ℕ}
    {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r)
    (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
    (hvl : ∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i)
    (hvu : ∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax)
    (hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P')
    (hX_meas : ∀ i ∈ Finset.Icc 1 n, Measurable (X i))
    (hX_sak : ∀ i ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X i)) lam)
    (hN_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ N i.1) P)
    (hN_meas : ∀ i ∈ Finset.Icc 1 n, Measurable (N i))
    (hN_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (N i) (gaussianReal 0 (v i).toNNReal) P)
    (hm : m ≤ M) (hk : k ≤ m) (hj : j < 2 ^ k) :
    Integrable (mainCoupledBlock P' P n M v X N m k j) P ∧
      ∫ ω, mainCoupledBlock P' P n M v X N m k j ω ∂P = 0 := by
  have hCN := lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas
    hN_law hm
  have hv := mainLeafVar_pos hCmin hC hr hnMin hn hM hm hvl hvu
  have hc := mainLeafCard_pos hCmin hC hr hnMin hn hM hm hvl hvu
  have heq : mainCoupledBlock P' P n M v X N m k j =
      fun ω ↦ ∑ i ∈ dyadicBlockIdx n M m k j v, mainCoupledElem P' P n M v X N m i ω :=
    funext fun ω ↦ mainCoupledBlock_eq_sum_elems P' P hv hc X N hk hj ω
  rw [heq]
  have helem : ∀ i ∈ dyadicBlockIdx n M m k j v,
      Integrable (mainCoupledElem P' P n M v X N m i) P ∧
        ∫ ω, mainCoupledElem P' P n M v X N m i ω ∂P = 0 := fun i hi ↦ by
    have hi_J : i ∈ blockIndices n M m := dyadicBlockIdx_subset_blockIndices _ _ _ _ _ _ hi
    have hlaw := (hCN.2.2.2.1 i hi_J).2
    by_cases hodd : i ∈ blockOddIndices n M m
    · simp only [hodd, ↓reduceIte] at hlaw
      have hsak := hX_sak _ (mem_Icc_of_mem_blockIndices hi_J)
      refine ⟨(integrable_map_measure measurable_id.aestronglyMeasurable
        hlaw.aemeasurable).mp (hlaw.map_eq ▸ hsak.integrable_id), ?_⟩
      have hm_id : AEStronglyMeasurable (fun x : ℝ ↦ x)
          (P.map (mainCoupledElem P' P n M v X N m i)) :=
        measurable_id.aestronglyMeasurable
      calc ∫ ω, mainCoupledElem P' P n M v X N m i ω ∂P
          = ∫ x, x ∂(P.map (mainCoupledElem P' P n M v X N m i)) :=
            (integral_map hlaw.aemeasurable hm_id).symm
        _ = ∫ x, x ∂(P'.map (X (i * 2 ^ (M - m)))) := by rw [hlaw.map_eq]
        _ = 0 := hsak.integral_id
    · simp only [hodd, ↓reduceIte] at hlaw
      exact integrable_and_integral_eq_zero_of_hasLaw_gaussianReal hlaw
  refine ⟨integrable_finsetSum _ fun i hi ↦ (helem i hi).1, ?_⟩
  dsimp only
  rw [integral_finsetSum _ fun i hi ↦ (helem i hi).1]
  exact Finset.sum_eq_zero fun i hi ↦ (helem i hi).2

/-- First-moment integrability and zero mean for the root coupling error
`mainCoupledBlockErr P' P n M v X N m`. -/
theorem mainCoupledBlockErr_integral_zero
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
    {Cmin Cmax r lam : ℝ} {n nMin M m : ℕ}
    {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r)
    (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
    (hvl : ∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i)
    (hvu : ∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax)
    (hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P')
    (hX_meas : ∀ i ∈ Finset.Icc 1 n, Measurable (X i))
    (hX_sak : ∀ i ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X i)) lam)
    (hN_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ N i.1) P)
    (hN_meas : ∀ i ∈ Finset.Icc 1 n, Measurable (N i))
    (hN_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (N i) (gaussianReal 0 (v i).toNNReal) P)
    (hm : m ≤ M) :
    Integrable (mainCoupledBlockErr P' P n M v X N m) P ∧
      ∫ ω, mainCoupledBlockErr P' P n M v X N m ω ∂P = 0 := by
  have hY0 := mainCoupledBlock_integrable_and_integral_zero hCmin hC hr hnMin hn hM hvl hvu
    hX_indep hX_meas hX_sak hN_indep hN_meas hN_law hm (Nat.zero_le m) (j := 0) (by simp)
  have hW0_law := mainGaussBlock_hasLaw hCmin hC hr hnMin hn hM hm hvl hvu hX_indep hX_meas
    hN_indep hN_meas hN_law (Nat.zero_le m) (j := 0) (by simp)
  have hW0 := integrable_and_integral_eq_zero_of_hasLaw_gaussianReal hW0_law
  have heq : mainCoupledBlockErr P' P n M v X N m =
      fun ω ↦ mainCoupledBlock P' P n M v X N m 0 0 ω - mainGaussBlock P' P n M v X N m 0 0 ω :=
    funext fun ω ↦ mainCoupledBlockErr_def P' P n M v X N m ω
  rw [heq]
  refine ⟨hY0.1.sub hW0.1, ?_⟩
  rw [integral_sub hY0.1 hW0.1, hY0.2, hW0.2, sub_zero]

/-- First-moment integrability and zero mean for the dyadic difference coupling error
`mainCoupledDiffErr P' P n M v X N m k j`. -/
theorem mainCoupledDiffErr_integral_zero
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
    {Cmin Cmax r lam : ℝ} {n nMin M m k j : ℕ}
    {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r)
    (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
    (hvl : ∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i)
    (hvu : ∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax)
    (hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P')
    (hX_meas : ∀ i ∈ Finset.Icc 1 n, Measurable (X i))
    (hX_sak : ∀ i ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X i)) lam)
    (hN_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ N i.1) P)
    (hN_meas : ∀ i ∈ Finset.Icc 1 n, Measurable (N i))
    (hN_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (N i) (gaussianReal 0 (v i).toNNReal) P)
    (hm : m ≤ M) (hk : k < m) (hj : j < 2 ^ k) :
    Integrable (mainCoupledDiffErr P' P n M v X N m k j) P ∧
      ∫ ω, mainCoupledDiffErr P' P n M v X N m k j ω ∂P = 0 := by
  have hjL : 2 * j < 2 ^ (k + 1) := by rw [pow_succ']; omega
  have hjR : 2 * j + 1 < 2 ^ (k + 1) := by rw [pow_succ']; omega
  have hY1 := mainCoupledBlock_integrable_and_integral_zero hCmin hC hr hnMin hn hM hvl hvu
    hX_indep hX_meas hX_sak hN_indep hN_meas hN_law hm (Nat.succ_le_of_lt hk) hjL
  have hY2 := mainCoupledBlock_integrable_and_integral_zero hCmin hC hr hnMin hn hM hvl hvu
    hX_indep hX_meas hX_sak hN_indep hN_meas hN_law hm (Nat.succ_le_of_lt hk) hjR
  have hv := mainLeafVar_pos hCmin hC hr hnMin hn hM hm hvl hvu
  let α₁ : ℝ := dyadicAlphaLeft m (mainLeafVar n M m v) k j
  let α₂ : ℝ := dyadicAlphaRight m (mainLeafVar n M m v) k j
  have hT_eq : mainCoupledDiff P' P n M v X N m k j = fun ω ↦
      α₂ * mainCoupledBlock P' P n M v X N m (k + 1) (2 * j) ω -
        α₁ * mainCoupledBlock P' P n M v X N m (k + 1) (2 * j + 1) ω :=
    funext fun ω ↦ (mainCoupledBlock_children_weightedDiff P' P hv X N hk hj ω).symm
  have hT_int : Integrable (mainCoupledDiff P' P n M v X N m k j) P := by
    rw [hT_eq]; exact (hY1.1.const_mul α₂).sub (hY2.1.const_mul α₁)
  have hT_zero : ∫ ω, mainCoupledDiff P' P n M v X N m k j ω ∂P = 0 := by
    rw [hT_eq, integral_sub (hY1.1.const_mul α₂) (hY2.1.const_mul α₁),
      integral_const_mul, integral_const_mul, hY1.2, hY2.2, mul_zero, mul_zero, sub_zero]
  have hV_law := mainGaussDiff_hasLaw hCmin hC hr hnMin hn hM hm hvl hvu hX_indep hX_meas
    hN_indep hN_meas hN_law hk hj
  have hV := integrable_and_integral_eq_zero_of_hasLaw_gaussianReal hV_law
  have heq : mainCoupledDiffErr P' P n M v X N m k j = fun ω ↦
      mainCoupledDiff P' P n M v X N m k j ω - mainGaussDiff P' P n M v X N m k j ω :=
    funext fun ω ↦ mainCoupledDiffErr_def P' P n M v X N m k j ω
  rw [heq]
  refine ⟨hT_int.sub hV.1, ?_⟩
  rw [integral_sub hT_int hV.1, hT_zero, hV.2, sub_zero]

end RootAndZeroMean

/-! ### Uniform Subexponential Coupling Error Bounds (`L P2`, `L P3`, `lemma-basic`) -/

section SubexponentialBounds

/-- Uniform exponential moment bound for the dyadic difference coupling error `S̃_{k,j}^m`
over `m ≤ M`, `k < m`, `j < 2 ^ k`, and `r ≤ 1`. -/
theorem lemma_L_P2 :
    ∀ {Cmin Cmax lam : ℝ}, 0 < Cmin → Cmin ≤ Cmax → 0 < lam →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
          {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
          {n nMin M : ℕ} {r : ℝ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ},
          0 < r → r ≤ 1 → 2 * Cmax / Cmin < (nMin : ℝ) → nMin ≤ n →
          M = blockMaxLevel n nMin →
          (∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i) →
          (∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax) →
          (∀ i ∈ Finset.Icc 1 n, v i = ∫ ω', X i ω' ^ 2 ∂P') →
          iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P' →
          (∀ i ∈ Finset.Icc 1 n, Measurable (X i)) →
          (∀ i ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X i)) lam) →
          iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ N i.1) P →
          (∀ i ∈ Finset.Icc 1 n, Measurable (N i)) →
          (∀ i ∈ Finset.Icc 1 n, HasLaw (N i) (gaussianReal 0 (v i).toNNReal) P) →
          ∀ {m k j : ℕ}, m ≤ M → k < m → j < 2 ^ k →
            Integrable (fun ω ↦ Real.exp (c₁ * |mainCoupledDiffErr P' P n M v X N m k j ω|)) P ∧
              ∫ ω, Real.exp (c₁ * |mainCoupledDiffErr P' P n M v X N m k j ω|) ∂P ≤ c₂ := by
  intro Cmin Cmax lam hCmin hC hlam
  obtain ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, hB5⟩ := lemma_L_B5 hCmin hC hlam
  let ε : ℝ := min (1 : ℝ) b₂
  have hε : 0 < ε := lt_min one_pos hb₂
  obtain ⟨c_p1, hc_p1, hP1⟩ := lemma_L_P1 hCmin hC hlam hε
  obtain ⟨d₁, d₂, d₃, hd₁, hd₂, hd₃, hExp⟩ := exp_bound_diffErr_scaled hCmin hC hlam
  let lam' : ℝ := min lam (1 / (8 * Real.sqrt Cmax))
  have hsCmax_pos : 0 < Real.sqrt Cmax := Real.sqrt_pos.mpr (lt_of_lt_of_le hCmin hC)
  have hlam'_pos : 0 < lam' := lt_min hlam (div_pos one_pos (mul_pos (by norm_num) hsCmax_pos))
  let a₁ : ℝ := (1 / 4 : ℝ) * min (lam' / 3) (1 / 2)
  have ha₁_pos : 0 < a₁ := by positivity
  let t : ℝ := min (min (d₁ / 2) (Real.sqrt (c_p1 / (16 * d₃)))) (a₁ / b₁)
  have ht_pos : 0 < t := lt_min (lt_min (half_pos hd₁) (Real.sqrt_pos.mpr (by positivity)))
    (div_pos ha₁_pos hb₁)
  have ht_half : t ≤ d₁ / 2 := (min_le_left _ (a₁ / b₁)).trans (min_le_left (d₁ / 2) _)
  have ht_d1 : t ≤ d₁ := by linarith
  have ht2_d1 : 2 * t ≤ d₁ := by linarith
  have ht_b1 : t * b₁ ≤ a₁ :=
    (le_div_iff₀ hb₁).mp ((min_le_right _ _).trans (by rfl))
  have ht_sq : 2 * d₃ * t ^ 2 ≤ c_p1 / 8 := by
    have ht_r : t ≤ Real.sqrt (c_p1 / (16 * d₃)) :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hsq : t ^ 2 ≤ c_p1 / (16 * d₃) :=
      (pow_le_pow_left₀ ht_pos.le ht_r 2).trans (Real.sq_sqrt (by positivity)).le
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * d₃)
    refine hmul.trans_eq ?_
    field_simp [hd₃.ne']
    ring
  let c₂ : ℝ := max (d₂ * Real.exp (4 * d₃ * t ^ 2 * b₃))
    (2 * Real.sqrt d₂ + Real.exp a₁ * (1 + 2 / a₁) ^ 2)
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨t, c₂, ht_pos, hc₂_pos, ?_⟩
  intro Ω Ω' _ _ P' _ P _ n nMin M r v X N hr hr1 hnMin hn hM hvl hvu hv_eq
    hX_indep hX_meas hX_sak hN_indep hN_meas hN_law m k j hm hk hj
  have hjL : 2 * j < 2 ^ (k + 1) := by rw [pow_succ']; omega
  have hjR : 2 * j + 1 < 2 ^ (k + 1) := by rw [pow_succ']; omega
  set B : ℝ := blockVarSum n M m k j v
  set B₁ : ℝ := blockVarSum n M m (k + 1) (2 * j) v
  set B₂ : ℝ := blockVarSum n M m (k + 1) (2 * j + 1) v
  have hvl' : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m)) :=
    fun _ hi ↦ hvl _ (mem_Icc_of_mem_blockIndices hi)
  have hvu' : ∀ i ∈ blockIndices n M m, v (i * 2 ^ (M - m)) ≤ r ^ 2 * Cmax :=
    fun _ hi ↦ hvu _ (mem_Icc_of_mem_blockIndices hi)
  have hB_split : B = B₁ + B₂ := blockVarSum_split n M m k j v
  have hB_pos_ch := blockVarSum_children_pos hCmin hC hr hnMin hn hM hm hk hj hvl' hvu'
  have hB₁_pos : 0 < B₁ := hB_pos_ch.1
  have hB₂_pos : 0 < B₂ := hB_pos_ch.2
  have hB_pos : 0 < B := hB_split ▸ add_pos hB₁_pos hB₂_pos
  have hratio := prop_P_B2 hCmin hC hr hnMin hn hM hm hk hj hvl' hvu'
  have hB₁_le_3B₂ : B₁ ≤ 3 * B₂ := (div_le_iff₀ hB₂_pos).mp hratio.2
  have hB₂_le_3B₁ : B₂ ≤ 3 * B₁ := by have := (le_div_iff₀ hB₂_pos).mp hratio.1; linarith
  have hS_t := hExp hr hr1 hnMin hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak hN_indep hN_meas
    hN_law hm hk hj ⟨ht_pos.le, ht_d1⟩
  refine ⟨hS_t.1, ?_⟩
  by_cases hsmall : B₁ < b₃ ∨ B₂ < b₃
  · have hB_lt : B < 4 * b₃ := by
      rcases hsmall with h1 | h2 <;> [linarith; linarith]
    have hexp_le : d₃ * t ^ 2 * B ≤ 4 * d₃ * t ^ 2 * b₃ := by
      have hnn : 0 ≤ d₃ * t ^ 2 := by positivity
      calc d₃ * t ^ 2 * B ≤ d₃ * t ^ 2 * (4 * b₃) := mul_le_mul_of_nonneg_left hB_lt.le hnn
        _ = 4 * d₃ * t ^ 2 * b₃ := by ring
    exact hS_t.2.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le)
      hd₂.le).trans (le_max_left _ _))
  · push Not at hsmall
    rcases hsmall with ⟨hb₃_1, hb₃_2⟩
    let Y₁ := mainCoupledBlock P' P n M v X N m (k + 1) (2 * j)
    let Y₂ := mainCoupledBlock P' P n M v X N m (k + 1) (2 * j + 1)
    let f : Ω → ℝ := fun ω ↦ Real.exp (t * |mainCoupledDiffErr P' P n M v X N m k j ω|)
    let G : Set Ω := {ω | |Y₁ ω| ≤ ε * B₁ ∧ |Y₂ ω| ≤ ε * B₂}
    have hY₁_m : Measurable Y₁ := measurable_mainCoupledBlock hCmin hC hr hnMin hn hM hvl hvu
      hX_indep hX_meas hN_indep hN_meas hN_law hm (Nat.succ_le_of_lt hk)
    have hY₂_m : Measurable Y₂ := measurable_mainCoupledBlock hCmin hC hr hnMin hn hM hvl hvu
      hX_indep hX_meas hN_indep hN_meas hN_law hm (Nat.succ_le_of_lt hk)
    have hG_meas : MeasurableSet G :=
      (measurableSet_le (continuous_abs.measurable.comp hY₁_m) measurable_const).inter
        (measurableSet_le (continuous_abs.measurable.comp hY₂_m) measurable_const)
    have hS_2t := hExp hr hr1 hnMin hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak hN_indep
      hN_meas hN_law hm hk hj ⟨by linarith, ht2_d1⟩
    have hQ1 : ∫ ω in Gᶜ, f ω ∂P ≤ 2 * Real.sqrt d₂ := by
      by_cases hGc0 : P.real Gᶜ = 0
      · have hP0 : P Gᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top P _)).mp hGc0
        rw [Measure.restrict_eq_zero.mpr hP0, integral_zero_measure]
        positivity
      · have hGc_pos : 0 < P.real Gᶜ :=
          lt_of_le_of_ne measureReal_nonneg (Ne.symm hGc0)
        have hsub : Gᶜ ⊆ {ω | ε * B₁ < |Y₁ ω|} ∪ {ω | ε * B₂ < |Y₂ ω|} := fun ω hω ↦ by
          simp only [G, mem_compl_iff, mem_ofPred_eq, not_and_or, not_le, mem_union] at hω ⊢
          exact hω
        have hP1_1 := hP1 hr hr1 hnMin hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak hN_indep
          hN_meas hN_law hm (Nat.succ_le_of_lt hk) hjL
        have hP1_2 := hP1 hr hr1 hnMin hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak hN_indep
          hN_meas hN_law hm (Nat.succ_le_of_lt hk) hjR
        have hB4_1 : B / 4 ≤ B₁ := by linarith
        have hB4_2 : B / 4 ≤ B₂ := by linarith
        have hexp1 : Real.exp (-c_p1 * B₁) ≤ Real.exp (-(c_p1 / 4) * B) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hexp2 : Real.exp (-c_p1 * B₂) ≤ Real.exp (-(c_p1 / 4) * B) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hGc_le : P.real Gᶜ ≤ 4 * Real.exp (-(c_p1 / 4) * B) := calc
          P.real Gᶜ ≤ P.real ({ω | ε * B₁ < |Y₁ ω|} ∪ {ω | ε * B₂ < |Y₂ ω|}) :=
              measureReal_mono hsub
          _ ≤ P.real {ω | ε * B₁ < |Y₁ ω|} + P.real {ω | ε * B₂ < |Y₂ ω|} :=
              measureReal_union_le _ _
          _ ≤ 2 * Real.exp (-c_p1 * B₁) + 2 * Real.exp (-c_p1 * B₂) := add_le_add hP1_1 hP1_2
          _ ≤ 2 * Real.exp (-(c_p1 / 4) * B) + 2 * Real.exp (-(c_p1 / 4) * B) := by gcongr
          _ = 4 * Real.exp (-(c_p1 / 4) * B) := by ring
        have hS_m : Measurable (mainCoupledDiffErr P' P n M v X N m k j) :=
          measurable_mainCoupledDiffErr hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas
            hN_indep hN_meas hN_law hm hk hj
        have hf_m : AEStronglyMeasurable f (P.restrict Gᶜ) :=
          (Real.measurable_exp.comp (measurable_const.mul continuous_abs.measurable)
            |>.comp hS_m).aestronglyMeasurable
        have hf_sq : (fun ω ↦ f ω ^ 2) =
            fun ω ↦ Real.exp (2 * t * |mainCoupledDiffErr P' P n M v X N m k j ω|) := by
          ext ω; dsimp only [f]; rw [← Real.exp_nat_mul]; congr 1; ring
        have hf_sq_int : Integrable (fun ω ↦ f ω ^ 2) P := hf_sq ▸ hS_2t.1
        let M₁ : ℝ := d₂ * Real.exp (4 * d₃ * t ^ 2 * B)
        have hM₁_pos : 0 < M₁ := by positivity
        have hf_bd : ∫ ω in Gᶜ, f ω ^ 2 ∂P ≤ M₁ := by
          refine (setIntegral_le_integral hf_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)).trans ?_
          rw [hf_sq]
          refine hS_2t.2.trans_eq ?_
          dsimp only [M₁, B]; congr 2; ring
        have hg_int : Integrable (fun _ : Ω ↦ (1 : ℝ) ^ 2) (P.restrict Gᶜ) :=
          integrable_const ((1 : ℝ) ^ 2)
        have hg_bd : ∫ _ in Gᶜ, (1 : ℝ) ^ 2 ∂P ≤ P.real Gᶜ := by
          simp only [one_pow, setIntegral_const, smul_eq_mul, mul_one, le_refl]
        have hcs := l2_am_gm_mul_bound hf_m aestronglyMeasurable_const
          (fun ω ↦ (Real.exp_pos _).le) (fun _ ↦ zero_le_one) hM₁_pos hGc_pos
          hf_sq_int.restrict hg_int hf_bd hg_bd
        have hcs' : ∫ ω in Gᶜ, f ω ∂P ≤ Real.sqrt M₁ * Real.sqrt (P.real Gᶜ) := by
          simpa only [mul_one] using hcs.2
        have hsM₁ : Real.sqrt M₁ = Real.sqrt d₂ * Real.exp (2 * d₃ * t ^ 2 * B) := by
          dsimp only [M₁]
          rw [Real.sqrt_mul hd₂.le,
            show Real.exp (4 * d₃ * t ^ 2 * B) = (Real.exp (2 * d₃ * t ^ 2 * B)) ^ 2 by
              rw [← Real.exp_nat_mul]; congr 1; ring,
            Real.sqrt_sq (Real.exp_pos _).le]
        have hsGc : Real.sqrt (P.real Gᶜ) ≤ 2 * Real.exp (-(c_p1 / 8) * B) := by
          have h4 : 4 * Real.exp (-(c_p1 / 4) * B) =
              (2 * Real.exp (-(c_p1 / 8) * B)) ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
          calc Real.sqrt (P.real Gᶜ) ≤ Real.sqrt (4 * Real.exp (-(c_p1 / 4) * B)) :=
                Real.sqrt_le_sqrt hGc_le
            _ = 2 * Real.exp (-(c_p1 / 8) * B) := by rw [h4, Real.sqrt_sq (by positivity)]
        have hexp_mul : Real.exp (2 * d₃ * t ^ 2 * B) * Real.exp (-(c_p1 / 8) * B) ≤ 1 := by
          rw [← Real.exp_add, Real.exp_le_one_iff,
            show 2 * d₃ * t ^ 2 * B + -(c_p1 / 8) * B = (2 * d₃ * t ^ 2 - c_p1 / 8) * B by ring]
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht_sq) hB_pos.le
        calc ∫ ω in Gᶜ, f ω ∂P
            ≤ Real.sqrt M₁ * Real.sqrt (P.real Gᶜ) := hcs'
          _ ≤ (Real.sqrt d₂ * Real.exp (2 * d₃ * t ^ 2 * B)) *
                (2 * Real.exp (-(c_p1 / 8) * B)) := by
              rw [hsM₁]
              exact mul_le_mul_of_nonneg_left hsGc (by positivity)
          _ = 2 * Real.sqrt d₂ *
                (Real.exp (2 * d₃ * t ^ 2 * B) * Real.exp (-(c_p1 / 8) * B)) := by ring
          _ ≤ 2 * Real.sqrt d₂ * 1 :=
              mul_le_mul_of_nonneg_left hexp_mul (by positivity)
          _ = 2 * Real.sqrt d₂ := mul_one _
    let φ₁ : ℝ → ℝ := fun y ↦ Real.exp (a₁ * ((if |y| ≤ B₁ then y else 0) ^ 2 / B₁))
    let φ₂ : ℝ → ℝ := fun y ↦ Real.exp (a₁ * ((if |y| ≤ B₂ then y else 0) ^ 2 / B₂))
    have hφ₁_m : Measurable φ₁ := Real.measurable_exp.comp (measurable_const.mul
      (((Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_id measurable_const).pow_const 2).div_const B₁))
    have hφ₂_m : Measurable φ₂ := Real.measurable_exp.comp (measurable_const.mul
      (((Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_id measurable_const).pow_const 2).div_const B₂))
    have hT1 := mainCoupledBlock_truncSq_exp_moment_le hCmin hC hr hr1 hlam hnMin hn hM hm
      (Nat.succ_le_of_lt hk) hjL hvl hvu hv_eq hX_indep hX_meas hX_sak hN_indep hN_meas hN_law
    have hT2 := mainCoupledBlock_truncSq_exp_moment_le hCmin hC hr hr1 hlam hnMin hn hM hm
      (Nat.succ_le_of_lt hk) hjR hvl hvu hv_eq hX_indep hX_meas hX_sak hN_indep hN_meas hN_law
    dsimp only at hT1 hT2
    have hind_Y : IndepFun Y₁ Y₂ P :=
      (mainCoupledBlock_iIndepFun hCmin hC hr hnMin hn hM hm hvl hvu hX_indep hX_meas hN_indep
        hN_meas hN_law (Nat.succ_le_of_lt hk)).indepFun
        (Fin.ne_of_val_ne (by dsimp; omega) :
          (⟨2 * j, hjL⟩ : Fin (2 ^ (k + 1))) ≠ ⟨2 * j + 1, hjR⟩)
    have hind_φ : IndepFun (fun ω ↦ φ₁ (Y₁ ω)) (fun ω ↦ φ₂ (Y₂ ω)) P :=
      hind_Y.comp hφ₁_m hφ₂_m
    have hprod_int : Integrable (fun ω ↦ φ₁ (Y₁ ω) * φ₂ (Y₂ ω)) P :=
      hind_φ.integrable_mul hT1.1 hT2.1
    have hae_B5 := hB5 hr hr1 hnMin hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak hN_indep
      hN_meas hN_law hm hk hj
    have hpt_ae : G.indicator f ≤ᵐ[P] fun ω ↦ Real.exp (t * b₁) * (φ₁ (Y₁ ω) * φ₂ (Y₂ ω)) := by
      filter_upwards [hae_B5] with ω hω
      by_cases hG : ω ∈ G
      · rw [Set.indicator_of_mem hG]
        have hY1_le : |Y₁ ω| ≤ b₂ * B₁ := hG.1.trans (mul_le_mul_of_nonneg_right
          (min_le_right _ _) hB₁_pos.le)
        have hY2_le : |Y₂ ω| ≤ b₂ * B₂ := hG.2.trans (mul_le_mul_of_nonneg_right
          (min_le_right _ _) hB₂_pos.le)
        have hY1_B : |Y₁ ω| ≤ B₁ := hG.1.trans (by
          calc ε * B₁ ≤ 1 * B₁ := mul_le_mul_of_nonneg_right (min_le_left _ _) hB₁_pos.le
            _ = B₁ := one_mul B₁)
        have hY2_B : |Y₂ ω| ≤ B₂ := hG.2.trans (by
          calc ε * B₂ ≤ 1 * B₂ := mul_le_mul_of_nonneg_right (min_le_left _ _) hB₂_pos.le
            _ = B₂ := one_mul B₂)
        have hdev := hω hY1_le hY2_le hb₃_1 hb₃_2
        have h1_star : (if |Y₁ ω| ≤ B₁ then Y₁ ω else 0) = Y₁ ω :=
          ite_eq_left_iff.mpr fun h ↦ absurd hY1_B h
        have h2_star : (if |Y₂ ω| ≤ B₂ then Y₂ ω else 0) = Y₂ ω :=
          ite_eq_left_iff.mpr fun h ↦ absurd hY2_B h
        dsimp only [f, φ₁, φ₂]
        rw [h1_star, h2_star, ← Real.exp_add, ← Real.exp_add, mainCoupledDiffErr_def]
        refine Real.exp_le_exp.mpr ?_
        have hq1_nn : 0 ≤ Y₁ ω ^ 2 / B₁ := div_nonneg (sq_nonneg _) hB₁_pos.le
        have hq2_nn : 0 ≤ Y₂ ω ^ 2 / B₂ := div_nonneg (sq_nonneg _) hB₂_pos.le
        calc t * |mainCoupledDiff P' P n M v X N m k j ω -
              mainGaussDiff P' P n M v X N m k j ω|
            ≤ t * (b₁ * (1 + Y₁ ω ^ 2 / B₁ + Y₂ ω ^ 2 / B₂)) :=
              mul_le_mul_of_nonneg_left hdev ht_pos.le
          _ = t * b₁ + (t * b₁) * (Y₁ ω ^ 2 / B₁) + (t * b₁) * (Y₂ ω ^ 2 / B₂) := by ring
          _ ≤ t * b₁ + a₁ * (Y₁ ω ^ 2 / B₁) + a₁ * (Y₂ ω ^ 2 / B₂) := by gcongr
          _ = t * b₁ + (a₁ * (Y₁ ω ^ 2 / B₁) + a₁ * (Y₂ ω ^ 2 / B₂)) := by ring
      · rw [Set.indicator_of_notMem hG]
        positivity
    have hQ2 : ∫ ω in G, f ω ∂P ≤ Real.exp a₁ * (1 + 2 / a₁) ^ 2 := by
      rw [← integral_indicator hG_meas]
      have hmono := integral_mono_ae (hS_t.1.indicator hG_meas) (hprod_int.const_mul _) hpt_ae
      rw [integral_const_mul] at hmono
      have hmul := hind_φ.integral_fun_mul_eq_mul_integral hT1.1.aestronglyMeasurable
        hT2.1.aestronglyMeasurable
      change ∫ ω, φ₁ (Y₁ ω) * φ₂ (Y₂ ω) ∂P =
        (∫ ω, φ₁ (Y₁ ω) ∂P) * ∫ ω, φ₂ (Y₂ ω) ∂P at hmul
      rw [hmul] at hmono
      have hprod_bd : (∫ ω, φ₁ (Y₁ ω) ∂P) * (∫ ω, φ₂ (Y₂ ω) ∂P) ≤ (1 + 2 / a₁) ^ 2 := by
        calc (∫ ω, φ₁ (Y₁ ω) ∂P) * (∫ ω, φ₂ (Y₂ ω) ∂P)
            ≤ (1 + 2 / a₁) * (1 + 2 / a₁) :=
              mul_le_mul hT1.2 hT2.2 (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (by positivity)
          _ = (1 + 2 / a₁) ^ 2 := (sq _).symm
      have hexp_tb : Real.exp (t * b₁) ≤ Real.exp a₁ := Real.exp_le_exp.mpr ht_b1
      exact hmono.trans (mul_le_mul hexp_tb hprod_bd (by positivity) (Real.exp_pos _).le)
    rw [← integral_add_compl hG_meas hS_t.1]
    exact (add_le_add hQ2 hQ1).trans (by
      calc Real.exp a₁ * (1 + 2 / a₁) ^ 2 + 2 * Real.sqrt d₂
          = 2 * Real.sqrt d₂ + Real.exp a₁ * (1 + 2 / a₁) ^ 2 := add_comm _ _
        _ ≤ c₂ := le_max_right _ _)

/-- Uniform exponential moment bound for the root coupling error `S̃_0^m` over `m ≤ M` and
`r ≤ 1`. -/
theorem lemma_L_P3 :
    ∀ {Cmin Cmax lam : ℝ}, 0 < Cmin → Cmin ≤ Cmax → 0 < lam →
      ∀ {nMin : ℕ}, 2 * Cmax / Cmin < (nMin : ℝ) →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
          {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
          {n M : ℕ} {r : ℝ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ},
          0 < r → r ≤ 1 → nMin ≤ n → M = blockMaxLevel n nMin →
          (∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i) →
          (∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax) →
          (∀ i ∈ Finset.Icc 1 n, v i = ∫ ω', X i ω' ^ 2 ∂P') →
          iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P' →
          (∀ i ∈ Finset.Icc 1 n, Measurable (X i)) →
          (∀ i ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X i)) lam) →
          iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ N i.1) P →
          (∀ i ∈ Finset.Icc 1 n, Measurable (N i)) →
          (∀ i ∈ Finset.Icc 1 n, HasLaw (N i) (gaussianReal 0 (v i).toNNReal) P) →
          ∀ {m : ℕ}, m ≤ M →
            Integrable (fun ω ↦ Real.exp (c₁ * |mainCoupledBlockErr P' P n M v X N m ω|)) P ∧
              ∫ ω, Real.exp (c₁ * |mainCoupledBlockErr P' P n M v X N m ω|) ∂P ≤ c₂ := by
  intro Cmin Cmax lam hCmin hC hlam nMin hnMin
  obtain ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, hB4⟩ := lemma_L_B4 hCmin hC hlam hnMin
  let ε : ℝ := min (1 : ℝ) b₂
  have hε : 0 < ε := lt_min one_pos hb₂
  obtain ⟨c_p1, hc_p1, hP1⟩ := lemma_L_P1 hCmin hC hlam hε
  obtain ⟨d₁, d₂, d₃, hd₁, hd₂, hd₃, hExp⟩ := exp_bound_blockErr_scaled hCmin hC hlam
  let lam' : ℝ := min lam (1 / (8 * Real.sqrt Cmax))
  have hsCmax_pos : 0 < Real.sqrt Cmax := Real.sqrt_pos.mpr (lt_of_lt_of_le hCmin hC)
  have hlam'_pos : 0 < lam' := lt_min hlam (div_pos one_pos (mul_pos (by norm_num) hsCmax_pos))
  let a₁ : ℝ := (1 / 4 : ℝ) * min (lam' / 3) (1 / 2)
  have ha₁_pos : 0 < a₁ := by positivity
  let t : ℝ := min (min (d₁ / 2) (Real.sqrt (c_p1 / (4 * d₃)))) (a₁ / b₁)
  have ht_pos : 0 < t := lt_min (lt_min (half_pos hd₁) (Real.sqrt_pos.mpr (by positivity)))
    (div_pos ha₁_pos hb₁)
  have ht_half : t ≤ d₁ / 2 := (min_le_left _ (a₁ / b₁)).trans (min_le_left (d₁ / 2) _)
  have ht_d1 : t ≤ d₁ := by linarith
  have ht2_d1 : 2 * t ≤ d₁ := by linarith
  have ht_b1 : t * b₁ ≤ a₁ :=
    (le_div_iff₀ hb₁).mp ((min_le_right _ _).trans (by rfl))
  have ht_sq : 2 * d₃ * t ^ 2 ≤ c_p1 / 2 := by
    have ht_r : t ≤ Real.sqrt (c_p1 / (4 * d₃)) := (min_le_left _ _).trans (min_le_right _ _)
    have hsq : t ^ 2 ≤ c_p1 / (4 * d₃) :=
      (pow_le_pow_left₀ ht_pos.le ht_r 2).trans (Real.sq_sqrt (by positivity)).le
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * d₃)
    refine hmul.trans_eq ?_
    field_simp [hd₃.ne']
    ring
  let c₂ : ℝ := max (d₂ * Real.exp (d₃ * t ^ 2 * b₃))
    (Real.sqrt 2 * Real.sqrt d₂ + Real.exp a₁ * (1 + 2 / a₁))
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨t, c₂, ht_pos, hc₂_pos, ?_⟩
  intro Ω Ω' _ _ P' _ P _ n M r v X N hr hr1 hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak
    hN_indep hN_meas hN_law m hm
  set B : ℝ := blockVarSum n M m 0 0 v
  have hB_pos : 0 < B := blockVarSum_pos hCmin hC hr hnMin hn hM hm (Nat.zero_le m) (by simp)
    (fun _ hi ↦ hvl _ (mem_Icc_of_mem_blockIndices hi))
    (fun _ hi ↦ hvu _ (mem_Icc_of_mem_blockIndices hi))
  have hS_t := hExp hr hr1 hnMin hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak hN_indep hN_meas
    hN_law hm ⟨ht_pos.le, ht_d1⟩
  refine ⟨hS_t.1, ?_⟩
  by_cases hsmall : B < b₃
  · have hexp_le : d₃ * t ^ 2 * B ≤ d₃ * t ^ 2 * b₃ :=
      mul_le_mul_of_nonneg_left hsmall.le (by positivity)
    exact hS_t.2.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le)
      hd₂.le).trans (le_max_left _ _))
  · push Not at hsmall
    let Y0 := mainCoupledBlock P' P n M v X N m 0 0
    let f : Ω → ℝ := fun ω ↦ Real.exp (t * |mainCoupledBlockErr P' P n M v X N m ω|)
    let G : Set Ω := {ω | |Y0 ω| ≤ ε * B}
    have hY0_m : Measurable Y0 := measurable_mainCoupledBlock hCmin hC hr hnMin hn hM hvl hvu
      hX_indep hX_meas hN_indep hN_meas hN_law hm (Nat.zero_le m)
    have hG_meas : MeasurableSet G :=
      measurableSet_le (continuous_abs.measurable.comp hY0_m) measurable_const
    have hS_2t := hExp hr hr1 hnMin hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak hN_indep
      hN_meas hN_law hm ⟨by linarith, ht2_d1⟩
    have hQ1 : ∫ ω in Gᶜ, f ω ∂P ≤ Real.sqrt 2 * Real.sqrt d₂ := by
      by_cases hGc0 : P.real Gᶜ = 0
      · have hP0 : P Gᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top P _)).mp hGc0
        rw [Measure.restrict_eq_zero.mpr hP0, integral_zero_measure]
        positivity
      · have hGc_pos : 0 < P.real Gᶜ :=
          lt_of_le_of_ne measureReal_nonneg (Ne.symm hGc0)
        have hGc_eq : Gᶜ = {ω | ε * B < |Y0 ω|} := by
          ext ω; simp only [G, mem_compl_iff, mem_ofPred_eq, not_le]
        have hP1_0 := hP1 hr hr1 hnMin hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak hN_indep
          hN_meas hN_law hm (Nat.zero_le m) (by simp : 0 < 2 ^ 0)
        rw [← hGc_eq] at hP1_0
        have hS_m : Measurable (mainCoupledBlockErr P' P n M v X N m) :=
          measurable_mainCoupledBlockErr hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas
            hN_indep hN_meas hN_law hm
        have hf_m : AEStronglyMeasurable f (P.restrict Gᶜ) :=
          (Real.measurable_exp.comp (measurable_const.mul continuous_abs.measurable)
            |>.comp hS_m).aestronglyMeasurable
        have hf_sq : (fun ω ↦ f ω ^ 2) =
            fun ω ↦ Real.exp (2 * t * |mainCoupledBlockErr P' P n M v X N m ω|) := by
          ext ω; dsimp only [f]; rw [← Real.exp_nat_mul]; congr 1; ring
        have hf_sq_int : Integrable (fun ω ↦ f ω ^ 2) P := hf_sq ▸ hS_2t.1
        let M₁ : ℝ := d₂ * Real.exp (4 * d₃ * t ^ 2 * B)
        have hM₁_pos : 0 < M₁ := by positivity
        have hf_bd : ∫ ω in Gᶜ, f ω ^ 2 ∂P ≤ M₁ := by
          refine (setIntegral_le_integral hf_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)).trans ?_
          rw [hf_sq]
          refine hS_2t.2.trans_eq ?_
          dsimp only [M₁, B]; congr 2; ring
        have hg_int : Integrable (fun _ : Ω ↦ (1 : ℝ) ^ 2) (P.restrict Gᶜ) :=
          integrable_const ((1 : ℝ) ^ 2)
        have hg_bd : ∫ _ in Gᶜ, (1 : ℝ) ^ 2 ∂P ≤ P.real Gᶜ := by
          simp only [one_pow, setIntegral_const, smul_eq_mul, mul_one, le_refl]
        have hcs := l2_am_gm_mul_bound hf_m aestronglyMeasurable_const
          (fun ω ↦ (Real.exp_pos _).le) (fun _ ↦ zero_le_one) hM₁_pos hGc_pos
          hf_sq_int.restrict hg_int hf_bd hg_bd
        have hcs' : ∫ ω in Gᶜ, f ω ∂P ≤ Real.sqrt M₁ * Real.sqrt (P.real Gᶜ) := by
          simpa only [mul_one] using hcs.2
        have hsM₁ : Real.sqrt M₁ = Real.sqrt d₂ * Real.exp (2 * d₃ * t ^ 2 * B) := by
          dsimp only [M₁]
          rw [Real.sqrt_mul hd₂.le,
            show Real.exp (4 * d₃ * t ^ 2 * B) = (Real.exp (2 * d₃ * t ^ 2 * B)) ^ 2 by
              rw [← Real.exp_nat_mul]; congr 1; ring,
            Real.sqrt_sq (Real.exp_pos _).le]
        have hsGc : Real.sqrt (P.real Gᶜ) ≤ Real.sqrt 2 * Real.exp (-(c_p1 / 2) * B) := by
          have h2 : 2 * Real.exp (-c_p1 * B) =
              (Real.sqrt 2 * Real.exp (-(c_p1 / 2) * B)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]
            congr 2; ring
          calc Real.sqrt (P.real Gᶜ) ≤ Real.sqrt (2 * Real.exp (-c_p1 * B)) :=
                Real.sqrt_le_sqrt hP1_0
            _ = Real.sqrt 2 * Real.exp (-(c_p1 / 2) * B) := by
                rw [h2, Real.sqrt_sq (by positivity)]
        have hexp_mul : Real.exp (2 * d₃ * t ^ 2 * B) * Real.exp (-(c_p1 / 2) * B) ≤ 1 := by
          rw [← Real.exp_add, Real.exp_le_one_iff,
            show 2 * d₃ * t ^ 2 * B + -(c_p1 / 2) * B = (2 * d₃ * t ^ 2 - c_p1 / 2) * B by ring]
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht_sq) hB_pos.le
        calc ∫ ω in Gᶜ, f ω ∂P
            ≤ Real.sqrt M₁ * Real.sqrt (P.real Gᶜ) := hcs'
          _ ≤ (Real.sqrt d₂ * Real.exp (2 * d₃ * t ^ 2 * B)) *
                (Real.sqrt 2 * Real.exp (-(c_p1 / 2) * B)) := by
              rw [hsM₁]
              exact mul_le_mul_of_nonneg_left hsGc (by positivity)
          _ = Real.sqrt 2 * Real.sqrt d₂ *
                (Real.exp (2 * d₃ * t ^ 2 * B) * Real.exp (-(c_p1 / 2) * B)) := by ring
          _ ≤ Real.sqrt 2 * Real.sqrt d₂ * 1 :=
              mul_le_mul_of_nonneg_left hexp_mul (by positivity)
          _ = Real.sqrt 2 * Real.sqrt d₂ := mul_one _
    let φ₀ : ℝ → ℝ := fun y ↦ Real.exp (a₁ * ((if |y| ≤ B then y else 0) ^ 2 / B))
    have hT0 := mainCoupledBlock_truncSq_exp_moment_le hCmin hC hr hr1 hlam hnMin hn hM hm
      (Nat.zero_le m) (j := 0) (by simp) hvl hvu hv_eq hX_indep hX_meas hX_sak hN_indep
      hN_meas hN_law
    dsimp only at hT0
    have hpt_ae : G.indicator f ≤ᵐ[P] fun ω ↦ Real.exp (t * b₁) * φ₀ (Y0 ω) :=
      ae_of_all P fun ω ↦ by
        by_cases hG : ω ∈ G
        · rw [Set.indicator_of_mem hG]
          have hY0_le : |Y0 ω| ≤ b₂ * B := hG.trans (mul_le_mul_of_nonneg_right
            (min_le_right _ _) hB_pos.le)
          have hY0_B : |Y0 ω| ≤ B := hG.trans (by
            calc ε * B ≤ 1 * B := mul_le_mul_of_nonneg_right (min_le_left _ _) hB_pos.le
              _ = B := one_mul B)
          have hdev := hB4 hr hr1 hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak hN_indep hN_meas
            hN_law hm ω hY0_le hsmall
          have h0_star : (if |Y0 ω| ≤ B then Y0 ω else 0) = Y0 ω :=
            ite_eq_left_iff.mpr fun h ↦ absurd hY0_B h
          dsimp only [f, φ₀]
          rw [h0_star, ← Real.exp_add, mainCoupledBlockErr_def]
          refine Real.exp_le_exp.mpr ?_
          have hq0_nn : 0 ≤ Y0 ω ^ 2 / B := div_nonneg (sq_nonneg _) hB_pos.le
          calc t * |Y0 ω - mainGaussBlock P' P n M v X N m 0 0 ω|
              ≤ t * (b₁ * (1 + Y0 ω ^ 2 / B)) := mul_le_mul_of_nonneg_left hdev ht_pos.le
            _ = t * b₁ + (t * b₁) * (Y0 ω ^ 2 / B) := by ring
            _ ≤ t * b₁ + a₁ * (Y0 ω ^ 2 / B) := by gcongr
        · rw [Set.indicator_of_notMem hG]
          positivity
    have hQ2 : ∫ ω in G, f ω ∂P ≤ Real.exp a₁ * (1 + 2 / a₁) := by
      rw [← integral_indicator hG_meas]
      have hmono := integral_mono_ae (hS_t.1.indicator hG_meas) (hT0.1.const_mul _) hpt_ae
      rw [integral_const_mul] at hmono
      have hexp_tb : Real.exp (t * b₁) ≤ Real.exp a₁ := Real.exp_le_exp.mpr ht_b1
      exact hmono.trans (mul_le_mul hexp_tb hT0.2 (by positivity) (Real.exp_pos _).le)
    rw [← integral_add_compl hG_meas hS_t.1]
    exact (add_le_add hQ2 hQ1).trans (by
      calc Real.exp a₁ * (1 + 2 / a₁) + Real.sqrt 2 * Real.sqrt d₂
          = Real.sqrt 2 * Real.sqrt d₂ + Real.exp a₁ * (1 + 2 / a₁) := add_comm _ _
        _ ≤ c₂ := le_max_right _ _)

/-- **Lemma exp-bound**: uniform sub-Gaussian exponential moment bound
`E exp(t |S̃_{k,j}^m|) ≤ c₂ * exp(t^2 * B_{k,j}^m)` for `t ∈ [0, c₁]`, `k < m ≤ M`,
`j < 2 ^ k`, and `r ≤ 1`. -/
theorem lemma_exp_bound {Cmin Cmax lam : ℝ} (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax)
    (hlam : 0 < lam) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
        {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
        {n nMin M : ℕ} {r : ℝ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ},
        0 < r → r ≤ 1 → 2 * Cmax / Cmin < (nMin : ℝ) → nMin ≤ n → M = blockMaxLevel n nMin →
        (∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i) →
        (∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax) →
        (∀ i ∈ Finset.Icc 1 n, v i = ∫ ω', X i ω' ^ 2 ∂P') →
        iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ X k.1) P' →
        (∀ k ∈ Finset.Icc 1 n, Measurable (X k)) →
        (∀ i ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X i)) lam) →
        iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ N k.1) P →
        (∀ k ∈ Finset.Icc 1 n, Measurable (N k)) →
        (∀ k ∈ Finset.Icc 1 n, HasLaw (N k) (gaussianReal 0 (v k).toNNReal) P) →
        ∀ {m k j : ℕ}, m ≤ M → k < m → j < 2 ^ k → ∀ {t : ℝ}, t ∈ Set.Icc 0 c₁ →
          Integrable (fun ω ↦ Real.exp (t * |mainCoupledDiffErr P' P n M v X N m k j ω|)) P ∧
            ∫ ω, Real.exp (t * |mainCoupledDiffErr P' P n M v X N m k j ω|) ∂P ≤
              c₂ * Real.exp (t ^ 2 * blockVarSum n M m k j v) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hP2⟩ := lemma_L_P2 hCmin hC hlam
  refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
  intro Ω Ω' _ _ P' _ P _ n nMin M r v X N hr hr1 hnMin hn hM hvl hvu hv_eq hX_indep
    hX_meas hX_sak hN_indep hN_meas hN_law m k j hm hk hj t ht
  have hP2_bd := hP2 hr hr1 hnMin hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak hN_indep hN_meas
    hN_law hm hk hj
  have hS_m : Measurable (mainCoupledDiffErr P' P n M v X N m k j) :=
    measurable_mainCoupledDiffErr hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep
      hN_meas hN_law hm hk hj
  have hpt : ∀ ω, Real.exp (t * |mainCoupledDiffErr P' P n M v X N m k j ω|) ≤
      Real.exp (c₁ * |mainCoupledDiffErr P' P n M v X N m k j ω|) := fun ω ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _))
  have hint : Integrable (fun ω ↦ Real.exp (t * |mainCoupledDiffErr P' P n M v X N m k j ω|))
      P :=
    hP2_bd.1.mono' (by fun_prop) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt ω)
  have hB_pos : 0 < blockVarSum n M m k j v :=
    blockVarSum_pos hCmin hC hr hnMin hn hM hm hk.le hj
      (fun _ hi ↦ hvl _ (mem_Icc_of_mem_blockIndices hi))
      (fun _ hi ↦ hvu _ (mem_Icc_of_mem_blockIndices hi))
  have hexp_ge : 1 ≤ Real.exp (t ^ 2 * blockVarSum n M m k j v) :=
    Real.one_le_exp (mul_nonneg (sq_nonneg t) hB_pos.le)
  refine ⟨hint, ?_⟩
  calc ∫ ω, Real.exp (t * |mainCoupledDiffErr P' P n M v X N m k j ω|) ∂P
      ≤ ∫ ω, Real.exp (c₁ * |mainCoupledDiffErr P' P n M v X N m k j ω|) ∂P :=
        integral_mono hint hP2_bd.1 hpt
    _ ≤ c₂ := hP2_bd.2
    _ = c₂ * 1 := (mul_one c₂).symm
    _ ≤ c₂ * Real.exp (t ^ 2 * blockVarSum n M m k j v) :=
        mul_le_mul_of_nonneg_left hexp_ge hc₂.le

/-- Uniform sub-Gaussian exponential moment bound for the root coupling error
`mainCoupledBlockErr P' P n M v X N m` with exact exponent `t ^ 2 * blockVarSum n M m 0 0 v`. -/
theorem lemma_exp_bound_blockErr {Cmin Cmax lam : ℝ} (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax)
    (hlam : 0 < lam) {nMin : ℕ} (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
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
        ∀ {m : ℕ}, m ≤ M → ∀ {t : ℝ}, t ∈ Set.Icc 0 c₁ →
          Integrable (fun ω ↦ Real.exp (t * |mainCoupledBlockErr P' P n M v X N m ω|)) P ∧
            ∫ ω, Real.exp (t * |mainCoupledBlockErr P' P n M v X N m ω|) ∂P ≤
              c₂ * Real.exp (t ^ 2 * blockVarSum n M m 0 0 v) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hP3⟩ := lemma_L_P3 hCmin hC hlam hnMin
  refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
  intro Ω Ω' _ _ P' _ P _ n M r v X N hr hr1 hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak
    hN_indep hN_meas hN_law m hm t ht
  have hP3_bd := hP3 hr hr1 hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak hN_indep hN_meas
    hN_law hm
  have hS_m : Measurable (mainCoupledBlockErr P' P n M v X N m) :=
    measurable_mainCoupledBlockErr hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep
      hN_meas hN_law hm
  have hpt : ∀ ω, Real.exp (t * |mainCoupledBlockErr P' P n M v X N m ω|) ≤
      Real.exp (c₁ * |mainCoupledBlockErr P' P n M v X N m ω|) := fun ω ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _))
  have hint : Integrable (fun ω ↦ Real.exp (t * |mainCoupledBlockErr P' P n M v X N m ω|)) P :=
    hP3_bd.1.mono' (by fun_prop) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt ω)
  have hB_pos : 0 < blockVarSum n M m 0 0 v :=
    blockVarSum_pos hCmin hC hr hnMin hn hM hm (Nat.zero_le m) (by simp)
      (fun _ hi ↦ hvl _ (mem_Icc_of_mem_blockIndices hi))
      (fun _ hi ↦ hvu _ (mem_Icc_of_mem_blockIndices hi))
  have hexp_ge : 1 ≤ Real.exp (t ^ 2 * blockVarSum n M m 0 0 v) :=
    Real.one_le_exp (mul_nonneg (sq_nonneg t) hB_pos.le)
  refine ⟨hint, ?_⟩
  calc ∫ ω, Real.exp (t * |mainCoupledBlockErr P' P n M v X N m ω|) ∂P
      ≤ ∫ ω, Real.exp (c₁ * |mainCoupledBlockErr P' P n M v X N m ω|) ∂P :=
        integral_mono hint hP3_bd.1 hpt
    _ ≤ c₂ := hP3_bd.2
    _ = c₂ * 1 := (mul_one c₂).symm
    _ ≤ c₂ * Real.exp (t ^ 2 * blockVarSum n M m 0 0 v) :=
        mul_le_mul_of_nonneg_left hexp_ge hc₂.le

/-- Uniform quadratic exponential moment bound for both the root coupling error `S̃_0^m` and
the dyadic difference coupling errors `S̃_{k,j}^m` (`|t| ≤ c₀`). -/
theorem lemma_basic :
    ∀ {Cmin Cmax lam : ℝ}, 0 < Cmin → Cmin ≤ Cmax → 0 < lam →
      ∀ {nMin : ℕ}, 2 * Cmax / Cmin < (nMin : ℝ) →
      ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
        ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
          {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
          {n M : ℕ} {r : ℝ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ},
          0 < r → r ≤ 1 → nMin ≤ n → M = blockMaxLevel n nMin →
          (∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i) →
          (∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax) →
          (∀ i ∈ Finset.Icc 1 n, v i = ∫ ω', X i ω' ^ 2 ∂P') →
          iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P' →
          (∀ i ∈ Finset.Icc 1 n, Measurable (X i)) →
          (∀ i ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X i)) lam) →
          iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ N i.1) P →
          (∀ i ∈ Finset.Icc 1 n, Measurable (N i)) →
          (∀ i ∈ Finset.Icc 1 n, HasLaw (N i) (gaussianReal 0 (v i).toNNReal) P) →
          ∀ {m : ℕ}, m ≤ M → ∀ {t : ℝ}, |t| ≤ c₀ →
            (Integrable (fun ω ↦ Real.exp (t * mainCoupledBlockErr P' P n M v X N m ω)) P ∧
              ∫ ω, Real.exp (t * mainCoupledBlockErr P' P n M v X N m ω) ∂P ≤
                Real.exp (c₁ * t ^ 2)) ∧
            ∀ {k j : ℕ}, k < m → j < 2 ^ k →
              Integrable (fun ω ↦ Real.exp (t * mainCoupledDiffErr P' P n M v X N m k j ω)) P ∧
                ∫ ω, Real.exp (t * mainCoupledDiffErr P' P n M v X N m k j ω) ∂P ≤
                  Real.exp (c₁ * t ^ 2) := by
  intro Cmin Cmax lam hCmin hC hlam nMin hnMin
  obtain ⟨a₀, K₀, ha₀, hK₀, hP3⟩ := lemma_L_P3 hCmin hC hlam hnMin
  obtain ⟨b₀, K₁, hb₀, hK₁, hP2⟩ := lemma_L_P2 hCmin hC hlam
  let c₀ : ℝ := min a₀ b₀ / 2
  let c₁ : ℝ := 4 * max K₀ K₁ / (min a₀ b₀) ^ 2
  have hmin_pos : 0 < min a₀ b₀ := lt_min ha₀ hb₀
  refine ⟨c₀, c₁, by positivity, by positivity, ?_⟩
  intro Ω Ω' _ _ P' _ P _ n M r v X N hr hr1 hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak
    hN_indep hN_meas hN_law m hm t ht
  constructor
  · have hS0_m := measurable_mainCoupledBlockErr hCmin hC hr hnMin hn hM hvl hvu hX_indep
      hX_meas hN_indep hN_meas hN_law hm
    have hS0_zero := (mainCoupledBlockErr_integral_zero hCmin hC hr hnMin hn hM hvl hvu
      hX_indep hX_meas hX_sak hN_indep hN_meas hN_law hm).2
    have hS0_exp := hP3 hr hr1 hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak hN_indep hN_meas
      hN_law hm
    have ht_a : |t| ≤ a₀ / 2 :=
      ht.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have hA2 := lemma_L_A2 hS0_m ha₀ hS0_zero hS0_exp.1 hS0_exp.2 ht_a
    refine ⟨hA2.1, hA2.2.trans (Real.exp_le_exp.mpr ?_)⟩
    have hc_le : 4 * K₀ / a₀ ^ 2 ≤ c₁ := by
      dsimp only [c₁]
      gcongr
      · exact le_max_left _ _
      · exact min_le_left _ _
    exact mul_le_mul_of_nonneg_right hc_le (sq_nonneg t)
  · intro k j hk hj
    have hS_m := measurable_mainCoupledDiffErr hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas
      hN_indep hN_meas hN_law hm hk hj
    have hS_zero := (mainCoupledDiffErr_integral_zero hCmin hC hr hnMin hn hM hvl hvu
      hX_indep hX_meas hX_sak hN_indep hN_meas hN_law hm hk hj).2
    have hS_exp := hP2 hr hr1 hnMin hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak hN_indep
      hN_meas hN_law hm hk hj
    have ht_b : |t| ≤ b₀ / 2 := ht.trans (div_le_div_of_nonneg_right (min_le_right _ _)
      (by norm_num))
    have hA2 := lemma_L_A2 hS_m hb₀ hS_zero hS_exp.1 hS_exp.2 ht_b
    refine ⟨hA2.1, hA2.2.trans (Real.exp_le_exp.mpr ?_)⟩
    have hc_le : 4 * K₁ / b₀ ^ 2 ≤ c₁ := by
      dsimp only [c₁]
      gcongr
      · exact le_max_right _ _
      · exact min_le_right _ _
    exact mul_le_mul_of_nonneg_right hc_le (sq_nonneg t)

end SubexponentialBounds

end Papers.arxiv_2412_15043
