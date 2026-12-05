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

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Dyadic Error Decomposition and Haar Remainder MGF Bounds

Formalization of the first half of Section 6.2 (`\label{sec:ProofT2}`, lines 1732–1896) of Grama
and Nussbaum: the weighted coupling error sum `S_n(f)` (`errorSum`), the levelwise sums `S^m`
(`levelErrorSum`), the logarithmic MGF rescaling factor `u_n = (M + 1) / (log n)^2` (`mgfScale`),
the Haar remainder and truncated Haar level sums `S_1^m` (`haarRemErrorSum`) and `S_2^m`
(`haarTruncErrorSum`), algebraic decompositions (`\eqref{Z.4}`, `\eqref{Y.3a}`), logarithmic scale
estimates (`\eqref{Z.5}`), the base-level MGF bound (`\eqref{Z.6}` at `m = 0`), and the Haar
remainder MGF bound.

## Main declarations

* `Papers.arxiv_2412_15043.errorSum`, `Papers.arxiv_2412_15043.errorSum_def`,
  `Papers.arxiv_2412_15043.measurable_errorSum`: weighted coupling error sum and measurability.
* `Papers.arxiv_2412_15043.levelErrorSum`, `Papers.arxiv_2412_15043.levelErrorSum_def`,
  `Papers.arxiv_2412_15043.measurable_levelErrorSum`: level-`m` coupling error sum.
* `Papers.arxiv_2412_15043.mgfScale`, `Papers.arxiv_2412_15043.mgfScale_def`,
  `Papers.arxiv_2412_15043.mgfScale_pos`, `Papers.arxiv_2412_15043.mgfScale_le_one`,
  `Papers.arxiv_2412_15043.mul_mgfScale_le`: logarithmic scale factor and uniform bounds.
* `Papers.arxiv_2412_15043.haarRemErrorSum`, `Papers.arxiv_2412_15043.haarTruncErrorSum`:
  Haar approximation remainder and truncated Haar level error sums, with `*_def`, measurability,
  and splitting identities `Papers.arxiv_2412_15043.errorSum_eq_sum_levelErrorSum` and
  `Papers.arxiv_2412_15043.levelErrorSum_eq_haarRem_add_haarTrunc`.
* `Papers.arxiv_2412_15043.mgf_m_zero`: sub-Gaussian MGF bound at the coarsest level `m = 0`.
* `Papers.arxiv_2412_15043.prop_P_M1`: uniform sub-Gaussian MGF bound for `haarRemErrorSum`.

## Source correspondence

* `main.tex`: Section 6.2 (lines 1732–1896), including equations
  `\eqref{Z.1}`, `\eqref{Z.4}`, `\eqref{Z.5}`, `\eqref{Z.6}`, `\eqref{Z.8}`, `\eqref{Y.3a}`,
  `\eqref{Y.4}`, and Proposition `\label{P M1}`.

## Formalization Notes

* `main.tex:1890`: prints `#J_m ≤ 2^{m+1}` instead of `#J_m < n_min * 2^{m+1}`
  (`blockIndices_card_lt`).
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

private lemma integral_sq_gaussianReal_eq (v₀ : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v₀ = (v₀ : ℝ) := by
  have hvar := variance_eq_sub (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := v₀) 2)
  simp only [variance_id_gaussianReal, id_eq, Pi.pow_apply, integral_id_gaussianReal] at hvar
  linarith

end Helpers

/-! ### Error Sums, Logarithmic Scale, and Measurability -/

section DefsAndMeasurability

/-- Weighted coupling error sum `S_n(f) = ∑ i ∈ 1..n, f(t_i) (X̃_i - N_i)`. -/
noncomputable def errorSum {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P]
    (n M : ℕ) (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (f : ℝ → ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, f (designPoint n i) * (mainConstructed P' P n M v X N i ω - N i ω)

/-- Unfolding identity for `errorSum`. -/
lemma errorSum_def {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P]
    (n M : ℕ) (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (f : ℝ → ℝ) (ω : Ω) :
    errorSum P' P n M v X N f ω =
      ∑ i ∈ Finset.Icc 1 n,
        f (designPoint n i) * (mainConstructed P' P n M v X N i ω - N i ω) := by rfl

/-- Level-`m` coupling error sum `S^m = ∑ i ∈ J_m, f(t_i^m) (Ỹ_i^m - W_i^m)`. -/
noncomputable def levelErrorSum {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P]
    (n M : ℕ) (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (f : ℝ → ℝ) (m : ℕ)
    (ω : Ω) : ℝ :=
  ∑ i ∈ blockIndices n M m,
    f (blockDesignPoint n M m i) *
      (mainCoupledElem P' P n M v X N m i ω - mainGaussElem P' P n M v X N m i ω)

/-- Unfolding identity for `levelErrorSum`. -/
lemma levelErrorSum_def {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P]
    (n M : ℕ) (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (f : ℝ → ℝ) (m : ℕ)
    (ω : Ω) :
    levelErrorSum P' P n M v X N f m ω =
      ∑ i ∈ blockIndices n M m,
        f (blockDesignPoint n M m i) *
          (mainCoupledElem P' P n M v X N m i ω - mainGaussElem P' P n M v X N m i ω) := by rfl

/-- Logarithmic MGF rescaling factor `u_n = (M + 1) / (log n)^2`. -/
noncomputable def mgfScale (n M : ℕ) : ℝ := ((M : ℝ) + 1) / (Real.log (n : ℝ)) ^ 2

/-- Unfolding identity for `mgfScale`. -/
lemma mgfScale_def (n M : ℕ) :
    mgfScale n M = ((M : ℝ) + 1) / (Real.log (n : ℝ)) ^ 2 := by rfl

/-- Haar approximation remainder sum `S_1^m` at level `m` under the variance time change
`g = f ∘ a_m`. -/
noncomputable def haarRemErrorSum {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P]
    (n M : ℕ) (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (f : ℝ → ℝ) (m : ℕ)
    (ω : Ω) : ℝ :=
  let g := f ∘ blockTimeInv n M m v
  ∑ i ∈ blockIndices n M m,
    (g (blockTimeScale n M m v (blockDesignPoint n M m i)) -
        truncHaar g m (blockTimeScale n M m v (blockDesignPoint n M m i))) *
      (mainCoupledElem P' P n M v X N m i ω - mainGaussElem P' P n M v X N m i ω)

/-- Unfolding identity for `haarRemErrorSum`. -/
lemma haarRemErrorSum_def {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P]
    (n M : ℕ) (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (f : ℝ → ℝ) (m : ℕ)
    (ω : Ω) :
    haarRemErrorSum P' P n M v X N f m ω =
      let g := f ∘ blockTimeInv n M m v
      ∑ i ∈ blockIndices n M m,
        (g (blockTimeScale n M m v (blockDesignPoint n M m i)) -
            truncHaar g m (blockTimeScale n M m v (blockDesignPoint n M m i))) *
          (mainCoupledElem P' P n M v X N m i ω - mainGaussElem P' P n M v X N m i ω) := by rfl

/-- Truncated Haar expansion sum `S_2^m` at level `m` under the variance time change
`g = f ∘ a_m`. -/
noncomputable def haarTruncErrorSum {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P]
    (n M : ℕ) (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (f : ℝ → ℝ) (m : ℕ)
    (ω : Ω) : ℝ :=
  let g := f ∘ blockTimeInv n M m v
  ∑ i ∈ blockIndices n M m,
    truncHaar g m (blockTimeScale n M m v (blockDesignPoint n M m i)) *
      (mainCoupledElem P' P n M v X N m i ω - mainGaussElem P' P n M v X N m i ω)

/-- Unfolding identity for `haarTruncErrorSum`. -/
lemma haarTruncErrorSum_def {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P]
    (n M : ℕ) (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (f : ℝ → ℝ) (m : ℕ)
    (ω : Ω) :
    haarTruncErrorSum P' P n M v X N f m ω =
      let g := f ∘ blockTimeInv n M m v
      ∑ i ∈ blockIndices n M m,
        truncHaar g m (blockTimeScale n M m v (blockDesignPoint n M m i)) *
          (mainCoupledElem P' P n M v X N m i ω - mainGaussElem P' P n M v X N m i ω) := by rfl

section Measurability
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
  {n nMin M : ℕ} {Cmin Cmax r : ℝ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ}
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

/-- Measurability of the weighted coupling error sum `errorSum P' P n M v X N f`. -/
lemma measurable_errorSum (f : ℝ → ℝ) : Measurable (errorSum P' P n M v X N f) := by
  rw [show errorSum P' P n M v X N f = fun ω ↦ ∑ i ∈ Finset.Icc 1 n,
      f (designPoint n i) * (mainConstructed P' P n M v X N i ω - N i ω) from
    funext (errorSum_def P' P n M v X N f)]
  refine Finset.measurable_sum _ fun i hi ↦ measurable_const.mul ?_
  exact (measurable_mainConstructed hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep
    hN_meas hN_law i).sub (hN_meas i hi)

/-- Measurability of the level-`m` coupling error sum `levelErrorSum P' P n M v X N f m` for
`m ≤ M`. -/
lemma measurable_levelErrorSum {m : ℕ} (hm : m ≤ M) (f : ℝ → ℝ) :
    Measurable (levelErrorSum P' P n M v X N f m) := by
  have hCN := lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas
    hN_law hm
  rw [show levelErrorSum P' P n M v X N f m = fun ω ↦ ∑ i ∈ blockIndices n M m,
      f (blockDesignPoint n M m i) *
        (mainCoupledElem P' P n M v X N m i ω - mainGaussElem P' P n M v X N m i ω) from
    funext (levelErrorSum_def P' P n M v X N f m)]
  exact Finset.measurable_sum _ fun i hi ↦
    measurable_const.mul ((hCN.2.1 i hi).sub (hCN.1.1 i hi))

/-- Measurability of the Haar remainder sum `haarRemErrorSum P' P n M v X N f m` for `m ≤ M`. -/
lemma measurable_haarRemErrorSum {m : ℕ} (hm : m ≤ M) (f : ℝ → ℝ) :
    Measurable (haarRemErrorSum P' P n M v X N f m) := by
  have hCN := lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas
    hN_law hm
  rw [show haarRemErrorSum P' P n M v X N f m = fun ω ↦
      let g := f ∘ blockTimeInv n M m v
      ∑ i ∈ blockIndices n M m,
        (g (blockTimeScale n M m v (blockDesignPoint n M m i)) -
            truncHaar g m (blockTimeScale n M m v (blockDesignPoint n M m i))) *
          (mainCoupledElem P' P n M v X N m i ω - mainGaussElem P' P n M v X N m i ω) from
    funext (haarRemErrorSum_def P' P n M v X N f m)]
  exact Finset.measurable_sum _ fun i hi ↦
    measurable_const.mul ((hCN.2.1 i hi).sub (hCN.1.1 i hi))

/-- Measurability of the truncated Haar sum `haarTruncErrorSum P' P n M v X N f m` for
`m ≤ M`. -/
lemma measurable_haarTruncErrorSum {m : ℕ} (hm : m ≤ M) (f : ℝ → ℝ) :
    Measurable (haarTruncErrorSum P' P n M v X N f m) := by
  have hCN := lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas
    hN_law hm
  rw [show haarTruncErrorSum P' P n M v X N f m = fun ω ↦
      let g := f ∘ blockTimeInv n M m v
      ∑ i ∈ blockIndices n M m,
        truncHaar g m (blockTimeScale n M m v (blockDesignPoint n M m i)) *
          (mainCoupledElem P' P n M v X N m i ω - mainGaussElem P' P n M v X N m i ω) from
    funext (haarTruncErrorSum_def P' P n M v X N f m)]
  exact Finset.measurable_sum _ fun i hi ↦
    measurable_const.mul ((hCN.2.1 i hi).sub (hCN.1.1 i hi))

end Measurability

end DefsAndMeasurability

/-! ### Algebraic Identities and Logarithmic Scale Estimates -/

section IdentitiesAndScale

/-- Levelwise telescoping decomposition of `errorSum` into
`∑ m ∈ range (M + 1), levelErrorSum`. -/
theorem errorSum_eq_sum_levelErrorSum {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P]
    (n M : ℕ) (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (f : ℝ → ℝ) (ω : Ω) :
    errorSum P' P n M v X N f ω =
      ∑ m ∈ Finset.range (M + 1), levelErrorSum P' P n M v X N f m ω := by
  rw [errorSum_def]
  simp_rw [levelErrorSum_def]
  exact prop_P_R1 P' P n M v X N f ω

/-- Haar approximation split `levelErrorSum = haarRemErrorSum + haarTruncErrorSum` via the
variance time-change inverse identity `a_m (b_m (t_i^m)) = t_i^m`. -/
theorem levelErrorSum_eq_haarRem_add_haarTrunc {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P']
    [IsFiniteMeasure P] {n M m : ℕ} {Cmin r : ℝ} {v : ℕ → ℝ} (hnm : 2 ^ (M - m) ≤ n)
    (hCmin : 0 < Cmin) (hr : 0 < r)
    (hvl : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m)))
    (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (f : ℝ → ℝ) (ω : Ω) :
    levelErrorSum P' P n M v X N f m ω =
      haarRemErrorSum P' P n M v X N f m ω + haarTruncErrorSum P' P n M v X N f m ω := by
  rw [levelErrorSum_def, haarRemErrorSum_def, haarTruncErrorSum_def]
  dsimp only
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hs : blockDesignPoint n M m i ∈ Set.Icc (0 : ℝ) 1 :=
    blockDesignPoint_mem_Icc (mem_blockIndices_iff.mp hi).2
  have hinv := blockTimeInv_blockTimeScale hnm hCmin hr hvl hs
  have hfg : (f ∘ blockTimeInv n M m v)
      (blockTimeScale n M m v (blockDesignPoint n M m i)) = f (blockDesignPoint n M m i) := by
    simp only [Function.comp_apply, hinv]
  rw [← add_mul, sub_add_cancel, hfg]

private lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  have hexp3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h3n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt : Real.exp 1 < (n : ℝ) := hexp3.trans_le h3n
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlt

private lemma one_add_two_thirds_mul_le_log {n nMin M : ℕ} (hnMin : 3 ≤ nMin) (hn : nMin ≤ n)
    (hM : M = blockMaxLevel n nMin) : 1 + (2 / 3 : ℝ) * (M : ℝ) ≤ Real.log (n : ℝ) := by
  have hlb : nMin * 2 ^ M ≤ n := hM ▸ (blockMaxLevel_bounds (by omega : 0 < nMin) hn).1
  have h3M : 3 * (2 : ℝ) ^ M ≤ (n : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right (2 ^ M) hnMin).trans hlb
  have hlog_le : Real.log (3 * (2 : ℝ) ^ M) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) h3M
  have hlog3 : 1 < Real.log 3 := one_lt_log_of_three_le le_rfl
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog_le
  nlinarith [Nat.cast_nonneg (α := ℝ) M]

/-- Positivity of `mgfScale n M` whenever `3 ≤ nMin ≤ n`. -/
lemma mgfScale_pos {n nMin M : ℕ} (hnMin : 3 ≤ nMin) (hn : nMin ≤ n) : 0 < mgfScale n M := by
  have hlog : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le (hnMin.trans hn)
  rw [mgfScale_def]
  positivity

/-- Uniform upper bound `mgfScale n M ≤ 1` whenever `3 ≤ nMin ≤ n` and
`M = blockMaxLevel n nMin`. -/
theorem mgfScale_le_one {n nMin M : ℕ} (hnMin : 3 ≤ nMin) (hn : nMin ≤ n)
    (hM : M = blockMaxLevel n nMin) : mgfScale n M ≤ 1 := by
  have hlin := one_add_two_thirds_mul_le_log hnMin hn hM
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have h1 : (M : ℝ) + 1 ≤ (1 + (2 / 3 : ℝ) * (M : ℝ)) ^ 2 := by nlinarith
  have h2 : (1 + (2 / 3 : ℝ) * (M : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
  have hlog_pos : 0 < Real.log (n : ℝ) := by nlinarith
  rw [mgfScale_def, div_le_one (sq_pos_of_pos hlog_pos)]
  exact h1.trans h2

/-- Uniform scaled level bound `((m : ℝ) + 1) * mgfScale n M ≤ 9 / 4` for all `m ≤ M`. -/
theorem mul_mgfScale_le {n nMin M m : ℕ} (hnMin : 3 ≤ nMin) (hn : nMin ≤ n)
    (hM : M = blockMaxLevel n nMin) (hm : m ≤ M) :
    ((m : ℝ) + 1) * mgfScale n M ≤ 9 / 4 := by
  have hlin := one_add_two_thirds_mul_le_log hnMin hn hM
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hlog_pos : 0 < Real.log (n : ℝ) := by nlinarith
  have hM_le : (M : ℝ) + 1 ≤ (3 / 2 : ℝ) * Real.log (n : ℝ) := by nlinarith
  have hdiv_le : ((M : ℝ) + 1) / Real.log (n : ℝ) ≤ 3 / 2 := (div_le_iff₀ hlog_pos).mpr hM_le
  have hm_le : (m : ℝ) + 1 ≤ (M : ℝ) + 1 := by
    have : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm
    linarith
  have hsq_le : (((M : ℝ) + 1) / Real.log (n : ℝ)) ^ 2 ≤ 9 / 4 := by
    have hnn : 0 ≤ ((M : ℝ) + 1) / Real.log (n : ℝ) := by positivity
    nlinarith
  rw [mgfScale_def]
  calc ((m : ℝ) + 1) * (((M : ℝ) + 1) / (Real.log (n : ℝ)) ^ 2)
      ≤ ((M : ℝ) + 1) * (((M : ℝ) + 1) / (Real.log (n : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hm_le (by positivity)
    _ = (((M : ℝ) + 1) / Real.log (n : ℝ)) ^ 2 := by ring
    _ ≤ 9 / 4 := hsq_le

end IdentitiesAndScale

/-! ### Level-`0` and Haar Remainder Exponential Moment Bounds -/

section HaarMGFBounds

private lemma hasSakhanenkoCond_mainCoupledElem {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω}
    [IsProbabilityMeasure P] {n nMin M m i : ℕ} {Cmin Cmax r lam : ℝ} {v : ℕ → ℝ}
    {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r) (hr1 : r ≤ 1)
    (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
    (hvl : ∀ k ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v k)
    (hvu : ∀ k ∈ Finset.Icc 1 n, v k ≤ r ^ 2 * Cmax)
    (hX_indep : iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ X k.1) P')
    (hX_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (X k))
    (hlam : 0 < lam) (hX_sak : ∀ k ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X k)) lam)
    (hN_indep : iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ N k.1) P)
    (hN_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (N k))
    (hN_law : ∀ k ∈ Finset.Icc 1 n, HasLaw (N k) (gaussianReal 0 (v k).toNNReal) P)
    (hm : m ≤ M) (hi : i ∈ blockIndices n M m) :
    HasSakhanenkoCond (P.map (mainCoupledElem P' P n M v X N m i))
      (min lam (1 / (8 * Real.sqrt Cmax))) := by
  let lam' := min lam (1 / (8 * Real.sqrt Cmax))
  have hCmax_pos : 0 < Cmax := hCmin.trans_le hC
  have hsCmax_pos : 0 < Real.sqrt Cmax := Real.sqrt_pos.mpr hCmax_pos
  have hlam'_pos : 0 < lam' := lt_min hlam (by positivity)
  have hCN := lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas
    hN_law hm
  have hlaw := (hCN.2.2.2.1 i hi).2
  have hi_Icc : i * 2 ^ (M - m) ∈ Finset.Icc 1 n := mem_Icc_of_mem_blockIndices hi
  rw [hlaw.map_eq]
  by_cases hodd : i ∈ blockOddIndices n M m
  · simp only [hodd, ↓reduceIte]
    exact (hX_sak _ hi_Icc).mono hlam'_pos (min_le_left _ _)
  · simp only [hodd, ↓reduceIte]
    have hv_pos : 0 < v (i * 2 ^ (M - m)) :=
      (mul_pos (sq_pos_of_pos hr) hCmin).trans_le (hvl _ hi_Icc)
    have hv_nn : ((v (i * 2 ^ (M - m))).toNNReal : ℝ) = v (i * 2 ^ (M - m)) :=
      Real.coe_toNNReal _ hv_pos.le
    refine hasSakhanenkoCond_gaussianReal (by rw [hv_nn]; exact hv_pos) hlam'_pos ?_
    rw [hv_nn]
    have hsq_le : Real.sqrt (v (i * 2 ^ (M - m))) ≤ Real.sqrt Cmax := by
      calc Real.sqrt (v (i * 2 ^ (M - m)))
          ≤ Real.sqrt (r ^ 2 * Cmax) := Real.sqrt_le_sqrt (hvu _ hi_Icc)
        _ = r * Real.sqrt Cmax := by rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
        _ ≤ 1 * Real.sqrt Cmax := mul_le_mul_of_nonneg_right hr1 hsCmax_pos.le
        _ = Real.sqrt Cmax := one_mul _
    calc lam' * Real.sqrt (v (i * 2 ^ (M - m)))
        ≤ lam' * Real.sqrt Cmax := mul_le_mul_of_nonneg_left hsq_le hlam'_pos.le
      _ ≤ (1 / (8 * Real.sqrt Cmax)) * Real.sqrt Cmax :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hsCmax_pos.le
      _ = 1 / 8 := by field_simp [hsCmax_pos.ne']

private lemma integral_sq_mainCoupledElem {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
    {n nMin M m i : ℕ} {Cmin Cmax r : ℝ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r) (hnMin : 2 * Cmax / Cmin < (nMin : ℝ))
    (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
    (hvl : ∀ k ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v k)
    (hvu : ∀ k ∈ Finset.Icc 1 n, v k ≤ r ^ 2 * Cmax)
    (hv_eq : ∀ k ∈ Finset.Icc 1 n, v k = ∫ ω', X k ω' ^ 2 ∂P')
    (hX_indep : iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ X k.1) P')
    (hX_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (X k))
    (hN_indep : iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ N k.1) P)
    (hN_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (N k))
    (hN_law : ∀ k ∈ Finset.Icc 1 n, HasLaw (N k) (gaussianReal 0 (v k).toNNReal) P)
    (hm : m ≤ M) (hi : i ∈ blockIndices n M m) :
    ∫ ω, mainCoupledElem P' P n M v X N m i ω ^ 2 ∂P = v (i * 2 ^ (M - m)) := by
  have hCN := lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas
    hN_law hm
  have hlaw := (hCN.2.2.2.1 i hi).2
  have hi_Icc : i * 2 ^ (M - m) ∈ Finset.Icc 1 n := mem_Icc_of_mem_blockIndices hi
  rw [integral_sq_eq_of_hasLaw hlaw]
  by_cases hodd : i ∈ blockOddIndices n M m
  · simp only [hodd, ↓reduceIte]
    rw [integral_map (hX_meas _ hi_Icc).aemeasurable (by fun_prop), hv_eq _ hi_Icc]
  · simp only [hodd, ↓reduceIte, integral_sq_gaussianReal_eq]
    have hv_pos : 0 < v (i * 2 ^ (M - m)) :=
      (mul_pos (sq_pos_of_pos hr) hCmin).trans_le (hvl _ hi_Icc)
    exact Real.coe_toNNReal _ hv_pos.le

/-- Sub-Gaussian exponential moment bound at the coarsest dyadic level `m = 0`:
`E exp (t * u_n * S^0) ≤ exp (c₁ * t^2)` uniformly for `|t| ≤ c₀` and `r ≤ 1`. -/
theorem mgf_m_zero :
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
              Real.exp (t * mgfScale n M * levelErrorSum P' P n M v X N f 0 ω)) P ∧
              ∫ ω, Real.exp (t * mgfScale n M * levelErrorSum P' P n M v X N f 0 ω) ∂P ≤
                Real.exp (c₁ * t ^ 2) := by
  intro Cmin Cmax lam L hCmin hC hlam hL nMin hnMin
  have hCmax_pos : 0 < Cmax := hCmin.trans_le hC
  refine ⟨lam / (2 * (L + 1)), 2 * (nMin : ℝ) * L ^ 2 * Cmax + 1, by positivity, by positivity,
    ?_⟩
  intro Ω Ω' _ _ P' _ P _ n M r v X N hr hr1 hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak
    hN_indep hN_meas hN_law f hf t ht
  have h3 : 3 ≤ nMin := three_le_of_gt_two_mul_div hCmin hC hnMin
  have hu_pos : 0 < mgfScale n M := mgfScale_pos h3 hn
  have hu_le : mgfScale n M ≤ 1 := mgfScale_le_one h3 hn hM
  let J := blockIndices n M 0
  let a (i : ℕ) : ℝ := 2 * t * mgfScale n M * f (blockDesignPoint n M 0 i)
  have hf_bd (i : ℕ) (hi : i ∈ J) : |f (blockDesignPoint n M 0 i)| ≤ L / 2 :=
    (mem_holderHalfBall_iff.mp hf).2 _ (blockDesignPoint_mem_Icc (mem_blockIndices_iff.mp hi).2)
  have ha_le (i : ℕ) (hi : i ∈ J) : |a i| ≤ lam := by
    have ha_eq : |a i| = 2 * |t| * mgfScale n M * |f (blockDesignPoint n M 0 i)| := by
      dsimp only [a]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_pos hu_pos]
    have hmul : 2 * |t| * mgfScale n M * |f (blockDesignPoint n M 0 i)| ≤
        2 * (lam / (2 * (L + 1))) * 1 * (L / 2) := by
      have h1 : 2 * |t| * mgfScale n M ≤ 2 * (lam / (2 * (L + 1))) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) hu_le hu_pos.le (by positivity)
      exact mul_le_mul h1 (hf_bd i hi) (abs_nonneg _) (by positivity)
    have hfrac : 2 * (lam / (2 * (L + 1))) * 1 * (L / 2) ≤ lam := by
      have hL1 : 0 < L + 1 := by linarith
      rw [show 2 * (lam / (2 * (L + 1))) * 1 * (L / 2) = lam * (L / (2 * (L + 1))) by
        field_simp [hL1.ne']]
      exact mul_le_of_le_one_right hlam.le
        ((div_le_one (by positivity : 0 < 2 * (L + 1))).mpr (by linarith))
    exact ha_eq ▸ hmul.trans hfrac
  have hCN := lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas
    hN_law (Nat.zero_le M)
  have hsak_Y (i : ℕ) (hi : i ∈ J) :
      HasSakhanenkoCond (P.map (mainCoupledElem P' P n M v X N 0 i)) lam := by
    have hi0 : i ∈ blockIndices n M 0 := hi
    have hlaw := (hCN.2.2.2.1 i hi0).2
    rw [blockOddIndices_zero] at hlaw
    simp only [hi0, ↓reduceIte] at hlaw
    rw [hlaw.map_eq]
    exact hX_sak _ (mem_Icc_of_mem_blockIndices hi0)
  have hv_nn (i : ℕ) (hi : i ∈ J) : 0 ≤ v (i * 2 ^ (M - 0)) :=
    (mul_pos (sq_pos_of_pos hr) hCmin).le.trans (hvl _ (mem_Icc_of_mem_blockIndices hi))
  have hY_mgf := mgf_finsetSum_mul_le_exp_of_hasSakhanenkoCond hCN.2.1 hCN.2.2.1 hsak_Y ha_le
  have hW_mgf := mgf_finsetSum_mul_le_exp_gaussianReal (a := fun i ↦ -a i) hCN.1.1 hCN.1.2.1
    hv_nn hCN.1.2.2
  have hsum_le : ∑ i ∈ J, a i ^ 2 * v (i * 2 ^ (M - 0)) ≤
      (2 * (nMin : ℝ) * L ^ 2 * Cmax + 1) * t ^ 2 := by
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have hterm_le (i : ℕ) (hi : i ∈ J) :
        a i ^ 2 * v (i * 2 ^ (M - 0)) ≤ t ^ 2 * L ^ 2 * Cmax := by
      have hf2 : (f (blockDesignPoint n M 0 i)) ^ 2 ≤ (L / 2) ^ 2 := by
        rw [← sq_abs (f (blockDesignPoint n M 0 i))]
        exact pow_le_pow_left₀ (abs_nonneg _) (hf_bd i hi) 2
      have ha2 : a i ^ 2 ≤ 4 * t ^ 2 * (L / 2) ^ 2 := by
        dsimp only [a]
        rw [show (2 * t * mgfScale n M * f (blockDesignPoint n M 0 i)) ^ 2 =
            4 * t ^ 2 * (mgfScale n M) ^ 2 * (f (blockDesignPoint n M 0 i)) ^ 2 by ring]
        have hu2 : (mgfScale n M) ^ 2 ≤ 1 := by nlinarith
        calc 4 * t ^ 2 * (mgfScale n M) ^ 2 * (f (blockDesignPoint n M 0 i)) ^ 2
            ≤ 4 * t ^ 2 * 1 * (L / 2) ^ 2 := by
              gcongr
          _ = 4 * t ^ 2 * (L / 2) ^ 2 := by ring
      have hv_ub : v (i * 2 ^ (M - 0)) ≤ Cmax :=
        (hvu _ (mem_Icc_of_mem_blockIndices hi)).trans (by nlinarith)
      calc a i ^ 2 * v (i * 2 ^ (M - 0))
          ≤ (4 * t ^ 2 * (L / 2) ^ 2) * Cmax :=
            mul_le_mul ha2 hv_ub (hv_nn i hi) (by positivity)
        _ = t ^ 2 * L ^ 2 * Cmax := by ring
    have hbounds := blockMaxLevel_bounds (by omega : 0 < nMin) hn
    rw [← hM] at hbounds
    have hcard : J.card ≤ 2 * nMin := (blockIndices_zero_card_bounds hbounds.1 hbounds.2).2
    calc ∑ i ∈ J, a i ^ 2 * v (i * 2 ^ (M - 0))
        ≤ ∑ _ ∈ J, (t ^ 2 * L ^ 2 * Cmax) := Finset.sum_le_sum hterm_le
      _ = (J.card : ℝ) * (t ^ 2 * L ^ 2 * Cmax) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (nMin : ℝ)) * (t ^ 2 * L ^ 2 * Cmax) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = (2 * (nMin : ℝ) * L ^ 2 * Cmax) * t ^ 2 := by ring
      _ ≤ (2 * (nMin : ℝ) * L ^ 2 * Cmax + 1) * t ^ 2 := by nlinarith [sq_nonneg t]
  have hY_bound : ∫ ω, Real.exp (∑ i ∈ J, a i * mainCoupledElem P' P n M v X N 0 i ω) ∂P ≤
      Real.exp ((2 * (nMin : ℝ) * L ^ 2 * Cmax + 1) * t ^ 2) := by
    have heq_int : (∑ i ∈ J, a i ^ 2 * ∫ ω, mainCoupledElem P' P n M v X N 0 i ω ^ 2 ∂P) =
        ∑ i ∈ J, a i ^ 2 * v (i * 2 ^ (M - 0)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [integral_sq_mainCoupledElem hCmin hC hr hnMin hn hM hvl hvu hv_eq hX_indep hX_meas
          hN_indep hN_meas hN_law (Nat.zero_le M) hi]
    exact hY_mgf.2.trans (Real.exp_le_exp.mpr (heq_int ▸ hsum_le))
  have hW_bound : ∫ ω, Real.exp (∑ i ∈ J, -a i * mainGaussElem P' P n M v X N 0 i ω) ∂P ≤
      Real.exp ((2 * (nMin : ℝ) * L ^ 2 * Cmax + 1) * t ^ 2) :=
    hW_mgf.2.trans (Real.exp_le_exp.mpr (by simp_rw [neg_sq]; exact hsum_le))
  let F (ω : Ω) : ℝ := Real.exp (∑ i ∈ J,
    (t * mgfScale n M * f (blockDesignPoint n M 0 i)) * mainCoupledElem P' P n M v X N 0 i ω)
  let G (ω : Ω) : ℝ := Real.exp (∑ i ∈ J,
    -(t * mgfScale n M * f (blockDesignPoint n M 0 i)) * mainGaussElem P' P n M v X N 0 i ω)
  have hF_m : Measurable F :=
    Real.measurable_exp.comp (Finset.measurable_sum _ fun i hi ↦
      measurable_const.mul (hCN.2.1 i hi))
  have hG_m : Measurable G :=
    Real.measurable_exp.comp (Finset.measurable_sum _ fun i hi ↦
      measurable_const.mul (hCN.1.1 i hi))
  have hF_sq : (fun ω ↦ F ω ^ 2) =
      fun ω ↦ Real.exp (∑ i ∈ J, a i * mainCoupledElem P' P n M v X N 0 i ω) := by
    ext ω; dsimp only [F, a]
    rw [← Real.exp_nat_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  have hG_sq : (fun ω ↦ G ω ^ 2) =
      fun ω ↦ Real.exp (∑ i ∈ J, -a i * mainGaussElem P' P n M v X N 0 i ω) := by
    ext ω; dsimp only [G, a]
    rw [← Real.exp_nat_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  have hFG : (fun ω ↦ F ω * G ω) =
      fun ω ↦ Real.exp (t * mgfScale n M * levelErrorSum P' P n M v X N f 0 ω) := by
    ext ω; dsimp only [F, G]
    rw [← Real.exp_add, levelErrorSum_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
  simpa only [hFG] using integrable_mul_and_integral_le_of_sq_le hF_m hG_m
    (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
    (hF_sq ▸ hY_mgf.1) (hG_sq ▸ hW_mgf.1) (hF_sq ▸ hY_bound) (hG_sq ▸ hW_bound)

/-- Uniform sub-Gaussian exponential moment bound for the Haar approximation remainder level sum:
`E exp (t * u_n * S_1^m) ≤ exp (c₁ * t^2)` uniformly in `m ≤ M`, `|t| ≤ c₀`, and `r ≤ 1`. -/
theorem prop_P_M1 :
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
              Real.exp (t * mgfScale n M * haarRemErrorSum P' P n M v X N f m ω)) P ∧
              ∫ ω, Real.exp (t * mgfScale n M * haarRemErrorSum P' P n M v X N f m ω) ∂P ≤
                Real.exp (c₁ * t ^ 2) := by
  intro Cmin Cmax lam L hCmin hC hlam hL nMin hnMin
  have hCmax_pos : 0 < Cmax := hCmin.trans_le hC
  let L₀ : ℝ := L * Real.sqrt (Cmax / Cmin)
  let lam' : ℝ := min lam (1 / (8 * Real.sqrt Cmax))
  have hL₀_nn : 0 ≤ L₀ := by positivity
  have hlam'_pos : 0 < lam' := lt_min hlam (by positivity)
  refine ⟨lam' / (2 * (L₀ + 1)), 8 * (nMin : ℝ) * L₀ ^ 2 * Cmax + 1,
    by positivity, by positivity, ?_⟩
  intro Ω Ω' _ _ P' _ P _ n M r v X N hr hr1 hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak
    hN_indep hN_meas hN_law m hm f hf t ht
  have h3 : 3 ≤ nMin := three_le_of_gt_two_mul_div hCmin hC hnMin
  have hu_pos : 0 < mgfScale n M := mgfScale_pos h3 hn
  have hu_le : mgfScale n M ≤ 1 := mgfScale_le_one h3 hn hM
  have hnm : 2 ^ (M - m) ≤ n := two_pow_sub_le_of_hyp hCmin hC hnMin hn hM
  have hvl_m : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m)) :=
    fun _ hi ↦ hvl _ (mem_Icc_of_mem_blockIndices hi)
  have hvu_m : ∀ i ∈ blockIndices n M m, v (i * 2 ^ (M - m)) ≤ r ^ 2 * Cmax :=
    fun _ hi ↦ hvu _ (mem_Icc_of_mem_blockIndices hi)
  let g : ℝ → ℝ := f ∘ blockTimeInv n M m v
  have hg_ball : g ∈ holderHalfBall L₀ :=
    holderHalfBall_comp_blockTimeInv hnm hCmin hC hr hvl_m hvu_m hL hf
  let J := blockIndices n M m
  let d (i : ℕ) : ℝ := g (blockTimeScale n M m v (blockDesignPoint n M m i)) -
    truncHaar g m (blockTimeScale n M m v (blockDesignPoint n M m i))
  let ρ (i : ℕ) : ℝ := 2 * t * mgfScale n M * d i
  have hd_le (i : ℕ) (hi : i ∈ J) : |d i| ≤ L₀ * (2 : ℝ) ^ (-(m : ℝ) / 2) := by
    have hs_mem : blockTimeScale n M m v (blockDesignPoint n M m i) ∈ Set.Icc (0 : ℝ) 1 :=
      blockTimeScale_mapsTo hnm (fun _ hj ↦ (by positivity : 0 ≤ r ^ 2 * Cmin).trans (hvl_m _ hj))
        (blockDesignPoint_mem_Icc (mem_blockIndices_iff.mp hi).2)
    exact prop_P_HE2 hL₀_nn hg_ball m hs_mem
  have hpow_le_one : (2 : ℝ) ^ (-(m : ℝ) / 2) ≤ 1 := by
    have hexp : -(m : ℝ) / 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) (by norm_num)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  have hρ_le (i : ℕ) (hi : i ∈ J) : |ρ i| ≤ lam' := by
    have hd_abs : |d i| ≤ L₀ := (hd_le i hi).trans (by
      calc L₀ * (2 : ℝ) ^ (-(m : ℝ) / 2) ≤ L₀ * 1 := mul_le_mul_of_nonneg_left hpow_le_one hL₀_nn
        _ = L₀ := mul_one _)
    have hρ_eq : |ρ i| = 2 * |t| * mgfScale n M * |d i| := by
      dsimp only [ρ]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_pos hu_pos]
    have hmul : 2 * |t| * mgfScale n M * |d i| ≤ 2 * (lam' / (2 * (L₀ + 1))) * 1 * L₀ := by
      have h1 : 2 * |t| * mgfScale n M ≤ 2 * (lam' / (2 * (L₀ + 1))) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) hu_le hu_pos.le (by positivity)
      exact mul_le_mul h1 hd_abs (abs_nonneg _) (by positivity)
    have hfrac : 2 * (lam' / (2 * (L₀ + 1))) * 1 * L₀ ≤ lam' := by
      have hL1 : 0 < L₀ + 1 := by linarith
      rw [show 2 * (lam' / (2 * (L₀ + 1))) * 1 * L₀ = lam' * (L₀ / (L₀ + 1)) by
        field_simp [hL1.ne']]
      exact mul_le_of_le_one_right hlam'_pos.le
        ((div_le_one hL1).mpr (by linarith))
    exact hρ_eq ▸ hmul.trans hfrac
  have hCN := lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas
    hN_law hm
  have hsak_Y (i : ℕ) (hi : i ∈ J) :
      HasSakhanenkoCond (P.map (mainCoupledElem P' P n M v X N m i)) lam' :=
    hasSakhanenkoCond_mainCoupledElem hCmin hC hr hr1 hnMin hn hM hvl hvu hX_indep hX_meas
      hlam hX_sak hN_indep hN_meas hN_law hm hi
  have hv_nn (i : ℕ) (hi : i ∈ J) : 0 ≤ v (i * 2 ^ (M - m)) :=
    (mul_pos (sq_pos_of_pos hr) hCmin).le.trans (hvl_m _ hi)
  have hY_mgf := mgf_finsetSum_mul_le_exp_of_hasSakhanenkoCond hCN.2.1 hCN.2.2.1 hsak_Y hρ_le
  have hW_mgf := mgf_finsetSum_mul_le_exp_gaussianReal (a := fun i ↦ -ρ i) hCN.1.1 hCN.1.2.1
    hv_nn hCN.1.2.2
  have hsum_le : ∑ i ∈ J, ρ i ^ 2 * v (i * 2 ^ (M - m)) ≤
      (8 * (nMin : ℝ) * L₀ ^ 2 * Cmax + 1) * t ^ 2 := by
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have hpow2 : ((2 : ℝ) ^ (-(m : ℝ) / 2)) ^ 2 = (2 : ℝ)⁻¹ ^ m := by
      rw [sq, ← Real.rpow_add two_pos, show -(m : ℝ) / 2 + -(m : ℝ) / 2 = -(m : ℝ) by ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
    have hterm_le (i : ℕ) (hi : i ∈ J) :
        ρ i ^ 2 * v (i * 2 ^ (M - m)) ≤ 4 * L₀ ^ 2 * Cmax * (2 : ℝ)⁻¹ ^ m * t ^ 2 := by
      have hd2 : d i ^ 2 ≤ L₀ ^ 2 * (2 : ℝ)⁻¹ ^ m := by
        calc d i ^ 2 = |d i| ^ 2 := (sq_abs _).symm
          _ ≤ (L₀ * (2 : ℝ) ^ (-(m : ℝ) / 2)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hd_le i hi) 2
          _ = L₀ ^ 2 * ((2 : ℝ) ^ (-(m : ℝ) / 2)) ^ 2 := by ring
          _ = L₀ ^ 2 * (2 : ℝ)⁻¹ ^ m := by rw [hpow2]
      have hρ2 : ρ i ^ 2 ≤ 4 * t ^ 2 * (L₀ ^ 2 * (2 : ℝ)⁻¹ ^ m) := by
        dsimp only [ρ]
        rw [show (2 * t * mgfScale n M * d i) ^ 2 =
            4 * t ^ 2 * (mgfScale n M) ^ 2 * d i ^ 2 by ring]
        have hu2 : (mgfScale n M) ^ 2 ≤ 1 := by nlinarith
        calc 4 * t ^ 2 * (mgfScale n M) ^ 2 * d i ^ 2
            ≤ 4 * t ^ 2 * 1 * (L₀ ^ 2 * (2 : ℝ)⁻¹ ^ m) := by gcongr
          _ = 4 * t ^ 2 * (L₀ ^ 2 * (2 : ℝ)⁻¹ ^ m) := by ring
      have hv_ub : v (i * 2 ^ (M - m)) ≤ Cmax := (hvu_m i hi).trans (by nlinarith)
      calc ρ i ^ 2 * v (i * 2 ^ (M - m))
          ≤ (4 * t ^ 2 * (L₀ ^ 2 * (2 : ℝ)⁻¹ ^ m)) * Cmax :=
            mul_le_mul hρ2 hv_ub (hv_nn i hi) (by positivity)
        _ = 4 * L₀ ^ 2 * Cmax * (2 : ℝ)⁻¹ ^ m * t ^ 2 := by ring
    have hbounds := blockMaxLevel_bounds (by omega : 0 < nMin) hn
    rw [← hM] at hbounds
    have hcard : J.card < nMin * 2 ^ (m + 1) := blockIndices_card_lt hbounds.2 hm
    have hpow_cancel : ((2 : ℝ) ^ (m + 1)) * (2 : ℝ)⁻¹ ^ m = 2 := by
      rw [pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]
    calc ∑ i ∈ J, ρ i ^ 2 * v (i * 2 ^ (M - m))
        ≤ ∑ _ ∈ J, (4 * L₀ ^ 2 * Cmax * (2 : ℝ)⁻¹ ^ m * t ^ 2) := Finset.sum_le_sum hterm_le
      _ = (J.card : ℝ) * (4 * L₀ ^ 2 * Cmax * (2 : ℝ)⁻¹ ^ m * t ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((nMin : ℝ) * (2 : ℝ) ^ (m + 1)) * (4 * L₀ ^ 2 * Cmax * (2 : ℝ)⁻¹ ^ m * t ^ 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.le) (by positivity)
      _ = 4 * (nMin : ℝ) * L₀ ^ 2 * Cmax * (((2 : ℝ) ^ (m + 1)) * (2 : ℝ)⁻¹ ^ m) * t ^ 2 := by
          ring
      _ = (8 * (nMin : ℝ) * L₀ ^ 2 * Cmax) * t ^ 2 := by rw [hpow_cancel]; ring
      _ ≤ (8 * (nMin : ℝ) * L₀ ^ 2 * Cmax + 1) * t ^ 2 := by nlinarith [sq_nonneg t]
  have hY_bound : ∫ ω, Real.exp (∑ i ∈ J, ρ i * mainCoupledElem P' P n M v X N m i ω) ∂P ≤
      Real.exp ((8 * (nMin : ℝ) * L₀ ^ 2 * Cmax + 1) * t ^ 2) := by
    have heq_int : (∑ i ∈ J, ρ i ^ 2 * ∫ ω, mainCoupledElem P' P n M v X N m i ω ^ 2 ∂P) =
        ∑ i ∈ J, ρ i ^ 2 * v (i * 2 ^ (M - m)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [integral_sq_mainCoupledElem hCmin hC hr hnMin hn hM hvl hvu hv_eq hX_indep hX_meas
          hN_indep hN_meas hN_law hm hi]
    exact hY_mgf.2.trans (Real.exp_le_exp.mpr (heq_int ▸ hsum_le))
  have hW_bound : ∫ ω, Real.exp (∑ i ∈ J, -ρ i * mainGaussElem P' P n M v X N m i ω) ∂P ≤
      Real.exp ((8 * (nMin : ℝ) * L₀ ^ 2 * Cmax + 1) * t ^ 2) :=
    hW_mgf.2.trans (Real.exp_le_exp.mpr (by simp_rw [neg_sq]; exact hsum_le))
  let F (ω : Ω) : ℝ :=
    Real.exp (∑ i ∈ J, (t * mgfScale n M * d i) * mainCoupledElem P' P n M v X N m i ω)
  let G (ω : Ω) : ℝ :=
    Real.exp (∑ i ∈ J, -(t * mgfScale n M * d i) * mainGaussElem P' P n M v X N m i ω)
  have hF_m : Measurable F :=
    Real.measurable_exp.comp (Finset.measurable_sum _ fun i hi ↦
      measurable_const.mul (hCN.2.1 i hi))
  have hG_m : Measurable G :=
    Real.measurable_exp.comp (Finset.measurable_sum _ fun i hi ↦
      measurable_const.mul (hCN.1.1 i hi))
  have hF_sq : (fun ω ↦ F ω ^ 2) =
      fun ω ↦ Real.exp (∑ i ∈ J, ρ i * mainCoupledElem P' P n M v X N m i ω) := by
    ext ω; dsimp only [F, ρ]
    rw [← Real.exp_nat_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  have hG_sq : (fun ω ↦ G ω ^ 2) =
      fun ω ↦ Real.exp (∑ i ∈ J, -ρ i * mainGaussElem P' P n M v X N m i ω) := by
    ext ω; dsimp only [G, ρ]
    rw [← Real.exp_nat_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  have hFG : (fun ω ↦ F ω * G ω) =
      fun ω ↦ Real.exp (t * mgfScale n M * haarRemErrorSum P' P n M v X N f m ω) := by
    ext ω; dsimp only [F, G, d]
    rw [← Real.exp_add, haarRemErrorSum_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [g]; ring
  simpa only [hFG] using integrable_mul_and_integral_le_of_sq_le hF_m hG_m
    (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
    (hF_sq ▸ hY_mgf.1) (hG_sq ▸ hW_mgf.1) (hF_sq ▸ hY_bound) (hG_sq ▸ hW_bound)

end HaarMGFBounds

end Papers.arxiv_2412_15043
