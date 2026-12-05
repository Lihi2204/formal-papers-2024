/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Boyi Liu, Zhuoran Yang, Zhaoran
   Wang, Mengdi Wang, "Double Duality: Variational Primal-Dual Policy Optimization for
   Constrained Reinforcement Learning", arXiv:2402.10810 (v1), https://arxiv.org/abs/2402.10810v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_10810/README.md.
-/

public import Papers.arxiv_2402_10810.KNRConfidence
public import Papers.arxiv_2402_10810.OnlinePrimalDual
public import Papers.arxiv_2402_10810.GaussianDivergences

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Probability.Kernel.CondExpKernel
import PaperLib.Probability.Martingale.VanRyzin
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.Kernel.Condexp

/-!
# KNR Simulation, Estimation Error, Main Regret/Violation Theorem, and Applications

Formalizes the Kernelized Nonlinear Regulator (KNR) analysis of VPDPO (`alg:OPDO`, `alg:OE`)
from `main.tex` (`arXiv:2402.10810v1`, Secs. 4.1, 4.5, App. B).

## Main declarations

* `Papers.arxiv_2402_10810.knr_valueFun_sub_le_bounded`,
  `Papers.arxiv_2402_10810.knr_simulation_lemma_linear_cost`,
  `Papers.arxiv_2402_10810.knr_norm_kernelEmbedding_sub_le`: KNR simulation lemmas
  (`lem:simulation-lemma1`).
* `Papers.arxiv_2402_10810.knr_norm_sub_apply_le_of_mem_confidenceSet`,
  `Papers.arxiv_2402_10810.knr_optimism_prob`,
  `Papers.arxiv_2402_10810.knrEstErrorBound`,
  `Papers.arxiv_2402_10810.knr_estimation_error_prob`: confidence-ellipsoid optimism and
  non-asymptotic KNR estimation error (`lem:value-difference-knr`, `lem:est-error`,
  `lem:estimate-error`, `eq:bound-trans-norm`).
* `Papers.arxiv_2402_10810.knr_main_regret_and_violation_prob`,
  `Papers.arxiv_2402_10810.knr_unconstrained_regret_prob`,
  `Papers.arxiv_2402_10810.knr_multiObjective_regret_and_violation_prob`,
  `Papers.arxiv_2402_10810.knr_feasibility_regret_prob`: Main KNR Theorem (`thm:main-thm`) and
  Section 4.5 Multi-objective / Feasibility corollaries.

## Source correspondence & errata

Read against `main.tex` (`arXiv:2402.10810v1`, Secs. 4.1, 4.5,
App. B). Repairs: `knrEstErrorBound` retains the exact `√(T * H)` Cauchy–Schwarz factor over `T * H`
terms (`lem:estimate-error`, `main.tex:1181-1184`, `H^{3/2} d` scaling) and the Azuma–Hoeffding
term `H √(2 T log(2 / δ))` (`README.md#formalization-notes`).
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory BigOperators InnerProductSpace
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator
namespace Papers.arxiv_2402_10810

section SimulationLemma
private lemma measurable_norm_toEuclideanLin {α : Type*} [MeasurableSpace α] {d₁ d₂ : ℕ}
    (M : Matrix (Fin d₁) (Fin d₂) ℝ) {f : α → EuclideanSpace ℝ (Fin d₂)} (hf : Measurable f) :
    Measurable fun x ↦ ‖M.toEuclideanLin (f x)‖ :=
  (LinearMap.toContinuousLinearMap M.toEuclideanLin).continuous.norm.measurable.comp hf
private lemma norm_toEuclideanLin_apply_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  rw [Matrix.l2_opNorm_def]; exact (LinearMap.toContinuousLinearMap M.toEuclideanLin).le_opNorm v

/-- **Bounded-cost KNR Simulation Lemma (`lem:simulation-lemma1` step 1, `main.tex:841-847`)**. -/
theorem knr_valueFun_sub_le_bounded {dS d H : ℕ} {A : Type*} [MeasurableSpace A] {σ : ℝ}
    (hσ : 0 < σ) (WStar W : Matrix (Fin dS) (Fin d) ℝ)
    {ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d)} (hϕ : Measurable ϕ)
    (π : MarkovPolicy (EuclideanSpace ℝ (Fin dS)) A H)
    {c : Fin H → EuclideanSpace ℝ (Fin dS) × A → ℝ} (hc : ∀ h, StronglyMeasurable (c h))
    {M_c : ℝ} (hbd : ∀ h sa, |c h sa| ≤ M_c) {V_max : ℝ}
    (hV : ∀ (h : Fin H) (s : EuclideanSpace ℝ (Fin dS)),
      |valueFun (knrEpisodicKernel H W hϕ σ) π c (h.1 + 1) s| ≤ V_max)
    (sBar : EuclideanSpace ℝ (Fin dS)) :
    |valueFun (knrEpisodicKernel H WStar hϕ σ) π c 0 sBar -
      valueFun (knrEpisodicKernel H W hϕ σ) π c 0 sBar| ≤
      V_max * ∑ h : Fin H, ∫ sa, min (‖(WStar - W).toEuclideanLin (ϕ sa)‖ / σ) 2
        ∂stageVisitation (knrEpisodicKernel H WStar hϕ σ) π sBar h := by
  let PStar := knrEpisodicKernel H WStar hϕ σ; let P := knrEpisodicKernel H W hϕ σ
  rw [abs_sub_comm, valueFun_sub_eq_of_same_cost P PStar π hc hbd sBar, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_)
  let V := valueFun P π c (h.1 + 1); have hVmax : 0 ≤ V_max := (abs_nonneg _).trans (hV h 0)
  have hf_sm := valueFun_stronglyMeasurable P π hc (h.1 + 1)
  have hker_sm : StronglyMeasurable fun sa ↦
      kernelEval (P.kernel h) V sa - kernelEval (PStar.kernel h) V sa := by
    simp only [kernelEval_def]; exact hf_sm.integral_kernel.sub hf_sm.integral_kernel
  have hpt sa : |kernelEval (P.kernel h) V sa - kernelEval (PStar.kernel h) V sa| ≤
      V_max * min (‖(WStar - W).toEuclideanLin (ϕ sa)‖ / σ) 2 := by
    simp only [kernelEval_def, V, P, PStar, knrEpisodicKernel_kernel, knrStageKernel_apply]
    have htv := abs_integral_sub_integral_le_multivariateGaussian_iso hσ
      (W.toEuclideanLin (ϕ sa)) (WStar.toEuclideanLin (ϕ sa)) hf_sm.measurable (hV h)
    rwa [norm_sub_rev, ← LinearMap.sub_apply, ← map_sub Matrix.toEuclideanLin] at htv
  have hbd2 sa : V_max * min (‖(WStar - W).toEuclideanLin (ϕ sa)‖ / σ) 2 ≤ 2 * V_max :=
    (mul_le_mul_of_nonneg_left (min_le_right _ 2) hVmax).trans_eq (mul_comm _ _)
  exact abs_integral_le_integral_abs.trans ((integral_mono (Integrable.of_bound
    (continuous_abs.comp_stronglyMeasurable hker_sm).aestronglyMeasurable (2 * V_max)
    (ae_of_all _ fun s ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact (hpt s).trans (hbd2 s)))
    (Integrable.of_bound (((measurable_norm_toEuclideanLin _ hϕ).div_const σ).min
      measurable_const |>.const_mul V_max).stronglyMeasurable.aestronglyMeasurable (2 * V_max)
      (ae_of_all _ fun sa ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg hVmax (le_min (by positivity) zero_le_two))]
        exact hbd2 sa)) hpt).trans_eq (integral_const_mul _ _))

/-- **KNR Simulation Lemma for linear costs (`lem:simulation-lemma1`, `main.tex:830-853`)**. -/
theorem knr_simulation_lemma_linear_cost {dS d dψ H : ℕ} {A : Type*} [MeasurableSpace A]
    {σ B : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B) (WStar W : Matrix (Fin dS) (Fin d) ℝ)
    {ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d)} (hϕ : Measurable ϕ)
    {ψ : Fin H → EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin dψ)}
    (hψ_sm : ∀ h, StronglyMeasurable (ψ h)) (hψ_bd : ∀ h sa, ‖ψ h sa‖ ≤ B)
    (x : EuclideanSpace ℝ (Fin H × Fin dψ)) (hx : ‖x‖ ≤ 1)
    (π : MarkovPolicy (EuclideanSpace ℝ (Fin dS)) A H) (sBar : EuclideanSpace ℝ (Fin dS))
    (hϕ_int : ∀ h : Fin H, Integrable (fun sa ↦ ‖(WStar - W).toEuclideanLin (ϕ sa)‖)
      (stageVisitation (knrEpisodicKernel H WStar hϕ σ) π sBar h)) :
    |valueFun (knrEpisodicKernel H WStar hϕ σ) π (fun h sa ↦ ⟪blockSlice x h, ψ h sa⟫_ℝ) 0 sBar -
      valueFun (knrEpisodicKernel H W hϕ σ) π (fun h sa ↦ ⟪blockSlice x h, ψ h sa⟫_ℝ) 0 sBar| ≤
      (B * Real.sqrt H / σ) * ∑ h : Fin H, ∫ sa, ‖(WStar - W).toEuclideanLin (ϕ sa)‖
        ∂stageVisitation (knrEpisodicKernel H WStar hϕ σ) π sBar h := by
  let c h sa := ⟪blockSlice x h, ψ h sa⟫_ℝ
  have hc h : StronglyMeasurable (c h) := (continuous_inner.comp
    (continuous_const.prodMk continuous_id')).comp_stronglyMeasurable (hψ_sm h)
  have hbd_θ h sa : |c h sa| ≤ B * |‖blockSlice x h‖| := by
    rw [abs_of_nonneg (norm_nonneg _), mul_comm]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hψ_bd h sa)
      (norm_nonneg _))
  have hθ_sq : ∑ h : Fin H, ‖blockSlice x h‖ ^ 2 ≤ 1 := by
    have hx2 : ‖x‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg x) hx 2
    rw [EuclideanSpace.norm_sq_eq x, Fintype.sum_prod_type] at hx2
    exact (Finset.sum_le_sum fun h _ ↦ by rw [EuclideanSpace.norm_sq_eq]; simp [blockSlice_apply]
      ).trans hx2
  have hsum_le : (∑ h : Fin H, ∫ sa, min (‖(WStar - W).toEuclideanLin (ϕ sa)‖ / σ) 2
        ∂stageVisitation (knrEpisodicKernel H WStar hϕ σ) π sBar h) ≤
      (∑ h : Fin H, ∫ sa, ‖(WStar - W).toEuclideanLin (ϕ sa)‖
        ∂stageVisitation (knrEpisodicKernel H WStar hϕ σ) π sBar h) / σ := by
    rw [Finset.sum_div]; refine Finset.sum_le_sum fun h _ ↦ ?_; rw [← integral_div]
    exact integral_mono (Integrable.of_bound (((measurable_norm_toEuclideanLin (WStar - W)
      hϕ).div_const σ).min measurable_const).stronglyMeasurable.aestronglyMeasurable 2
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (le_min (by positivity) zero_le_two)]; exact min_le_right _ _))
      ((hϕ_int h).div_const σ) fun _ ↦ min_le_left _ _
  refine (knr_valueFun_sub_le_bounded hσ WStar W hϕ π hc (fun h sa ↦ (hbd_θ h sa).trans (by
    rw [abs_of_nonneg (norm_nonneg _)]; exact mul_le_of_le_one_right hB (le_of_sq_le_sq (by
      rw [one_pow]; exact (Finset.single_le_sum (f := fun h' : Fin H ↦ ‖blockSlice x h'‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ h)).trans hθ_sq) zero_le_one)))
    (fun h s ↦ abs_valueFun_le_sqrt _ π hc hB hθ_sq hbd_θ h.isLt s) sBar).trans
    ((mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hB (Real.sqrt_nonneg H))).trans_eq (by ring))

/-- **Norm Simulation Lemma for kernel embeddings (`main.tex:1156-1161`)**. -/
theorem knr_norm_kernelEmbedding_sub_le {dS d dψ H : ℕ} {A : Type*} [MeasurableSpace A]
    {σ B : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B) (WStar W : Matrix (Fin dS) (Fin d) ℝ)
    {ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d)} (hϕ : Measurable ϕ)
    {ψ : Fin H → EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin dψ)}
    (hψ_sm : ∀ h, StronglyMeasurable (ψ h)) (hψ_bd : ∀ h sa, ‖ψ h sa‖ ≤ B)
    (π : MarkovPolicy (EuclideanSpace ℝ (Fin dS)) A H) (sBar : EuclideanSpace ℝ (Fin dS))
    (hϕ_int : ∀ h : Fin H, Integrable (fun sa ↦ ‖(WStar - W).toEuclideanLin (ϕ sa)‖)
      (stageVisitation (knrEpisodicKernel H WStar hϕ σ) π sBar h)) :
    ‖kernelEmbedding (knrEpisodicKernel H WStar hϕ σ) ψ π sBar -
      kernelEmbedding (knrEpisodicKernel H W hϕ σ) ψ π sBar‖ ≤
      (B * Real.sqrt H / σ) * ∑ h : Fin H, ∫ sa, ‖(WStar - W).toEuclideanLin (ϕ sa)‖
        ∂stageVisitation (knrEpisodicKernel H WStar hϕ σ) π sBar h := by
  let PStar := knrEpisodicKernel H WStar hϕ σ; let P := knrEpisodicKernel H W hϕ σ
  let dΨ := kernelEmbedding PStar ψ π sBar - kernelEmbedding P ψ π sBar
  by_cases hdΨ : dΨ = 0
  · change ‖dΨ‖ ≤ _; rw [hdΨ, norm_zero]; positivity
  · have hpos : 0 < ‖dΨ‖ := norm_pos_iff.2 hdΨ
    have hdual : ‖dΨ‖ = ⟪‖dΨ‖⁻¹ • dΨ, kernelEmbedding PStar ψ π sBar⟫_ℝ -
        ⟪‖dΨ‖⁻¹ • dΨ, kernelEmbedding P ψ π sBar⟫_ℝ := by
      rw [← inner_sub_right]; change ‖dΨ‖ = ⟪‖dΨ‖⁻¹ • dΨ, dΨ⟫_ℝ
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hpos.ne', one_mul]
    change ‖dΨ‖ ≤ _; rw [hdual, inner_kernelEmbedding_eq_valueFun PStar hψ_sm hψ_bd,
      inner_kernelEmbedding_eq_valueFun P hψ_sm hψ_bd]
    exact (le_abs_self _).trans (knr_simulation_lemma_linear_cost hσ hB WStar W hϕ hψ_sm hψ_bd
      (‖dΨ‖⁻¹ • dΨ) (by simp [norm_smul, inv_mul_cancel₀ hpos.ne']) π sBar hϕ_int)
end SimulationLemma

section ConfidenceAndBoundHelpers
private lemma knrConfidenceSet_mono {Ω A : Type*} {dS d H : ℕ} {lam R₁ R₂ : ℝ} (hR : R₁ ≤ R₂)
    {ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d)}
    {sa : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A}
    {sNext : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS)} {t : ℕ} {ω : Ω}
    {W : Matrix (Fin dS) (Fin d) ℝ} (hW : W ∈ knrConfidenceSet lam ϕ sa sNext R₁ t ω) :
    W ∈ knrConfidenceSet lam ϕ sa sNext R₂ t ω :=
  let h := mem_knrConfidenceSet_iff.1 hW; mem_knrConfidenceSet_iff.2 ⟨h.1.trans hR, h.2⟩
private lemma optimism_mixed_of_kernel_set {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {H d : ℕ} (T : ℕ) (PStar : EpisodicKernel S A H) {B : ℝ}
    {ψ : Fin H → S × A → EuclideanSpace ℝ (Fin d)} (hψ_sm : ∀ h, StronglyMeasurable (ψ h))
    (hψ_bd : ∀ h p, ‖ψ h p‖ ≤ B) (sBar : S) (C : ℕ → Set (EpisodicKernel S A H))
    (PAlg : ℕ → EpisodicKernel S A H) (πAlg : ℕ → MarkovPolicy S A H)
    (θ : ℕ → EuclideanSpace ℝ (Fin H × Fin d)) (mStar : MixedPolicy S A H)
    (hmem : ∀ t < T, PStar ∈ C t) (hopt : ∀ t < T, ∀ π P, P ∈ C t →
      valueFun (PAlg t) (πAlg t) (fun h p ↦ ⟪blockSlice (θ t) h, ψ h p⟫_ℝ) 0 sBar ≤
      valueFun P π (fun h p ↦ ⟪blockSlice (θ t) h, ψ h p⟫_ℝ) 0 sBar) :
    ∑ t ∈ Finset.range T, ⟪θ t, kernelEmbedding (PAlg t) ψ (πAlg t) sBar -
      mixedKernelEmbedding PStar ψ mStar sBar⟫_ℝ ≤ 0 := by
  refine Finset.sum_nonpos fun t ht ↦ ?_; have htT := Finset.mem_range.1 ht
  rw [show kernelEmbedding (PAlg t) ψ (πAlg t) sBar - mixedKernelEmbedding PStar ψ mStar sBar =
      ∑ i, mStar.weights i • (kernelEmbedding (PAlg t) ψ (πAlg t) sBar -
        kernelEmbedding PStar ψ (mStar.policies i) sBar) by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, mStar.sum_weights, one_smul,
      ← mixedKernelEmbedding_def], inner_sum]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [real_inner_smul_right, inner_sub_right, inner_kernelEmbedding_eq_valueFun (PAlg t) hψ_sm
    hψ_bd, inner_kernelEmbedding_eq_valueFun PStar hψ_sm hψ_bd]
  exact mul_nonpos_of_nonneg_of_nonpos (mStar.weights_nonneg i)
    (sub_nonpos.2 (hopt t htT (mStar.policies i) PStar (hmem t htT)))

/-- **Pointwise confidence-ellipsoid transition error (`eq:bound-trans-norm`)**. -/
theorem knr_norm_sub_apply_le_of_mem_confidenceSet {Ω A : Type*} {dS d H : ℕ} {lam R : ℝ}
    (hlam : 0 < lam) {ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d)}
    {sa : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A}
    {sNext : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS)} {t : ℕ} {ω : Ω}
    {W₁ W₂ : Matrix (Fin dS) (Fin d) ℝ} (hW₁ : W₁ ∈ knrConfidenceSet lam ϕ sa sNext R t ω)
    (hW₂ : W₂ ∈ knrConfidenceSet lam ϕ sa sNext R t ω) (sa₀ : EuclideanSpace ℝ (Fin dS) × A) :
    ‖(W₁ - W₂).toEuclideanLin (ϕ sa₀)‖ ≤
      2 * Real.sqrt R * ‖((CFC.sqrt (knrGram lam ϕ sa t ω))⁻¹).toEuclideanLin (ϕ sa₀)‖ := by
  let Λ := knrGram lam ϕ sa t ω; let W0 := knrRidgeEst lam ϕ sa sNext t ω
  have happ : (W₁ - W₂).toEuclideanLin (ϕ sa₀) =
      ((W₁ - W₂) * CFC.sqrt Λ).toEuclideanLin (((CFC.sqrt Λ)⁻¹).toEuclideanLin (ϕ sa₀)) := by
    have hunit := (Matrix.isUnit_iff_isUnit_det _).1
      ((posDef_knrGram hlam ϕ sa t ω).isStrictlyPositive.isUnit_cfcSqrt Λ)
    conv_lhs => rw [show W₁ - W₂ = ((W₁ - W₂) * CFC.sqrt Λ) * (CFC.sqrt Λ)⁻¹ by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2)]
  have hop : ‖(W₁ - W₂).toEuclideanLin (ϕ sa₀)‖ ≤
      ‖(W₁ - W₂) * CFC.sqrt Λ‖ * ‖((CFC.sqrt Λ)⁻¹).toEuclideanLin (ϕ sa₀)‖ :=
    happ ▸ norm_toEuclideanLin_apply_le _ _
  have hdiff : ‖(W₁ - W₂) * CFC.sqrt Λ‖ ≤ 2 * Real.sqrt R := by
    rw [show (W₁ - W₂) * CFC.sqrt Λ = (W₁ - W0) * CFC.sqrt Λ - (W₂ - W0) * CFC.sqrt Λ by
      rw [← Matrix.sub_mul]; congr 1; abel]
    linarith [Real.le_sqrt_of_sq_le (mem_knrConfidenceSet_iff.1 hW₁).1,
      Real.le_sqrt_of_sq_le (mem_knrConfidenceSet_iff.1 hW₂).1,
      norm_sub_le ((W₁ - W0) * CFC.sqrt Λ) ((W₂ - W0) * CFC.sqrt Λ)]
  exact hop.trans (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _))

/-- Explicit non-asymptotic KNR estimation-error bound (`lem:est-error`, `lem:estimate-error`). -/
def knrEstErrorBound (dS d H T : ℕ) (B σ δ : ℝ) : ℝ := let lam := max (σ ^ 2) 1
  (B * Real.sqrt H / σ) * (2 * Real.sqrt (knrMaxRadius dS d H T lam σ δ)) *
    (Real.sqrt ((T : ℝ) * (H : ℝ)) * Real.sqrt (2 * (H : ℝ) * (d : ℝ) *
      Real.log (1 + (T : ℝ) * (H : ℝ) / ((d : ℝ) * lam))) +
      (H : ℝ) * Real.sqrt (2 * (T : ℝ) * Real.log (2 / δ)))
theorem knrEstErrorBound_def (dS d H T : ℕ) (B σ δ : ℝ) :
    knrEstErrorBound dS d H T B σ δ = let lam := max (σ ^ 2) 1
      (B * Real.sqrt H / σ) * (2 * Real.sqrt (knrMaxRadius dS d H T lam σ δ)) *
        (Real.sqrt ((T : ℝ) * (H : ℝ)) * Real.sqrt (2 * (H : ℝ) * (d : ℝ) *
          Real.log (1 + (T : ℝ) * (H : ℝ) / ((d : ℝ) * lam))) +
          (H : ℝ) * Real.sqrt (2 * (T : ℝ) * Real.log (2 / δ))) := by unfold knrEstErrorBound; rfl
private lemma knrMaxRadius_nonneg_of_le_two {dS d H T : ℕ} {lam σ δ : ℝ} (hlam : 0 < lam)
    (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) : 0 ≤ knrMaxRadius dS d H T lam σ δ := by
  rw [knrMaxRadius_def]; have h1 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)
  have h2 : 0 ≤ Real.log (1 + (T : ℝ) * (H : ℝ) / ((d : ℝ) * lam)) :=
    Real.log_nonneg (by linarith [show 0 ≤ (T : ℝ) * (H : ℝ) / ((d : ℝ) * lam) by positivity])
  have h3 := Real.log_nonneg ((one_le_div hδ0).2 hδ2); positivity
theorem knrEstErrorBound_nonneg {dS d H T : ℕ} {B σ δ : ℝ} (hB : 0 ≤ B) (hσ : 0 < σ)
    (hδ : 0 < δ) (hδ2 : δ ≤ 2) : 0 ≤ knrEstErrorBound dS d H T B σ δ := by
  rw [knrEstErrorBound_def]
  have hR := knrMaxRadius_nonneg_of_le_two (dS := dS) (d := d) (H := H) (T := T)
    (lam := max (σ ^ 2) 1) (σ := σ) (lt_of_lt_of_le zero_lt_one (le_max_right _ 1)) hδ hδ2
  positivity
private lemma measurable_knrGram_entry {Ω A : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace A]
    {ℱ : Filtration ℕ m0} {dS d H : ℕ} (lam : ℝ)
    {ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d)} (hϕ : Measurable ϕ)
    {saHist : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A}
    (hsa_meas : ∀ τ (h : Fin H), Measurable[ℱ (τ * H + h.1)] (saHist τ h)) (t i j : _) :
    Measurable[ℱ (t * H)] (fun ω ↦ knrGram lam ϕ saHist t ω i j) := by
  simp only [knrGram_eq_add_sum, Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  refine measurable_const.add
    (Finset.measurable_sum _ fun τ hτ ↦ Finset.measurable_sum _ fun h _ ↦ ?_)
  have hc k : Measurable[ℱ (t * H)] (fun ω ↦ (ϕ (saHist τ h ω)) k) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable.comp (hϕ.comp ((hsa_meas τ h).mono
      (ℱ.mono (by have := Finset.mem_range.1 hτ; have := h.isLt; nlinarith)) le_rfl))
  exact (hc i).mul (hc j)
private lemma measurable_matrix_det {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : ∀ i j, Measurable[m] (fun ω ↦ M ω i j)) :
    Measurable[m] (fun ω ↦ (M ω).det) := by
  simp only [Matrix.det_apply']; exact Finset.measurable_sum _ fun p _ ↦
    measurable_const.mul (Finset.measurable_prod _ fun i _ ↦ hM (p i) i)
private lemma measurable_knrGram_inv_entry {Ω A : Type*} {m0 : MeasurableSpace Ω}
    [MeasurableSpace A] {ℱ : Filtration ℕ m0} {dS d H : ℕ} (lam : ℝ)
    {ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d)} (hϕ : Measurable ϕ)
    {saHist : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A}
    (hsa_meas : ∀ τ (h : Fin H), Measurable[ℱ (τ * H + h.1)] (saHist τ h)) (t : ℕ)
    (i j : Fin d) : Measurable[ℱ (t * H)] (fun ω ↦ (knrGram lam ϕ saHist t ω)⁻¹ i j) := by
  have hM := measurable_knrGram_entry lam hϕ hsa_meas t
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  refine (measurable_matrix_det hM).inv.mul (by
    simp only [Matrix.adjugate_apply]; refine measurable_matrix_det fun a b ↦ ?_
    by_cases ha : a = j <;> [subst ha; simpa [Matrix.updateRow_ne ha] using hM a b]
    simp [Matrix.updateRow_self, measurable_const])
private lemma inv_sqrt_norm_le_one {d : ℕ} {lam : ℝ} (hlam : 1 ≤ lam)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM_ge : lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ M)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ ≤ 1) : ‖((CFC.sqrt M)⁻¹).toEuclideanLin v‖ ≤ 1 := by
  have hM : M.PosDef := by simpa [add_sub_cancel] using ((Matrix.PosDef.one (n := Fin d)
    (R := ℝ)).smul (lt_of_lt_of_le zero_lt_one hlam)).add_posSemidef (Matrix.le_iff.1 hM_ge)
  have h1M : (1 : Matrix (Fin d) (Fin d) ℝ) ≤ M := Matrix.le_iff.2 (by
    rw [show M - 1 = (M - lam • 1) + (lam - 1) • (1 : Matrix (Fin d) (Fin d) ℝ) by
      rw [sub_smul, one_smul]; abel]
    exact (Matrix.le_iff.1 hM_ge).add (Matrix.PosSemidef.one.smul (sub_nonneg.2 hlam)))
  have hq := (Matrix.le_iff.1 (by simpa using Matrix.PosDef.inv_le_inv Matrix.PosDef.one h1M)
    ).re_dotProduct_nonneg v.ofLp
  simp only [star_trivial, RCLike.re_to_real, Matrix.sub_mulVec, dotProduct_sub,
    show v.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ v.ofLp = ‖v‖ ^ 2 by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq],
    show v.ofLp ⬝ᵥ (M⁻¹) *ᵥ v.ofLp = ⟪v, (M⁻¹).toEuclideanLin v⟫_ℝ by
      simp [PiLp.inner_apply, dotProduct, mul_comm]] at hq
  refine le_of_sq_le_sq ?_ zero_le_one; rw [norm_inv_cfcSqrt_toEuclideanLin_sq hM, one_pow]
  nlinarith [pow_le_pow_left₀ (norm_nonneg v) hv 2]
private lemma knrGram_ge_lam_one {Ω A : Type*} {dS d H : ℕ} (lam : ℝ)
    (ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d))
    (saHist : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A) (t : ℕ) (ω : Ω) :
    lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ knrGram lam ϕ saHist t ω := by
  rw [Matrix.le_iff, knrGram_eq_add_sum, add_sub_cancel_left]
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) .zero fun τ _ ↦
    Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) .zero fun h _ ↦ by
      simpa using Matrix.posSemidef_vecMulVec_self_star (ϕ (saHist τ h ω)).ofLp
end ConfidenceAndBoundHelpers

section StochasticKNR
variable {Ω A : Type*} {m0 : MeasurableSpace Ω} [StandardBorelSpace Ω] [MeasurableSpace A]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}

private lemma knr_condExp_potential_ae_eq {dS d H : ℕ} {lam σ : ℝ} (hlam : 1 ≤ lam)
    (WStar : Matrix (Fin dS) (Fin d) ℝ)
    {ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d)} (hϕ : Measurable ϕ)
    (hϕ_bd : ∀ p, ‖ϕ p‖ ≤ 1) (sBar : EuclideanSpace ℝ (Fin dS))
    (saHist : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A)
    (hsa_meas : ∀ τ (h : Fin H), Measurable[ℱ (τ * H + h.1)] (saHist τ h))
    (πAlg : ℕ → Ω → MarkovPolicy (EuclideanSpace ℝ (Fin dS)) A H) {t : ℕ}
    (hrollout : ∀ h : Fin H, ∀ᵐ ω ∂μ.trim (ℱ.le (t * H)),
      (condExpKernel μ (ℱ (t * H)) ω).map (saHist t h) =
        stageVisitation (knrEpisodicKernel H WStar hϕ σ) (πAlg t ω) sBar h) :
    let K : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦ (CFC.sqrt (knrGram lam ϕ saHist t ω))⁻¹
    (μ[fun ω ↦ ∑ h : Fin H, ‖(K ω).toEuclideanLin (ϕ (saHist t h ω))‖ | ℱ (t * H)] =ᵐ[μ]
      fun ω ↦ ∑ h : Fin H, ∫ sa, ‖(K ω).toEuclideanLin (ϕ sa)‖
        ∂stageVisitation (knrEpisodicKernel H WStar hϕ σ) (πAlg t ω) sBar h) ∧
    StronglyMeasurable[ℱ ((t + 1) * H)]
      (fun ω ↦ ∑ h : Fin H, ‖(K ω).toEuclideanLin (ϕ (saHist t h ω))‖) ∧
    (∀ ω, 0 ≤ (∑ h : Fin H, ‖(K ω).toEuclideanLin (ϕ (saHist t h ω))‖) ∧
      (∑ h : Fin H, ‖(K ω).toEuclideanLin (ϕ (saHist t h ω))‖) ≤ (H : ℝ)) := by
  intro K; have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hterm_m h : Measurable[ℱ ((t + 1) * H)]
      (fun ω ↦ ‖(K ω).toEuclideanLin (ϕ (saHist t h ω))‖) := by
    rw [show (fun ω ↦ ‖(K ω).toEuclideanLin (ϕ (saHist t h ω))‖) = fun ω ↦ Real.sqrt
        (∑ i : Fin d, ∑ j : Fin d, ϕ (saHist t h ω) i *
          ((knrGram lam ϕ saHist t ω)⁻¹ i j * ϕ (saHist t h ω) j)) from funext fun ω ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_inv_cfcSqrt_toEuclideanLin_sq
        (posDef_knrGram hlam0 ϕ saHist t ω)]
      congr 1; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        mul_comm (ϕ (saHist t h ω) _) _]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul]]
    have hinv i j := (measurable_knrGram_inv_entry lam hϕ hsa_meas t i j).mono
      (ℱ.mono (Nat.mul_le_mul_right H (Nat.le_succ t))) le_rfl
    have hv i := (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
      (hϕ.comp ((hsa_meas t h).mono (ℱ.mono
        ((Nat.add_le_add_left h.isLt.le _).trans_eq (Nat.succ_mul t H).symm)) le_rfl))
    exact (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      (hv i).mul ((hinv i j).mul (hv j))).sqrt
  have hbd_term ω sa : ‖(K ω).toEuclideanLin (ϕ sa)‖ ≤ 1 :=
    inv_sqrt_norm_le_one hlam (knrGram_ge_lam_one lam ϕ saHist t ω) (hϕ_bd sa)
  have hterm_int h : Integrable (fun ω ↦ ‖(K ω).toEuclideanLin (ϕ (saHist t h ω))‖) μ :=
    Integrable.of_bound ((hterm_m h).mono (ℱ.le _) le_rfl).stronglyMeasurable.aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd_term ω _)
  have hG_all : ∀ᵐ ω ∂μ, ∀ᵐ y ∂condExpKernel μ (ℱ (t * H)) ω,
      knrGram lam ϕ saHist t y = knrGram lam ϕ saHist t ω := by
    have hG_bd ω (i j : Fin d) : |knrGram lam ϕ saHist t ω i j| ≤ lam + (t * H : ℝ) := by
      rw [knrGram_eq_add_sum, Matrix.add_apply, Matrix.sum_apply]
      refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
      · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
        split_ifs <;> simp [abs_of_nonneg hlam0.le, hlam0.le]
      · refine (Finset.sum_le_sum (g := fun _ ↦ (H : ℝ)) fun τ _ ↦ ?_).trans_eq (by simp)
        rw [Matrix.sum_apply]; refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun h _ ↦ ?_).trans_eq (by simp))
        simpa [Matrix.vecMulVec_apply, abs_mul] using mul_le_mul
          ((PiLp.norm_apply_le _ i).trans (hϕ_bd _)) ((PiLp.norm_apply_le _ j).trans (hϕ_bd _))
          (abs_nonneg _) zero_le_one
    exact (ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      let hm := measurable_knrGram_entry lam hϕ hsa_meas t i j
      ae_ae_eq_const_condExpKernel (ℱ.le (t * H)) (MemLp.of_bound (hm.stronglyMeasurable.mono
        (ℱ.le _)).aestronglyMeasurable (lam + (t * H : ℝ)) (ae_of_all _ fun ω ↦ by
          simpa [Real.norm_eq_abs] using hG_bd ω i j)) hm.stronglyMeasurable.aestronglyMeasurable
    ).mono fun ω hω ↦ (ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hω i j).mono fun _ hy ↦
      Matrix.ext hy
  have hterm_ce h : μ[fun ω ↦ ‖(K ω).toEuclideanLin (ϕ (saHist t h ω))‖ | ℱ (t * H)] =ᵐ[μ]
      fun ω ↦ ∫ sa, ‖(K ω).toEuclideanLin (ϕ sa)‖
        ∂stageVisitation (knrEpisodicKernel H WStar hϕ σ) (πAlg t ω) sBar h := by
    filter_upwards [condExp_ae_eq_integral_condExpKernel (ℱ.le (t * H)) (hterm_int h), hG_all,
      ae_of_ae_trim (ℱ.le (t * H)) (hrollout h)] with ω hce hG_ω hmap
    rw [hce, integral_congr_ae (hG_ω.mono fun y hy ↦ congrArg (fun M ↦
      ‖((CFC.sqrt M)⁻¹).toEuclideanLin (ϕ (saHist t h y))‖) hy), ← hmap]
    exact (integral_map ((hsa_meas t h).mono (ℱ.le _) le_rfl).aemeasurable
      (measurable_norm_toEuclideanLin (K ω) hϕ).aestronglyMeasurable).symm
  refine ⟨?_, (Finset.measurable_sum _ fun h _ ↦ hterm_m h).stronglyMeasurable, fun ω ↦
    ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
      (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ hbd_term ω _).trans_eq (by simp)⟩⟩
  filter_upwards [condExp_finsetSum (s := (Finset.univ : Finset (Fin H)))
    (f := fun h ω ↦ ‖(K ω).toEuclideanLin (ϕ (saHist t h ω))‖) (fun h _ ↦ hterm_int h)
    (ℱ (t * H)), ae_all_iff.2 hterm_ce] with ω hsum hω
  rw [show (fun ω' ↦ ∑ h : Fin H, ‖(K ω').toEuclideanLin (ϕ (saHist t h ω'))‖) =
    ∑ h : Fin H, fun ω' ↦ ‖(K ω').toEuclideanLin (ϕ (saHist t h ω'))‖ from
    funext fun _ ↦ by simp, hsum, Finset.sum_apply]; exact Finset.sum_congr rfl fun h _ ↦ hω h

/-- **KNR Optimism (`lem:value-difference-knr`, `main.tex:1110-1120`)**. -/
theorem knr_optimism_prob {dS d dψ H T : ℕ} {lam σ δ Γ : ℝ} (hlam : 0 < lam) (hσ : 0 < σ)
    (hδ : 0 < δ) (hΓ : 0 ≤ Γ) {WStar : Matrix (Fin dS) (Fin d) ℝ} (hWStar : ‖WStar‖ ≤ 1)
    {ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d)} (hϕ : Measurable ϕ)
    (hϕ_bd : ∀ p, ‖ϕ p‖ ≤ 1) {ψ : Fin H → EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin dψ)}
    (hψ_sm : ∀ h, StronglyMeasurable (ψ h)) {B : ℝ} (hψ_bd : ∀ h p, ‖ψ h p‖ ≤ B)
    (sBar : EuclideanSpace ℝ (Fin dS)) (saHist : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A)
    (hsa_meas : ∀ τ (h : Fin H), Measurable[ℱ (τ * H + h.1)] (saHist τ h))
    {sNext ε : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS)}
    (hε_meas : ∀ τ (h : Fin H), Measurable[ℱ (τ * H + h.1 + 1)] (ε τ h))
    (hε_subG : ∀ τ (h : Fin H), ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin dS)) 1,
      HasCondSubgaussianMGF (ℱ (τ * H + h.1)) (ℱ.le _) (fun ω ↦ ⟪w, ε τ h ω⟫_ℝ)
        ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    (hsNext : ∀ τ (h : Fin H) ω, sNext τ h ω = WStar.toEuclideanLin (ϕ (saHist τ h ω)) + ε τ h ω)
    (WAlg : ℕ → Ω → Matrix (Fin dS) (Fin d) ℝ)
    (πAlg : ℕ → Ω → MarkovPolicy (EuclideanSpace ℝ (Fin dS)) A H)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin H × Fin dψ))
    (mStar : MixedPolicy (EuclideanSpace ℝ (Fin dS)) A H)
    (hopt : ∀ t < T, ∀ ω,
        WStar ∈ knrConfidenceSet lam ϕ saHist sNext (knrMaxRadius dS d H T lam σ δ) t ω →
        ∀ (π : MarkovPolicy (EuclideanSpace ℝ (Fin dS)) A H) (W : Matrix (Fin dS) (Fin d) ℝ),
        W ∈ knrConfidenceSet lam ϕ saHist sNext (knrMaxRadius dS d H T lam σ δ) t ω →
      valueFun (knrEpisodicKernel H (WAlg t ω) hϕ σ) (πAlg t ω)
          (fun h p ↦ ⟪blockSlice (θ t ω) h, ψ h p⟫_ℝ) 0 sBar ≤
        valueFun (knrEpisodicKernel H W hϕ σ) π (fun h p ↦ ⟪blockSlice (θ t ω) h, ψ h p⟫_ℝ)
          0 sBar) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ / 2 ≤ μ.real E ∧ 1 - δ ≤ μ.real E ∧ ∀ ω ∈ E,
      (∑ t ∈ Finset.range T, ⟪θ t ω, kernelEmbedding (knrEpisodicKernel H (WAlg t ω) hϕ σ)
        ψ (πAlg t ω) sBar - mixedKernelEmbedding (knrEpisodicKernel H WStar hϕ σ) ψ mStar sBar⟫_ℝ
        ≤ 0) ∧
      (∑ t ∈ Finset.range T, ⟪θ t ω, kernelEmbedding (knrEpisodicKernel H (WAlg t ω) hϕ σ)
        ψ (πAlg t ω) sBar - mixedKernelEmbedding (knrEpisodicKernel H WStar hϕ σ)
        ψ mStar sBar⟫_ℝ ≤ (1 + Γ) * Real.sqrt H) := by
  obtain ⟨E, hEm, hEprob, hEsub⟩ := knr_forall_mem_confidenceSet_prob (μ := μ) hlam hσ hδ hWStar
    hϕ hsa_meas hε_meas hε_subG hsNext
  refine ⟨E, hEm, hEprob, by linarith, fun ω hω ↦ ?_⟩
  have hW_mem t (ht : t < T) :
      WStar ∈ knrConfidenceSet lam ϕ saHist sNext (knrMaxRadius dS d H T lam σ δ) t ω :=
    knrConfidenceSet_mono
      (knrUniformRadius_le_knrMaxRadius hlam hδ hϕ_bd saHist ht.le ω) (hEsub ω hω t)
  have hle0 := optimism_mixed_of_kernel_set T (knrEpisodicKernel H WStar hϕ σ) hψ_sm hψ_bd sBar
    (fun t ↦ knrKernelConfidenceSet H lam hϕ σ saHist sNext (knrMaxRadius dS d H T lam σ δ) t ω)
    (fun t ↦ knrEpisodicKernel H (WAlg t ω) hϕ σ) (fun t ↦ πAlg t ω) (fun t ↦ θ t ω) mStar
    (fun t ht ↦ (mem_knrKernelConfidenceSet_iff hϕ).2 ⟨WStar, hW_mem t ht, rfl⟩)
    (fun t ht π P hP ↦ by
      obtain ⟨W, hW, rfl⟩ := (mem_knrKernelConfidenceSet_iff hϕ).1 hP
      exact hopt t ht ω (hW_mem t ht) π W hW)
  exact ⟨hle0, hle0.trans (mul_nonneg (by linarith) (Real.sqrt_nonneg H))⟩

section KNRShared
variable {dS d dψ H T : ℕ} {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hT : 0 < T)
  {WStar : Matrix (Fin dS) (Fin d) ℝ} (hWStar : ‖WStar‖ ≤ 1)
  {ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d)} (hϕ : Measurable ϕ)
  (hϕ_bd : ∀ p, ‖ϕ p‖ ≤ 1) (sBar : EuclideanSpace ℝ (Fin dS))
  (saHist : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A)
  (hsa_meas : ∀ τ (h : Fin H), Measurable[ℱ (τ * H + h.1)] (saHist τ h))
  {sNext ε : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS)}
  (hε_meas : ∀ τ (h : Fin H), Measurable[ℱ (τ * H + h.1 + 1)] (ε τ h))
  (hε_subG : ∀ τ (h : Fin H), ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin dS)) 1,
    HasCondSubgaussianMGF (ℱ (τ * H + h.1)) (ℱ.le _) (fun ω ↦ ⟪w, ε τ h ω⟫_ℝ)
      ⟨σ ^ 2, sq_nonneg σ⟩ μ)
  (hsNext : ∀ τ (h : Fin H) ω, sNext τ h ω = WStar.toEuclideanLin (ϕ (saHist τ h ω)) + ε τ h ω)
  (WAlg : ℕ → Ω → Matrix (Fin dS) (Fin d) ℝ)
  (hWAlg_mem : ∀ t < T, ∀ ω,
    WStar ∈ knrConfidenceSet (max (σ ^ 2) 1) ϕ saHist sNext
      (knrMaxRadius dS d H T (max (σ ^ 2) 1) σ δ) t ω →
    WAlg t ω ∈ knrConfidenceSet (max (σ ^ 2) 1) ϕ saHist sNext
      (knrMaxRadius dS d H T (max (σ ^ 2) 1) σ δ) t ω)
  (πAlg : ℕ → Ω → MarkovPolicy (EuclideanSpace ℝ (Fin dS)) A H)
  (hrollout : ∀ t < T, ∀ h : Fin H, ∀ᵐ ω ∂μ.trim (ℱ.le (t * H)),
    (condExpKernel μ (ℱ (t * H)) ω).map (saHist t h) =
      stageVisitation (knrEpisodicKernel H WStar hϕ σ) (πAlg t ω) sBar h)
include ℱ hσ hδ hWStar hϕ_bd hsa_meas hε_meas hε_subG hsNext hWAlg_mem hrollout

/-- **KNR Estimation Error (`lem:est-error`, `lem:estimate-error`,
`main.tex:855-862, 1149-1203`)**. -/
theorem knr_estimation_error_prob {B : ℝ} (hB : 0 ≤ B)
    {ψ : Fin H → EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin dψ)}
    (hψ_sm : ∀ h, StronglyMeasurable (ψ h)) (hψ_bd : ∀ h p, ‖ψ h p‖ ≤ B) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧ ∀ ω ∈ E,
      (∀ t < T, knrEpisodicKernel H WStar hϕ σ ∈ knrKernelConfidenceSet H (max (σ ^ 2) 1) hϕ σ
        saHist sNext (knrMaxRadius dS d H T (max (σ ^ 2) 1) σ δ) t ω) ∧
      (T : ℝ) * ‖mixedKernelEmbedding (knrEpisodicKernel H WStar hϕ σ) ψ
          (uniformMixPolicy hT fun t ↦ πAlg t.1 ω) sBar -
        (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T,
          kernelEmbedding (knrEpisodicKernel H (WAlg t ω) hϕ σ) ψ (πAlg t ω) sBar‖ ≤
        knrEstErrorBound dS d H T B σ δ := by
  by_cases hδ2 : 2 ≤ δ
  · exact ⟨∅, MeasurableSet.empty, by rw [measureReal_empty]; linarith, fun _ h ↦ h.elim⟩
  push Not at hδ2; let PStar := knrEpisodicKernel H WStar hϕ σ; let lam := max (σ ^ 2) 1
  have hlam1 : 1 ≤ lam := le_max_right _ _; have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  obtain ⟨E_cb, hEcb_m, hEcb_p, hEcb_sub⟩ := knr_forall_mem_confidenceSet_prob (μ := μ) hlam0 hσ hδ
    hWStar hϕ hsa_meas hε_meas hε_subG hsNext
  by_cases hH : H = 0
  · subst hH; refine ⟨E_cb, hEcb_m, by linarith, fun ω hω ↦ ⟨fun t ht ↦
      (mem_knrKernelConfidenceSet_iff hϕ).2 ⟨WStar, knrConfidenceSet_mono
        (knrUniformRadius_le_knrMaxRadius hlam0 hδ hϕ_bd saHist ht.le ω) (hEcb_sub ω hω t), rfl⟩,
      by have hz (P : EpisodicKernel (EuclideanSpace ℝ (Fin dS)) A 0) π :
            kernelEmbedding P ψ π sBar = 0 := by ext ⟨h, _⟩; exact Fin.elim0 h
         simp [mixedKernelEmbedding_uniformMix, hz, knrEstErrorBound_def]⟩⟩
  · let 𝒢 : Filtration ℕ m0 := ⟨fun t ↦ ℱ (t * H),
      fun _ _ h ↦ ℱ.mono (Nat.mul_le_mul_right H h), fun t ↦ ℱ.le (t * H)⟩
    let K t ω := (CFC.sqrt (knrGram lam ϕ saHist t ω))⁻¹
    let Y t ω := ∑ h : Fin H, ‖(K t ω).toEuclideanLin (ϕ (saHist t h ω))‖
    let mY t ω := ∑ h : Fin H,
      ∫ sa, ‖(K t ω).toEuclideanLin (ϕ sa)‖ ∂stageVisitation PStar (πAlg t ω) sBar h
    let D t ω := if t < T then μ[Y t | 𝒢 t] ω - Y t ω else 0
    have hprops t (ht : t < T) :=
      knr_condExp_potential_ae_eq hlam1 WStar hϕ hϕ_bd sBar saHist hsa_meas πAlg (hrollout t ht)
    have hD_adap t : StronglyMeasurable[𝒢 (t + 1)] (D t) := by
      by_cases ht : t < T <;> simp only [D, ht, ↓reduceIte]
      · exact (stronglyMeasurable_condExp.mono (𝒢.mono (Nat.le_succ t))).sub (hprops t ht).2.1
      · exact stronglyMeasurable_const
    have hY_int t (ht : t < T) : Integrable (Y t) μ := Integrable.of_bound
      ((hprops t ht).2.1.mono (𝒢.le (t + 1))).aestronglyMeasurable (H : ℝ) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg ((hprops t ht).2.2 ω).1]; exact ((hprops t ht).2.2 ω).2)
    have hD_bdd t : ∀ᵐ ω ∂μ, |D t ω| ≤ (H : ℝ) := by
      by_cases ht : t < T
      · filter_upwards [condExp_nonneg (ae_of_all _ fun ω ↦ ((hprops t ht).2.2 ω).1),
          (condExp_mono (m := 𝒢 t) (hY_int t ht) (integrable_const (H : ℝ))
            (ae_of_all _ fun ω ↦ ((hprops t ht).2.2 ω).2)).trans_eq
            (Filter.EventuallyEq.of_eq (condExp_const (𝒢.le t) (H : ℝ)))]
          with ω (h0 : 0 ≤ μ[Y t | 𝒢 t] ω) hH_le
        simp only [D, ht, ↓reduceIte, abs_le]
        exact ⟨by linarith [((hprops t ht).2.2 ω).2], by linarith [((hprops t ht).2.2 ω).1]⟩
      · exact ae_of_all _ fun ω ↦ by simp [D, ht]
    have hD_mart t : μ[D t | 𝒢 t] =ᵐ[μ] 0 := by
      by_cases ht : t < T
      · rw [show D t = μ[Y t | 𝒢 t] - Y t from funext fun ω ↦ by simp [D, ht]]
        have hid := condExp_of_stronglyMeasurable (𝒢.le t)
          (stronglyMeasurable_condExp (m := 𝒢 t) (μ := μ) (f := Y t)) integrable_condExp
        filter_upwards [condExp_sub integrable_condExp (hY_int t ht) (𝒢 t)] with ω hsub
        change μ[μ[Y t | 𝒢 t] - Y t | 𝒢 t] ω = 0; rw [hsub, Pi.sub_apply, hid, sub_self]
      · rw [show D t = 0 from funext fun ω ↦ by simp [D, ht], condExp_zero]
    let ε_az := (H : ℝ) * Real.sqrt (2 * (T : ℝ) * Real.log (2 / δ))
    have hlog2 := Real.log_nonneg ((one_le_div hδ).2 hδ2.le)
    have haz := azuma_hoeffding_ge_le hD_adap (fun _ ↦ Nat.cast_nonneg H) hD_bdd hD_mart T
      (by positivity : 0 ≤ ε_az)
    rw [show -ε_az ^ 2 / (2 * ∑ _t ∈ Finset.range T, (H : ℝ) ^ 2) = -Real.log (2 / δ) by
      dsimp only [ε_az]; rw [mul_pow, Real.sq_sqrt (by positivity), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      field_simp [Nat.cast_ne_zero.2 hT.ne', Nat.cast_ne_zero.2 hH],
      Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ), inv_div] at haz
    let Bad_az : Set Ω := {ω | ε_az ≤ ∑ t ∈ Finset.range T, D t ω}
    have hBad_az_m : MeasurableSet Bad_az := (Finset.measurable_sum _ fun t _ ↦
      ((hD_adap t).mono (𝒢.le (t + 1))).measurable) measurableSet_Ici
    obtain ⟨Null, hsub_null, hNull_m, hNull_zero⟩ := exists_measurable_superset_of_null (ae_iff.1
      ((ae_all_iff.2 fun t : Fin T ↦ (hprops t.1 t.2).1).mono fun ω hω t ht ↦ hω ⟨t, ht⟩))
    have hmeas : MeasurableSet (E_cb ∩ (Bad_az ∪ Null)ᶜ) :=
      hEcb_m.inter (hBad_az_m.union hNull_m).compl
    have hc_le : μ.real (E_cb ∩ (Bad_az ∪ Null)ᶜ)ᶜ ≤ δ := by
      have hsub : (E_cb ∩ (Bad_az ∪ Null)ᶜ)ᶜ ⊆ E_cbᶜ ∪ (Bad_az ∪ Null) := fun _ h ↦ by
        simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union] at h ⊢; tauto
      have hEc : μ.real E_cbᶜ ≤ δ / 2 := by rw [probReal_compl_eq_one_sub hEcb_m]; linarith
      have hN : μ.real Null = 0 := by simp [Measure.real, hNull_zero]
      linarith [measureReal_mono hsub (measure_ne_top μ _), measureReal_union_le (μ := μ)
        E_cbᶜ (Bad_az ∪ Null), measureReal_union_le (μ := μ) Bad_az Null]
    refine ⟨E_cb ∩ (Bad_az ∪ Null)ᶜ, hmeas,
      by rw [probReal_compl_eq_one_sub hmeas] at hc_le; linarith, fun ω ⟨hω_cb, hω_bn⟩ ↦ ?_⟩
    have hω_mY t (ht : t < T) : μ[Y t | 𝒢 t] ω = mY t ω := by
      by_contra! hnot; exact hω_bn (Or.inr (hsub_null fun h ↦ hnot (h t ht)))
    let Rmax := knrMaxRadius dS d H T lam σ δ
    have hRmax : 0 ≤ Rmax := knrMaxRadius_nonneg_of_le_two hlam0 hδ hδ2.le
    have hW_mem t (ht : t < T) : WStar ∈ knrConfidenceSet lam ϕ saHist sNext Rmax t ω :=
      knrConfidenceSet_mono (knrUniformRadius_le_knrMaxRadius hlam0 hδ hϕ_bd saHist ht.le ω)
        (hEcb_sub ω hω_cb t)
    refine ⟨fun t ht ↦ (mem_knrKernelConfidenceSet_iff hϕ).2 ⟨WStar, hW_mem t ht, rfl⟩, ?_⟩
    have hsum_emb : (T : ℝ) * ‖mixedKernelEmbedding PStar ψ
          (uniformMixPolicy hT fun t ↦ πAlg t.1 ω) sBar - (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T,
          kernelEmbedding (knrEpisodicKernel H (WAlg t ω) hϕ σ) ψ (πAlg t ω) sBar‖ ≤
        ∑ t ∈ Finset.range T, ‖kernelEmbedding PStar ψ (πAlg t ω) sBar -
          kernelEmbedding (knrEpisodicKernel H (WAlg t ω) hϕ σ) ψ (πAlg t ω) sBar‖ := by
      rw [mixedKernelEmbedding_uniformMix, Fin.sum_univ_eq_sum_range (fun t ↦
          kernelEmbedding PStar ψ (πAlg t ω) sBar) T, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg T)), ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 hT.ne'), one_mul, ← Finset.sum_sub_distrib]
      exact norm_sum_le _ _
    have hsim_sum : ∑ t ∈ Finset.range T, ‖kernelEmbedding PStar ψ (πAlg t ω) sBar -
          kernelEmbedding (knrEpisodicKernel H (WAlg t ω) hϕ σ) ψ (πAlg t ω) sBar‖ ≤
        (B * Real.sqrt H / σ) * (2 * Real.sqrt Rmax) * ∑ t ∈ Finset.range T, mY t ω := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_; have htT := Finset.mem_range.1 ht
      have hint_t h : Integrable (fun sa ↦ ‖(WStar - WAlg t ω).toEuclideanLin (ϕ sa)‖)
          (stageVisitation PStar (πAlg t ω) sBar h) := Integrable.of_bound
        (measurable_norm_toEuclideanLin _ hϕ).stronglyMeasurable.aestronglyMeasurable
        ‖WStar - WAlg t ω‖ (ae_of_all _ fun sa ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_toEuclideanLin_apply_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
            (hϕ_bd sa)))
      refine (knr_norm_kernelEmbedding_sub_le hσ hB WStar (WAlg t ω) hϕ hψ_sm hψ_bd (πAlg t ω) sBar
        hint_t).trans ((mul_le_mul_of_nonneg_left (by
          dsimp only [mY]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun h _ ↦ ?_
          rw [← integral_const_mul]
          exact integral_mono (hint_t h) (Integrable.of_bound ((measurable_norm_toEuclideanLin
              (K t ω) hϕ).const_mul (2 * Real.sqrt Rmax)).stronglyMeasurable.aestronglyMeasurable
            (2 * Real.sqrt Rmax) (ae_of_all _ fun sa ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
              exact mul_le_of_le_one_right (by positivity) (inv_sqrt_norm_le_one hlam1
                (knrGram_ge_lam_one lam ϕ saHist t ω) (hϕ_bd sa)))) fun sa ↦
            knr_norm_sub_apply_le_of_mem_confidenceSet hlam0 (hW_mem t htT)
              (hWAlg_mem t htT ω (hW_mem t htT)) sa)
          (by positivity)).trans_eq (mul_assoc _ _ _).symm)
    have haz_sum : ∑ t ∈ Finset.range T, mY t ω ≤ ∑ t ∈ Finset.range T, Y t ω + ε_az := by
      have hlt : ∑ t ∈ Finset.range T, D t ω < ε_az := by by_contra! hge; exact hω_bn (Or.inl hge)
      have hsub : ∑ t ∈ Finset.range T, D t ω = ∑ t ∈ Finset.range T, (mY t ω - Y t ω) :=
        Finset.sum_congr rfl fun t ht ↦ by
          have htT := Finset.mem_range.1 ht; simp only [D, htT, ↓reduceIte, hω_mY t htT]
      rw [Finset.sum_sub_distrib] at hsub; linarith
    have hcs : ∑ t ∈ Finset.range T, Y t ω ≤ Real.sqrt ((T : ℝ) * (H : ℝ)) * Real.sqrt
        (2 * (H : ℝ) * (d : ℝ) * Real.log (1 + (T : ℝ) * (H : ℝ) / ((d : ℝ) * lam))) := by
      let S := Finset.range T ×ˢ (Finset.univ : Finset (Fin H))
      let f (p : ℕ × Fin H) := ‖(K p.1 ω).toEuclideanLin (ϕ (saHist p.1 p.2 ω))‖
      have hellip : ∑ p ∈ S, f p ^ 2 ≤ 2 * (H : ℝ) * (d : ℝ) *
          Real.log (1 + (T : ℝ) * (H : ℝ) / ((d : ℝ) * lam)) := by
        rw [show ∑ p ∈ S, f p ^ 2 = ∑ t ∈ Finset.range T, ∑ h : Fin H, f (t, h) ^ 2 from
          Finset.sum_product' (Finset.range T) Finset.univ fun t h ↦ f (t, h) ^ 2]
        exact (Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun h _ ↦ by
          dsimp only [f, K]; rw [← knrGram_def lam ϕ saHist t ω,
            norm_inv_cfcSqrt_toEuclideanLin_sq (posDef_knrGram hlam0 ϕ saHist t ω)]).trans_le
          (sum_ellipPotential_le_log hlam1 (fun τ h ↦ hϕ_bd _) T)
      rw [show ∑ t ∈ Finset.range T, Y t ω = ∑ p ∈ S, f p from
          (Finset.sum_product' (Finset.range T) Finset.univ fun t h ↦ f (t, h)).symm,
        ← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
        ← Real.sqrt_mul (by positivity : 0 ≤ (T : ℝ) * (H : ℝ))]
      refine Real.sqrt_le_sqrt ((sq_sum_le_card_mul_sum_sq (s := S) (f := f)).trans ?_)
      simpa [S, Finset.card_product, Nat.cast_mul] using
        mul_le_mul_of_nonneg_left hellip (by positivity)
    rw [knrEstErrorBound_def]; exact (hsum_emb.trans hsim_sum).trans
      (mul_le_mul_of_nonneg_left (haz_sum.trans (add_le_add_left hcs _)) (by positivity))

section MainAndApps
variable {B : ℝ} (hB : 0 ≤ B)
  {ψ : Fin H → EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin dψ)}
  (hψ_sm : ∀ h, StronglyMeasurable (ψ h)) (hψ_bd : ∀ h p, ‖ψ h p‖ ≤ B)
  (q u : Ω → ℕ → WithLp 2 (EuclideanSpace ℝ (Fin H × Fin dψ) ×
    WithLp 2 (EuclideanSpace ℝ (Fin H × Fin dψ) × ℝ)))
  (hopt : ∀ t < T, ∀ ω,
      knrEpisodicKernel H WStar hϕ σ ∈ knrKernelConfidenceSet H (max (σ ^ 2) 1) hϕ σ saHist
        sNext (knrMaxRadius dS d H T (max (σ ^ 2) 1) σ δ) t ω →
      ∀ (π : MarkovPolicy (EuclideanSpace ℝ (Fin dS)) A H)
        (P : EpisodicKernel (EuclideanSpace ℝ (Fin dS)) A H),
        P ∈ knrKernelConfidenceSet H (max (σ ^ 2) 1) hϕ σ saHist sNext
          (knrMaxRadius dS d H T (max (σ ^ 2) 1) σ δ) t ω →
      valueFun (knrEpisodicKernel H (WAlg t ω) hϕ σ) (πAlg t ω)
          (fun h p ↦ ⟪blockSlice ((q ω t).fst + (q ω t).snd.fst) h, ψ h p⟫_ℝ) 0 sBar ≤
        valueFun P π (fun h p ↦ ⟪blockSlice ((q ω t).fst + (q ω t).snd.fst) h, ψ h p⟫_ℝ)
          0 sBar)
include hB hψ_sm hψ_bd hopt

/-- **Main KNR Regret & Constraint-Violation Theorem (`thm:main-thm`, `main.tex:806-816`)**. -/
theorem knr_main_regret_and_violation_prob {Γ : ℝ} (hΓ : 0 < Γ)
    {f g : EuclideanSpace ℝ (Fin H × Fin dψ) → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lip : LipschitzWith 1 f) (hg_conv : ConvexOn ℝ Set.univ g) (hg_lip : LipschitzWith 1 g)
    (mSlater mStar : MixedPolicy (EuclideanSpace ℝ (Fin dS)) A H)
    (hg_slater : g (mixedKernelEmbedding (knrEpisodicKernel H WStar hϕ σ) ψ mSlater sBar) < 0)
    (hg_star : g (mixedKernelEmbedding (knrEpisodicKernel H WStar hϕ σ) ψ mStar sBar) ≤ 0)
    (hmin_star : IsMinOn f {x ∈ visitationSet (knrEpisodicKernel H WStar hϕ σ) ψ sBar | g x ≤ 0}
      (mixedKernelEmbedding (knrEpisodicKernel H WStar hϕ σ) ψ mStar sBar))
    (hΓ_ge : slaterMultiplierBound f g
      (mixedKernelEmbedding (knrEpisodicKernel H WStar hϕ σ) ψ mSlater sBar)
      (mixedKernelEmbedding (knrEpisodicKernel H WStar hϕ σ) ψ mStar sBar) ≤ Γ)
    (hq_traj : ∀ ω, IsOPDODualTraj
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin H × Fin dψ)) (B * Real.sqrt H)) f g Γ T
      (fun _ ↦ opdoDualRadius Γ /
        (opdoDualGradBound (B * Real.sqrt H) (|g 0| + B * Real.sqrt H) * Real.sqrt T))
      (fun t ↦ kernelEmbedding (knrEpisodicKernel H (WAlg t ω) hϕ σ) ψ (πAlg t ω) sBar)
      (q ω) (u ω)) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧ ∀ ω ∈ E,
      let PStar := knrEpisodicKernel H WStar hϕ σ
      let ΨHat := mixedKernelEmbedding PStar ψ (uniformMixPolicy hT fun t ↦ πAlg t.1 ω) sBar
      let ΨStar := mixedKernelEmbedding PStar ψ mStar sBar
      let Δ := knrEstErrorBound dS d H T B σ δ; let G_g := |g 0| + B * Real.sqrt H
      c2mdpRegret T f ΨHat ΨStar ≤
        Δ + opdoDualRadius Γ * opdoDualGradBound (B * Real.sqrt H) G_g * Real.sqrt T ∧
      c2mdpViolation T g ΨHat ≤ ((1 + 2 * Γ) * Δ +
        opdoDualRadius Γ * opdoDualGradBound (B * Real.sqrt H) G_g * Real.sqrt T) / Γ := by
  by_cases hδ2 : 2 ≤ δ
  · exact ⟨∅, MeasurableSet.empty, by rw [measureReal_empty]; linarith, fun _ h ↦ h.elim⟩
  push Not at hδ2; let PStar := knrEpisodicKernel H WStar hϕ σ
  let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin H × Fin dψ)) (B * Real.sqrt H)
  obtain ⟨γStar, _, hγ_le, hsad⟩ := exists_lagrangianSaddle_visitationSet_of_slater PStar ψ sBar
    (hf_conv.subset (Set.subset_univ _) (convex_visitationSet PStar ψ sBar))
    (hg_conv.subset (Set.subset_univ _) (convex_visitationSet PStar ψ sBar))
    ((mem_visitationSet_iff _ _ _ _).2 ⟨mSlater, rfl⟩) hg_slater
    ((mem_visitationSet_iff _ _ _ _).2 ⟨mStar, rfl⟩) hg_star hmin_star
  obtain ⟨E, hEm, hEprob, hEsub⟩ := knr_estimation_error_prob hσ hδ hT hWStar hϕ hϕ_bd sBar
    saHist hsa_meas hε_meas hε_subG hsNext WAlg hWAlg_mem πAlg hrollout hB hψ_sm hψ_bd
  refine ⟨E, hEm, hEprob, fun ω hω ↦ ?_⟩; obtain ⟨hmem_C, hest⟩ := hEsub ω hω
  have hD_bd x (hx : x ∈ D) : ‖x‖ ≤ B * Real.sqrt H := mem_closedBall_zero_iff.1 hx
  dsimp only; rw [c2mdpRegret_def, c2mdpViolation_def]
  exact opdo_regret_and_violation_of_proxy_dist (convex_closedBall 0 (B * Real.sqrt H)) hf_conv
    hf_lip hg_conv hg_lip hΓ (knrEstErrorBound_nonneg hB hσ hδ hδ2.le) hD_bd (fun x hx ↦ by
      linarith [abs_sub_abs_le_abs_sub (g x) (g 0), hD_bd x hx,
        show |g x - g 0| ≤ ‖x‖ by simpa [Real.dist_eq, dist_eq_norm] using hg_lip.dist_le_mul x 0])
    hT (fun t _ ↦ mem_closedBall_zero_iff.2 (norm_kernelEmbedding_le hB _ hψ_sm hψ_bd (πAlg t ω)
      sBar)) (hq_traj ω) (mem_closedBall_zero_iff.2 (norm_mixedKernelEmbedding_le hB PStar hψ_sm
      hψ_bd mStar sBar)) ((mem_visitationSet_iff _ _ _ _).2 ⟨uniformMixPolicy hT fun t ↦
      πAlg t.1 ω, rfl⟩) hsad (hγ_le.trans hΓ_ge) (optimism_mixed_of_kernel_set T PStar hψ_sm
      hψ_bd sBar _ (fun t ↦ knrEpisodicKernel H (WAlg t ω) hϕ σ) (fun t ↦ πAlg t ω) _ mStar
      hmem_C (fun t ht π P hP ↦ hopt t ht ω (hmem_C t ht) π P hP)) hest

/-- **Unconstrained KNR Regret Bound** (`g = 0`, `Γ = 0`) via `opdo_regret_proxy_le`. -/
theorem knr_unconstrained_regret_prob {f : EuclideanSpace ℝ (Fin H × Fin dψ) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : LipschitzWith 1 f)
    (mStar : MixedPolicy (EuclideanSpace ℝ (Fin dS)) A H)
    (hq_traj : ∀ ω, IsOPDODualTraj
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin H × Fin dψ)) (B * Real.sqrt H)) f 0 0 T
      (fun _ ↦ opdoDualRadius 0 / (opdoDualGradBound (B * Real.sqrt H) 0 * Real.sqrt T))
      (fun t ↦ kernelEmbedding (knrEpisodicKernel H (WAlg t ω) hϕ σ) ψ (πAlg t ω) sBar)
      (q ω) (u ω)) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧ ∀ ω ∈ E,
      let PStar := knrEpisodicKernel H WStar hϕ σ
      let ΨHat := mixedKernelEmbedding PStar ψ (uniformMixPolicy hT fun t ↦ πAlg t.1 ω) sBar
      let ΨStar := mixedKernelEmbedding PStar ψ mStar sBar
      c2mdpRegret T f ΨHat ΨStar ≤ knrEstErrorBound dS d H T B σ δ +
        opdoDualRadius 0 * opdoDualGradBound (B * Real.sqrt H) 0 * Real.sqrt T := by
  let PStar := knrEpisodicKernel H WStar hϕ σ
  obtain ⟨E, hEm, hEprob, hEsub⟩ := knr_estimation_error_prob hσ hδ hT hWStar hϕ hϕ_bd sBar
    saHist hsa_meas hε_meas hε_subG hsNext WAlg hWAlg_mem πAlg hrollout hB hψ_sm hψ_bd
  refine ⟨E, hEm, hEprob, fun ω hω ↦ ?_⟩; obtain ⟨hmem_C, hest⟩ := hEsub ω hω
  let ΨHat := mixedKernelEmbedding PStar ψ (uniformMixPolicy hT fun t ↦ πAlg t.1 ω) sBar
  let ΨProxy := (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T,
    kernelEmbedding (knrEpisodicKernel H (WAlg t ω) hϕ σ) ψ (πAlg t ω) sBar
  have hf_diff : f ΨHat - f ΨProxy ≤ ‖ΨHat - ΨProxy‖ := (le_abs_self _).trans
    (by simpa [Real.dist_eq, dist_eq_norm] using hf_lip.dist_le_mul ΨHat ΨProxy)
  have hreg := opdo_regret_proxy_le (convex_closedBall 0 (B * Real.sqrt H)) hf_conv hf_lip
    (convexOn_const 0 convex_univ) (LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp) le_rfl
    (fun _ hx ↦ mem_closedBall_zero_iff.1 hx) (fun _ _ ↦ by simp) hT
    (fun t _ ↦ mem_closedBall_zero_iff.2 (norm_kernelEmbedding_le hB _ hψ_sm hψ_bd (πAlg t ω)
      sBar)) (hq_traj ω) (mem_closedBall_zero_iff.2 (norm_mixedKernelEmbedding_le hB PStar hψ_sm
      hψ_bd mStar sBar)) le_rfl (optimism_mixed_of_kernel_set T PStar hψ_sm hψ_bd sBar _
      (fun t ↦ knrEpisodicKernel H (WAlg t ω) hϕ σ) (fun t ↦ πAlg t ω) _ mStar hmem_C
      (fun t ht π P hP ↦ hopt t ht ω (hmem_C t ht) π P hP))
  dsimp only; rw [c2mdpRegret_def]; linarith [mul_le_mul_of_nonneg_left hf_diff (Nat.cast_nonneg T)]

/-- **Multi-objective MDP Corollary (`Section 4.5 Corollary 1`, `main.tex:953-965`)**. -/
theorem knr_multiObjective_regret_and_violation_prob {I : ℕ} {Γ Rθ : ℝ} (hΓ : 0 < Γ)
    (hRθ : 0 ≤ Rθ) (θ : Fin I → Fin H → EuclideanSpace ℝ (Fin dψ)) (hθ : ∀ i h, ‖θ i h‖ ≤ Rθ)
    {h₁ h₂ : EuclideanSpace ℝ (Fin I) → ℝ} (hh₁_conv : ConvexOn ℝ Set.univ h₁)
    (hh₁_lip : LipschitzWith 1 h₁) (hh₂_conv : ConvexOn ℝ Set.univ h₂)
    (hh₂_lip : LipschitzWith 1 h₂) (mSlater mStar : MixedPolicy (EuclideanSpace ℝ (Fin dS)) A H)
    (hh₂_slater : h₂ (multiObjectiveValueMap θ
      (mixedKernelEmbedding (knrEpisodicKernel H WStar hϕ σ) ψ mSlater sBar)) < 0)
    (hh₂_star : h₂ (multiObjectiveValueMap θ
      (mixedKernelEmbedding (knrEpisodicKernel H WStar hϕ σ) ψ mStar sBar)) ≤ 0)
    (hmin_star : IsMinOn (fun Ψ ↦ h₁ (multiObjectiveValueMap θ Ψ))
      {x ∈ visitationSet (knrEpisodicKernel H WStar hϕ σ) ψ sBar |
        h₂ (multiObjectiveValueMap θ x) ≤ 0}
      (mixedKernelEmbedding (knrEpisodicKernel H WStar hϕ σ) ψ mStar sBar))
    (hΓ_ge : slaterMultiplierBound (fun Ψ ↦ h₁ (multiObjectiveValueMap θ Ψ))
      (fun Ψ ↦ h₂ (multiObjectiveValueMap θ Ψ))
      (mixedKernelEmbedding (knrEpisodicKernel H WStar hϕ σ) ψ mSlater sBar)
      (mixedKernelEmbedding (knrEpisodicKernel H WStar hϕ σ) ψ mStar sBar) ≤ Γ)
    (hq_traj : ∀ ω, let L := max (Rθ * Real.sqrt ((H * I : ℕ) : ℝ)) 1
      IsOPDODualTraj (Metric.closedBall (0 : EuclideanSpace ℝ (Fin H × Fin dψ))
          (L * B * Real.sqrt H)) (fun Ψ ↦ h₁ (multiObjectiveValueMap θ (L⁻¹ • Ψ)))
        (fun Ψ ↦ h₂ (multiObjectiveValueMap θ (L⁻¹ • Ψ))) Γ T
        (fun _ ↦ opdoDualRadius Γ / (opdoDualGradBound (L * B * Real.sqrt H)
          (|h₂ 0| + L * B * Real.sqrt H) * Real.sqrt T))
        (fun t ↦ L • kernelEmbedding (knrEpisodicKernel H (WAlg t ω) hϕ σ) ψ (πAlg t ω) sBar)
        (q ω) (u ω)) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧ ∀ ω ∈ E,
      let L := max (Rθ * Real.sqrt ((H * I : ℕ) : ℝ)) 1
      let PStar := knrEpisodicKernel H WStar hϕ σ
      let ΨHat := mixedKernelEmbedding PStar ψ (uniformMixPolicy hT fun t ↦ πAlg t.1 ω) sBar
      let ΨStar := mixedKernelEmbedding PStar ψ mStar sBar
      let Δ := knrEstErrorBound dS d H T (L * B) σ δ; let G_g := |h₂ 0| + L * B * Real.sqrt H
      c2mdpRegret T (fun Ψ ↦ h₁ (multiObjectiveValueMap θ Ψ)) ΨHat ΨStar ≤
        Δ + opdoDualRadius Γ * opdoDualGradBound (L * B * Real.sqrt H) G_g * Real.sqrt T ∧
      c2mdpViolation T (fun Ψ ↦ h₂ (multiObjectiveValueMap θ Ψ)) ΨHat ≤ ((1 + 2 * Γ) * Δ +
        opdoDualRadius Γ * opdoDualGradBound (L * B * Real.sqrt H) G_g * Real.sqrt T) / Γ := by
  let L := max (Rθ * Real.sqrt ((H * I : ℕ) : ℝ)) 1
  let PStar := knrEpisodicKernel H WStar hϕ σ
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ψTil : Fin H → EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin dψ) :=
    fun h sa ↦ L • ψ h sa
  have hψTil_sm : ∀ h, StronglyMeasurable (ψTil h) := fun h ↦ (hψ_sm h).const_smul L
  have hψTil_bd h p : ‖ψTil h p‖ ≤ L * B := by
    simpa [ψTil, norm_smul, Real.norm_of_nonneg hL0.le] using
      mul_le_mul_of_nonneg_left (hψ_bd h p) hL0.le
  have hk_smul P π : kernelEmbedding P ψTil π sBar = L • kernelEmbedding P ψ π sBar := by
    simp only [kernelEmbedding_def, ψTil, ← blockVec_smul]
    exact congrArg blockVec (funext fun _ ↦ integral_smul L (ψ _))
  have hm_smul P m : mixedKernelEmbedding P ψTil m sBar = L • mixedKernelEmbedding P ψ m sBar := by
    simp only [mixedKernelEmbedding_def, hk_smul, smul_comm (m.weights _) L, ← Finset.smul_sum]
  have hL_inv (x : EuclideanSpace ℝ (Fin H × Fin dψ)) : L⁻¹ • (L • x) = x := by
    rw [smul_smul, inv_mul_cancel₀ hL0.ne', one_smul]
  let fTil Ψ := h₁ (multiObjectiveValueMap θ (L⁻¹ • Ψ))
  let gTil Ψ := h₂ (multiObjectiveValueMap θ (L⁻¹ • Ψ))
  have hconv {k : EuclideanSpace ℝ (Fin I) → ℝ} (hk : ConvexOn ℝ Set.univ k) :
      ConvexOn ℝ Set.univ (fun Ψ ↦ k (multiObjectiveValueMap θ (L⁻¹ • Ψ))) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      have hsm (c : ℝ) z : multiObjectiveValueMap θ (L⁻¹ • (c • z)) =
          c • multiObjectiveValueMap θ (L⁻¹ • z) := by rw [smul_comm, map_smul]
      dsimp only; rw [smul_add, map_add, hsm a x, hsm b y]
      exact hk.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩
  have hlip {k : EuclideanSpace ℝ (Fin I) → ℝ} (hk : LipschitzWith 1 k) :
      LipschitzWith 1 (fun Ψ ↦ k (multiObjectiveValueMap θ (L⁻¹ • Ψ))) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      have h1 := hk.dist_le_mul (multiObjectiveValueMap θ (L⁻¹ • x))
        (multiObjectiveValueMap θ (L⁻¹ • y))
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub, ← smul_sub] at h1 ⊢
      have h2 := (norm_multiObjectiveValueMap_le θ hRθ hθ (L⁻¹ • (x - y))).trans_eq
        (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL0.le)])
      have h3 : Rθ * Real.sqrt ((H * I : ℕ) : ℝ) * L⁻¹ ≤ 1 :=
        (mul_inv_le_iff₀ hL0).2 ((le_max_left _ _).trans_eq (one_mul L).symm)
      nlinarith [norm_nonneg (x - y)]
  have hval {ω t} (P' : EpisodicKernel (EuclideanSpace ℝ (Fin dS)) A H) π' : valueFun P' π'
        (fun h p ↦ ⟪blockSlice ((q ω t).fst + (q ω t).snd.fst) h, ψTil h p⟫_ℝ) 0 sBar =
      L * valueFun P' π' (fun h p ↦ ⟪blockSlice ((q ω t).fst + (q ω t).snd.fst) h,
        ψ h p⟫_ℝ) 0 sBar := by
    rw [← inner_kernelEmbedding_eq_valueFun P' hψTil_sm hψTil_bd,
      ← inner_kernelEmbedding_eq_valueFun P' hψ_sm hψ_bd, hk_smul, real_inner_smul_right]
  obtain ⟨E, hEm, hEprob, hEsub⟩ := knr_main_regret_and_violation_prob hσ hδ hT hWStar hϕ hϕ_bd
    sBar saHist hsa_meas hε_meas hε_subG hsNext WAlg hWAlg_mem πAlg hrollout
    (mul_nonneg hL0.le hB) hψTil_sm hψTil_bd q u (fun t ht ω hmem π P hP ↦ by
      rw [hval, hval]; exact mul_le_mul_of_nonneg_left (hopt t ht ω hmem π P hP) hL0.le)
    hΓ (hconv hh₁_conv) (hlip hh₁_lip) (hconv hh₂_conv) (hlip hh₂_lip) mSlater mStar
    (by simpa only [gTil, hm_smul, hL_inv] using hh₂_slater)
    (by simpa only [gTil, hm_smul, hL_inv] using hh₂_star)
    (fun x ⟨hxV, hx⟩ ↦ by
      obtain ⟨m, rfl⟩ := (mem_visitationSet_iff _ _ _ _).1 hxV
      change fTil (mixedKernelEmbedding PStar ψTil mStar sBar) ≤
        fTil (mixedKernelEmbedding PStar ψTil m sBar)
      simpa only [fTil, hm_smul, hL_inv] using isMinOn_iff.1 hmin_star _
        ⟨(mem_visitationSet_iff _ _ _ _).2 ⟨m, rfl⟩,
          by simpa only [gTil, hm_smul, hL_inv] using hx⟩)
    (by simpa only [slaterMultiplierBound_def, fTil, gTil, hm_smul, hL_inv] using hΓ_ge)
    (fun ω ↦ by simpa only [gTil, hk_smul, smul_zero, map_zero] using hq_traj ω)
  exact ⟨E, hEm, hEprob, fun ω hω ↦ by
    have hE := hEsub ω hω
    dsimp only at hE ⊢
    simpa only [c2mdpRegret_def, c2mdpViolation_def, fTil, gTil, hm_smul, hL_inv, smul_zero,
      map_zero] using hE⟩

/-- **Feasibility/Apprenticeship Learning Corollary (`Section 4.5 Cor. 1`,
`main.tex:959`)**. -/
theorem knr_feasibility_regret_prob {W : Set (EuclideanSpace ℝ (Fin H × Fin dψ))}
    (hW_ne : W.Nonempty) (hW_conv : Convex ℝ W)
    (mStar : MixedPolicy (EuclideanSpace ℝ (Fin dS)) A H)
    (hq_traj : ∀ ω, IsOPDODualTraj
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin H × Fin dψ)) (B * Real.sqrt H))
      (feasibilityObj W) 0 0 T
      (fun _ ↦ opdoDualRadius 0 / (opdoDualGradBound (B * Real.sqrt H) 0 * Real.sqrt T))
      (fun t ↦ kernelEmbedding (knrEpisodicKernel H (WAlg t ω) hϕ σ) ψ (πAlg t ω) sBar)
      (q ω) (u ω)) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧ ∀ ω ∈ E,
      let PStar := knrEpisodicKernel H WStar hϕ σ
      let ΨHat := mixedKernelEmbedding PStar ψ (uniformMixPolicy hT fun t ↦ πAlg t.1 ω) sBar
      let ΨStar := mixedKernelEmbedding PStar ψ mStar sBar
      c2mdpRegret T (feasibilityObj W) ΨHat ΨStar ≤ knrEstErrorBound dS d H T B σ δ +
        opdoDualRadius 0 * opdoDualGradBound (B * Real.sqrt H) 0 * Real.sqrt T :=
  knr_unconstrained_regret_prob hσ hδ hT hWStar hϕ hϕ_bd sBar saHist hsa_meas hε_meas hε_subG
    hsNext WAlg hWAlg_mem πAlg hrollout hB hψ_sm hψ_bd q u hopt
    (convexOn_feasibilityObj hW_ne hW_conv) (lipschitzWith_feasibilityObj W) mStar hq_traj
end MainAndApps
end KNRShared
end StochasticKNR

end Papers.arxiv_2402_10810
