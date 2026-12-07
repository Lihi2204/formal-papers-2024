module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinzi Zhang, Ashok Cutkosky, "Random
   Scaling and Momentum for Non-smooth Non-convex Optimization", arXiv:2405.09742 (v2),
   https://arxiv.org/abs/2405.09742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2405_09742.ExponentiatedO2NCLemmas

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Convergence Analysis of Exponentiated O2NC (`Theorem \ref{thm:o2nc-formal}` and
`Theorem \ref{thm:o2nc}`)

This module formalizes the main convergence theorems for Exponentiated O2NC
(`Algorithm \ref{alg:O2NC-exp-avg}`, `Section \ref{sec:alg-conv}`, and `Appendix \ref{app:alg}`):
1. **Single-coordinate expectations (`Lemma \ref{lem:exp-scaling}` and gradient unbiasedness)**:
   replacing `⟪g_t, Δ_t⟫` with `⟪∇F(x_{t+1}), Δ_t⟫` and connecting `𝔼[F(x_{t+1}) - F(x_t)]` to
   `𝔼[⟪∇F(x_{t+1}), Δ_t⟫]` via coordinate-wise disintegration over `(expMeasure 1)^N × μZ^N`.
2. **Main convergence theorems (`Theorem \ref{thm:o2nc-formal}` and `Theorem \ref{thm:o2nc}`)**:
   `expO2NC_stationarityNorm_le` and `expO2NC_stationarityNorm_le_main` bounding the expected
   `(c, ·)`-stationarity norm `𝔼‖∇F(x̄)‖_c` under the joint product distribution
   `(expMeasure 1)^N × μZ^N × uniformFinMeasure N`.

## Main declarations

- `expO2NC_stationarityNorm_le`: formal convergence bound with explicit constant
  `12 * c * D^2 / α^2` (`Theorem \ref{thm:o2nc-formal}`).
- `expO2NC_stationarityNorm_le_main`: main convergence bound with `24 * c * D^2 / α^2`
  (`Theorem \ref{thm:o2nc}`).
- `expO2NC_witness`: unconditional non-degenerate joint-hypothesis witness inhabiting all
  hypotheses of both theorems simultaneously.

## Source correspondence

- `o2nc.tex`: `Theorem \ref{thm:o2nc}` (`\label{sec:alg-conv}`).
- `appendix/o2nc_proof.tex`: `Theorem \ref{thm:o2nc-formal}` (`\label{app:alg}`) and equations
  `\eqref{eq:exp-1}`–`\eqref{eq:exp-4a}`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2405_09742

/-! ### Single-coordinate expectations and main convergence theorems -/

section MainTheorems

private lemma integrable_inner_grad_action
    {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] [Nonempty Z]
    {G : ℝ} {F : E → ℝ} (hF : Differentiable ℝ F) (hG : IsLipschitzObjective G F)
    (ocoStep : (t : ℕ) → (Fin t → E) → E) (gradEst : E → Z → E) (x₀ : E)
    (μZ : Measure Z) [IsProbabilityMeasure μZ] (hoco : ∀ k : ℕ, Measurable (ocoStep k))
    (hgrad_m : Measurable (Function.uncurry gradEst)) {N t : ℕ}
    (hint : Integrable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
      ‖expO2NCAction ocoStep gradEst x₀
        (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t‖ ^ 2)
      ((expO2NCScaleMeasure N).prod (expO2NCNoiseMeasure μZ N))) :
    Integrable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
      ⟪gradient F (expO2NCIterate ocoStep gradEst x₀
          (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) (t + 1)),
        expO2NCAction ocoStep gradEst x₀
          (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t⟫_ℝ)
      ((expO2NCScaleMeasure N).prod (expO2NCNoiseMeasure μZ N)) := by
  have : ∀ _ : Fin N, IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    fun _ ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have : ∀ _ : Fin N, IsProbabilityMeasure μZ := fun _ ↦ inferInstance
  have hj := measurable_expO2NC_joint ocoStep gradEst x₀ hoco hgrad_m N
  refine (((integrable_const (G ^ 2)).add hint).div_const 2).mono'
    (measurable_inner_pair
      ((gradient_measurable_of_differentiable hF).comp (hj (t + 1)).1)
      (hj t).2.1).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  have hcs := abs_real_inner_le_norm
    (gradient F (expO2NCIterate ocoStep gradEst x₀
      (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) (t + 1)))
    (expO2NCAction ocoStep gradEst x₀ (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t)
  have hgn : ‖gradient F (expO2NCIterate ocoStep gradEst x₀
      (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) (t + 1))‖ ≤ G :=
    hG.norm_gradient_le hF _
  have hnn_a : 0 ≤ ‖expO2NCAction ocoStep gradEst x₀
      (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t‖ := norm_nonneg _
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (G - ‖expO2NCAction ocoStep gradEst x₀
    (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t‖)]

private lemma integral_grad_inner_action_eq
    {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] [Nonempty Z]
    {G σ : ℝ} {F : E → ℝ} {gradEst : E → Z → E} {μZ : Measure Z}
    (hF : Differentiable ℝ F) (hG : IsLipschitzObjective G F)
    (horacle : HasStochasticGradOracle F gradEst μZ σ)
    (ocoStep : (t : ℕ) → (Fin t → E) → E) (x₀ : E) (hoco : ∀ k : ℕ, Measurable (ocoStep k))
    {N t : ℕ} (htN : t < N)
    (hint : Integrable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
      ‖expO2NCAction ocoStep gradEst x₀
        (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t‖ ^ 2)
      ((expO2NCScaleMeasure N).prod (expO2NCNoiseMeasure μZ N))) :
    let μJoint := (expO2NCScaleMeasure N).prod (expO2NCNoiseMeasure μZ N)
    ∫ p : (Fin N → ℝ) × (Fin N → Z),
      ⟪expO2NCGrad ocoStep gradEst x₀ (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t,
        expO2NCAction ocoStep gradEst x₀
          (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t⟫_ℝ ∂μJoint =
    ∫ p : (Fin N → ℝ) × (Fin N → Z),
      ⟪gradient F (expO2NCIterate ocoStep gradEst x₀
          (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) (t + 1)),
        expO2NCAction ocoStep gradEst x₀
          (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t⟫_ℝ ∂μJoint := by
  intro μJoint
  have hor := horacle; rw [hasStochasticGradOracle_def] at hor
  rcases hor with ⟨_, hμZ, hgrad_m, hint_g, hunb_g, _, _⟩
  have : ∀ _ : Fin N, IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    fun _ ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have : ∀ _ : Fin N, IsProbabilityMeasure μZ := fun _ ↦ inferInstance
  have hj := measurable_expO2NC_joint ocoStep gradEst x₀ hoco hgrad_m N
  have hint_glhs : Integrable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
      ⟪expO2NCGrad ocoStep gradEst x₀ (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t,
        expO2NCAction ocoStep gradEst x₀
          (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t⟫_ℝ) μJoint := by
    refine (((grad_sq_joint_integrable hF hG horacle ocoStep x₀ hoco htN).1.add
      hint).div_const 2).mono'
      (measurable_inner_pair (hj t).2.2 (hj t).2.1).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]; have hcs := abs_real_inner_le_norm
      (expO2NCGrad ocoStep gradEst x₀ (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t)
      (expO2NCAction ocoStep gradEst x₀ (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t)
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖expO2NCGrad ocoStep gradEst x₀
        (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t‖ -
      ‖expO2NCAction ocoStep gradEst x₀
        (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t‖)]
  have hint_grhs := integrable_inner_grad_action hF hG ocoStep gradEst x₀ μZ hoco hgrad_m hint
  rw [integral_prod _ hint_glhs, integral_prod _ hint_grhs]
  refine integral_congr_ae ?_; filter_upwards [hint_glhs.prod_right_ae] with s hs_int
  rw [integral_pi_coord_eq (⟨t, htN⟩ : Fin N) hs_int]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  let y : E :=
    expO2NCIterate ocoStep gradEst x₀ (expO2NCExtendScale N s) (expO2NCExtendNoise N w) (t + 1)
  let d : E :=
    expO2NCAction ocoStep gradEst x₀ (expO2NCExtendScale N s) (expO2NCExtendNoise N w) t
  have hupd_eq : ∀ a : Z,
      ⟪expO2NCGrad ocoStep gradEst x₀ (expO2NCExtendScale N s)
          (expO2NCExtendNoise N (Function.update w (⟨t, htN⟩ : Fin N) a)) t,
        expO2NCAction ocoStep gradEst x₀ (expO2NCExtendScale N s)
          (expO2NCExtendNoise N (Function.update w (⟨t, htN⟩ : Fin N) a)) t⟫_ℝ =
      ⟪d, gradEst y a⟫_ℝ := fun a ↦ by
    have hu := expO2NC_update_z ocoStep gradEst x₀ htN s w a
    rw [real_inner_comm, hu.2.2.1, hu.2.2.2]
  simp_rw [hupd_eq]
  rw [integral_inner (μ := μZ) (𝕜 := ℝ) (c := d) (hint_g y), hunb_g y, real_inner_comm]

private lemma integral_obj_sub_eq_inner_action
    {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] [Nonempty Z]
    {G σ : ℝ} {F : E → ℝ} {gradEst : E → Z → E} {μZ : Measure Z}
    (hF : Differentiable ℝ F) (hG : IsLipschitzObjective G F)
    (horacle : HasStochasticGradOracle F gradEst μZ σ)
    (ocoStep : (t : ℕ) → (Fin t → E) → E) (x₀ : E) (hoco : ∀ k : ℕ, Measurable (ocoStep k))
    {N t : ℕ} (htN : t < N)
    (hint : Integrable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
      ‖expO2NCAction ocoStep gradEst x₀
        (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t‖ ^ 2)
      ((expO2NCScaleMeasure N).prod (expO2NCNoiseMeasure μZ N))) :
    let μJoint := (expO2NCScaleMeasure N).prod (expO2NCNoiseMeasure μZ N)
    ∫ p : (Fin N → ℝ) × (Fin N → Z),
      (F (expO2NCIterate ocoStep gradEst x₀
          (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) (t + 1)) -
        F (expO2NCIterate ocoStep gradEst x₀
          (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t)) ∂μJoint =
    ∫ p : (Fin N → ℝ) × (Fin N → Z),
      ⟪gradient F (expO2NCIterate ocoStep gradEst x₀
          (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) (t + 1)),
        expO2NCAction ocoStep gradEst x₀
          (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t⟫_ℝ ∂μJoint := by
  intro μJoint
  have hor := horacle; rw [hasStochasticGradOracle_def] at hor
  rcases hor with ⟨_, hμZ, hgrad_m, _, _, _, _⟩
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have : ∀ _ : Fin N, IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) := fun _ ↦ inferInstance
  have : ∀ _ : Fin N, IsProbabilityMeasure μZ := fun _ ↦ inferInstance
  have hj := measurable_expO2NC_joint ocoStep gradEst x₀ hoco hgrad_m N
  have hint_sub : Integrable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
      F (expO2NCIterate ocoStep gradEst x₀
          (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) (t + 1)) -
        F (expO2NCIterate ocoStep gradEst x₀
          (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t)) μJoint := by
    refine ((((integrable_sExt_sq (μZ := μZ) htN).add hint).div_const 2).const_mul G).mono'
      ((hF.continuous.measurable.comp (hj (t + 1)).1).sub
        (hF.continuous.measurable.comp (hj t).1)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    have hlip := hG.lipschitz
      (expO2NCIterate ocoStep gradEst x₀
        (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) (t + 1))
      (expO2NCIterate ocoStep gradEst x₀
        (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t)
    rw [expO2NCIterate_succ] at hlip ⊢
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hlip
    refine hlip.trans (mul_le_mul_of_nonneg_left ?_ hG.nonneg)
    have hnn1 : 0 ≤ |expO2NCExtendScale N p.1 t| := abs_nonneg _
    have hnn2 : 0 ≤ ‖expO2NCAction ocoStep gradEst x₀
        (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t‖ := norm_nonneg _
    have hsq1 : |expO2NCExtendScale N p.1 t| ^ 2 = (expO2NCExtendScale N p.1 t) ^ 2 := sq_abs _
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (|expO2NCExtendScale N p.1 t| - ‖expO2NCAction ocoStep gradEst x₀
      (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t‖)]
  have hint_grhs := integrable_inner_grad_action hF hG ocoStep gradEst x₀ μZ hoco hgrad_m hint
  rw [integral_prod_symm _ hint_sub, integral_prod_symm _ hint_grhs]
  refine integral_congr_ae ?_
  filter_upwards [hint_sub.prod_left_ae, hint_grhs.prod_left_ae] with z hz_sub hz_grhs
  rw [integral_pi_coord_eq (⟨t, htN⟩ : Fin N) hz_sub,
    integral_pi_coord_eq (⟨t, htN⟩ : Fin N) hz_grhs]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  let w₀ : Fin N → ℝ := Function.update w (⟨t, htN⟩ : Fin N) 0
  let xPrev : E :=
    expO2NCIterate ocoStep gradEst x₀ (expO2NCExtendScale N w₀) (expO2NCExtendNoise N z) t
  let d : E :=
    expO2NCAction ocoStep gradEst x₀ (expO2NCExtendScale N w₀) (expO2NCExtendNoise N z) t
  have hupd_eq : ∀ a : ℝ,
      expO2NCIterate ocoStep gradEst x₀
        (expO2NCExtendScale N (Function.update w (⟨t, htN⟩ : Fin N) a))
        (expO2NCExtendNoise N z) t = xPrev ∧
      expO2NCAction ocoStep gradEst x₀
        (expO2NCExtendScale N (Function.update w (⟨t, htN⟩ : Fin N) a))
        (expO2NCExtendNoise N z) t = d ∧
      expO2NCIterate ocoStep gradEst x₀
        (expO2NCExtendScale N (Function.update w (⟨t, htN⟩ : Fin N) a))
        (expO2NCExtendNoise N z) (t + 1) = xPrev + a • d := by
    intro a
    have hlt_eq : ∀ i < t, expO2NCExtendScale N (Function.update w (⟨t, htN⟩ : Fin N) a) i =
        expO2NCExtendScale N w₀ i := by
      intro i hi; have hiN : i < N := hi.trans htN
      have hne : (⟨i, hiN⟩ : Fin N) ≠ ⟨t, htN⟩ := by
        intro h; have hval := congrArg Fin.val h; change i = t at hval; omega
      rw [expO2NCExtendScale_of_lt _ hiN, expO2NCExtendScale_of_lt _ hiN]
      dsimp only [w₀]; rw [Function.update_of_ne hne, Function.update_of_ne hne]
    have hx_prev : expO2NCIterate ocoStep gradEst x₀
        (expO2NCExtendScale N (Function.update w (⟨t, htN⟩ : Fin N) a))
        (expO2NCExtendNoise N z) t = xPrev := by
      dsimp only [xPrev]
      cases t with
      | zero => simp only [expO2NCIterate_zero]
      | succ k =>
          exact expO2NCIterate_succ_congr ocoStep gradEst x₀
            (fun i hi ↦ hlt_eq i (Nat.lt_succ_of_le hi)) (fun _ _ ↦ rfl)
    have hd_eq : expO2NCAction ocoStep gradEst x₀
        (expO2NCExtendScale N (Function.update w (⟨t, htN⟩ : Fin N) a))
        (expO2NCExtendNoise N z) t = d :=
      expO2NCAction_congr_lt ocoStep gradEst x₀ fun i hi ↦ ⟨hlt_eq i hi, rfl⟩
    have hs_t : expO2NCExtendScale N (Function.update w (⟨t, htN⟩ : Fin N) a) t = a := by
      rw [expO2NCExtendScale_of_lt _ htN, Function.update_self]
    refine ⟨hx_prev, hd_eq, ?_⟩; rw [expO2NCIterate_succ, hx_prev, hd_eq, hs_t]
  have hlhs_fn : (fun a : ℝ ↦
      F (expO2NCIterate ocoStep gradEst x₀
          (expO2NCExtendScale N (Function.update w (⟨t, htN⟩ : Fin N) a))
          (expO2NCExtendNoise N z) (t + 1)) -
        F (expO2NCIterate ocoStep gradEst x₀
          (expO2NCExtendScale N (Function.update w (⟨t, htN⟩ : Fin N) a))
          (expO2NCExtendNoise N z) t)) =
      fun a : ℝ ↦ F (xPrev + a • d) - F xPrev :=
    funext fun a ↦ by rw [(hupd_eq a).2.2, (hupd_eq a).1]
  have hrhs_fn : (fun a : ℝ ↦
      ⟪gradient F (expO2NCIterate ocoStep gradEst x₀
          (expO2NCExtendScale N (Function.update w (⟨t, htN⟩ : Fin N) a))
          (expO2NCExtendNoise N z) (t + 1)),
        expO2NCAction ocoStep gradEst x₀
          (expO2NCExtendScale N (Function.update w (⟨t, htN⟩ : Fin N) a))
          (expO2NCExtendNoise N z) t⟫_ℝ) =
      fun a : ℝ ↦ ⟪gradient F (xPrev + a • d), d⟫_ℝ :=
    funext fun a ↦ by rw [(hupd_eq a).2.2, (hupd_eq a).2.1]
  dsimp only
  rw [hlhs_fn, hrhs_fn, integral_expMeasure_sub_eq_div hF hG zero_lt_one xPrev d, div_one]

/-- **Theorem C.1 (`\label{thm:o2nc-formal}`, `appendix/o2nc_proof.tex:7-22`):**
Convergence bound for Exponentiated O2NC (`Algorithm \ref{alg:O2NC-exp-avg}`) with quadratic
regularizers `R_t(Δ) = (μ_t / 2) ‖Δ‖^2`, `μ_t = (24 c D / α^2) β^{-(t + 1)}`, `α = 1 - β`:
`𝔼‖∇F(x̄)‖_c ≤ F* / (D N) + (2 G + σ) / (α N) + σ √α + 12 c D^2 / α^2 +`
`(β^{N+1} 𝔼[regret_N(u_{N-1})] + α ∑_{n < N} β^{n+1} 𝔼[regret_{n+1}(u_n)]) / (D N)`. -/
theorem expO2NC_stationarityNorm_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Z : Type*} [MeasurableSpace Z] [Nonempty Z]
    {G σ FStar D c β : ℝ} {F : E → ℝ}
    (ocoStep : (t : ℕ) → (Fin t → E) → E) (gradEst : E → Z → E) (x₀ : E) (μZ : Measure Z)
    {N : ℕ} (hN : 1 ≤ N) (hβ0 : 0 < β) (hβ1 : β < 1) (hD : 0 < D) (hc : 0 ≤ c)
    (hF : Differentiable ℝ F) (hG : IsLipschitzObjective G F)
    (hFStar : HasBoundedSuboptimality F x₀ FStar) (horacle : HasStochasticGradOracle F gradEst μZ σ)
    (hoco : ∀ t : ℕ, Measurable (ocoStep t))
    (hint : ∀ t < N, Integrable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
      ‖expO2NCAction ocoStep gradEst x₀
        (fun k ↦ if hk : k < N then p.1 ⟨k, hk⟩ else 0)
        (fun k ↦ if hk : k < N then p.2 ⟨k, hk⟩ else Classical.arbitrary Z) t‖ ^ 2)
      ((Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1).prod
        (Measure.pi fun _ : Fin N ↦ μZ))) :
    let α : ℝ := 1 - β
    let μ : ℕ → ℝ := fun t ↦ (24 * c * D / α ^ 2) * β ^ (-(t + 1 : ℤ))
    let μS : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1
    let μZFin : Measure (Fin N → Z) := Measure.pi fun _ : Fin N ↦ μZ
    let μAll : Measure ((Fin N → ℝ) × (Fin N → Z) × Fin N) :=
      μS.prod (μZFin.prod (ProbabilityTheory.uniformFinMeasure N hN))
    let sExt : (Fin N → ℝ) → ℕ → ℝ := fun s k ↦ if hk : k < N then s ⟨k, hk⟩ else 0
    let zExt : (Fin N → Z) → ℕ → Z := fun z k ↦
      if hk : k < N then z ⟨k, hk⟩ else Classical.arbitrary Z
    let u : (Fin N → ℝ) → (Fin N → Z) → ℕ → E := fun s z n ↦
      expO2NCComparator D β
        (fun t ↦ gradient F (expO2NCIterate ocoStep gradEst x₀ (sExt s) (zExt z) (t + 1))) n
    ∫ ω, stationarityNorm F c
      (expO2NCAvg ocoStep gradEst x₀ β (sExt ω.1) (zExt ω.2.1) ω.2.2.1) ∂μAll ≤
      FStar / (D * N) + (2 * G + σ) / (α * N) + σ * Real.sqrt α + 12 * c * D ^ 2 / α ^ 2 +
        (β ^ (N + 1) * ∫ p, ocoRegret
            (expO2NCLoss β μ (expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2)))
            (expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2))
            N (u p.1 p.2 (N - 1)) ∂(μS.prod μZFin) +
          α * ∑ n ∈ Finset.range N, β ^ (n + 1) * ∫ p, ocoRegret
            (expO2NCLoss β μ (expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2)))
            (expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2))
            (n + 1) (u p.1 p.2 n) ∂(μS.prod μZFin)) / (D * N) := by
  intro α μ μS μZFin μAll sExt zExt u
  have hmeas_stat : Measurable (stationarityNorm F c) := measurable_stationarityNorm hF hG hc
  have hor := horacle; rw [hasStochasticGradOracle_def] at hor
  rw [hasBoundedSuboptimality_def] at hFStar
  rcases hor with ⟨hσ_nn, hμZ, hgrad_m, _, _, _, _⟩
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have : ∀ _ : Fin N, IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) := fun _ ↦ inferInstance
  have : ∀ _ : Fin N, IsProbabilityMeasure μZ := fun _ ↦ inferInstance
  have hα : 0 < α := sub_pos.mpr hβ1
  have hD_nn : 0 ≤ D := le_of_lt hD
  have hG_nn : 0 ≤ G := hG.nonneg
  let ΩJoint := (Fin N → ℝ) × (Fin N → Z)
  let μJoint : Measure ΩJoint := μS.prod μZFin
  let x : ℕ → ΩJoint → E := fun t p ↦ expO2NCIterate ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t
  let Δ : ℕ → ΩJoint → E := fun t p ↦ expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t
  let g : ℕ → ΩJoint → E := fun t p ↦ expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t
  let xBar : ℕ → ΩJoint → E := fun n p ↦ expO2NCAvg ocoStep gradEst x₀ β (sExt p.1) (zExt p.2) n
  let P_out : ℕ → ΩJoint → Measure E := fun n p ↦ expO2NCOutputDist (fun i ↦ x (i + 1) p) β n
  let quadTerm : ℕ → ℕ → ΩJoint → ℝ := fun t k p ↦
    -(μ t / 2) * ‖Δ t p‖ ^ 2 + (μ t / 2) * ‖u p.1 p.2 k‖ ^ 2
  let regExp : ℕ → ℕ → ℝ := fun m k ↦
    ∫ p, ocoRegret (expO2NCLoss β μ (fun t ↦ g t p)) (fun t ↦ Δ t p) m (u p.1 p.2 k) ∂μJoint
  have hj := measurable_expO2NC_joint ocoStep gradEst x₀ hoco hgrad_m N
  have hint_Δ : ∀ t < N, Integrable (fun p : ΩJoint ↦ ‖Δ t p‖ ^ 2) μJoint := fun t htN ↦ hint t htN
  have hs_sq_int : ∀ t < N, Integrable (fun p : ΩJoint ↦ (sExt p.1 t) ^ 2) μJoint :=
    fun _ htN ↦ integrable_sExt_sq (μZ := μZ) htN
  have hgrad_z_meas : ∀ (z : Fin N → Z) (k : ℕ), Measurable (fun y : E ↦ gradEst y (zExt z k)) :=
    fun _ _ ↦ hgrad_m.comp (measurable_id.prodMk measurable_const)
  have hae_hint_s : ∀ᵐ z ∂μZFin, ∀ t < N, Integrable (fun s : Fin N → ℝ ↦ ‖Δ t (s, z)‖ ^ 2) μS := by
    have h1 : ∀ t ∈ Finset.range N, ∀ᵐ z ∂μZFin,
        Integrable (fun s : Fin N → ℝ ↦ ‖Δ t (s, z)‖ ^ 2) μS :=
      fun t ht ↦ (hint_Δ t (Finset.mem_range.mp ht)).prod_left_ae
    filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range N))).2 h1] with z hz t htN
    exact hz t (Finset.mem_range.mpr htN)
  have hstep_sq_int : ∀ t < N,
      Integrable (fun p : ΩJoint ↦ (sExt p.1 t) ^ 2 * ‖Δ t p‖ ^ 2) μJoint := by
    intro t htN
    have hs_eq : (fun p : ΩJoint ↦ (sExt p.1 t) ^ 2) = fun p ↦ (p.1 ⟨t, htN⟩) ^ 2 :=
      funext fun _ ↦ by dsimp only [sExt]; rw [dite_eq_left htN]
    have hmeas_sd : Measurable (fun p : ΩJoint ↦ (sExt p.1 t) ^ 2 * ‖Δ t p‖ ^ 2) := by
      have hs_m : Measurable (fun p : ΩJoint ↦ (sExt p.1 t) ^ 2) := by
        rw [hs_eq]
        exact ((measurable_pi_apply (⟨t, htN⟩ : Fin N)).comp measurable_fst).pow_const 2
      exact hs_m.mul ((hj t).2.1.norm.pow_const 2)
    refine (integrable_of_lintegral_ofReal_lt_top hmeas_sd
      (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (C := 2 * ∫ p : ΩJoint, ‖Δ t p‖ ^ 2 ∂μJoint)
      (mul_nonneg zero_le_two (integral_nonneg fun _ ↦ sq_nonneg _)) ?_).1
    rw [lintegral_prod_symm _ hmeas_sd.ennreal_ofReal.aemeasurable]
    have hae_slice : ∀ᵐ z ∂μZFin,
        ∫⁻ s : Fin N → ℝ, ENNReal.ofReal ((sExt s t) ^ 2 * ‖Δ t (s, z)‖ ^ 2) ∂μS =
          ENNReal.ofReal (2 * ∫ s : Fin N → ℝ, ‖Δ t (s, z)‖ ^ 2 ∂μS) := by
      filter_upwards [hae_hint_s] with z hz
      have hsp := integral_sq_mul_expO2NCAction_sq_expMeasure_pi ocoStep gradEst x₀ (zExt z)
        hoco (hgrad_z_meas z) htN (hz t htN)
      have hcongr : (fun s : Fin N → ℝ ↦ ENNReal.ofReal ((sExt s t) ^ 2 * ‖Δ t (s, z)‖ ^ 2)) =
          fun s : Fin N → ℝ ↦ ENNReal.ofReal ((s ⟨t, htN⟩) ^ 2 * ‖Δ t (s, z)‖ ^ 2) :=
        funext fun _ ↦ by dsimp only [sExt]; rw [dite_eq_left htN]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hsp.1
        (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)), hsp.2]
    have hz_int : Integrable (fun z : Fin N → Z ↦
        2 * ∫ s : Fin N → ℝ, ‖Δ t (s, z)‖ ^ 2 ∂μS) μZFin :=
      (hint_Δ t htN).integral_prod_right.const_mul 2
    rw [lintegral_congr_ae hae_slice,
      ← ofReal_integral_eq_lintegral_ofReal (μ := μZFin) hz_int
        (Eventually.of_forall fun _ ↦ mul_nonneg zero_le_two (integral_nonneg fun _ ↦ sq_nonneg _)),
      integral_const_mul, ← integral_prod_symm _ (hint_Δ t htN)]
  have hobj_sub_int : ∀ t < N,
      Integrable (fun p : ΩJoint ↦ F (x (t + 1) p) - F (x t p)) μJoint := by
    intro t htN
    refine ((((hs_sq_int t htN).add (hint_Δ t htN)).div_const 2).const_mul G).mono'
      ((hF.continuous.measurable.comp (hj (t + 1)).1).sub
        (hF.continuous.measurable.comp (hj t).1)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]; have hlip := hG.lipschitz (x (t + 1) p) (x t p)
    dsimp only [x, Δ, Pi.add_apply] at hlip ⊢
    rw [expO2NCIterate_succ] at hlip ⊢
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hlip
    refine hlip.trans (mul_le_mul_of_nonneg_left ?_ hG_nn)
    have hnn1 : 0 ≤ |sExt p.1 t| := abs_nonneg _
    have hnn2 : 0 ≤ ‖expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t‖ := norm_nonneg _
    have hsq1 : |sExt p.1 t| ^ 2 = (sExt p.1 t) ^ 2 := sq_abs _
    nlinarith [sq_nonneg (|sExt p.1 t| -
      ‖expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t‖)]
  have hg_act_int : ∀ t < N, Integrable (fun p : ΩJoint ↦ ⟪g t p, Δ t p⟫_ℝ) μJoint := by
    intro t htN
    refine (((grad_sq_joint_integrable hF hG horacle ocoStep x₀ hoco htN).1.add
      (hint_Δ t htN)).div_const 2).mono'
      (measurable_inner_pair (hj t).2.2 (hj t).2.1).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]; have hcs := abs_real_inner_le_norm (g t p) (Δ t p)
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖g t p‖ - ‖Δ t p‖)]
  have hu_meas : ∀ n : ℕ, Measurable (fun p : ΩJoint ↦ u p.1 p.2 n) := fun n ↦ by
    dsimp only [u]; simp_rw [expO2NCComparator_def]
    have hv_meas : Measurable (fun p : ΩJoint ↦
        ∑ t ∈ Finset.range (n + 1), expO2NCWeight β n t •
          gradient F (expO2NCIterate ocoStep gradEst x₀ (sExt p.1) (zExt p.2) (t + 1))) :=
      Finset.measurable_sum _ fun t _ ↦
        ((gradient_measurable_of_differentiable hF).comp (hj (t + 1)).1).const_smul _
    exact (measurable_const.div hv_meas.norm).smul hv_meas
  have hgrad_u_int : ∀ (t n : ℕ),
      Integrable (fun p : ΩJoint ↦ ⟪gradient F (x (t + 1) p), u p.1 p.2 n⟫_ℝ) μJoint :=
    fun t n ↦ (integrable_const (G * D)).mono'
      (measurable_inner_pair ((gradient_measurable_of_differentiable hF).comp (hj (t + 1)).1)
        (hu_meas n)).aestronglyMeasurable (Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hG.norm_gradient_le hF _) (norm_expO2NCComparator_le hD_nn β _ n)
              (norm_nonneg _) hG_nn))
  have hg_norm_int : ∀ t < N, Integrable (fun p : ΩJoint ↦ ‖g t p‖) μJoint := fun t htN ↦ by
    refine (((integrable_const (1 : ℝ)).add
      (grad_sq_joint_integrable hF hG horacle ocoStep x₀ hoco htN).1).div_const 2).mono'
      (hj t).2.2.norm.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]; dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖g t p‖ - 1)]
  have hg_u_int : ∀ t < N, ∀ n : ℕ,
      Integrable (fun p : ΩJoint ↦ ⟪g t p, u p.1 p.2 n⟫_ℝ) μJoint := fun t htN n ↦ by
    refine ((hg_norm_int t htN).const_mul D).mono'
      (measurable_inner_pair (hj t).2.2 (hu_meas n)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |⟪g t p, u p.1 p.2 n⟫_ℝ| ≤ ‖g t p‖ * ‖u p.1 p.2 n‖ := abs_real_inner_le_norm _ _
      _ = ‖u p.1 p.2 n‖ * ‖g t p‖ := mul_comm _ _
      _ ≤ D * ‖g t p‖ :=
          mul_le_mul_of_nonneg_right (norm_expO2NCComparator_le hD_nn β _ n) (norm_nonneg _)
  have hquad_int : ∀ t < N, ∀ k : ℕ, Integrable (quadTerm t k) μJoint := fun t htN k ↦ by
    refine ((hint_Δ t htN).const_mul _).add ((integrable_const ((μ t / 2) * D ^ 2)).mono'
      (measurable_const.mul ((hu_meas k).norm.pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_))
    have hμ_nn : 0 ≤ μ t / 2 :=
      div_nonneg (mul_nonneg (by positivity) (zpow_nonneg hβ0.le _)) zero_le_two
    rw [Real.norm_of_nonneg (mul_nonneg hμ_nn (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [norm_nonneg (u p.1 p.2 k), hD])
        (norm_expO2NCComparator_le hD_nn β _ k)) hμ_nn
  have hreg_int : ∀ m ≤ N, ∀ n : ℕ,
      Integrable (fun p : ΩJoint ↦
        ocoRegret (expO2NCLoss β μ (fun t ↦ g t p)) (fun t ↦ Δ t p) m (u p.1 p.2 n)) μJoint := by
    intro m hmN n; simp_rw [ocoRegret_def, expO2NCLoss_def]
    refine integrable_finsetSum _ fun t ht ↦ ?_
    have htN : t < N := (Finset.mem_range.mp ht).trans_le hmN
    have h1 : Integrable (fun p : ΩJoint ↦ ⟪β ^ (-(t + 1 : ℤ)) • g t p, Δ t p⟫_ℝ) μJoint := by
      simp_rw [real_inner_smul_left]; exact (hg_act_int t htN).const_mul _
    have h3 : Integrable (fun p : ΩJoint ↦ ⟪β ^ (-(t + 1 : ℤ)) • g t p, u p.1 p.2 n⟫_ℝ) μJoint := by
      simp_rw [real_inner_smul_left]; exact (hg_u_int t htN n).const_mul _
    exact (h1.sub (h3.add (hquad_int t htN n))).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply, Pi.sub_apply, quadTerm]; ring)
  have hloss_sub_int : ∀ t < N, ∀ k : ℕ,
      Integrable (fun p : ΩJoint ↦
        expO2NCLoss β μ (fun s ↦ g s p) t (Δ t p) -
          expO2NCLoss β μ (fun s ↦ g s p) t (u p.1 p.2 k)) μJoint := fun t htN k ↦ by
    have hsub_r : (fun p : ΩJoint ↦
        expO2NCLoss β μ (fun s ↦ g s p) t (Δ t p) -
          expO2NCLoss β μ (fun s ↦ g s p) t (u p.1 p.2 k)) =
        fun p ↦ ocoRegret (expO2NCLoss β μ (fun s ↦ g s p)) (fun s ↦ Δ s p) (t + 1) (u p.1 p.2 k) -
          ocoRegret (expO2NCLoss β μ (fun s ↦ g s p)) (fun s ↦ Δ s p) t (u p.1 p.2 k) :=
      funext fun _ ↦ by rw [ocoRegret_succ]; ring
    rw [hsub_r]; exact (hreg_int (t + 1) (Nat.succ_le_of_lt htN) k).sub (hreg_int t htN.le k)
  have hmeas_xBar : ∀ n : ℕ, Measurable (xBar n) := fun n ↦ by
    dsimp only [xBar]; simp_rw [expO2NCAvg_def]
    exact Finset.measurable_sum _ fun t _ ↦ (hj (t + 1)).1.const_smul _
  have hvar_out_int : ∀ n < N,
      Integrable (fun p : ΩJoint ↦ ∫ y : E, ‖y - xBar n p‖ ^ 2 ∂(P_out n p)) μJoint := by
    intro n hnN
    have heq_sum : (fun p : ΩJoint ↦ ∫ y : E, ‖y - xBar n p‖ ^ 2 ∂(P_out n p)) =
        fun p ↦ ∑ t ∈ Finset.range (n + 1), expO2NCWeight β n t * ‖x (t + 1) p - xBar n p‖ ^ 2 :=
      funext fun p ↦ by
        dsimp only [P_out]; rw [integral_expO2NCOutputDist _ hβ0.le hβ1 n]; simp only [smul_eq_mul]
    have hmeas_v : Measurable (fun p : ΩJoint ↦ ∫ y : E, ‖y - xBar n p‖ ^ 2 ∂(P_out n p)) := by
      rw [heq_sum]; exact Finset.measurable_sum _ fun t _ ↦
        measurable_const.mul (((hj (t + 1)).1.sub (hmeas_xBar n)).norm.pow_const 2)
    refine (integrable_finsetSum _ fun t ht ↦
      (hstep_sq_int t ((Finset.mem_range.mp ht).trans_le hnN)).const_mul
        (expO2NCVarianceCoeff β n t / 2)).mono'
      hmeas_v.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact expO2NCOutputDist_variance_le_pointwise ocoStep gradEst x₀ hβ0.le hβ1
      (sExt p.1) (zExt p.2) n
  have hgrad_out_norm_int : ∀ n < N,
      Integrable (fun p : ΩJoint ↦ ‖∫ y : E, gradient F y ∂(P_out n p)‖) μJoint := by
    intro n _
    have heq_sum : (fun p : ΩJoint ↦ ‖∫ y : E, gradient F y ∂(P_out n p)‖) = fun p ↦
        ‖∑ t ∈ Finset.range (n + 1), expO2NCWeight β n t • gradient F (x (t + 1) p)‖ :=
      funext fun p ↦ by dsimp only [P_out]; rw [integral_expO2NCOutputDist _ hβ0.le hβ1 n]
    have hmeas_gn : Measurable (fun p : ΩJoint ↦ ‖∫ y : E, gradient F y ∂(P_out n p)‖) := by
      rw [heq_sum]; exact (Finset.measurable_sum _ fun t _ ↦
        ((gradient_measurable_of_differentiable hF).comp (hj (t + 1)).1).const_smul _).norm
    refine (integrable_const G).mono'
      hmeas_gn.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), congrFun heq_sum p]
    calc ‖∑ t ∈ Finset.range (n + 1), expO2NCWeight β n t • gradient F (x (t + 1) p)‖
        ≤ ∑ t ∈ Finset.range (n + 1), ‖expO2NCWeight β n t • gradient F (x (t + 1) p)‖ :=
            norm_sum_le _ _
      _ = ∑ t ∈ Finset.range (n + 1), expO2NCWeight β n t * ‖gradient F (x (t + 1) p)‖ :=
            Finset.sum_congr rfl fun t _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (expO2NCWeight_nonneg hβ0.le hβ1 n t)]
      _ ≤ ∑ t ∈ Finset.range (n + 1), expO2NCWeight β n t * G :=
            Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hG.norm_gradient_le hF _)
              (expO2NCWeight_nonneg hβ0.le hβ1 n t)
      _ = G := by rw [← Finset.sum_mul, sum_expO2NCWeight hβ0.le hβ1 n, one_mul]
  have hstat_le_pw : ∀ (n : ℕ) (p : ΩJoint),
      stationarityNorm F c (xBar n p) ≤
        ‖∫ y : E, gradient F y ∂(P_out n p)‖ + c * ∫ y : E, ‖y - xBar n p‖ ^ 2 ∂(P_out n p) := by
    intro n p
    have : IsProbabilityMeasure (P_out n p) := isProbabilityMeasure_expO2NCOutputDist _ hβ0.le hβ1 n
    refine stationarityNorm_le_of_measure hc inferInstance (integrable_expO2NCOutputDist _ β n id)
      (integrable_expO2NCOutputDist _ β n (gradient F))
      (integrable_expO2NCOutputDist _ β n (fun y : E ↦ ‖y - xBar n p‖ ^ 2)) ?_
    dsimp only [P_out, xBar]; rw [integral_expO2NCOutputDist _ hβ0.le hβ1 n, expO2NCAvg_def]
  have hstat_int : ∀ n < N,
      Integrable (fun p : ΩJoint ↦ stationarityNorm F c (xBar n p)) μJoint := fun n hnN ↦
    ((hgrad_out_norm_int n hnN).add ((hvar_out_int n hnN).const_mul c)).mono'
      (hmeas_stat.comp (hmeas_xBar n)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (stationarityNorm_nonneg F hc _)]; exact hstat_le_pw n p)
  have hsum_int : ∀ (S : Finset ℕ) (f : ℕ → ΩJoint → ℝ), (∀ i ∈ S, Integrable (f i) μJoint) →
      (∑ i ∈ S, ∫ p, f i p ∂μJoint) = ∫ p, ∑ i ∈ S, f i p ∂μJoint :=
    fun S f hf ↦ (integral_finsetSum S hf).symm
  have hloss_rew : ∀ {m t k : ℕ}, t ≤ m → t < N →
      β ^ (m - t) * ∫ p, ⟪g t p, Δ t p - u p.1 p.2 k⟫_ℝ ∂μJoint =
      β ^ (m + 1) * ∫ p, (expO2NCLoss β μ (fun s ↦ g s p) t (Δ t p) -
        expO2NCLoss β μ (fun s ↦ g s p) t (u p.1 p.2 k)) ∂μJoint +
      ∫ p, β ^ (m + 1) * quadTerm t k p ∂μJoint := by
    intro m t k htm htN
    have hpow_eq := pow_sub_eq_pow_succ_mul_zpow hβ0.ne' htm
    have hsum_i : ∫ p,
        (β ^ (m + 1) * (expO2NCLoss β μ (fun s ↦ g s p) t (Δ t p) -
          expO2NCLoss β μ (fun s ↦ g s p) t (u p.1 p.2 k)) +
          β ^ (m + 1) * quadTerm t k p) ∂μJoint =
        β ^ (m + 1) * ∫ p, (expO2NCLoss β μ (fun s ↦ g s p) t (Δ t p) -
          expO2NCLoss β μ (fun s ↦ g s p) t (u p.1 p.2 k)) ∂μJoint +
        ∫ p, β ^ (m + 1) * quadTerm t k p ∂μJoint := by
      rw [integral_add ((hloss_sub_int t htN k).const_mul _) ((hquad_int t htN k).const_mul _),
        integral_const_mul]
    rw [← hsum_i, ← integral_const_mul (β ^ (m - t))]
    refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
    dsimp only [quadTerm]
    rw [expO2NCLoss_def, expO2NCLoss_def, real_inner_smul_left, real_inner_smul_left,
      inner_sub_right, hpow_eq]; ring
  -- Piece A: `\eqref{eq:exp-1}` telescoping inequality in expectation
  have hexp1 : -FStar ≤
      (∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
        β ^ (n - t) * α * ∫ p, (F (x (t + 1) p) - F (x t p)) ∂μJoint) +
      ∑ t ∈ Finset.range N, β ^ (N - t) * ∫ p, (F (x (t + 1) p) - F (x t p)) ∂μJoint := by
    have hpt : ∀ p : ΩJoint, -FStar ≤
        (∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
          β ^ (n - t) * α * (F (x (t + 1) p) - F (x t p))) +
        ∑ t ∈ Finset.range N, β ^ (N - t) * (F (x (t + 1) p) - F (x t p)) := fun p ↦ by
      rw [sum_weighted_sub_add_tail (fun t ↦ F (x t p)) β N]
      have hx0 : x 0 p = x₀ := expO2NCIterate_zero _ _ _ _ _; rw [hx0]; linarith [hFStar (x N p)]
    have hsum1_int := integrable_finsetSum _ fun n hn ↦ integrable_finsetSum _ fun t ht ↦
      (hobj_sub_int t ((Finset.mem_range.mp ht).trans_le (Finset.mem_range.mp hn))).const_mul
        (β ^ (n - t) * α)
    have hsum2_int := integrable_finsetSum _ fun t ht ↦
      (hobj_sub_int t (Finset.mem_range.mp ht)).const_mul (β ^ (N - t))
    have hint_le := integral_mono (integrable_const (-FStar)) (hsum1_int.add hsum2_int) hpt
    dsimp only [Pi.add_apply] at hint_le
    rw [integral_const, probReal_univ, one_smul, integral_add hsum1_int hsum2_int] at hint_le
    refine hint_le.trans_eq ?_; congr 1
    · rw [← hsum_int _ _ fun n hn ↦ integrable_finsetSum _ fun t ht ↦
        (hobj_sub_int t ((Finset.mem_range.mp ht).trans_le (Finset.mem_range.mp hn))).const_mul _]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [← hsum_int _ _ fun t ht ↦
        (hobj_sub_int t ((Finset.mem_range.mp ht).trans_le (Finset.mem_range.mp hn))).const_mul _]
      exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
    · rw [← hsum_int _ _ fun t ht ↦ (hobj_sub_int t (Finset.mem_range.mp ht)).const_mul _]
      exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
  have hobj_eq_g : ∀ t < N,
      ∫ p, (F (x (t + 1) p) - F (x t p)) ∂μJoint = ∫ p, ⟪g t p, Δ t p⟫_ℝ ∂μJoint := fun t htN ↦
    (integral_obj_sub_eq_inner_action hF hG horacle ocoStep x₀ hoco htN (hint t htN)).trans
      (integral_grad_inner_action_eq hF hG horacle ocoStep x₀ hoco htN (hint t htN)).symm
  -- Piece B: First summation `\eqref{eq:exp-2a}` + `\eqref{eq:exp-2b}` + `\eqref{eq:exp-2c}`
  have hfirst_sum :
      (∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
        β ^ (n - t) * α * ∫ p, (F (x (t + 1) p) - F (x t p)) ∂μJoint) ≤
      (-D * ∑ n ∈ Finset.range N, ∫ p, ‖∫ y : E, gradient F y ∂(P_out n p)‖ ∂μJoint) +
        D * G / α + σ * D * N * Real.sqrt α +
        α * ∑ n ∈ Finset.range N, β ^ (n + 1) * regExp (n + 1) n +
        ∫ p, ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
          α * β ^ (n + 1) * quadTerm t n p ∂μJoint := by
    have hnoise_u_int : ∀ t < N, ∀ n : ℕ,
        Integrable (fun p : ΩJoint ↦ ⟪gradient F (x (t + 1) p) - g t p, -u p.1 p.2 n⟫_ℝ) μJoint :=
      fun t htN n ↦ ((hg_u_int t htN n).sub (hgrad_u_int t n)).congr
        (Eventually.of_forall fun _ ↦ by
          dsimp only [Pi.sub_apply]; rw [inner_sub_left, inner_neg_right, inner_neg_right]; ring)
    have hdecomp1 : ∀ n ∈ Finset.range N, ∀ t ∈ Finset.range (n + 1),
        ∫ p, ⟪g t p, Δ t p⟫_ℝ ∂μJoint =
          (∫ p, ⟪gradient F (x (t + 1) p), u p.1 p.2 n⟫_ℝ ∂μJoint) +
          (∫ p, ⟪gradient F (x (t + 1) p) - g t p, -u p.1 p.2 n⟫_ℝ ∂μJoint) +
          (∫ p, ⟪g t p, Δ t p - u p.1 p.2 n⟫_ℝ ∂μJoint) := by
      intro n hn t ht
      have htN : t < N := (Finset.mem_range.mp ht).trans_le (Finset.mem_range.mp hn)
      have i1 := hgrad_u_int t n; have i2 := hnoise_u_int t htN n
      have i3 : Integrable (fun p : ΩJoint ↦ ⟪g t p, Δ t p - u p.1 p.2 n⟫_ℝ) μJoint :=
        ((hg_act_int t htN).sub (hg_u_int t htN n)).congr
          (Eventually.of_forall fun _ ↦ (inner_sub_right _ _ _).symm)
      have i12 : Integrable (fun p : ΩJoint ↦
          ⟪gradient F (x (t + 1) p), u p.1 p.2 n⟫_ℝ +
            ⟪gradient F (x (t + 1) p) - g t p, -u p.1 p.2 n⟫_ℝ) μJoint := i1.add i2
      have hsum_i : ∫ p, (⟪gradient F (x (t + 1) p), u p.1 p.2 n⟫_ℝ +
          ⟪gradient F (x (t + 1) p) - g t p, -u p.1 p.2 n⟫_ℝ +
          ⟪g t p, Δ t p - u p.1 p.2 n⟫_ℝ) ∂μJoint =
          (∫ p, ⟪gradient F (x (t + 1) p), u p.1 p.2 n⟫_ℝ ∂μJoint) +
          (∫ p, ⟪gradient F (x (t + 1) p) - g t p, -u p.1 p.2 n⟫_ℝ ∂μJoint) +
          (∫ p, ⟪g t p, Δ t p - u p.1 p.2 n⟫_ℝ ∂μJoint) := by
        rw [integral_add i12 i3, integral_add i1 i2]
      rw [← hsum_i]; refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
      dsimp only; rw [inner_sub_left, inner_neg_right, inner_neg_right, inner_sub_right]; ring
    have hsub1 : (∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
        β ^ (n - t) * α * ∫ p, ⟪gradient F (x (t + 1) p), u p.1 p.2 n⟫_ℝ ∂μJoint) ≤
        (-D * ∑ n ∈ Finset.range N, ∫ p, ‖∫ y : E, gradient F y ∂(P_out n p)‖ ∂μJoint) +
          D * G / α := by
      have hlhs_int := integrable_finsetSum (Finset.range N) fun n _ ↦
        integrable_finsetSum (Finset.range (n + 1)) fun t _ ↦
          (hgrad_u_int t n).const_mul (β ^ (n - t) * α)
      have hpull : (∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
          β ^ (n - t) * α * ∫ p, ⟪gradient F (x (t + 1) p), u p.1 p.2 n⟫_ℝ ∂μJoint) =
          ∫ p, ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
            β ^ (n - t) * α * ⟪gradient F (x (t + 1) p), u p.1 p.2 n⟫_ℝ ∂μJoint := by
        rw [← hsum_int _ _ fun n _ ↦
          integrable_finsetSum _ fun t _ ↦ (hgrad_u_int t n).const_mul _]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [← hsum_int _ _ fun t _ ↦ (hgrad_u_int t n).const_mul _]
        exact Finset.sum_congr rfl fun _ _ ↦ (integral_const_mul _ _).symm
      rw [hpull]
      have hrhs_int := ((integrable_finsetSum (Finset.range N) fun n hn ↦
        hgrad_out_norm_int n (Finset.mem_range.mp hn)).const_mul (-D)).add
        (integrable_const (D * G / α))
      refine (integral_mono hlhs_int hrhs_int fun p ↦
        sum_comparator_inner_le hF hG hβ0 hβ1 hD_nn (fun i ↦ x (i + 1) p) N).trans_eq ?_
      dsimp only [Pi.add_apply]
      rw [integral_add ((integrable_finsetSum _ fun n hn ↦
            hgrad_out_norm_int n (Finset.mem_range.mp hn)).const_mul (-D)) (integrable_const _),
        integral_const_mul, ← hsum_int _ _ fun n hn ↦ hgrad_out_norm_int n (Finset.mem_range.mp hn),
        integral_const, probReal_univ, one_smul]
    have hsub2 : (∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
        β ^ (n - t) * α * ∫ p, ⟪gradient F (x (t + 1) p) - g t p, -u p.1 p.2 n⟫_ℝ ∂μJoint) ≤
        σ * D * N * Real.sqrt α := by
      have hterm_n : ∀ n ∈ Finset.range N,
          (∑ t ∈ Finset.range (n + 1),
            β ^ (n - t) * α * ∫ p, ⟪gradient F (x (t + 1) p) - g t p, -u p.1 p.2 n⟫_ℝ ∂μJoint) ≤
            σ * D * Real.sqrt α := by
        intro n hn; have hnN : n < N := Finset.mem_range.mp hn
        have hrew : (∑ t ∈ Finset.range (n + 1),
            β ^ (n - t) * α * ∫ p, ⟪gradient F (x (t + 1) p) - g t p, -u p.1 p.2 n⟫_ℝ ∂μJoint) =
            α * ∫ p, ∑ t ∈ Finset.range (n + 1),
              β ^ (n - t) * ⟪gradient F (x (t + 1) p) - g t p, -u p.1 p.2 n⟫_ℝ ∂μJoint := by
          rw [← hsum_int _ _ fun t ht ↦
                (hnoise_u_int t ((Finset.mem_range.mp ht).trans_le hnN) n).const_mul _,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_const_mul]; ring
        rw [hrew]
        exact integral_inner_noise_comparator_le hF hG horacle ocoStep x₀ hoco hβ0 hβ1 hD_nn hnN
      calc (∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
            β ^ (n - t) * α * ∫ p, ⟪gradient F (x (t + 1) p) - g t p, -u p.1 p.2 n⟫_ℝ ∂μJoint)
          ≤ ∑ _n ∈ Finset.range N, (σ * D * Real.sqrt α) := Finset.sum_le_sum hterm_n
        _ = σ * D * N * Real.sqrt α := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hsub3 : (∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
        β ^ (n - t) * α * ∫ p, ⟪g t p, Δ t p - u p.1 p.2 n⟫_ℝ ∂μJoint) =
        α * ∑ n ∈ Finset.range N, β ^ (n + 1) * regExp (n + 1) n +
        ∫ p, ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
          α * β ^ (n + 1) * quadTerm t n p ∂μJoint := by
      have h1 : ∀ n ∈ Finset.range N,
          (∑ t ∈ Finset.range (n + 1),
            β ^ (n - t) * α * ∫ p, ⟪g t p, Δ t p - u p.1 p.2 n⟫_ℝ ∂μJoint) =
          α * β ^ (n + 1) * regExp (n + 1) n +
          ∑ t ∈ Finset.range (n + 1), ∫ p, α * β ^ (n + 1) * quadTerm t n p ∂μJoint := by
        intro n hn; have hnN : n < N := Finset.mem_range.mp hn
        have hterm : ∀ t ∈ Finset.range (n + 1),
            β ^ (n - t) * α * ∫ p, ⟪g t p, Δ t p - u p.1 p.2 n⟫_ℝ ∂μJoint =
            α * β ^ (n + 1) * ∫ p, (expO2NCLoss β μ (fun s ↦ g s p) t (Δ t p) -
              expO2NCLoss β μ (fun s ↦ g s p) t (u p.1 p.2 n)) ∂μJoint +
            ∫ p, α * β ^ (n + 1) * quadTerm t n p ∂μJoint := fun t ht ↦ by
          have htn : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          have hr := hloss_rew (k := n) htn (htn.trans_lt hnN)
          have hmul_a : α * ∫ p, β ^ (n + 1) * quadTerm t n p ∂μJoint =
              ∫ p, α * β ^ (n + 1) * quadTerm t n p ∂μJoint := by
            rw [← integral_const_mul]
            exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
          calc β ^ (n - t) * α * ∫ p, ⟪g t p, Δ t p - u p.1 p.2 n⟫_ℝ ∂μJoint
              = α * (β ^ (n - t) * ∫ p, ⟪g t p, Δ t p - u p.1 p.2 n⟫_ℝ ∂μJoint) := by ring
            _ = α * (β ^ (n + 1) * ∫ p, (expO2NCLoss β μ (fun s ↦ g s p) t (Δ t p) -
                  expO2NCLoss β μ (fun s ↦ g s p) t (u p.1 p.2 n)) ∂μJoint +
                ∫ p, β ^ (n + 1) * quadTerm t n p ∂μJoint) := by rw [hr]
            _ = _ := by rw [mul_add, hmul_a]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
          hsum_int _ _ fun t ht ↦ hloss_sub_int t ((Finset.mem_range.mp ht).trans_le hnN) n]
        dsimp only [regExp]; simp_rw [ocoRegret_def]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      congr 1
      · simp_rw [mul_assoc]; rw [← Finset.mul_sum]
      · have hinner : ∀ n ∈ Finset.range N,
            (∑ t ∈ Finset.range (n + 1), ∫ p, α * β ^ (n + 1) * quadTerm t n p ∂μJoint) =
            ∫ p, ∑ t ∈ Finset.range (n + 1), α * β ^ (n + 1) * quadTerm t n p ∂μJoint :=
          fun n hn ↦ hsum_int _ _ fun t ht ↦
            (hquad_int t ((Finset.mem_range.mp ht).trans_le (Finset.mem_range.mp hn)) n).const_mul _
        rw [Finset.sum_congr rfl hinner, hsum_int _ _ fun n hn ↦ integrable_finsetSum _ fun t ht ↦
          (hquad_int t ((Finset.mem_range.mp ht).trans_le (Finset.mem_range.mp hn)) n).const_mul _]
    have hsplit_all : (∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
        β ^ (n - t) * α * ∫ p, (F (x (t + 1) p) - F (x t p)) ∂μJoint) =
        (∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
          β ^ (n - t) * α * ∫ p, ⟪gradient F (x (t + 1) p), u p.1 p.2 n⟫_ℝ ∂μJoint) +
        (∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
          β ^ (n - t) * α * ∫ p, ⟪gradient F (x (t + 1) p) - g t p, -u p.1 p.2 n⟫_ℝ ∂μJoint) +
        (∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
          β ^ (n - t) * α * ∫ p, ⟪g t p, Δ t p - u p.1 p.2 n⟫_ℝ ∂μJoint) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun t ht ↦ ?_
      rw [hobj_eq_g t ((Finset.mem_range.mp ht).trans_le (Finset.mem_range.mp hn)),
        hdecomp1 n hn t ht]; ring
    rw [hsplit_all, hsub3]; linarith
  -- Piece C: Second summation `\eqref{eq:exp-3}`
  have hsecond_sum :
      (∑ t ∈ Finset.range N, β ^ (N - t) * ∫ p, (F (x (t + 1) p) - F (x t p)) ∂μJoint) ≤
      β ^ (N + 1) * regExp N (N - 1) + D * (G + σ) / α +
        ∫ p, ∑ t ∈ Finset.range N, β ^ (N + 1) * quadTerm t (N - 1) p ∂μJoint := by
    have hg_norm_le : ∀ t < N, ∫ p, ‖g t p‖ ∂μJoint ≤ G + σ := by
      intro t htN; rw [integral_prod _ (hg_norm_int t htN)]
      have hslice : ∀ s : Fin N → ℝ, ∫ z : Fin N → Z, ‖g t (s, z)‖ ∂μZFin ≤ G + σ := by
        intro s
        have hm : Measurable (fun z : Fin N → Z ↦ ‖g t (s, z)‖ ^ 2) :=
          ((hj t).2.2.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2
        have hg_sq_s := (integrable_of_lintegral_ofReal_lt_top hm (fun _ ↦ sq_nonneg _)
          (by positivity) (grad_sq_slice_bound hF hG horacle ocoStep x₀ hoco htN s)).1
        have hgn_s : Integrable (fun z : Fin N → Z ↦ ‖g t (s, z)‖) μZFin := by
          refine (((integrable_const (1 : ℝ)).add hg_sq_s).div_const 2).mono'
            ((hj t).2.2.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable
            (Eventually.of_forall fun z ↦ ?_)
          rw [Real.norm_of_nonneg (norm_nonneg _)]; dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (‖g t (s, z)‖ - 1)]
        rw [integral_pi_coord_eq (⟨t, htN⟩ : Fin N) hgn_s]
        have hinner : ∀ w : Fin N → Z,
            (∫ a : Z, ‖g t (s, Function.update w (⟨t, htN⟩ : Fin N) a)‖ ∂μZ) ≤ G + σ := fun w ↦ by
          have hupd : (fun a : Z ↦ ‖g t (s, Function.update w (⟨t, htN⟩ : Fin N) a)‖) =
              fun a : Z ↦
                ‖gradEst (expO2NCIterate ocoStep gradEst x₀ (sExt s) (zExt w) (t + 1)) a‖ :=
            funext fun a ↦ by
              dsimp only [g]; rw [(expO2NC_update_z ocoStep gradEst x₀ htN s w a).2.2.2]
          rw [hupd]; exact horacle.integral_norm_le hF hG _
        calc ∫ w : Fin N → Z, (∫ a : Z, ‖g t (s, Function.update w (⟨t, htN⟩ : Fin N) a)‖ ∂μZ)
              ∂μZFin
            ≤ ∫ _w : Fin N → Z, (G + σ) ∂μZFin :=
                integral_mono_of_nonneg
                  (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
                  (integrable_const _) (Eventually.of_forall hinner)
          _ = G + σ := by simp [Measure.real]
      calc ∫ s : Fin N → ℝ, ∫ z : Fin N → Z, ‖g t (s, z)‖ ∂μZFin ∂μS
          ≤ ∫ _s : Fin N → ℝ, (G + σ) ∂μS :=
              integral_mono_of_nonneg
                (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
                (integrable_const _) (Eventually.of_forall hslice)
        _ = G + σ := by simp [Measure.real]
    have hsplit_t : ∀ t ∈ Finset.range N,
        β ^ (N - t) * ∫ p, (F (x (t + 1) p) - F (x t p)) ∂μJoint ≤
        β ^ (N + 1) * ∫ p, (expO2NCLoss β μ (fun s ↦ g s p) t (Δ t p) -
          expO2NCLoss β μ (fun s ↦ g s p) t (u p.1 p.2 (N - 1))) ∂μJoint +
        β ^ (N - t) * (D * (G + σ)) +
        ∫ p, β ^ (N + 1) * quadTerm t (N - 1) p ∂μJoint := by
      intro t ht; have htN : t < N := Finset.mem_range.mp ht
      have h1 : β ^ (N - t) * ∫ p, (F (x (t + 1) p) - F (x t p)) ∂μJoint =
          β ^ (N - t) * ∫ p, ⟪g t p, Δ t p - u p.1 p.2 (N - 1)⟫_ℝ ∂μJoint +
          β ^ (N - t) * ∫ p, ⟪g t p, u p.1 p.2 (N - 1)⟫_ℝ ∂μJoint := by
        have hi : ∫ p,
            (⟪g t p, Δ t p - u p.1 p.2 (N - 1)⟫_ℝ + ⟪g t p, u p.1 p.2 (N - 1)⟫_ℝ) ∂μJoint =
            (∫ p, ⟪g t p, Δ t p - u p.1 p.2 (N - 1)⟫_ℝ ∂μJoint) +
            (∫ p, ⟪g t p, u p.1 p.2 (N - 1)⟫_ℝ ∂μJoint) :=
          integral_add (((hg_act_int t htN).sub (hg_u_int t htN (N - 1))).congr
            (Eventually.of_forall fun _ ↦ (inner_sub_right _ _ _).symm))
            (hg_u_int t htN (N - 1))
        rw [hobj_eq_g t htN, ← mul_add, ← hi]; congr 1
        refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
        dsimp only; rw [inner_sub_right]; ring
      have h2 : ∫ p, ⟪g t p, u p.1 p.2 (N - 1)⟫_ℝ ∂μJoint ≤ D * (G + σ) := by
        calc ∫ p, ⟪g t p, u p.1 p.2 (N - 1)⟫_ℝ ∂μJoint
            ≤ ∫ p, D * ‖g t p‖ ∂μJoint :=
                integral_mono (hg_u_int t htN (N - 1)) ((hg_norm_int t htN).const_mul D)
                  fun p ↦ (real_inner_le_norm _ _).trans (by
                    rw [mul_comm]
                    exact mul_le_mul_of_nonneg_right
                      (norm_expO2NCComparator_le hD_nn β _ (N - 1)) (norm_nonneg _))
          _ = D * ∫ p, ‖g t p‖ ∂μJoint := integral_const_mul D _
          _ ≤ D * (G + σ) := mul_le_mul_of_nonneg_left (hg_norm_le t htN) hD_nn
      rw [h1, hloss_rew (k := N - 1) htN.le htN]
      linarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg hβ0.le (N - t))]
    have hgeom_tail : ∑ t ∈ Finset.range N, β ^ (N - t) * (D * (G + σ)) ≤ D * (G + σ) / α := by
      have hsum_pow : ∑ t ∈ Finset.range N, β ^ (N - t) ≤ 1 / α := by
        have hrev : ∑ t ∈ Finset.range N, β ^ (N - t) = ∑ k ∈ Finset.range N, β ^ (k + 1) := by
          have h1 : ∑ t ∈ Finset.range N, β ^ (N - t) =
              ∑ t ∈ Finset.range N, β ^ ((N - 1 - t) + 1) :=
            Finset.sum_congr rfl fun t ht ↦ by
              have htN : t < N := Finset.mem_range.mp ht; congr 1; omega
          rw [h1]; exact Finset.sum_range_reflect (fun k ↦ β ^ (k + 1)) N
        rw [hrev, le_div_iff₀ hα]
        have h1 : α * ∑ k ∈ Finset.range N, β ^ (k + 1) = β * (1 - β ^ N) := by
          have h2 : ∑ k ∈ Finset.range N, β ^ (k + 1) = β * ∑ k ∈ Finset.range N, β ^ k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
          rw [h2]; have hg := geom_sum_mul β N; dsimp only [α]; nlinarith
        rw [mul_comm, h1]; linarith [mul_nonneg hβ0.le (pow_nonneg hβ0.le N)]
      calc ∑ t ∈ Finset.range N, β ^ (N - t) * (D * (G + σ))
          = (∑ t ∈ Finset.range N, β ^ (N - t)) * (D * (G + σ)) := by rw [← Finset.sum_mul]
        _ ≤ (1 / α) * (D * (G + σ)) :=
            mul_le_mul_of_nonneg_right hsum_pow (mul_nonneg hD_nn (add_nonneg hG_nn hσ_nn))
        _ = D * (G + σ) / α := by ring
    calc ∑ t ∈ Finset.range N, β ^ (N - t) * ∫ p, (F (x (t + 1) p) - F (x t p)) ∂μJoint
        ≤ ∑ t ∈ Finset.range N,
            (β ^ (N + 1) * ∫ p, (expO2NCLoss β μ (fun s ↦ g s p) t (Δ t p) -
              expO2NCLoss β μ (fun s ↦ g s p) t (u p.1 p.2 (N - 1))) ∂μJoint +
            β ^ (N - t) * (D * (G + σ)) +
            ∫ p, β ^ (N + 1) * quadTerm t (N - 1) p ∂μJoint) := Finset.sum_le_sum hsplit_t
      _ = β ^ (N + 1) * regExp N (N - 1) +
          (∑ t ∈ Finset.range N, β ^ (N - t) * (D * (G + σ))) +
          ∫ p, ∑ t ∈ Finset.range N, β ^ (N + 1) * quadTerm t (N - 1) p ∂μJoint := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            hsum_int _ _ fun t ht ↦ hloss_sub_int t (Finset.mem_range.mp ht) (N - 1),
            hsum_int _ _ fun t ht ↦ (hquad_int t (Finset.mem_range.mp ht) (N - 1)).const_mul _]
          dsimp only [regExp]; simp_rw [ocoRegret_def]
      _ ≤ _ := by linarith
  -- Piece D: Regularizer combination + `Lemma \ref{lem:variance-regularizer}` (`\eqref{eq:exp-4a}`)
  have hreg_and_var :
      (∫ p, ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
        α * β ^ (n + 1) * quadTerm t n p ∂μJoint) +
      (∫ p, ∑ t ∈ Finset.range N, β ^ (N + 1) * quadTerm t (N - 1) p ∂μJoint) ≤
      (-c * D * ∑ n ∈ Finset.range N, ∫ p, (∫ y : E, ‖y - xBar n p‖ ^ 2 ∂(P_out n p)) ∂μJoint) +
        (12 * c * D ^ 3 * N) / α ^ 2 := by
    have hreg_int1 := integrable_finsetSum (Finset.range N) fun n hn ↦
      integrable_finsetSum (Finset.range (n + 1)) fun t ht ↦
        (hquad_int t ((Finset.mem_range.mp ht).trans_le (Finset.mem_range.mp hn)) n).const_mul
          (α * β ^ (n + 1))
    have hreg_int2 := integrable_finsetSum (Finset.range N) fun t ht ↦
      (hquad_int t (Finset.mem_range.mp ht) (N - 1)).const_mul (β ^ (N + 1))
    have hcomb_int := ((integrable_finsetSum (Finset.range N) fun t ht ↦
      hint_Δ t (Finset.mem_range.mp ht)).const_mul (-(12 * c * D / α ^ 2))).add
      (integrable_const ((12 * c * D ^ 3 * N) / α ^ 2))
    have hreg_bd :
        (∫ p, ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
          α * β ^ (n + 1) * quadTerm t n p ∂μJoint) +
        (∫ p, ∑ t ∈ Finset.range N, β ^ (N + 1) * quadTerm t (N - 1) p ∂μJoint) ≤
        -(12 * c * D / α ^ 2) * (∑ t ∈ Finset.range N, ∫ p, ‖Δ t p‖ ^ 2 ∂μJoint) +
          (12 * c * D ^ 3 * N) / α ^ 2 := by
      rw [← integral_add hreg_int1 hreg_int2]
      refine (integral_mono (hreg_int1.add hreg_int2) hcomb_int fun p ↦
        sum_regularizer_combine hβ0 hβ1 hD hc (fun t ↦ Δ t p) (u p.1 p.2)
          (fun n ↦ norm_expO2NCComparator_le hD_nn β _ n) N).trans_eq ?_
      dsimp only [Pi.add_apply]
      rw [integral_add
          ((integrable_finsetSum _ fun t ht ↦ hint_Δ t (Finset.mem_range.mp ht)).const_mul _)
          (integrable_const _), integral_const_mul,
        ← hsum_int _ _ fun t ht ↦ hint_Δ t (Finset.mem_range.mp ht),
        integral_const, probReal_univ, one_smul]
    have hvar_bd :
        (∑ n ∈ Finset.range N, ∫ p, (∫ y : E, ‖y - xBar n p‖ ^ 2 ∂(P_out n p)) ∂μJoint) ≤
        (12 / α ^ 2) * ∑ t ∈ Finset.range N, ∫ p, ‖Δ t p‖ ^ 2 ∂μJoint := by
      have hae_z : ∀ᵐ z ∂μZFin,
          (∑ n ∈ Finset.range N,
            ∫ s : Fin N → ℝ, (∫ y : E, ‖y - xBar n (s, z)‖ ^ 2 ∂(P_out n (s, z))) ∂μS) ≤
          ∑ t ∈ Finset.range N, (12 / α ^ 2) * ∫ s : Fin N → ℝ, ‖Δ t (s, z)‖ ^ 2 ∂μS := by
        filter_upwards [hae_hint_s] with z hz
        exact sum_expO2NCOutputDist_variance_le ocoStep gradEst x₀ hβ0.le hβ1 (zExt z) N
          hoco (hgrad_z_meas z) hz
      have hint_z := integral_mono_ae
        (integrable_finsetSum (Finset.range N) fun n hn ↦
          (hvar_out_int n (Finset.mem_range.mp hn)).integral_prod_right)
        (integrable_finsetSum (Finset.range N) fun t ht ↦
          ((hint_Δ t (Finset.mem_range.mp ht)).integral_prod_right).const_mul (12 / α ^ 2))
        hae_z
      rw [integral_finsetSum _ fun n hn ↦
            (hvar_out_int n (Finset.mem_range.mp hn)).integral_prod_right,
          integral_finsetSum _ fun t ht ↦
            ((hint_Δ t (Finset.mem_range.mp ht)).integral_prod_right).const_mul _,
          show (∑ n ∈ Finset.range N, ∫ z : Fin N → Z, ∫ s : Fin N → ℝ,
                (∫ y : E, ‖y - xBar n (s, z)‖ ^ 2 ∂(P_out n (s, z))) ∂μS ∂μZFin) =
              ∑ n ∈ Finset.range N, ∫ p, (∫ y : E, ‖y - xBar n p‖ ^ 2 ∂(P_out n p)) ∂μJoint from
            Finset.sum_congr rfl fun n hn ↦
              (integral_prod_symm _ (hvar_out_int n (Finset.mem_range.mp hn))).symm,
          show (∑ t ∈ Finset.range N, ∫ z : Fin N → Z,
                (12 / α ^ 2) * ∫ s : Fin N → ℝ, ‖Δ t (s, z)‖ ^ 2 ∂μS ∂μZFin) =
              (12 / α ^ 2) * ∑ t ∈ Finset.range N, ∫ p, ‖Δ t p‖ ^ 2 ∂μJoint by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
            rw [integral_const_mul,
              ← integral_prod_symm _ (hint_Δ t (Finset.mem_range.mp ht))]] at hint_z
      exact hint_z
    have hmul_var := mul_le_mul_of_nonneg_left hvar_bd (mul_nonneg hc hD_nn)
    have hcoeff : (c * D) * ((12 / α ^ 2) * ∑ t ∈ Finset.range N, ∫ p, ‖Δ t p‖ ^ 2 ∂μJoint) =
        (12 * c * D / α ^ 2) * ∑ t ∈ Finset.range N, ∫ p, ‖Δ t p‖ ^ 2 ∂μJoint := by ring
    rw [hcoeff] at hmul_var; linarith
  -- Piece E: Combine all bounds, apply `stationarityNorm_le_of_measure`, and average over `Fin N`
  have hcombined : -FStar ≤
      (-D * ∑ n ∈ Finset.range N, ∫ p, stationarityNorm F c (xBar n p) ∂μJoint) +
        D * (2 * G + σ) / α + σ * D * N * Real.sqrt α + (12 * c * D ^ 3 * N) / α ^ 2 +
        (β ^ (N + 1) * regExp N (N - 1) +
          α * ∑ n ∈ Finset.range N, β ^ (n + 1) * regExp (n + 1) n) := by
    have hstat_sum_le :
        (∑ n ∈ Finset.range N, ∫ p, stationarityNorm F c (xBar n p) ∂μJoint) ≤
        (∑ n ∈ Finset.range N, ∫ p, ‖∫ y : E, gradient F y ∂(P_out n p)‖ ∂μJoint) +
          c * ∑ n ∈ Finset.range N, ∫ p, (∫ y : E, ‖y - xBar n p‖ ^ 2 ∂(P_out n p)) ∂μJoint := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun n hn ↦ ?_
      have hnN : n < N := Finset.mem_range.mp hn
      rw [← integral_const_mul c,
        ← integral_add (hgrad_out_norm_int n hnN) ((hvar_out_int n hnN).const_mul c)]
      exact integral_mono (hstat_int n hnN)
        ((hgrad_out_norm_int n hnN).add ((hvar_out_int n hnN).const_mul c)) (hstat_le_pw n)
    have hD_stat := mul_le_mul_of_nonneg_left hstat_sum_le hD_nn
    have hG_sum : D * G / α + D * (G + σ) / α = D * (2 * G + σ) / α := by ring
    linarith
  have hDN_pos : 0 < D * (N : ℝ) := mul_pos hD (Nat.cast_pos.mpr (by omega))
  have hsum_div :
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ∫ p, stationarityNorm F c (xBar n p) ∂μJoint ≤
      FStar / (D * N) + (2 * G + σ) / (α * N) + σ * Real.sqrt α + 12 * c * D ^ 2 / α ^ 2 +
        (β ^ (N + 1) * regExp N (N - 1) +
          α * ∑ n ∈ Finset.range N, β ^ (n + 1) * regExp (n + 1) n) / (D * N) := by
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hD_ne : D ≠ 0 := hD.ne'; have hα_ne : α ≠ 0 := hα.ne'
    have hmove :
        ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ∫ p, stationarityNorm F c (xBar n p) ∂μJoint) *
          (D * (N : ℝ)) ≤
        FStar + D * (2 * G + σ) / α + σ * D * N * Real.sqrt α + (12 * c * D ^ 3 * N) / α ^ 2 +
          (β ^ (N + 1) * regExp N (N - 1) +
            α * ∑ n ∈ Finset.range N, β ^ (n + 1) * regExp (n + 1) n) := by
      calc ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ∫ p, stationarityNorm F c (xBar n p) ∂μJoint) *
            (D * (N : ℝ))
          = D * ((N : ℝ)⁻¹ * (N : ℝ)) *
              ∑ n ∈ Finset.range N, ∫ p, stationarityNorm F c (xBar n p) ∂μJoint := by ring
        _ = D * ∑ n ∈ Finset.range N, ∫ p, stationarityNorm F c (xBar n p) ∂μJoint := by
              rw [inv_mul_cancel₀ hN_ne, mul_one]
        _ ≤ _ := by linarith
    rw [← le_div_iff₀ hDN_pos] at hmove; refine hmove.trans_eq ?_; field_simp [hD_ne, hN_ne, hα_ne]
  -- Connect `(N : ℝ)⁻¹ * ∑ n < N, 𝔼_{s, z}[stationarityNorm F c (xBar n)]` to `∫ ω, ... ∂μAll`
  have hunif_eq : ∫ ω, stationarityNorm F c
      (expO2NCAvg ocoStep gradEst x₀ β (sExt ω.1) (zExt ω.2.1) ω.2.2.1) ∂μAll =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ∫ p, stationarityNorm F c (xBar n p) ∂μJoint := by
    let V : ℕ → ΩJoint → ℝ := fun n p ↦ stationarityNorm F c (xBar n p)
    let eAssoc : ((Fin N → ℝ) × (Fin N → Z) × Fin N) ≃ᵐ ΩJoint × Fin N :=
      MeasurableEquiv.prodAssoc.symm
    have hmp : MeasurePreserving eAssoc μAll
        (μJoint.prod (ProbabilityTheory.uniformFinMeasure N hN)) :=
      (measurePreserving_prodAssoc μS μZFin (ProbabilityTheory.uniformFinMeasure N hN)).symm
    exact (hmp.integral_comp eAssoc.measurableEmbedding
        (fun q : ΩJoint × Fin N ↦ V q.2.1 q.1)).trans
      (ProbabilityTheory.integral_prod_uniformFinMeasure (P := μJoint) hN (V := V)
        fun n hnN ↦ hstat_int n hnN)
  rw [hunif_eq]; exact hsum_div

/-- **Theorem 3.3 (`\label{thm:o2nc}`, `o2nc.tex:171-179`):**
Main convergence bound for Exponentiated O2NC (`Algorithm \ref{alg:O2NC-exp-avg}`):
`𝔼‖∇F(x̄)‖_c ≤ F* / (D N) + (2 G + σ) / (α N) + σ √α + 24 c D^2 / α^2 +`
`(β^{N+1} 𝔼[regret_N(u_{N-1})] + α ∑_{n < N} β^{n+1} 𝔼[regret_{n+1}(u_n)]) / (D N)`. -/
theorem expO2NC_stationarityNorm_le_main
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Z : Type*} [MeasurableSpace Z] [Nonempty Z]
    {G σ FStar D c β : ℝ} {F : E → ℝ}
    (ocoStep : (t : ℕ) → (Fin t → E) → E) (gradEst : E → Z → E) (x₀ : E) (μZ : Measure Z)
    {N : ℕ} (hN : 1 ≤ N) (hβ0 : 0 < β) (hβ1 : β < 1) (hD : 0 < D) (hc : 0 ≤ c)
    (hF : Differentiable ℝ F) (hG : IsLipschitzObjective G F)
    (hFStar : HasBoundedSuboptimality F x₀ FStar) (horacle : HasStochasticGradOracle F gradEst μZ σ)
    (hoco : ∀ t : ℕ, Measurable (ocoStep t))
    (hint : ∀ t < N, Integrable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
      ‖expO2NCAction ocoStep gradEst x₀
        (fun k ↦ if hk : k < N then p.1 ⟨k, hk⟩ else 0)
        (fun k ↦ if hk : k < N then p.2 ⟨k, hk⟩ else Classical.arbitrary Z) t‖ ^ 2)
      ((Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1).prod
        (Measure.pi fun _ : Fin N ↦ μZ))) :
    let α : ℝ := 1 - β
    let μ : ℕ → ℝ := fun t ↦ (24 * c * D / α ^ 2) * β ^ (-(t + 1 : ℤ))
    let μS : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1
    let μZFin : Measure (Fin N → Z) := Measure.pi fun _ : Fin N ↦ μZ
    let μAll : Measure ((Fin N → ℝ) × (Fin N → Z) × Fin N) :=
      μS.prod (μZFin.prod (ProbabilityTheory.uniformFinMeasure N hN))
    let sExt : (Fin N → ℝ) → ℕ → ℝ := fun s k ↦ if hk : k < N then s ⟨k, hk⟩ else 0
    let zExt : (Fin N → Z) → ℕ → Z := fun z k ↦
      if hk : k < N then z ⟨k, hk⟩ else Classical.arbitrary Z
    let u : (Fin N → ℝ) → (Fin N → Z) → ℕ → E := fun s z n ↦
      expO2NCComparator D β
        (fun t ↦ gradient F (expO2NCIterate ocoStep gradEst x₀ (sExt s) (zExt z) (t + 1))) n
    ∫ ω, stationarityNorm F c
      (expO2NCAvg ocoStep gradEst x₀ β (sExt ω.1) (zExt ω.2.1) ω.2.2.1) ∂μAll ≤
      FStar / (D * N) + (2 * G + σ) / (α * N) + σ * Real.sqrt α + 24 * c * D ^ 2 / α ^ 2 +
        (β ^ (N + 1) * ∫ p, ocoRegret
            (expO2NCLoss β μ (expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2)))
            (expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2))
            N (u p.1 p.2 (N - 1)) ∂(μS.prod μZFin) +
          α * ∑ n ∈ Finset.range N, β ^ (n + 1) * ∫ p, ocoRegret
            (expO2NCLoss β μ (expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2)))
            (expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2))
            (n + 1) (u p.1 p.2 n) ∂(μS.prod μZFin)) / (D * N) := by
  have h1 := expO2NC_stationarityNorm_le ocoStep gradEst x₀ μZ hN hβ0 hβ1 hD hc
    hF hG hFStar horacle hoco hint
  have hα : 0 < 1 - β := sub_pos.mpr hβ1
  have hterm : 12 * c * D ^ 2 / (1 - β) ^ 2 ≤ 24 * c * D ^ 2 / (1 - β) ^ 2 := by
    have hnn : 0 ≤ c * D ^ 2 / (1 - β) ^ 2 := by positivity
    linarith [show 12 * c * D ^ 2 / (1 - β) ^ 2 = 12 * (c * D ^ 2 / (1 - β) ^ 2) by ring,
      show 24 * c * D ^ 2 / (1 - β) ^ 2 = 24 * (c * D ^ 2 / (1 - β) ^ 2) by ring]
  linarith

/-- Unconditional non-degenerate joint-hypothesis witness inhabiting all hypotheses of
`expO2NC_stationarityNorm_le` and `expO2NC_stationarityNorm_le_main` simultaneously on
`EuclideanSpace ℝ (Fin 1)` with `F(x) = 1 - cos(x₀)`, a nontrivial Bernoulli stochastic gradient
oracle (`σ = 1`), and a nonzero constant OCO step rule `ocoStep`. -/
theorem expO2NC_witness :
    let E := EuclideanSpace ℝ (Fin 1)
    let e₀ : E := EuclideanSpace.single 0 1
    let F : E → ℝ := fun x ↦ 1 - Real.cos (x 0)
    let gradEst : E → Bool → E := fun x b ↦ gradient F x + (if b then (1 : ℝ) else -1) • e₀
    let μZ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count
    let ocoStep : (t : ℕ) → (Fin t → E) → E := fun _ _ ↦ e₀
    let x₀ : E := 0
    let N : ℕ := 2
    let G : ℝ := 1
    let σ : ℝ := 1
    let FStar : ℝ := 2
    let D : ℝ := 1
    let c : ℝ := 1
    let β : ℝ := 1 / 2
    1 ≤ N ∧ 0 < β ∧ β < 1 ∧ 0 < D ∧ 0 ≤ c ∧
      Differentiable ℝ F ∧ IsLipschitzObjective G F ∧
      HasBoundedSuboptimality F x₀ FStar ∧ HasStochasticGradOracle F gradEst μZ σ ∧
      (∀ t : ℕ, Measurable (ocoStep t)) ∧
      (∀ t < N, Integrable (fun p : (Fin N → ℝ) × (Fin N → Bool) ↦
        ‖expO2NCAction ocoStep gradEst x₀
          (fun k ↦ if hk : k < N then p.1 ⟨k, hk⟩ else 0)
          (fun k ↦ if hk : k < N then p.2 ⟨k, hk⟩ else Classical.arbitrary Bool) t‖ ^ 2)
        ((Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1).prod
          (Measure.pi fun _ : Fin N ↦ μZ))) ∧
      F (EuclideanSpace.single 0 Real.pi) ≠ F 0 ∧
      (∀ x, gradEst x true ≠ gradEst x false) ∧
      ocoStep 0 Fin.elim0 ≠ 0 := by
  intro E e₀ F gradEst μZ ocoStep x₀ N G σ FStar D c β
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  have hproj : Differentiable ℝ (fun x : E ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiable
  have hF : Differentiable ℝ F :=
    (differentiable_const 1).sub (Real.differentiable_cos.comp hproj)
  have hgrad : ∀ x : E, gradient F x = Real.sin (x 0) • e₀ := by
    intro x
    have hc : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (Real.sin (x 0)) (x 0) := by
      convert (hasDerivAt_const (x 0) (1 : ℝ)).sub (Real.hasDerivAt_cos (x 0)) using 1
      simp
    have hfd : HasFDerivAt F
        (Real.sin (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
      simpa [F, Function.comp_def] using
        hc.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    have hdual : InnerProductSpace.toDual ℝ E e₀ =
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
      ext v
      change ⟪e₀, v⟫_ℝ = v 0
      dsimp only [e₀]
      rw [EuclideanSpace.inner_single_left]
      simp
    have hga : HasGradientAt F (Real.sin (x 0) • e₀) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul, hdual]
      exact hfd
    exact hga.gradient
  have hG : IsLipschitzObjective G F := by
    rw [isLipschitzObjective_iff_norm_gradient_le hF]
    refine ⟨zero_le_one, fun x ↦ ?_⟩
    rw [hgrad x, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
    exact Real.abs_sin_le_one (x 0)
  have hFStar : HasBoundedSuboptimality F x₀ FStar := by
    rw [hasBoundedSuboptimality_def]
    intro x
    dsimp only [E, F, x₀, FStar]
    simp only [PiLp.zero_apply, Real.cos_zero]
    linarith [Real.cos_le_one (x 0)]
  have hprob : IsProbabilityMeasure μZ := ⟨by
    dsimp only [μZ]
    rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool,
      smul_eq_mul, one_div, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hcont_grad : Continuous (gradient F) := by
    rw [show gradient F = fun x : E ↦ Real.sin (x 0) • e₀ from funext hgrad]
    exact (Real.continuous_sin.comp hproj.continuous).smul continuous_const
  have hcont_est : Continuous (Function.uncurry gradEst) :=
    (hcont_grad.comp continuous_fst).add
      (((continuous_of_discreteTopology (f := fun b : Bool ↦ if b = true then (1 : ℝ) else -1)).comp
        continuous_snd).smul continuous_const)
  have hmeas : Measurable (Function.uncurry gradEst) := hcont_est.measurable
  have hμ_sing : ∀ b : Bool, μZ.real {b} = 1 / 2 := fun b ↦ by
    simp [Measure.real, μZ]
  have horacle : HasStochasticGradOracle F gradEst μZ σ := by
    rw [hasStochasticGradOracle_def]
    refine ⟨zero_le_one, hprob, hmeas, fun _ ↦ Integrable.of_finite, fun x ↦ ?_,
      fun _ ↦ Integrable.of_finite, fun x ↦ ?_⟩
    · rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, hμ_sing true, hμ_sing false]
      dsimp only [gradEst]
      simp only [↓reduceIte, Bool.false_eq_true]
      module
    · rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, hμ_sing true, hμ_sing false]
      have hv : ∀ b : Bool, ‖gradient F x - gradEst x b‖ ^ 2 = 1 := fun b ↦ by
        dsimp only [gradEst]
        rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
        cases b <;> norm_num
      rw [hv true, hv false]
      dsimp only [σ]
      norm_num
  have hoco : ∀ t : ℕ, Measurable (ocoStep t) := fun _ ↦ measurable_const
  have hint : ∀ t < N, Integrable (fun p : (Fin N → ℝ) × (Fin N → Bool) ↦
      ‖expO2NCAction ocoStep gradEst x₀
        (fun k ↦ if hk : k < N then p.1 ⟨k, hk⟩ else 0)
        (fun k ↦ if hk : k < N then p.2 ⟨k, hk⟩ else Classical.arbitrary Bool) t‖ ^ 2)
      ((Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1).prod
        (Measure.pi fun _ : Fin N ↦ μZ)) := by
    have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
      ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
    have : ∀ _ : Fin N, IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
      fun _ ↦ inferInstance
    have : ∀ _ : Fin N, IsProbabilityMeasure μZ := fun _ ↦ hprob
    intro t _
    have hact_sq : (fun p : (Fin N → ℝ) × (Fin N → Bool) ↦
        ‖expO2NCAction ocoStep gradEst x₀
          (fun k ↦ if hk : k < N then p.1 ⟨k, hk⟩ else 0)
          (fun k ↦ if hk : k < N then p.2 ⟨k, hk⟩ else Classical.arbitrary Bool) t‖ ^ 2) =
        fun _ ↦ (1 : ℝ) := by
      ext p
      rw [expO2NCAction_def]
      dsimp only [ocoStep]
      rw [he₀_norm, one_pow]
    rw [hact_sq]
    exact integrable_const (1 : ℝ)
  have hF_ne : F (EuclideanSpace.single 0 Real.pi) ≠ F 0 := by
    dsimp only [E, F]
    simp only [PiLp.single_eq_same, PiLp.zero_apply, Real.cos_pi, Real.cos_zero]
    norm_num
  have hnoise_ne : ∀ x : E, gradEst x true ≠ gradEst x false := by
    intro x h
    have h1 : (2 : ℝ) • e₀ = 0 := by
      have hsub' := congrArg (fun v ↦ v - gradient F x) h
      dsimp only [gradEst] at hsub'
      simp only [↓reduceIte, Bool.false_eq_true, add_sub_cancel_left] at hsub'
      rw [← sub_eq_zero, ← sub_smul] at hsub'
      convert hsub' using 2
      norm_num
    have h2 := congrArg norm h1
    simp [norm_smul, he₀_norm] at h2
  have hoco_ne : ocoStep 0 Fin.elim0 ≠ 0 := by
    dsimp only [ocoStep]
    intro h
    have hnorm := congrArg norm h
    rw [he₀_norm, norm_zero] at hnorm
    norm_num at hnorm
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hF, hG, hFStar, horacle, hoco, hint, hF_ne, hnoise_ne, hoco_ne⟩

end MainTheorems

end Papers.arxiv_2405_09742
end
end
