module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanqi Hu, Qi Qi, Zhaosong Lu, Tianbao
   Yang, "Single-Loop Stochastic Algorithms for Difference of Max-Structured Weakly Convex
   Functions", arXiv:2405.18577, https://arxiv.org/abs/2405.18577. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18577.OneStepError
public import Papers.arxiv_2405_18577.SmagL2

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lemmas 2 and 5: Proximal and Dual Error Recursions in Expectation

Global expectation recursions for the Moreau proximal estimator errors and dual argmax errors
across both the `ϕ` branch and the `ψ` branch, proven via a
shared Fubini/product-measure step (`branch_error_succ_generic`) over `OneStepError` and `SmagL2`.

## Main declarations

- `lem2_proximal_error_phi_succ`, `lem2_proximal_error_phi`
- `lem5_proximal_error_psi_succ`, `lem5_proximal_error_psi`

## Source correspondence

From `SLDC_arxiv_v3.tex` (`arXiv:2405.18577v4`):
- `\label{lem:2}` (L563--575, proof L859--967): `lem2_proximal_error_phi_succ`,
  `lem2_proximal_error_phi`.
- `\label{lem:5}` (L844--855): `lem5_proximal_error_psi_succ`, `lem5_proximal_error_psi`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace Papers.arxiv_2405_18577

/-! ### Lemmas 2 and 5: Proximal and Dual Error Recursions in Expectation -/

section Lemmas2And5

private lemma integrable_prox_err_sq_of_lipschitz {Hₓ Ω : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [FiniteDimensional ℝ Hₓ]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ℝ≥0} {p : Hₓ → Hₓ} (hp_lip : LipschitzWith K p)
    {x xEst : Ω → Hₓ} (hx_meas : AEMeasurable x P) (hxEst_meas : AEMeasurable xEst P)
    (hx_sq : Integrable (fun ω ↦ ‖x ω‖ ^ 2) P) (hxEst_sq : Integrable (fun ω ↦ ‖xEst ω‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖xEst ω - p (x ω)‖ ^ 2) P := by
  have hp_bd : ∀ z : Hₓ, ‖p z‖ ≤ (K : ℝ) * ‖z‖ + ‖p 0‖ := fun z ↦ by
    have h := hp_lip.dist_le_mul z 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at h
    have htri : ‖p z‖ ≤ ‖p z - p 0‖ + ‖p 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (p z - p 0) (p 0)
    linarith only [h, htri]
  have hpt : ∀ ω, ‖xEst ω - p (x ω)‖ ^ 2 ≤
      2 * ‖xEst ω‖ ^ 2 + 4 * (K : ℝ) ^ 2 * ‖x ω‖ ^ 2 + 4 * ‖p 0‖ ^ 2 := fun ω ↦ by
    have h1 : ‖xEst ω - p (x ω)‖ ^ 2 ≤ 2 * ‖xEst ω‖ ^ 2 + 2 * ‖p (x ω)‖ ^ 2 := by
      have htri := norm_sub_le (xEst ω) (p (x ω))
      nlinarith [sq_nonneg (‖xEst ω‖ - ‖p (x ω)‖), norm_nonneg (xEst ω - p (x ω))]
    have h2 : ‖p (x ω)‖ ^ 2 ≤ 2 * (K : ℝ) ^ 2 * ‖x ω‖ ^ 2 + 2 * ‖p 0‖ ^ 2 := by
      have hb := hp_bd (x ω)
      have hsq : ‖p (x ω)‖ ^ 2 ≤ ((K : ℝ) * ‖x ω‖ + ‖p 0‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb 2
      nlinarith [sq_nonneg ((K : ℝ) * ‖x ω‖ - ‖p 0‖)]
    linarith only [h1, h2]
  have hrhs : Integrable (fun ω ↦
      2 * ‖xEst ω‖ ^ 2 + 4 * (K : ℝ) ^ 2 * ‖x ω‖ ^ 2 + 4 * ‖p 0‖ ^ 2) P :=
    ((hxEst_sq.const_mul 2).add (hx_sq.const_mul (4 * (K : ℝ) ^ 2))).add (integrable_const _)
  have hmeas :=
    (hxEst_meas.sub (hp_lip.continuous.measurable.comp_aemeasurable hx_meas)).norm.pow_const
      2 |>.aestronglyMeasurable
  exact hrhs.mono' hmeas (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt ω)

private lemma integrable_compact_err_sq {Hᵧ Ω : Type*}
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [FiniteDimensional ℝ Hᵧ]
    [MeasurableSpace Hᵧ] [BorelSpace Hᵧ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Set Hᵧ} (hY_comp : IsCompact Y)
    {y yStar : Ω → Hᵧ} (hy_meas : AEMeasurable y P) (hyStar_meas : AEMeasurable yStar P)
    (hy_mem : ∀ ω, y ω ∈ Y) (hyStar_mem : ∀ ω, yStar ω ∈ Y) :
    Integrable (fun ω ↦ ‖y ω - yStar ω‖ ^ 2) P := by
  obtain ⟨R, hR⟩ := hY_comp.isBounded.subset_closedBall (0 : Hᵧ)
  have hpt : ∀ ω, ‖y ω - yStar ω‖ ^ 2 ≤ (2 * R) ^ 2 := fun ω ↦ by
    have h1 : ‖y ω‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR (hy_mem ω)
    have h2 : ‖yStar ω‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (hyStar_mem ω)
    have htri : ‖y ω - yStar ω‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith only [h1, h2])
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hmeas := (hy_meas.sub hyStar_meas).norm.pow_const 2 |>.aestronglyMeasurable
  exact (integrable_const _).mono' hmeas (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt ω)

private lemma branch_error_succ_generic {Hₓ Hᵧ H_z H_b Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ] [FiniteDimensional ℝ Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z] [FiniteDimensional ℝ H_z]
    [NormedAddCommGroup H_b] [InnerProductSpace ℝ H_b] [CompleteSpace H_b] [FiniteDimensional ℝ H_b]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Hᵧ] [BorelSpace Hᵧ]
    [MeasurableSpace H_z] [BorelSpace H_z]
    [MeasurableSpace H_b] [BorelSpace H_b]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ϕ : Hₓ → Hᵧ → ℝ} {ψ : Hₓ → H_z → ℝ} {Y : Set Hᵧ} {Z : Set H_z} {γ : ℝ≥0}
    {δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M : ℝ}
    {gradPhiY : Hₓ → Hᵧ → Hᵧ} {gradPsiZ : Hₓ → H_z → H_z}
    {gPhiX : Hₓ → Hᵧ → Ξ → Hₓ} {gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ}
    {gPsiX : Hₓ → H_z → Ξ → Hₓ} {gPsiZ : Hₓ → H_z → Ξ → H_z}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}
    (hAss : DMaxAssumptions ϕ ψ Y Z γ δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M
      gradPhiY gradPsiZ gPhiX gPhiY gPsiX gPsiZ P ξ ν)
    (hγ : 0 < γ) {η₀ η₁ : ℝ} (x₀ xPhi₀ xPsi₀ : Hₓ) {y₀ : Hᵧ} {z₀ : H_z}
    (hy₀ : y₀ ∈ Y) (hz₀ : z₀ ∈ Z)
    {ϕb : Hₓ → H_b → ℝ} {B : Set H_b} {δ_b μ_b L_b : ℝ}
    {grad_b : Hₓ → H_b → H_b} {gXb : Hₓ → H_b → Ξ → Hₓ} {gYb : Hₓ → H_b → Ξ → H_b}
    (hb_ne : B.Nonempty) (hb_comp : IsCompact B) (hb_conv : Convex ℝ B)
    (hδ_b : 0 ≤ δ_b) (hγb : 0 < 1 - δ_b * (γ : ℝ)) (hμ_b : 0 < μ_b)
    (hη₁_pos : 0 < η₁) (hη₁_bd : η₁ ≤ (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_b) / 2)
    (hϕb_wc : ∀ b ∈ B, NonsmoothOptimization.IsWeaklyConvex δ_b (fun x ↦ ϕb x b))
    (hϕb_sc : ∀ x, StrongConcaveOn B μ_b (ϕb x))
    (hϕb_deriv : ∀ x, ∀ b ∈ B, HasGradientAt (ϕb x) (grad_b x b) b)
    (hϕb_lip : ∀ b ∈ B, ∀ x₁ x₂, ‖grad_b x₁ b - grad_b x₂ b‖ ≤ L_b * ‖x₁ - x₂‖)
    (h_meas_gXb : Measurable (fun p : (Hₓ × H_b) × Ξ ↦ gXb p.1.1 p.1.2 p.2))
    (h_meas_gYb : Measurable (fun p : (Hₓ × H_b) × Ξ ↦ gYb p.1.1 p.1.2 p.2))
    (h_unb_gXb : ∀ x, ∀ b ∈ B, (∫ η, gXb x b η ∂ν) ∈ frechetSubgradSet (fun u ↦ ϕb u b) x)
    (h_unb_gYb : ∀ x, ∀ b ∈ B, ∫ η, gYb x b η ∂ν = grad_b x b)
    (h_int_gXb : ∀ x, ∀ b ∈ B, Integrable (fun η ↦ ‖gXb x b η‖ ^ 2) ν)
    (h_int_gYb : ∀ x, ∀ b ∈ B, Integrable (fun η ↦ ‖gYb x b η‖ ^ 2) ν)
    (h_bd_gXb : ∀ x, ∀ b ∈ B, ∫ η, ‖gXb x b η‖ ^ 2 ∂ν ≤ M ^ 2)
    (h_bd_gYb : ∀ x, ∀ b ∈ B, ∫ η, ‖gYb x b η‖ ^ 2 ∂ν ≤ M ^ 2)
    (projX : SMAGIterate Hₓ Hᵧ H_z → Hₓ) (projB : SMAGIterate Hₓ Hᵧ H_z → H_b) (b₀ : H_b)
    (hstep_X : ∀ s η, projX (smagStep Y Z γ η₀ η₁ gPhiX gPhiY gPsiX gPsiZ s η) =
      projX s - η₁ • (gXb (projX s) (projB s) η + (γ : ℝ)⁻¹ • (projX s - s.x)))
    (hstep_B : ∀ s η, projB (smagStep Y Z γ η₀ η₁ gPhiX gPhiY gPsiX gPsiZ s η) =
      Optimization.metricProj B (projB s + η₁ • gYb (projX s) (projB s) η))
    (hb_mem : ∀ k u, projB (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ k u) ∈
      B)
    (hm_projX : ∀ k, Measurable (fun u ↦ projX (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀
      gPhiX gPhiY gPsiX gPsiZ k u)))
    (hm_projB : ∀ k, Measurable (fun u ↦ projB (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀
      gPhiX gPhiY gPsiX gPsiZ k u)))
    (hint_projX : ∀ k, Integrable (fun u ↦ ‖projX (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀
      gPhiX gPhiY gPsiX gPsiZ k u)‖ ^ 2) (P.map (fun ω (j : Fin k) ↦ ξ j.1 ω)))
    (t : ℕ) :
    let Φb := dmaxPhi ϕb B
    let s := smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ
    let pΦb := TauCeti.proximalMap (fun z ↦ (Φb z : EReal)) γ
    let bStar := fun x ↦ uniqueArgmax B (ϕb x) b₀
    (∫ ω, ‖projX (s (t + 2) ω) - pΦb (s (t + 1) ω).x‖ ^ 2 ∂P) +
        (∫ ω, ‖projB (s (t + 2) ω) - bStar (pΦb (s (t + 1) ω).x)‖ ^ 2 ∂P) ≤
      (1 - η₁ * ((γ : ℝ)⁻¹ - δ_b) / 2) *
          (∫ ω, ‖projX (s (t + 1) ω) - pΦb (s t ω).x‖ ^ 2 ∂P) +
        (1 - η₁ * μ_b) * (∫ ω, ‖projB (s (t + 1) ω) - bStar (pΦb (s t ω).x)‖ ^ 2 ∂P) +
        (2 * η₀ ^ 2 / (η₁ * (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_b) ^ 3) +
          L_b ^ 2 * η₀ ^ 2 / (η₁ * μ_b ^ 3 * (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_b) ^ 2)) *
          (∫ ω, ‖(s (t + 1) ω).grad‖ ^ 2 ∂P) +
        12 * M ^ 2 * η₁ ^ 2 := by
  dsimp only
  have : IsProbabilityMeasure ν := isProbabilityMeasure_of_hasLaw (hAss.hξ_law 0)
  set Φb := dmaxPhi ϕb B
  set pΦb := TauCeti.proximalMap (fun z ↦ (Φb z : EReal)) γ
  set bStar := fun x ↦ uniqueArgmax B (ϕb x) b₀
  set Eₜ := smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ t
  set Eₛ := smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ (t + 1)
  set μₛ := P.map (fun ω (k : Fin (t + 1)) ↦ ξ k.1 ω)
  have : IsProbabilityMeasure μₛ :=
    (Measure.isProbabilityMeasure_map_iff
      (aemeasurable_prefix (fun i ↦ (hAss.hξ_law i).aemeasurable) (t + 1))).2 ‹_›
  have hΦb_contY : ∀ u, ContinuousOn (ϕb u) B := fun u b hb ↦
    (hϕb_deriv u b hb).continuousAt.continuousWithinAt
  have hΦb_wc := isWeaklyConvex_dmaxPhi hb_ne hb_comp hϕb_wc hΦb_contY
  have hΦb_cont := continuous_of_isWeaklyConvex hΦb_wc
  have hpΦb_lip : LipschitzWith (Real.toNNReal (1 - δ_b * (γ : ℝ))⁻¹) pΦb :=
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.2 hγb.le)]
      exact norm_proximalMap_sub_le_of_isWeaklyConvex hΦb_wc hΦb_cont hγ hγb x₁ x₂
  have hbStar_lip : LipschitzWith (Real.toNNReal (max L_b 0 / μ_b)) bStar :=
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      exact (norm_uniqueArgmax_sub_le hb_ne hb_comp.isClosed hμ_b hϕb_sc hϕb_deriv hϕb_lip b₀
        x₁ x₂).trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (le_max_left _ _) hμ_b.le) (norm_nonneg _))
  have hm_t := measurable_smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀
    hAss.h_meas_gPhiX hAss.h_meas_gPhiY hAss.h_meas_gPsiX hAss.h_meas_gPsiZ t
  have hm_s := measurable_smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀
    hAss.h_meas_gPhiX hAss.h_meas_gPhiY hAss.h_meas_gPsiX hAss.h_meas_gPsiZ (t + 1)
  dsimp only at hm_t hm_s
  have hinit_meas : Measurable (Fin.init : (Fin (t + 1) → Ξ) → Fin t → Ξ) :=
    measurable_pi_iff.2 fun j : Fin t ↦ measurable_pi_apply (Fin.castSucc j)
  have hint_eval_t := integrable_smagEval_sq hAss hγ η₀ η₁ x₀ xPhi₀ xPsi₀ hy₀ hz₀ t
  have hint_eval_s := integrable_smagEval_sq hAss hγ η₀ η₁ x₀ xPhi₀ xPsi₀ hy₀ hz₀ (t + 1)
  have hm_t_x : Measurable (fun η ↦ (Eₜ η).x) := hm_t.1
  have hm_s_x : Measurable (fun η ↦ (Eₛ η).x) := hm_s.1
  have hm_t_init : Measurable (fun u : Fin (t + 1) → Ξ ↦ (Eₜ (Fin.init u)).x) := by
    simpa only [Function.comp_def] using hm_t_x.comp hinit_meas
  have hint_xPrev_init : Integrable (fun u ↦ ‖(Eₜ (Fin.init u)).x‖ ^ 2) μₛ := by
    dsimp only [μₛ]
    have hm_init : Measurable (fun u : Fin (t + 1) → Ξ ↦ ‖(Eₜ (Fin.init u)).x‖ ^ 2) :=
      hm_t_init.norm.pow_const 2
    rw [map_smagHistory_succ_eq hAss.hξ_indep hAss.hξ_law t,
      integrable_map_measure hm_init.aestronglyMeasurable
        (finSnocEquiv t Ξ).measurable.aemeasurable]
    have heq : ((fun u : Fin (t + 1) → Ξ ↦ ‖(Eₜ (Fin.init u)).x‖ ^ 2) ∘ finSnocEquiv t Ξ) =
        fun p ↦ ‖(Eₜ p.1).x‖ ^ 2 := by
      ext p
      simp only [Function.comp_def, finSnocEquiv_apply, Fin.init_snoc]
    rw [heq]
    exact hint_eval_t.1.comp_fst ν
  have hint_rhs1 : Integrable (fun u ↦ ‖projX (Eₛ u) - pΦb (Eₜ (Fin.init u)).x‖ ^ 2) μₛ :=
    integrable_prox_err_sq_of_lipschitz hpΦb_lip hm_t_init.aemeasurable
      (hm_projX (t + 1)).aemeasurable hint_xPrev_init (hint_projX (t + 1))
  have hu_ex : ∀ x, ∃! b, b ∈ B ∧ IsMaxOn (ϕb x) B b := fun x ↦
    existsUnique_isMaxOn_of_hasGradientAt_strongConcaveOn hb_ne hb_comp.isClosed hμ_b hϕb_sc
      hϕb_deriv x
  have hint_rhs2 : Integrable (fun u ↦ ‖projB (Eₛ u) - bStar (pΦb (Eₜ (Fin.init u)).x)‖ ^ 2) μₛ :=
    integrable_compact_err_sq hb_comp (hm_projB (t + 1)).aemeasurable
      (hbStar_lip.continuous.measurable.comp_aemeasurable
        (hpΦb_lip.continuous.measurable.comp_aemeasurable hm_t_init.aemeasurable))
      (fun u ↦ hb_mem (t + 1) u) (fun u ↦ uniqueArgmax_mem (hu_ex _))
  have hint_rhs3 : Integrable (fun u ↦ ‖(Eₛ u).grad‖ ^ 2) μₛ := hint_eval_s.2.2.2
  let fX : (Fin (t + 1) → Ξ) × Ξ → ℝ := fun p ↦
    ‖projX (smagStep Y Z γ η₀ η₁ gPhiX gPhiY gPsiX gPsiZ (Eₛ p.1) p.2) - pΦb (Eₛ p.1).x‖ ^ 2
  let fB : (Fin (t + 1) → Ξ) × Ξ → ℝ := fun p ↦
    ‖projB (smagStep Y Z γ η₀ η₁ gPhiX gPhiY gPsiX gPsiZ (Eₛ p.1) p.2) -
      bStar (pΦb (Eₛ p.1).x)‖ ^ 2
  have hfX_eq : ∀ p : (Fin (t + 1) → Ξ) × Ξ,
      fX p = ‖projX (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ (t + 2)
        (finSnocEquiv (t + 1) Ξ p)) - pΦb (Eₛ (Fin.init (finSnocEquiv (t + 1) Ξ p))).x‖ ^ 2 :=
    fun p ↦ by
      simp only [fX, smagEval_succ, finSnocEquiv_apply, Fin.init_snoc, Fin.snoc_last]
      rfl
  have hfB_eq : ∀ p : (Fin (t + 1) → Ξ) × Ξ,
      fB p = ‖projB (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ (t + 2)
        (finSnocEquiv (t + 1) Ξ p)) -
          bStar (pΦb (Eₛ (Fin.init (finSnocEquiv (t + 1) Ξ p))).x)‖ ^ 2 := fun p ↦ by
    simp only [fB, smagEval_succ, finSnocEquiv_apply, Fin.init_snoc, Fin.snoc_last]
    rfl
  have hm_init2 : Measurable (Fin.init : (Fin (t + 2) → Ξ) → Fin (t + 1) → Ξ) :=
    measurable_pi_iff.2 fun j : Fin (t + 1) ↦ measurable_pi_apply (Fin.castSucc j)
  have hm_s_init0 : Measurable (fun q : Fin (t + 2) → Ξ ↦ (Eₛ (Fin.init q)).x) := by
    simpa only [Function.comp_def] using hm_s_x.comp hm_init2
  have hm_fX_q : Measurable (fun q : Fin (t + 2) → Ξ ↦
      ‖projX (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ (t + 2) q) -
        pΦb (Eₛ (Fin.init q)).x‖ ^ 2) :=
    ((hm_projX (t + 2)).sub (hpΦb_lip.continuous.measurable.comp hm_s_init0)).norm.pow_const 2
  have hm_fB_q : Measurable (fun q : Fin (t + 2) → Ξ ↦
      ‖projB (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ (t + 2) q) -
        bStar (pΦb (Eₛ (Fin.init q)).x)‖ ^ 2) :=
    ((hm_projB (t + 2)).sub (hbStar_lip.continuous.measurable.comp
      (hpΦb_lip.continuous.measurable.comp hm_s_init0))).norm.pow_const 2
  have hfX_meas : StronglyMeasurable fX := by
    have heq : fX = (fun q ↦ ‖projX (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX
        gPsiZ (t + 2) q) - pΦb (Eₛ (Fin.init q)).x‖ ^ 2) ∘ finSnocEquiv (t + 1) Ξ :=
      funext hfX_eq
    rw [heq]
    exact (hm_fX_q.comp (finSnocEquiv (t + 1) Ξ).measurable).stronglyMeasurable
  have hfB_meas : StronglyMeasurable fB := by
    have heq : fB = (fun q ↦ ‖projB (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX
        gPsiZ (t + 2) q) - bStar (pΦb (Eₛ (Fin.init q)).x)‖ ^ 2) ∘ finSnocEquiv (t + 1) Ξ :=
      funext hfB_eq
    rw [heq]
    exact (hm_fB_q.comp (finSnocEquiv (t + 1) Ξ).measurable).stronglyMeasurable
  set μ₂ := P.map (fun ω (k : Fin (t + 2)) ↦ ξ k.1 ω)
  have hprob₂ : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff
      (aemeasurable_prefix (fun i ↦ (hAss.hξ_law i).aemeasurable) (t + 2))).2 ‹_›
  have hx_s_init : Integrable (fun q : Fin (t + 2) → Ξ ↦ ‖(Eₛ (Fin.init q)).x‖ ^ 2) μ₂ := by
    have hm_s_init : Measurable (fun q : Fin (t + 2) → Ξ ↦ ‖(Eₛ (Fin.init q)).x‖ ^ 2) :=
      hm_s_init0.norm.pow_const 2
    dsimp only [μ₂]
    rw [map_smagHistory_succ_eq hAss.hξ_indep hAss.hξ_law (t + 1),
      integrable_map_measure hm_s_init.aestronglyMeasurable
        (finSnocEquiv (t + 1) Ξ).measurable.aemeasurable]
    have heq' :
        ((fun q : Fin (t + 2) → Ξ ↦ ‖(Eₛ (Fin.init q)).x‖ ^ 2) ∘ finSnocEquiv (t + 1) Ξ) =
          fun p ↦ ‖(Eₛ p.1).x‖ ^ 2 := by
      ext p
      simp only [Function.comp_def, finSnocEquiv_apply, Fin.init_snoc]
    rw [heq']
    exact hint_eval_s.1.comp_fst ν
  have hfX_int_prod : Integrable fX (μₛ.prod ν) := by
    have heq : fX = (fun q ↦ ‖projX (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX
        gPsiZ (t + 2) q) - pΦb (Eₛ (Fin.init q)).x‖ ^ 2) ∘ finSnocEquiv (t + 1) Ξ :=
      funext hfX_eq
    have hq_int : Integrable (fun q : Fin (t + 2) → Ξ ↦
        ‖projX (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ (t + 2) q) -
          pΦb (Eₛ (Fin.init q)).x‖ ^ 2) μ₂ :=
      @integrable_prox_err_sq_of_lipschitz Hₓ (Fin (t + 2) → Ξ) _ _ _ _ _ _ μ₂ hprob₂ _ pΦb
        hpΦb_lip _ _ hm_s_init0.aemeasurable (hm_projX (t + 2)).aemeasurable hx_s_init
        (hint_projX (t + 2))
    dsimp only [μ₂] at hq_int
    dsimp only [μₛ]
    rw [heq, ← integrable_map_measure hm_fX_q.aestronglyMeasurable
      (finSnocEquiv (t + 1) Ξ).measurable.aemeasurable,
      ← map_smagHistory_succ_eq hAss.hξ_indep hAss.hξ_law (t + 1)]
    exact hq_int
  have hfB_int_prod : Integrable fB (μₛ.prod ν) := by
    have heq : fB = (fun q ↦ ‖projB (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX
        gPsiZ (t + 2) q) - bStar (pΦb (Eₛ (Fin.init q)).x)‖ ^ 2) ∘ finSnocEquiv (t + 1) Ξ :=
      funext hfB_eq
    have hq_int : Integrable (fun q : Fin (t + 2) → Ξ ↦
        ‖projB (smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ (t + 2) q) -
          bStar (pΦb (Eₛ (Fin.init q)).x)‖ ^ 2) μ₂ :=
      @integrable_compact_err_sq H_b (Fin (t + 2) → Ξ) _ _ _ _ _ _ μ₂ hprob₂ B hb_comp
        _ _ (hm_projB (t + 2)).aemeasurable
        (hbStar_lip.continuous.measurable.comp_aemeasurable
          (hpΦb_lip.continuous.measurable.comp_aemeasurable hm_s_init0.aemeasurable))
        (fun q ↦ hb_mem (t + 2) q) (fun q ↦ uniqueArgmax_mem (hu_ex _))
    dsimp only [μ₂] at hq_int
    dsimp only [μₛ]
    rw [heq, ← integrable_map_measure hm_fB_q.aestronglyMeasurable
      (finSnocEquiv (t + 1) Ξ).measurable.aemeasurable,
      ← map_smagHistory_succ_eq hAss.hξ_indep hAss.hξ_law (t + 1)]
    exact hq_int
  have hpt_u : ∀ u, (∫ η, fX (u, η) ∂ν) + (∫ η, fB (u, η) ∂ν) ≤
      (1 - η₁ * ((γ : ℝ)⁻¹ - δ_b) / 2) * ‖projX (Eₛ u) - pΦb (Eₜ (Fin.init u)).x‖ ^ 2 +
        (1 - η₁ * μ_b) * ‖projB (Eₛ u) - bStar (pΦb (Eₜ (Fin.init u)).x)‖ ^ 2 +
        (2 * η₀ ^ 2 / (η₁ * (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_b) ^ 3) +
          L_b ^ 2 * η₀ ^ 2 / (η₁ * μ_b ^ 3 * (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_b) ^ 2)) *
          ‖(Eₛ u).grad‖ ^ 2 +
        12 * M ^ 2 * η₁ ^ 2 := fun u ↦ by
    have hb_u : projB (Eₛ u) ∈ B := hb_mem (t + 1) u
    have hx_step : (Eₛ u).x = (Eₜ (Fin.init u)).x - η₀ • (Eₛ u).grad := rfl
    have hbd := (oneStep_branch_error_bound hb_ne hb_comp hb_conv hδ_b hγ hγb hμ_b
      hAss.hM_nn hη₁_pos hη₁_bd hϕb_wc hϕb_sc hϕb_deriv hϕb_lip h_meas_gXb h_meas_gYb
      h_unb_gXb h_unb_gYb h_int_gXb h_int_gYb h_bd_gXb h_bd_gYb b₀
      (xPhiCurr := projX (Eₛ u)) hx_step hb_u).2.2
    simpa only [fX, fB, hstep_X, hstep_B] using hbd
  have hint_lhs : Integrable (fun u ↦ (∫ η, fX (u, η) ∂ν) + (∫ η, fB (u, η) ∂ν)) μₛ :=
    hfX_int_prod.integral_prod_left.add hfB_int_prod.integral_prod_left
  let c₁ : ℝ := 1 - η₁ * ((γ : ℝ)⁻¹ - δ_b) / 2
  let c₂ : ℝ := 1 - η₁ * μ_b
  let c₃ : ℝ := 2 * η₀ ^ 2 / (η₁ * (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_b) ^ 3) +
    L_b ^ 2 * η₀ ^ 2 / (η₁ * μ_b ^ 3 * (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_b) ^ 2)
  let c₄ : ℝ := 12 * M ^ 2 * η₁ ^ 2
  have hint12 : Integrable (fun u ↦
      c₁ * ‖projX (Eₛ u) - pΦb (Eₜ (Fin.init u)).x‖ ^ 2 +
        c₂ * ‖projB (Eₛ u) - bStar (pΦb (Eₜ (Fin.init u)).x)‖ ^ 2) μₛ :=
    (hint_rhs1.const_mul c₁).add (hint_rhs2.const_mul c₂)
  have hint123 : Integrable (fun u ↦
      c₁ * ‖projX (Eₛ u) - pΦb (Eₜ (Fin.init u)).x‖ ^ 2 +
        c₂ * ‖projB (Eₛ u) - bStar (pΦb (Eₜ (Fin.init u)).x)‖ ^ 2 +
        c₃ * ‖(Eₛ u).grad‖ ^ 2) μₛ :=
    hint12.add (hint_rhs3.const_mul c₃)
  have hint_rhs_all : Integrable (fun u ↦
      c₁ * ‖projX (Eₛ u) - pΦb (Eₜ (Fin.init u)).x‖ ^ 2 +
        c₂ * ‖projB (Eₛ u) - bStar (pΦb (Eₜ (Fin.init u)).x)‖ ^ 2 +
        c₃ * ‖(Eₛ u).grad‖ ^ 2 + c₄) μₛ :=
    hint123.add (integrable_const c₄)
  have hmono_mu := integral_mono hint_lhs hint_rhs_all hpt_u
  have hL_split : ∫ u, ((∫ η, fX (u, η) ∂ν) + (∫ η, fB (u, η) ∂ν)) ∂μₛ =
      (∫ ω, ‖projX (smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ (t + 2)
        ω) - pΦb (smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ
        (t + 1) ω).x‖ ^ 2 ∂P) +
      (∫ ω, ‖projB (smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ (t + 2)
        ω) - bStar (pΦb (smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ
        (t + 1) ω).x)‖ ^ 2 ∂P) := by
    rw [integral_add hfX_int_prod.integral_prod_left hfB_int_prod.integral_prod_left,
      ← integral_prod fX hfX_int_prod, ← integral_prod fB hfB_int_prod,
      ← map_smagHistory_prod_eq hAss.hξ_indep hAss.hξ_law (t + 1)]
    have hpair_meas : AEMeasurable (fun ω ↦ (fun k : Fin (t + 1) ↦ ξ k.1 ω, ξ (t + 1) ω)) P :=
      (aemeasurable_prefix (fun i ↦ (hAss.hξ_law i).aemeasurable) (t + 1)).prodMk
        (hAss.hξ_law (t + 1)).aemeasurable
    rw [integral_map hpair_meas hfX_meas.aestronglyMeasurable,
      integral_map hpair_meas hfB_meas.aestronglyMeasurable]
    congr 1 <;> refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    · simp only [fX]
      rw [smagIter_eq_smagEval, smagIter_eq_smagEval]
      rfl
    · simp only [fB]
      rw [smagIter_eq_smagEval, smagIter_eq_smagEval]
      rfl
  have hR_split : ∫ u, (c₁ * ‖projX (Eₛ u) - pΦb (Eₜ (Fin.init u)).x‖ ^ 2 +
        c₂ * ‖projB (Eₛ u) - bStar (pΦb (Eₜ (Fin.init u)).x)‖ ^ 2 +
        c₃ * ‖(Eₛ u).grad‖ ^ 2 + c₄) ∂μₛ =
      c₁ * (∫ ω, ‖projX (smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ
            (t + 1) ω) - pΦb (smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ
            t ω).x‖ ^ 2 ∂P) +
        c₂ * (∫ ω, ‖projB (smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ
            (t + 1) ω) - bStar (pΦb (smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX
            gPsiZ ξ t ω).x)‖ ^ 2 ∂P) +
        c₃ * (∫ ω, ‖(smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ (t + 1)
            ω).grad‖ ^ 2 ∂P) + c₄ := by
    rw [integral_add hint123 (integrable_const c₄),
      integral_add hint12 (hint_rhs3.const_mul c₃),
      integral_add (hint_rhs1.const_mul c₁) (hint_rhs2.const_mul c₂),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hpref_meas : AEMeasurable (fun ω (k : Fin (t + 1)) ↦ ξ k.1 ω) P :=
      aemeasurable_prefix (fun i ↦ (hAss.hξ_law i).aemeasurable) (t + 1)
    have hi1 : ∫ u, ‖projX (Eₛ u) - pΦb (Eₜ (Fin.init u)).x‖ ^ 2 ∂μₛ =
        ∫ ω, ‖projX (smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ
          (t + 1) ω) - pΦb (smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ
          t ω).x‖ ^ 2 ∂P := by
      dsimp only [μₛ]
      rw [integral_map hpref_meas hint_rhs1.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [smagIter_eq_smagEval, smagIter_eq_smagEval]
      rfl
    have hi2 : ∫ u, ‖projB (Eₛ u) - bStar (pΦb (Eₜ (Fin.init u)).x)‖ ^ 2 ∂μₛ =
        ∫ ω, ‖projB (smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ
          (t + 1) ω) - bStar (pΦb (smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX
          gPsiZ ξ t ω).x)‖ ^ 2 ∂P := by
      dsimp only [μₛ]
      rw [integral_map hpref_meas hint_rhs2.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [smagIter_eq_smagEval, smagIter_eq_smagEval]
      rfl
    have hi3 : ∫ u, ‖(Eₛ u).grad‖ ^ 2 ∂μₛ =
        ∫ ω, ‖(smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ (t + 1)
          ω).grad‖ ^ 2 ∂P := by
      dsimp only [μₛ]
      rw [integral_map hpref_meas hint_rhs3.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [smagIter_eq_smagEval]
    rw [hi1, hi2, hi3]
  dsimp only [bStar] at hL_split hR_split
  dsimp only [c₁, c₂, c₃, c₄] at hR_split
  exact (hL_split.symm.trans_le hmono_mu).trans_eq hR_split

/-- **Lemma 2 (`t + 1` successor indexing)** (`\label{lem:2}` in `SLDC_arxiv_v3.tex`,
L563--575, L1056--1063). -/
theorem lem2_proximal_error_phi_succ {Hₓ Hᵧ H_z Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ] [FiniteDimensional ℝ Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z] [FiniteDimensional ℝ H_z]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Hᵧ] [BorelSpace Hᵧ]
    [MeasurableSpace H_z] [BorelSpace H_z]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ϕ : Hₓ → Hᵧ → ℝ} {ψ : Hₓ → H_z → ℝ} {Y : Set Hᵧ} {Z : Set H_z} {γ : ℝ≥0}
    {δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M : ℝ}
    {gradPhiY : Hₓ → Hᵧ → Hᵧ} {gradPsiZ : Hₓ → H_z → H_z}
    {gPhiX : Hₓ → Hᵧ → Ξ → Hₓ} {gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ}
    {gPsiX : Hₓ → H_z → Ξ → Hₓ} {gPsiZ : Hₓ → H_z → Ξ → H_z}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}
    (hAss : DMaxAssumptions ϕ ψ Y Z γ δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M
      gradPhiY gradPsiZ gPhiX gPhiY gPsiX gPsiZ P ξ ν)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ))
    {η₀ η₁ : ℝ} (hη₁_pos : 0 < η₁) (hη₁_bd : η₁ ≤ (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2)
    (x₀ xPhi₀ xPsi₀ : Hₓ) {y₀ : Hᵧ} {z₀ : H_z} (hy₀ : y₀ ∈ Y) (hz₀ : z₀ ∈ Z) (t : ℕ) :
    let Φ := dmaxPhi ϕ Y
    let s := smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ
    let pΦ := TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ
    let yStar := fun x ↦ uniqueArgmax Y (ϕ x) y₀
    (∫ ω, ‖(s (t + 2) ω).xPhi - pΦ (s (t + 1) ω).x‖ ^ 2 ∂P) +
        (∫ ω, ‖(s (t + 2) ω).y - yStar (pΦ (s (t + 1) ω).x)‖ ^ 2 ∂P) ≤
      (1 - η₁ * ((γ : ℝ)⁻¹ - δ_ϕ) / 2) *
          (∫ ω, ‖(s (t + 1) ω).xPhi - pΦ (s t ω).x‖ ^ 2 ∂P) +
        (1 - η₁ * μ_ϕ) * (∫ ω, ‖(s (t + 1) ω).y - yStar (pΦ (s t ω).x)‖ ^ 2 ∂P) +
        (2 * η₀ ^ 2 / (η₁ * (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) ^ 3) +
          L_ϕyx ^ 2 * η₀ ^ 2 / (η₁ * μ_ϕ ^ 3 * (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) ^ 2)) *
          (∫ ω, ‖(s (t + 1) ω).grad‖ ^ 2 ∂P) +
        12 * M ^ 2 * η₁ ^ 2 :=
  branch_error_succ_generic hAss hγ x₀ xPhi₀ xPsi₀ hy₀ hz₀
    hAss.hY_ne hAss.hY_comp hAss.hY_conv hAss.hδ_ϕ_nn hγϕ hAss.hμ_ϕ_pos
    hη₁_pos hη₁_bd hAss.hϕ_wc hAss.hϕ_sc hAss.hϕ_derivY hAss.hϕ_lipY
    hAss.h_meas_gPhiX hAss.h_meas_gPhiY hAss.h_unbiased_gPhiX hAss.h_unbiased_gPhiY
    hAss.h_int_gPhiX hAss.h_int_gPhiY hAss.h_bd_gPhiX hAss.h_bd_gPhiY
    SMAGIterate.xPhi SMAGIterate.y y₀ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun k u ↦ smagEval_y_mem hAss.hY_ne hAss.hY_comp.isClosed hAss.hY_conv Z γ η₀ η₁
      x₀ xPhi₀ xPsi₀ hy₀ z₀ gPhiX gPhiY gPsiX gPsiZ k u)
    (fun k ↦ (measurable_smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀
      hAss.h_meas_gPhiX hAss.h_meas_gPhiY hAss.h_meas_gPsiX hAss.h_meas_gPsiZ k).2.1)
    (fun k ↦ (measurable_smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀
      hAss.h_meas_gPhiX hAss.h_meas_gPhiY hAss.h_meas_gPsiX hAss.h_meas_gPsiZ k).2.2.2.1)
    (fun k ↦ (integrable_smagEval_sq hAss hγ η₀ η₁ x₀ xPhi₀ xPsi₀ hy₀ hz₀ k).2.1)
    t

/-- **Lemma 2 (`1 ≤ t` literal indexing)** (`\label{lem:2}` in `SLDC_arxiv_v3.tex`, L563--575). -/
theorem lem2_proximal_error_phi {Hₓ Hᵧ H_z Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ] [FiniteDimensional ℝ Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z] [FiniteDimensional ℝ H_z]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Hᵧ] [BorelSpace Hᵧ]
    [MeasurableSpace H_z] [BorelSpace H_z]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ϕ : Hₓ → Hᵧ → ℝ} {ψ : Hₓ → H_z → ℝ} {Y : Set Hᵧ} {Z : Set H_z} {γ : ℝ≥0}
    {δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M : ℝ}
    {gradPhiY : Hₓ → Hᵧ → Hᵧ} {gradPsiZ : Hₓ → H_z → H_z}
    {gPhiX : Hₓ → Hᵧ → Ξ → Hₓ} {gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ}
    {gPsiX : Hₓ → H_z → Ξ → Hₓ} {gPsiZ : Hₓ → H_z → Ξ → H_z}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}
    (hAss : DMaxAssumptions ϕ ψ Y Z γ δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M
      gradPhiY gradPsiZ gPhiX gPhiY gPsiX gPsiZ P ξ ν)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ))
    {η₀ η₁ : ℝ} (hη₁_pos : 0 < η₁) (hη₁_bd : η₁ ≤ (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2)
    (x₀ xPhi₀ xPsi₀ : Hₓ) {y₀ : Hᵧ} {z₀ : H_z} (hy₀ : y₀ ∈ Y) (hz₀ : z₀ ∈ Z)
    {t : ℕ} (ht : 1 ≤ t) :
    let Φ := dmaxPhi ϕ Y
    let s := smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ
    let pΦ := TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ
    let yStar := fun x ↦ uniqueArgmax Y (ϕ x) y₀
    (∫ ω, ‖(s (t + 1) ω).xPhi - pΦ (s t ω).x‖ ^ 2 ∂P) +
        (∫ ω, ‖(s (t + 1) ω).y - yStar (pΦ (s t ω).x)‖ ^ 2 ∂P) ≤
      (1 - η₁ * ((γ : ℝ)⁻¹ - δ_ϕ) / 2) *
          (∫ ω, ‖(s t ω).xPhi - pΦ (s (t - 1) ω).x‖ ^ 2 ∂P) +
        (1 - η₁ * μ_ϕ) * (∫ ω, ‖(s t ω).y - yStar (pΦ (s (t - 1) ω).x)‖ ^ 2 ∂P) +
        (2 * η₀ ^ 2 / (η₁ * (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) ^ 3) +
          L_ϕyx ^ 2 * η₀ ^ 2 / (η₁ * μ_ϕ ^ 3 * (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) ^ 2)) *
          (∫ ω, ‖(s t ω).grad‖ ^ 2 ∂P) +
        12 * M ^ 2 * η₁ ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  simpa only [Nat.add_sub_cancel] using
    lem2_proximal_error_phi_succ hAss hγ hγϕ hη₁_pos hη₁_bd x₀ xPhi₀ xPsi₀ hy₀ hz₀ k

/-- **Lemma 5 (`t + 1` successor indexing)** (`\label{lem:5}` in `SLDC_arxiv_v3.tex`,
L844--855, L1064--1070). -/
theorem lem5_proximal_error_psi_succ {Hₓ Hᵧ H_z Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ] [FiniteDimensional ℝ Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z] [FiniteDimensional ℝ H_z]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Hᵧ] [BorelSpace Hᵧ]
    [MeasurableSpace H_z] [BorelSpace H_z]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ϕ : Hₓ → Hᵧ → ℝ} {ψ : Hₓ → H_z → ℝ} {Y : Set Hᵧ} {Z : Set H_z} {γ : ℝ≥0}
    {δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M : ℝ}
    {gradPhiY : Hₓ → Hᵧ → Hᵧ} {gradPsiZ : Hₓ → H_z → H_z}
    {gPhiX : Hₓ → Hᵧ → Ξ → Hₓ} {gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ}
    {gPsiX : Hₓ → H_z → Ξ → Hₓ} {gPsiZ : Hₓ → H_z → Ξ → H_z}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}
    (hAss : DMaxAssumptions ϕ ψ Y Z γ δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M
      gradPhiY gradPsiZ gPhiX gPhiY gPsiX gPsiZ P ξ ν)
    (hγ : 0 < γ) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ))
    {η₀ η₁ : ℝ} (hη₁_pos : 0 < η₁) (hη₁_bd : η₁ ≤ (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ) / 2)
    (x₀ xPhi₀ xPsi₀ : Hₓ) {y₀ : Hᵧ} {z₀ : H_z} (hy₀ : y₀ ∈ Y) (hz₀ : z₀ ∈ Z) (t : ℕ) :
    let Ψ := dmaxPhi ψ Z
    let s := smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ
    let pΨ := TauCeti.proximalMap (fun z ↦ (Ψ z : EReal)) γ
    let zStar := fun x ↦ uniqueArgmax Z (ψ x) z₀
    (∫ ω, ‖(s (t + 2) ω).xPsi - pΨ (s (t + 1) ω).x‖ ^ 2 ∂P) +
        (∫ ω, ‖(s (t + 2) ω).z - zStar (pΨ (s (t + 1) ω).x)‖ ^ 2 ∂P) ≤
      (1 - η₁ * ((γ : ℝ)⁻¹ - δ_ψ) / 2) *
          (∫ ω, ‖(s (t + 1) ω).xPsi - pΨ (s t ω).x‖ ^ 2 ∂P) +
        (1 - η₁ * μ_ψ) * (∫ ω, ‖(s (t + 1) ω).z - zStar (pΨ (s t ω).x)‖ ^ 2 ∂P) +
        (2 * η₀ ^ 2 / (η₁ * (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ) ^ 3) +
          L_ψzx ^ 2 * η₀ ^ 2 / (η₁ * μ_ψ ^ 3 * (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ) ^ 2)) *
          (∫ ω, ‖(s (t + 1) ω).grad‖ ^ 2 ∂P) +
        12 * M ^ 2 * η₁ ^ 2 :=
  branch_error_succ_generic hAss hγ x₀ xPhi₀ xPsi₀ hy₀ hz₀
    hAss.hZ_ne hAss.hZ_comp hAss.hZ_conv hAss.hδ_ψ_nn hγψ hAss.hμ_ψ_pos
    hη₁_pos hη₁_bd hAss.hψ_wc hAss.hψ_sc hAss.hψ_derivZ hAss.hψ_lipZ
    hAss.h_meas_gPsiX hAss.h_meas_gPsiZ hAss.h_unbiased_gPsiX hAss.h_unbiased_gPsiZ
    hAss.h_int_gPsiX hAss.h_int_gPsiZ hAss.h_bd_gPsiX hAss.h_bd_gPsiZ
    SMAGIterate.xPsi SMAGIterate.z z₀ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun k u ↦ smagEval_z_mem Y hAss.hZ_ne hAss.hZ_comp.isClosed hAss.hZ_conv γ η₀ η₁
      x₀ xPhi₀ xPsi₀ y₀ hz₀ gPhiX gPhiY gPsiX gPsiZ k u)
    (fun k ↦ (measurable_smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀
      hAss.h_meas_gPhiX hAss.h_meas_gPhiY hAss.h_meas_gPsiX hAss.h_meas_gPsiZ k).2.2.1)
    (fun k ↦ (measurable_smagEval Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀
      hAss.h_meas_gPhiX hAss.h_meas_gPhiY hAss.h_meas_gPsiX hAss.h_meas_gPsiZ k).2.2.2.2.1)
    (fun k ↦ (integrable_smagEval_sq hAss hγ η₀ η₁ x₀ xPhi₀ xPsi₀ hy₀ hz₀ k).2.2.1)
    t

/-- **Lemma 5 (`1 ≤ t` literal indexing)** (`\label{lem:5}` in `SLDC_arxiv_v3.tex`, L844--855). -/
theorem lem5_proximal_error_psi {Hₓ Hᵧ H_z Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ] [FiniteDimensional ℝ Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z] [FiniteDimensional ℝ H_z]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Hᵧ] [BorelSpace Hᵧ]
    [MeasurableSpace H_z] [BorelSpace H_z]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ϕ : Hₓ → Hᵧ → ℝ} {ψ : Hₓ → H_z → ℝ} {Y : Set Hᵧ} {Z : Set H_z} {γ : ℝ≥0}
    {δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M : ℝ}
    {gradPhiY : Hₓ → Hᵧ → Hᵧ} {gradPsiZ : Hₓ → H_z → H_z}
    {gPhiX : Hₓ → Hᵧ → Ξ → Hₓ} {gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ}
    {gPsiX : Hₓ → H_z → Ξ → Hₓ} {gPsiZ : Hₓ → H_z → Ξ → H_z}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}
    (hAss : DMaxAssumptions ϕ ψ Y Z γ δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M
      gradPhiY gradPsiZ gPhiX gPhiY gPsiX gPsiZ P ξ ν)
    (hγ : 0 < γ) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ))
    {η₀ η₁ : ℝ} (hη₁_pos : 0 < η₁) (hη₁_bd : η₁ ≤ (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ) / 2)
    (x₀ xPhi₀ xPsi₀ : Hₓ) {y₀ : Hᵧ} {z₀ : H_z} (hy₀ : y₀ ∈ Y) (hz₀ : z₀ ∈ Z)
    {t : ℕ} (ht : 1 ≤ t) :
    let Ψ := dmaxPhi ψ Z
    let s := smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ
    let pΨ := TauCeti.proximalMap (fun z ↦ (Ψ z : EReal)) γ
    let zStar := fun x ↦ uniqueArgmax Z (ψ x) z₀
    (∫ ω, ‖(s (t + 1) ω).xPsi - pΨ (s t ω).x‖ ^ 2 ∂P) +
        (∫ ω, ‖(s (t + 1) ω).z - zStar (pΨ (s t ω).x)‖ ^ 2 ∂P) ≤
      (1 - η₁ * ((γ : ℝ)⁻¹ - δ_ψ) / 2) *
          (∫ ω, ‖(s t ω).xPsi - pΨ (s (t - 1) ω).x‖ ^ 2 ∂P) +
        (1 - η₁ * μ_ψ) * (∫ ω, ‖(s t ω).z - zStar (pΨ (s (t - 1) ω).x)‖ ^ 2 ∂P) +
        (2 * η₀ ^ 2 / (η₁ * (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ) ^ 3) +
          L_ψzx ^ 2 * η₀ ^ 2 / (η₁ * μ_ψ ^ 3 * (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ) ^ 2)) *
          (∫ ω, ‖(s t ω).grad‖ ^ 2 ∂P) +
        12 * M ^ 2 * η₁ ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  simpa only [Nat.add_sub_cancel] using
    lem5_proximal_error_psi_succ hAss hγ hγψ hη₁_pos hη₁_bd x₀ xPhi₀ xPsi₀ hy₀ hz₀ k

end Lemmas2And5

end Papers.arxiv_2405_18577

end
