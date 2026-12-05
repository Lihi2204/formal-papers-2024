module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Changxiao Cai, "Provable
   Acceleration for Diffusion Models under Minimal Assumptions", arXiv:2410.23285 (v3),
   https://arxiv.org/abs/2410.23285. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Papers.arxiv_2410_23285.Schedule
public import Papers.arxiv_2410_23285.GaussianSmoothing
public import Papers.arxiv_2410_23285.TailAndCondBounds
public import Papers.arxiv_2410_23285.PosteriorComparison
public import Papers.arxiv_2410_23285.DiscretizationMap

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin
import Papers.arxiv_2410_23285.ScoreDerivatives
import Papers.arxiv_2410_23285.ProbabilityFlowInvariance
import Papers.arxiv_2410_23285.ProbabilityFlowJacobian
import Papers.arxiv_2410_23285.CondDensityBounds
import Papers.arxiv_2410_23285.ScoreFlowExpr
import Papers.arxiv_2410_23285.ScoreFlowCalc
import Papers.arxiv_2410_23285.ScoreFlowU1Bounds
import Papers.arxiv_2410_23285.MidpointFlowBounds

/-!
# One-Step Deterministic Midpoint Total Variation Bound

Proves from first principles (under standard Lean axioms) the one-step deterministic midpoint
total-variation bound comparing the pushforward of `tildeLaw P₀ (tau T C₀ C₁ t)` under
`yStarMid P₀ T C₀ C₁ t` against `tildeLaw P₀ (tauMid T C₀ C₁ t)`, as cited from `[li2024sharp,
Lemma 4]` in `arXiv:2410.23285v3`.

## Main declarations

* `probTvDist_yStarMid_le`
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology
open scoped Papers.arxiv_2410_23285
open MeasureTheory ProbabilityTheory Real

/-! ### 1. Pointwise injectivity, log-density, and log-determinant bounds on `typicalSet` -/

section PointwiseBounds

private lemma yStarMid_injOn_of_small {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {C₀ C₁ C₂ C₃ c_R : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T)
    (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hStep4 : C₁ * Real.log T / T ≤ 1 / 4) {t : ℕ}
    (hsmall₁ : (1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t ≤
      (8 * √2 * (√(2 * (2 * C₁ + 1) + 6) + 2 * √8) ^ 2)⁻¹)
    (hsmall₂ : (1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t ≤
      (4 * (2 * (2 * C₁ + 1) + 32) * C₂)⁻¹) :
    Set.InjOn (yStarMid P₀ T C₀ C₁ t) (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t) := by
  have hC₀_pos : 0 < C₀ := by linarith
  have hStep : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  set τt := tau T C₀ C₁ t; set a := alpha T C₀ C₁ t
  set c := 2 * C₁ + 1; set Cs := √(2 * c + 6) + 2 * √8
  set δs := (1 - a) * (d : ℝ) * Real.log T / τt
  have hc_nn : 0 ≤ c := by dsimp only [c]; linarith
  have hτt : τt ∈ Set.Ioo 0 1 :=
    ⟨tau_pos hT hC₀_pos hC₁ hStep t, tau_lt_one hT hC₀_pos hC₁ hStep t⟩
  have hτt_pos : 0 < τt := hτt.1
  have hτt_lb : (T : ℝ) ^ (-c) ≤ τt := tau_rpow_lb hT hC₀ hC₁ hStep t
  have ha_half : 1 / 2 < a := alpha_gt_half hT hC₀_pos hC₁ hStep t
  have ha_pos : 0 < a := by linarith
  have h1a_nn : 0 ≤ 1 - a := sub_nonneg.mpr (alpha_le_one hT hC₀_pos hC₁ hStep t)
  have hlogT : 1 / 2 ≤ Real.log T := log_ge_half hT
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hratio_le : (1 - a) / τt ≤ 2 * δs := by
    have h1 : (1 : ℝ) ≤ 2 * (d : ℝ) * Real.log T := by nlinarith
    calc (1 - a) / τt = ((1 - a) / τt) * 1 := (mul_one _).symm
      _ ≤ ((1 - a) / τt) * (2 * (d : ℝ) * Real.log T) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg h1a_nn hτt.1.le)
      _ = 2 * δs := by dsimp only [δs]; ring
  intro x₁ hx₁ x₂ hx₂ heq
  have hx₁_d := ((mem_typicalSet_iff P₀ T C₀ C₁ C₂ C₃ c_R t x₁).mp hx₁).1
  have hx₂_d := ((mem_typicalSet_iff P₀ T C₀ C₁ C₂ C₃ c_R t x₂).mp hx₂).1
  have hsub_eq : x₁ - x₂ =
      -((1 - a) / (2 * a)) • (tildeScore P₀ τt x₁ - tildeScore P₀ τt x₂) := by
    rw [yStarMid_def, yStarMid_def] at heq
    have hsm : x₁ + ((1 - a) / (2 * a)) • tildeScore P₀ τt x₁ =
        x₂ + ((1 - a) / (2 * a)) • tildeScore P₀ τt x₂ := by
      have h := congrArg (fun v ↦ √a • v) heq
      rwa [smul_smul, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr ha_pos).ne', one_smul,
        one_smul] at h
    have hdiff := sub_eq_zero.mpr hsm
    calc x₁ - x₂ = (x₁ + ((1 - a) / (2 * a)) • tildeScore P₀ τt x₁ -
            (x₂ + ((1 - a) / (2 * a)) • tildeScore P₀ τt x₂)) -
            ((1 - a) / (2 * a)) • (tildeScore P₀ τt x₁ - tildeScore P₀ τt x₂) := by module
      _ = -((1 - a) / (2 * a)) • (tildeScore P₀ τt x₁ - tildeScore P₀ τt x₂) := by
          rw [hdiff, zero_sub, neg_smul]
  have hs1 := norm_tildeScore_le_of_neg_log_density P₀ hd hT hc_nn hC₂ hτt hτt_lb hx₁_d
  have hs2 := norm_tildeScore_le_of_neg_log_density P₀ hd hT hc_nn hC₂ hτt hτt_lb hx₂_d
  have hcoeff_le : (1 - a) / (2 * a) ≤ 1 - a := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hdist_coarse : ‖x₁ - x₂‖ ≤ (2 * Cs)⁻¹ * √(C₂ * d * τt * Real.log T / 2) := by
    have hnd : ‖x₁ - x₂‖ ≤ 2 * Cs * (1 - a) * √(C₂ * d * Real.log T / τt) := by
      rw [hsub_eq, norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg h1a_nn (by positivity))]
      calc (1 - a) / (2 * a) * ‖tildeScore P₀ τt x₁ - tildeScore P₀ τt x₂‖
          ≤ (1 - a) * (Cs * √(C₂ * d * Real.log T / τt) +
              Cs * √(C₂ * d * Real.log T / τt)) :=
            mul_le_mul hcoeff_le ((norm_sub_le _ _).trans (add_le_add hs1 hs2))
              (norm_nonneg _) h1a_nn
        _ = 2 * Cs * (1 - a) * √(C₂ * d * Real.log T / τt) := by ring
    have hsq_eq : (1 - a) * √(C₂ * d * Real.log T / τt) =
        ((1 - a) / τt) * √(C₂ * d * τt * Real.log T) := by
      have hsτ : 0 < √τt := Real.sqrt_pos.mpr hτt.1
      have hτs : τt = √τt * √τt := (Real.mul_self_sqrt hτt.1.le).symm
      rw [Real.sqrt_div (by positivity)]
      conv_rhs =>
        rw [show C₂ * d * τt * Real.log T = (C₂ * d * Real.log T) * τt by ring,
          Real.sqrt_mul (by positivity)]
      calc (1 - a) * (√(C₂ * ↑d * Real.log ↑T) / √τt)
          = (1 - a) / (√τt * √τt) * (√(C₂ * ↑d * Real.log ↑T) * √τt) := by
            field_simp [hsτ.ne']
        _ = (1 - a) / τt * (√(C₂ * ↑d * Real.log ↑T) * √τt) := by rw [← hτs]
    have hconst : 4 * Cs * δs ≤ (2 * Cs)⁻¹ / √2 := by
      have h1 : 8 * √2 * Cs ^ 2 * δs ≤ 1 :=
        (mul_le_mul_of_nonneg_left hsmall₁ (by positivity)).trans_eq
          (mul_inv_cancel₀ (by positivity))
      rw [le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two), inv_eq_one_div,
        le_div_iff₀ (by positivity)]; nlinarith
    calc ‖x₁ - x₂‖ ≤ 2 * Cs * (1 - a) * √(C₂ * d * Real.log T / τt) := hnd
      _ = 2 * Cs * ((1 - a) * √(C₂ * d * Real.log T / τt)) := by ring
      _ = 2 * Cs * (((1 - a) / τt) * √(C₂ * d * τt * Real.log T)) := by rw [hsq_eq]
      _ ≤ 2 * Cs * ((2 * δs) * √(C₂ * d * τt * Real.log T)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hratio_le (Real.sqrt_nonneg _)) (by positivity)
      _ = (4 * Cs * δs) * √(C₂ * d * τt * Real.log T) := by ring
      _ ≤ ((2 * Cs)⁻¹ / √2) * √(C₂ * d * τt * Real.log T) :=
          mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _)
      _ = (2 * Cs)⁻¹ * √(C₂ * d * τt * Real.log T / 2) := by
          rw [Real.sqrt_div (by positivity)]; ring
  let M : ℝ := (2 * c + 32) * (2 * C₂ * d * Real.log T) / τt
  have hjac_seg : ∀ z ∈ segment ℝ x₁ x₂, ‖fderiv ℝ (tildeScore P₀ τt) z‖ ≤ M := by
    intro z hz
    rw [← tildeJacobian_def]
    have hzx : ‖z - x₁‖ ≤ ‖x₁ - x₂‖ := by
      rcases hz with ⟨p, q, hp, hq, hpq, rfl⟩
      rw [show p • x₁ + q • x₂ - x₁ = (-q) • (x₁ - x₂) by
        rw [show p = 1 - q by linarith]; module, norm_smul, norm_neg, Real.norm_of_nonneg hq]
      nlinarith [norm_nonneg (x₁ - x₂)]
    have hz_d := neg_log_tildeDensity_ball_le P₀ hd hT hc_nn hC₂ hτt hτt_lb hx₁_d
      (hzx.trans hdist_coarse)
    exact opNorm_tildeJacobian_le_of_neg_log_density P₀ hd hT hc_nn (by linarith) hτt hτt_lb hz_d
  have hmvt := (convex_segment x₁ x₂).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (contDiff_tildeScore P₀ hτt).differentiable (by simp) z) hjac_seg
    (right_mem_segment ℝ x₁ x₂) (left_mem_segment ℝ x₁ x₂)
  have hcontract : (1 - a) * M ≤ 1 / 2 := by
    rw [show (1 - a) * M = 2 * (2 * c + 32) * C₂ * δs by dsimp only [M, δs]; ring]
    calc 2 * (2 * c + 32) * C₂ * δs
        ≤ 2 * (2 * c + 32) * C₂ * (4 * (2 * c + 32) * C₂)⁻¹ :=
          mul_le_mul_of_nonneg_left hsmall₂ (by positivity)
      _ = 1 / 2 := by field_simp [(by positivity : (0 : ℝ) < (2 * c + 32) * C₂).ne']; ring
  have hnorm_le : ‖x₁ - x₂‖ ≤ (1 / 2) * ‖x₁ - x₂‖ := by
    calc ‖x₁ - x₂‖
        = (1 - a) / (2 * a) * ‖tildeScore P₀ τt x₁ - tildeScore P₀ τt x₂‖ := by
          rw [hsub_eq, norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg h1a_nn (by positivity))]
      _ ≤ ((1 - a) * M) * ‖x₁ - x₂‖ :=
          (mul_le_mul hcoeff_le hmvt (norm_nonneg _) h1a_nn).trans_eq (by ring)
      _ ≤ (1 / 2) * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_right hcontract (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))

private lemma midpoint_tau_bounds {T : ℕ} {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ}
    (ht₁ : 2 ≤ t) (ht₂ : t ≤ T) :
    tau T C₀ C₁ t ∈ Set.Ioo 0 1 ∧
      tauMid T C₀ C₁ t < tau T C₀ C₁ t ∧
      (1 / 2) * tau T C₀ C₁ t ≤ tauMid T C₀ C₁ t ∧
      tauMid T C₀ C₁ t ∈ Set.Ioo 0 1 := by
  have hτt : tau T C₀ C₁ t ∈ Set.Ioo 0 1 :=
    ⟨tau_pos hT hC₀ hC₁ hStep t, tau_lt_one hT hC₀ hC₁ hStep t⟩
  have hτm_lt : tauMid T C₀ C₁ t < tau T C₀ C₁ t := tauMid_lt_tau hT hC₀ hC₁ hStep ht₁ ht₂
  have hτm_half : (1 / 2) * tau T C₀ C₁ t ≤ tauMid T C₀ C₁ t :=
    tauMid_ge_half_tau hT hC₀ hC₁ hStep ht₁
  exact ⟨hτt, hτm_lt, hτm_half, ⟨by linarith [hτt.1], hτm_lt.trans hτt.2⟩⟩

private lemma norm_yStarMid_sub_probFlow_le {C₀ C₁ C₂ : ℝ} (hC₀ : 1 ≤ C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hC₂ : 1 ≤ C₂) :
    ∃ C > 0, ∀ {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
      {t : ℕ} {x : EuclideanSpace ℝ (Fin d)},
      1 ≤ d → 2 ≤ T → 2 ≤ t → t ≤ T →
      2 * C₁ * Real.log T / T ≤ (32 * (2 * C₁ + 21))⁻¹ →
      -Real.log (tildeDensity P₀ (tau T C₀ C₁ t) x) ≤ C₂ * d * Real.log T →
      ‖yStarMid P₀ T C₀ C₁ t x - probFlow P₀ (tau T C₀ C₁ t) (tauMid T C₀ C₁ t) x‖ ≤
        C * (1 - alpha T C₀ C₁ t) ^ 2 *
          ((d : ℝ) * Real.log T / tau T C₀ C₁ t) ^ ((3 : ℝ) / 2) := by
  have hC₀_pos : 0 < C₀ := by linarith
  have hc_nn : 0 ≤ 2 * C₁ + 2 := by linarith
  obtain ⟨Cu1, hCu1_pos, hu1_bd⟩ := norm_u1Expr_le_of_neg_log_density hc_nn
  refine ⟨2 * √2 * Cu1 * (4 * C₂) ^ ((3 : ℝ) / 2), by positivity,
    fun {d T} P₀ _ {t} {x} hd hT ht₁ ht₂ hStep_sm hx ↦ ?_⟩
  have hStep : C₁ * Real.log T / T ≤ 1 / 2 := by
    have hinv : (32 * (2 * C₁ + 21))⁻¹ ≤ 1 / 2 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_le_inv₀ (by linarith) (by norm_num)]
      linarith
    have hStep2 : 2 * (C₁ * Real.log T / T) ≤ (32 * (2 * C₁ + 21))⁻¹ := by
      rw [← show 2 * C₁ * Real.log T / T = 2 * (C₁ * Real.log T / T) by ring]
      exact hStep_sm
    linarith [hStep2.trans hinv]
  set τt := tau T C₀ C₁ t; set τm := tauMid T C₀ C₁ t; set a := alpha T C₀ C₁ t
  have ha_half : 1 / 2 < a := alpha_gt_half hT hC₀_pos hC₁ hStep t
  obtain ⟨hτt, hτm_lt, hτm_half, hτm⟩ := midpoint_tau_bounds hT hC₀_pos hC₁ hStep ht₁ ht₂
  have hτt_pos : 0 < τt := hτt.1
  have h1τt : 0 < 1 - τt := sub_pos.mpr hτt.2
  have h1τm : 0 < 1 - τm := sub_pos.mpr hτm.2
  have hτp_lt : tauPrev T C₀ C₁ t < τm := tauPrev_lt_tauMid hT hC₀_pos hC₁ hStep ht₁ ht₂
  have hτm_lb : (T : ℝ) ^ (-(2 * C₁ + 2)) ≤ τm := tauMid_rpow_lb hT hC₀ hC₁ hStep ht₁
  have hlog_pos : 0 < Real.log T := by linarith [log_ge_half hT]
  have hsub_ioo : Set.Icc τm τt ⊆ Set.Ioo 0 1 :=
    fun r hr ↦ ⟨lt_of_lt_of_le hτm.1 hr.1, lt_of_le_of_lt hr.2 hτt.2⟩
  obtain ⟨h1τm_eq, _, hdiff_le⟩ := schedule_midpoint_identities hT hC₀_pos hC₁ hStep ht₁
  have h1τm_le : 1 - τm ≤ 2 * (1 - τt) := by
    rw [show 1 - τm = (1 - τt) / a from h1τm_eq, div_le_iff₀ (by linarith)]; nlinarith
  have hphi_eq : (√(1 - τm))⁻¹ • probFlow P₀ τt τm x =
      (√(1 - τt))⁻¹ • x + (1 / 2 : ℝ) • ∫ r in τm..τt, u0Expr P₀ r (probFlow P₀ τt r x) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ (√(1 - r))⁻¹ • probFlow P₀ τt r x)
      (f' := fun r ↦ -(1 / 2 : ℝ) • u0Expr P₀ r (probFlow P₀ τt r x))
      (fun r hr ↦ hasDerivAt_probFlow_div_sqrt_u0 P₀ hτt
        (hsub_ioo (Set.uIcc_of_le hτm_lt.le ▸ hr)) x)
      ((continuousOn_const (c := -(1 / 2 : ℝ))).smul ((continuousOn_u0Flow P₀ hτt x).mono
        (Set.uIcc_of_le hτm_lt.le ▸ hsub_ioo))).intervalIntegrable
    rw [probFlow_init P₀ hτt.2, intervalIntegral.integral_smul, neg_smul] at hftc
    calc (√(1 - τm))⁻¹ • probFlow P₀ τt τm x
        = (√(1 - τt))⁻¹ • x -
            ((√(1 - τt))⁻¹ • x - (√(1 - τm))⁻¹ • probFlow P₀ τt τm x) := by abel
      _ = (√(1 - τt))⁻¹ • x +
            (1 / 2 : ℝ) • ∫ r in τm..τt, u0Expr P₀ r (probFlow P₀ τt r x) := by
          rw [← hftc, sub_neg_eq_add]
  have hpsi_eq : (√(1 - τm))⁻¹ • yStarMid P₀ T C₀ C₁ t x =
      (√(1 - τt))⁻¹ • x + (1 / 2 : ℝ) • ∫ _ in τm..τt, u0Expr P₀ τt x := by
    rw [yStarMid_div_sqrt_eq P₀ hT hC₀_pos hC₁ hStep ht₁ x, intervalIntegral.integral_const,
      smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 1; congr 1; dsimp only [τt, τm]; ring
  have hsub_int : (√(1 - τm))⁻¹ • (yStarMid P₀ T C₀ C₁ t x - probFlow P₀ τt τm x) =
      (1 / 2 : ℝ) • ∫ r in τm..τt, (u0Expr P₀ τt x - u0Expr P₀ r (probFlow P₀ τt r x)) := by
    rw [smul_sub, hpsi_eq, hphi_eq, add_sub_add_left_eq_sub, ← smul_sub,
      ← intervalIntegral.integral_sub intervalIntegrable_const
        (((continuousOn_u0Flow P₀ hτt x).mono
          (Set.uIcc_of_le hτm_lt.le ▸ hsub_ioo)).intervalIntegrable)]
  set M : ℝ := Cu1 * (4 * C₂) ^ ((3 : ℝ) / 2) * (1 - τt)⁻¹ *
    ((d : ℝ) * Real.log T / (τt * (1 - τt))) ^ ((3 : ℝ) / 2)
  have hu1_pt : ∀ s ∈ Set.Icc τm τt, ‖u1Expr P₀ s (probFlow P₀ τt s x)‖ ≤ M := by
    intro s hs
    have hs_ioo : s ∈ Set.Ioo 0 1 := hsub_ioo hs
    have hs_dens := neg_log_tildeDensity_probFlow_schedule_le P₀ hd hT hC₀ hC₁ hStep_sm hC₂ ht₁
      ht₂ hx ⟨hτp_lt.le.trans hs.1, hs.2⟩
    have hbd := hu1_bd P₀ hd hT (by linarith) hs_ioo (hτm_lb.trans hs.1) hs_dens
    have hs_prod : τt * (1 - τt) / 2 ≤ s * (1 - s) := by
      have : τt / 2 ≤ s := by linarith [hτm_half, hs.1]
      have : 1 - τt ≤ 1 - s := by linarith [hs.2]
      nlinarith [hτt.1, h1τt]
    have hfrac : 2 * C₂ * d * Real.log T / (s * (1 - s)) ≤
        (4 * C₂) * ((d : ℝ) * Real.log T / (τt * (1 - τt))) := by
      calc 2 * C₂ * d * Real.log T / (s * (1 - s))
          ≤ 2 * C₂ * d * Real.log T / (τt * (1 - τt) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hs_prod
        _ = (4 * C₂) * ((d : ℝ) * Real.log T / (τt * (1 - τt))) := by
            field_simp [hτt.1.ne', h1τt.ne']; ring
    have hrpow : (2 * C₂ * d * Real.log T / (s * (1 - s))) ^ ((3 : ℝ) / 2) ≤
        (4 * C₂) ^ ((3 : ℝ) / 2) * ((d : ℝ) * Real.log T / (τt * (1 - τt))) ^ ((3 : ℝ) / 2) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by have := hs_ioo.1; have := sub_pos.mpr hs_ioo.2; positivity)
        hfrac (by norm_num)
    calc ‖u1Expr P₀ s (probFlow P₀ τt s x)‖
        ≤ Cu1 * (1 - τt)⁻¹ * ((4 * C₂) ^ ((3 : ℝ) / 2) *
            ((d : ℝ) * Real.log T / (τt * (1 - τt))) ^ ((3 : ℝ) / 2)) :=
          hbd.trans (mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ h1τt (by linarith [hs.2]))
            hCu1_pos.le) hrpow
            (by have := hs_ioo.1; have := sub_pos.mpr hs_ioo.2; positivity) (by positivity))
      _ = M := by dsimp only [M]; ring
  have hu0_diff : ∀ r ∈ Set.Icc τm τt,
      ‖u0Expr P₀ τt x - u0Expr P₀ r (probFlow P₀ τt r x)‖ ≤ M * (τt - τm) := by
    intro r hr
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ u0Expr P₀ s (probFlow P₀ τt s x))
      (f' := fun s ↦ u1Expr P₀ s (probFlow P₀ τt s x))
      (fun s hs ↦ hasDerivAt_u0Flow P₀ hτt (hsub_ioo (by
        rw [Set.uIcc_of_le hr.2] at hs; exact ⟨hr.1.trans hs.1, hs.2⟩)) x)
      (((continuousOn_u1Flow P₀ hτt x).mono (by
        rw [Set.uIcc_of_le hr.2]
        exact fun s hs ↦ hsub_ioo ⟨hr.1.trans hs.1, hs.2⟩)).intervalIntegrable)
    rw [probFlow_init P₀ hτt.2] at hftc
    rw [← hftc]
    calc ‖∫ s in r..τt, u1Expr P₀ s (probFlow P₀ τt s x)‖
        ≤ M * |τt - r| := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
          hu1_pt s (by rw [Set.uIoc_of_le hr.2] at hs; exact ⟨hr.1.trans hs.1.le, hs.2⟩)
      _ ≤ M * (τt - τm) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hr.2)]
          exact mul_le_mul_of_nonneg_left (by linarith [hr.1]) (by dsimp only [M]; positivity)
  have hnorm_sc : ‖(√(1 - τm))⁻¹ • (yStarMid P₀ T C₀ C₁ t x - probFlow P₀ τt τm x)‖ ≤
      (1 / 2) * M * (τt - τm) ^ 2 := by
    rw [hsub_int, norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc (1 / 2 : ℝ) * ‖∫ r in τm..τt, (u0Expr P₀ τt x - u0Expr P₀ r (probFlow P₀ τt r x))‖
        ≤ (1 / 2 : ℝ) * (M * (τt - τm) * |τt - τm|) :=
          mul_le_mul_of_nonneg_left
            (intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦
              hu0_diff r (by rw [Set.uIoc_of_le hτm_lt.le] at hr; exact ⟨hr.1.le, hr.2⟩))
            (by norm_num)
      _ = (1 / 2) * M * (τt - τm) ^ 2 := by rw [abs_of_pos (sub_pos.mpr hτm_lt)]; ring
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (Real.sqrt_pos.mpr h1τm)).le,
    inv_mul_le_iff₀ (Real.sqrt_pos.mpr h1τm)] at hnorm_sc
  have hcancel : √(1 - τt) * (1 - τt)⁻¹ *
      ((d : ℝ) * Real.log T / (τt * (1 - τt))) ^ ((3 : ℝ) / 2) * (1 - τt) ^ 2 =
      ((d : ℝ) * Real.log T / τt) ^ ((3 : ℝ) / 2) := by
    rw [show (d : ℝ) * Real.log T / (τt * (1 - τt)) = ((d : ℝ) * Real.log T / τt) / (1 - τt) by
        field_simp [hτt.1.ne', h1τt.ne'],
      Real.div_rpow (by positivity) h1τt.le]
    have h1r_c : √(1 - τt) * (1 - τt)⁻¹ / (1 - τt) ^ ((3 : ℝ) / 2) * (1 - τt) ^ 2 = 1 := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one (1 - τt),
        ← Real.rpow_neg h1τt.le, ← Real.rpow_natCast (1 - τt) 2,
        ← Real.rpow_add h1τt, ← Real.rpow_add h1τt, ← Real.rpow_add h1τt]; norm_num
    calc √(1 - τt) * (1 - τt)⁻¹ *
          (((d : ℝ) * Real.log T / τt) ^ ((3 : ℝ) / 2) / (1 - τt) ^ ((3 : ℝ) / 2)) * (1 - τt) ^ 2
        = (√(1 - τt) * (1 - τt)⁻¹ / (1 - τt) ^ ((3 : ℝ) / 2) * (1 - τt) ^ 2) *
            ((d : ℝ) * Real.log T / τt) ^ ((3 : ℝ) / 2) := by ring
      _ = ((d : ℝ) * Real.log T / τt) ^ ((3 : ℝ) / 2) := by rw [h1r_c, one_mul]
  calc ‖yStarMid P₀ T C₀ C₁ t x - probFlow P₀ τt τm x‖
      ≤ (√2 * √(1 - τt)) * ((1 / 2) * M * (2 * (1 - τt) * (1 - a)) ^ 2) :=
        hnorm_sc.trans (mul_le_mul
          (by rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt h1τm_le)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hτm_lt.le) hdiff_le 2)
            (by dsimp only [M]; positivity))
          (by dsimp only [M]; positivity) (by positivity))
    _ = 2 * √2 * Cu1 * (4 * C₂) ^ ((3 : ℝ) / 2) * (1 - a) ^ 2 *
          (√(1 - τt) * (1 - τt)⁻¹ *
            ((d : ℝ) * Real.log T / (τt * (1 - τt))) ^ ((3 : ℝ) / 2) * (1 - τt) ^ 2) := by
        dsimp only [M]; ring
    _ = 2 * √2 * Cu1 * (4 * C₂) ^ ((3 : ℝ) / 2) * (1 - a) ^ 2 *
          ((d : ℝ) * Real.log T / τt) ^ ((3 : ℝ) / 2) := by rw [hcancel]

private lemma abs_log_density_yStarMid_sub_probFlow_le {C₀ C₁ C₂ : ℝ} (hC₀ : 1 ≤ C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hC₂ : 1 ≤ C₂) :
    ∃ (c_sm C_A : ℝ), 0 < c_sm ∧ 0 < C_A ∧
      ∀ {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
        {t : ℕ} {x : EuclideanSpace ℝ (Fin d)},
        1 ≤ d → 2 ≤ T → 2 ≤ t → t ≤ T →
        C₁ * Real.log T / T ≤ 1 / 4 →
        (1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t ≤ c_sm →
        -Real.log (tildeDensity P₀ (tau T C₀ C₁ t) x) ≤ C₂ * d * Real.log T →
        |Real.log (tildeDensity P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x)) -
          Real.log (tildeDensity P₀ (tauMid T C₀ C₁ t)
            (probFlow P₀ (tau T C₀ C₁ t) (tauMid T C₀ C₁ t) x))| ≤
          C_A * ((1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t) ^ 2 := by
  have hC₀_pos : 0 < C₀ := by linarith
  have hC₁_pos : 0 < C₁ := by linarith
  obtain ⟨C_dist, hC_dist_pos, hdist_bd⟩ := norm_yStarMid_sub_probFlow_le hC₀ hC₁ hC₂
  set c := 2 * C₁ + 2; set Cs := √(2 * c + 6) + 2 * √8
  have hc_nn : 0 ≤ c := by dsimp only [c]; linarith
  have hCs_pos : 0 < Cs := by dsimp only [Cs]; positivity
  set c_sm : ℝ := min (256 * (2 * C₁ + 21))⁻¹ (min 1 (√C₂ / (4 * √2 * Cs * C_dist)))
  refine ⟨c_sm, Cs * √(8 * C₂) * C_dist, by dsimp only [c_sm]; positivity, by positivity,
    fun {d T} P₀ _ {t} {x} hd hT ht₁ ht₂ hStep4 hδ_sm hx ↦ ?_⟩
  have hStep : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  set τt := tau T C₀ C₁ t; set τm := tauMid T C₀ C₁ t; set a := alpha T C₀ C₁ t
  set δs := (1 - a) * (d : ℝ) * Real.log T / τt
  have hStep_sm : 2 * C₁ * Real.log T / T ≤ (32 * (2 * C₁ + 21))⁻¹ := by
    have h4 := step_le_of_delta_step hd hT hC₀ hC₁ hStep4 ht₁ ht₂
    have hsm1 : δs ≤ (256 * (2 * C₁ + 21))⁻¹ := hδ_sm.trans (min_le_left _ _)
    calc 2 * C₁ * Real.log T / T = 2 * (C₁ * Real.log T / T) := by ring
      _ ≤ 8 * (256 * (2 * C₁ + 21))⁻¹ := by linarith
      _ = (32 * (2 * C₁ + 21))⁻¹ := by
          field_simp [(by linarith : (0 : ℝ) < 2 * C₁ + 21).ne']; ring
  obtain ⟨hτt, hτm_lt, hτm_half, hτm⟩ := midpoint_tau_bounds hT hC₀_pos hC₁ hStep ht₁ ht₂
  have hτt_pos : 0 < τt := hτt.1
  have hτm_lb : (T : ℝ) ^ (-c) ≤ τm := tauMid_rpow_lb hT hC₀ hC₁ hStep ht₁
  have hτp_lt : tauPrev T C₀ C₁ t < τm := tauPrev_lt_tauMid hT hC₀_pos hC₁ hStep ht₁ ht₂
  have hlogT : 1 / 2 ≤ Real.log T := log_ge_half hT
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1a_nn : 0 ≤ 1 - a := sub_nonneg.mpr (alpha_le_one hT hC₀_pos hC₁ hStep t)
  have hδs_nn : 0 ≤ δs := by dsimp only [δs]; positivity
  set y₀ := probFlow P₀ τt τm x; set y₁ := yStarMid P₀ T C₀ C₁ t x
  have hy₀_d := neg_log_tildeDensity_probFlow_schedule_le P₀ hd hT hC₀ hC₁ hStep_sm hC₂ ht₁ ht₂ hx
    ⟨hτp_lt.le, hτm_lt.le⟩
  have hdist := hdist_bd P₀ hd hT ht₁ ht₂ hStep_sm hx
  have hdist_ball : ‖y₁ - y₀‖ ≤ (2 * Cs)⁻¹ * √(2 * C₂ * d * τm * Real.log T / 2) := by
    have hdl_pos : 0 < (d : ℝ) * Real.log T := by positivity
    have hpow32 : (1 - a) ^ 2 * ((d : ℝ) * Real.log T / τt) ^ ((3 : ℝ) / 2) =
        δs * ((1 - a) / τt) * √((d : ℝ) * τt * Real.log T) := by
      have hsτ : 0 < √τt := Real.sqrt_pos.mpr hτt.1
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (div_pos hdl_pos hτt.1),
        Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_div hdl_pos.le,
        show (d : ℝ) * τt * Real.log T = ((d : ℝ) * Real.log T) * τt by ring,
        Real.sqrt_mul hdl_pos.le]
      have hτs : τt = √τt * √τt := (Real.mul_self_sqrt hτt.1.le).symm
      dsimp only [δs]
      calc (1 - a) ^ 2 * ((↑d * Real.log ↑T / τt) * (√(↑d * Real.log ↑T) / √τt))
          = (1 - a) * ↑d * Real.log ↑T / τt * ((1 - a) / (√τt * √τt)) *
              (√(↑d * Real.log ↑T) * √τt) := by field_simp [hτt.1.ne', hsτ.ne']
        _ = (1 - a) * ↑d * Real.log ↑T / τt * ((1 - a) / τt) *
              (√(↑d * Real.log ↑T) * √τt) := by rw [← hτs]
    have hratio : (1 - a) / τt ≤ 2 * δs := by
      have h1 : (1 : ℝ) ≤ 2 * (d : ℝ) * Real.log T := by nlinarith
      calc (1 - a) / τt = ((1 - a) / τt) * 1 := (mul_one _).symm
        _ ≤ ((1 - a) / τt) * (2 * (d : ℝ) * Real.log T) :=
            mul_le_mul_of_nonneg_left h1 (div_nonneg h1a_nn hτt.1.le)
        _ = 2 * δs := by dsimp only [δs]; ring
    have hδ1 : δs ≤ 1 := hδ_sm.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδ2 : δs ≤ √C₂ / (4 * √2 * Cs * C_dist) :=
      hδ_sm.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hcoeff : 2 * C_dist * δs ^ 2 ≤ (2 * √2 * Cs)⁻¹ * √C₂ := by
      calc 2 * C_dist * δs ^ 2 ≤ 2 * C_dist * (√C₂ / (4 * √2 * Cs * C_dist)) :=
            mul_le_mul_of_nonneg_left ((by nlinarith : δs ^ 2 ≤ δs).trans hδ2) (by positivity)
        _ = (2 * √2 * Cs)⁻¹ * √C₂ := by field_simp [hC_dist_pos.ne', hCs_pos.ne']; ring
    have hrhs_ge : (2 * √2 * Cs)⁻¹ * √C₂ * √((d : ℝ) * τt * Real.log T) ≤
        (2 * Cs)⁻¹ * √(2 * C₂ * d * τm * Real.log T / 2) := by
      have hm_le : √((d : ℝ) * τt * Real.log T) / √2 ≤ √((d : ℝ) * τm * Real.log T) := by
        rw [← Real.sqrt_div (by positivity)]
        exact Real.sqrt_le_sqrt (by nlinarith [hτm_half, hdl_pos])
      calc (2 * √2 * Cs)⁻¹ * √C₂ * √((d : ℝ) * τt * Real.log T)
          = (2 * Cs)⁻¹ * √C₂ * (√((d : ℝ) * τt * Real.log T) / √2) := by
            field_simp [hCs_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
        _ ≤ (2 * Cs)⁻¹ * √C₂ * √((d : ℝ) * τm * Real.log T) :=
            mul_le_mul_of_nonneg_left hm_le (by positivity)
        _ = (2 * Cs)⁻¹ * √(2 * C₂ * d * τm * Real.log T / 2) := by
            have hsqrt_eq : √(2 * C₂ * d * τm * Real.log T / 2) =
                √C₂ * √((d : ℝ) * τm * Real.log T) := by
              rw [show 2 * C₂ * d * τm * Real.log T / 2 = C₂ * ((d : ℝ) * τm * Real.log T) by ring,
                Real.sqrt_mul (by positivity)]
            rw [hsqrt_eq]; ring
    calc ‖y₁ - y₀‖ ≤ C_dist * (δs * (2 * δs) * √((d : ℝ) * τt * Real.log T)) := by
          rw [mul_assoc C_dist, hpow32] at hdist
          exact hdist.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hratio hδs_nn) (Real.sqrt_nonneg _)) hC_dist_pos.le)
      _ ≤ ((2 * √2 * Cs)⁻¹ * √C₂) * √((d : ℝ) * τt * Real.log T) := by
          have := mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg ((d : ℝ) * τt * Real.log T))
          linarith
      _ ≤ (2 * Cs)⁻¹ * √(2 * C₂ * d * τm * Real.log T / 2) := hrhs_ge
  let M_sc : ℝ := Cs * √(8 * C₂ * d * Real.log T / τt)
  have hgrad_seg : ∀ z ∈ segment ℝ y₀ y₁,
      ‖fderiv ℝ (fun u ↦ Real.log (tildeDensity P₀ τm u)) z‖ ≤ M_sc := by
    intro z hz
    have hzy : ‖z - y₀‖ ≤ ‖y₁ - y₀‖ := by
      rcases hz with ⟨p, q, hp, hq, hpq, rfl⟩
      rw [show p • y₀ + q • y₁ - y₀ = q • (y₁ - y₀) by rw [show p = 1 - q by linarith]; module,
        norm_smul, Real.norm_of_nonneg hq]
      nlinarith [norm_nonneg (y₁ - y₀)]
    have hz_d := neg_log_tildeDensity_ball_le P₀ hd hT hc_nn (by linarith) hτm hτm_lb hy₀_d
      (hzy.trans hdist_ball)
    have hsc := norm_tildeScore_le_of_neg_log_density P₀ hd hT hc_nn (by linarith) hτm hτm_lb
      (by linarith : -Real.log (tildeDensity P₀ τm z) ≤ (4 * C₂) * d * Real.log T)
    rw [show ‖fderiv ℝ (fun u ↦ Real.log (tildeDensity P₀ τm u)) z‖ = ‖tildeScore P₀ τm z‖ by
      rw [tildeScore_def, LinearIsometryEquiv.norm_map]]
    exact hsc.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt <| by
      rw [div_le_div_iff₀ hτm.1 hτt.1]
      nlinarith [hτm_half, show 0 < C₂ * d * Real.log T by positivity]) hCs_pos.le)
  have hmvt := (convex_segment y₀ y₁).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ ((contDiff_tildeDensity P₀ hτm).differentiable (by simp) z).log
      (tildeDensity_pos P₀ hτm z).ne') hgrad_seg
    (left_mem_segment ℝ y₀ y₁) (right_mem_segment ℝ y₀ y₁)
  rw [Real.norm_eq_abs] at hmvt
  have hprod_eq : M_sc * (C_dist * (1 - a) ^ 2 * ((d : ℝ) * Real.log T / τt) ^ ((3 : ℝ) / 2)) =
      Cs * √(8 * C₂) * C_dist * δs ^ 2 := by
    have hdlτ_pos : 0 < (d : ℝ) * Real.log T / τt := by positivity
    have hMsc : M_sc = Cs * √(8 * C₂) * ((d : ℝ) * Real.log T / τt) ^ (1 / 2 : ℝ) := by
      dsimp only [M_sc]
      rw [show 8 * C₂ * d * Real.log T / τt = (8 * C₂) * ((d : ℝ) * Real.log T / τt) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((d : ℝ) * Real.log T / τt)]; ring
    have hpow2 : ((d : ℝ) * Real.log T / τt) ^ (1 / 2 : ℝ) *
        ((d : ℝ) * Real.log T / τt) ^ ((3 : ℝ) / 2) = ((d : ℝ) * Real.log T / τt) ^ 2 := by
      rw [← Real.rpow_add hdlτ_pos, show (1 / 2 : ℝ) + (3 : ℝ) / 2 = (2 : ℕ) by norm_num,
        Real.rpow_natCast]
    rw [hMsc]
    calc Cs * √(8 * C₂) * ((d : ℝ) * Real.log T / τt) ^ (1 / 2 : ℝ) *
          (C_dist * (1 - a) ^ 2 * ((d : ℝ) * Real.log T / τt) ^ ((3 : ℝ) / 2))
        = Cs * √(8 * C₂) * C_dist * (1 - a) ^ 2 *
            (((d : ℝ) * Real.log T / τt) ^ (1 / 2 : ℝ) *
              ((d : ℝ) * Real.log T / τt) ^ ((3 : ℝ) / 2)) := by ring
      _ = Cs * √(8 * C₂) * C_dist * δs ^ 2 := by rw [hpow2]; dsimp only [δs]; ring
  exact hmvt.trans
    ((mul_le_mul_of_nonneg_left hdist (by dsimp only [M_sc]; positivity)).trans_eq hprod_eq)

private lemma det_fderiv_probFlow_mid_eq {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) :
    LinearMap.det (fderiv ℝ (probFlow P₀ (tau T C₀ C₁ t) (tauMid T C₀ C₁ t)) x :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      (√(alpha T C₀ C₁ t))⁻¹ ^ d * Real.exp ((1 / 2) * ∫ r in tauMid T C₀ C₁ t..tau T C₀ C₁ t,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (tildeJ P₀ r (probFlow P₀ (tau T C₀ C₁ t) r x))) := by
  set τt := tau T C₀ C₁ t; set τm := tauMid T C₀ C₁ t; set a := alpha T C₀ C₁ t
  have ha_pos : 0 < a := by linarith [alpha_gt_half hT hC₀ hC₁ hStep t]
  have hτt : τt ∈ Set.Ioo 0 1 :=
    ⟨tau_pos hT hC₀ hC₁ hStep t, tau_lt_one hT hC₀ hC₁ hStep t⟩
  have hτm_lt : τm < τt := tauMid_lt_tau hT hC₀ hC₁ hStep ht₁ ht₂
  have hτm : τm ∈ Set.Ioo 0 1 :=
    ⟨by linarith [hτt.1, tauMid_ge_half_tau hT hC₀ hC₁ hStep ht₁], hτm_lt.trans hτt.2⟩
  have h1τt : 0 < 1 - τt := sub_pos.mpr hτt.2
  obtain ⟨h1τm_eq, _, _⟩ := schedule_midpoint_identities hT hC₀ hC₁ hStep ht₁
  let y₀ : EuclideanSpace ℝ (Fin d) := (√(1 - τt))⁻¹ • x
  have hy₀ : √(1 - τt) • y₀ = x := by
    dsimp only [y₀]; rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr h1τt).ne', one_smul]
  have hresc := det_fderiv_rescaled_probFlow_eq P₀ hτt hτm y₀
  rw [hy₀] at hresc
  have hfd_resc : fderiv ℝ (fun y ↦ (√(1 - τm))⁻¹ • probFlow P₀ τt τm (√(1 - τt) • y)) y₀ =
      √a • fderiv ℝ (probFlow P₀ τt τm) x := by
    have hdiff := ((contDiff_probFlow P₀ hτt hτm).differentiable (by simp)
      (√(1 - τt) • y₀)).hasFDerivAt
    have hcomp := (hdiff.comp y₀ ((hasFDerivAt_id y₀).const_smul (√(1 - τt)))).const_smul
      (√(1 - τm))⁻¹
    rw [hy₀] at hcomp
    have hfd_eq : fderiv ℝ (fun y ↦ (√(1 - τm))⁻¹ • probFlow P₀ τt τm (√(1 - τt) • y)) y₀ =
        ((√(1 - τm))⁻¹ • fderiv ℝ (probFlow P₀ τt τm) x) ∘L
          (√(1 - τt) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := hcomp.fderiv
    rw [hfd_eq, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul]
    congr 1
    rw [show 1 - τm = (1 - τt) / a from h1τm_eq, Real.sqrt_div h1τt.le, inv_div,
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr h1τt).ne']
  rw [hfd_resc, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    finrank_euclideanSpace_fin] at hresc
  have hint_eq : ∫ r in τt..τm, -(1 / 2) * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (tildeJ P₀ r (probFlow P₀ τt r x)) =
      (1 / 2) * ∫ r in τm..τt, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (tildeJ P₀ r (probFlow P₀ τt r x)) := by
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_const_mul]; ring
  rw [hint_eq] at hresc
  have hmul := congrArg (fun z ↦ (√a)⁻¹ ^ d * z) hresc
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (Real.sqrt_pos.mpr ha_pos).ne', one_pow,
    one_mul] at hmul
  exact hmul

private lemma abs_integral_trace_sub_le {C₀ C₁ C₂ : ℝ} (hC₀ : 1 ≤ C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hC₂ : 1 ≤ C₂) :
    ∃ C_B2 > 0, ∀ {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
      {t : ℕ} {x : EuclideanSpace ℝ (Fin d)},
      1 ≤ d → 2 ≤ T → 2 ≤ t → t ≤ T →
      2 * C₁ * Real.log T / T ≤ (32 * (2 * C₁ + 21))⁻¹ →
      -Real.log (tildeDensity P₀ (tau T C₀ C₁ t) x) ≤ C₂ * d * Real.log T →
      |(1 / 2) * ∫ r in tauMid T C₀ C₁ t..tau T C₀ C₁ t,
        (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (tildeJ P₀ (tau T C₀ C₁ t) x) -
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (tildeJ P₀ r (probFlow P₀ (tau T C₀ C₁ t) r x)))| ≤
        C_B2 * ((1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t) ^ 2 := by
  have hC₀_pos : 0 < C₀ := by linarith
  obtain ⟨Ctr, hCtr_pos, htr_bd⟩ := abs_traceTildeJDeriv_le (c := 2 * C₁ + 2) (by linarith)
  refine ⟨2 * Ctr * (4 * C₂) ^ 2, by positivity,
    fun {d T} P₀ _ {t} {x} hd hT ht₁ ht₂ hStep_sm hx ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  have hStep : C₁ * Real.log T / T ≤ 1 / 2 := by
    have hinv : (32 * (2 * C₁ + 21))⁻¹ ≤ 1 / 2 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_le_inv₀ (by linarith) (by norm_num)]
      linarith
    have hStep2 : 2 * (C₁ * Real.log T / T) ≤ (32 * (2 * C₁ + 21))⁻¹ := by
      rw [← show 2 * C₁ * Real.log T / T = 2 * (C₁ * Real.log T / T) by ring]
      exact hStep_sm
    linarith [hStep2.trans hinv]
  set τt := tau T C₀ C₁ t; set τm := tauMid T C₀ C₁ t; set a := alpha T C₀ C₁ t
  obtain ⟨hτt, hτm_lt, hτm_half, hτm⟩ := midpoint_tau_bounds hT hC₀_pos hC₁ hStep ht₁ ht₂
  have hτt_pos : 0 < τt := hτt.1
  have h1τt : 0 < 1 - τt := sub_pos.mpr hτt.2
  have hτp_lt : tauPrev T C₀ C₁ t < τm := tauPrev_lt_tauMid hT hC₀_pos hC₁ hStep ht₁ ht₂
  have hτm_lb : (T : ℝ) ^ (-(2 * C₁ + 2)) ≤ τm := tauMid_rpow_lb hT hC₀ hC₁ hStep ht₁
  have hlog_pos : 0 < Real.log T := by linarith [log_ge_half hT]
  obtain ⟨_, _, hdiff_le⟩ := schedule_midpoint_identities hT hC₀_pos hC₁ hStep ht₁
  set M_tr : ℝ := Ctr * (4 * C₂ * d * Real.log T / (τt * (1 - τt))) ^ 2
  have hM_tr_nn : 0 ≤ M_tr := by dsimp only [M_tr]; positivity
  have htr_diff : ∀ r ∈ Set.Icc τm τt,
      |LinearMap.trace ℝ E (tildeJ P₀ τt x) -
        LinearMap.trace ℝ E (tildeJ P₀ r (probFlow P₀ τt r x))| ≤ M_tr * (τt - τm) := by
    intro r hr
    by_cases hrt : r = τt
    · rw [hrt, probFlow_init P₀ hτt.2, sub_self, abs_zero]
      exact mul_nonneg hM_tr_nn (sub_nonneg.mpr hτm_lt.le)
    have hr_lt : r < τt := lt_of_le_of_ne hr.2 hrt
    let f : ℝ → ℝ := fun s ↦ LinearMap.trace ℝ E (tildeJ P₀ s (probFlow P₀ τt s x))
    have hf_d : ∀ s ∈ Set.Icc r τt,
        HasDerivAt f (traceTildeJDeriv P₀ s (probFlow P₀ τt s x)) s :=
      fun s hs ↦ hasDerivAt_trace_tildeJ_flow P₀ hτt
        ⟨lt_of_lt_of_le hτm.1 (hr.1.trans hs.1), lt_of_le_of_lt hs.2 hτt.2⟩ x
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f
      (fun s ↦ traceTildeJDeriv P₀ s (probFlow P₀ τt s x)) hr_lt
      (fun s hs ↦ (hf_d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hf_d s ⟨hs.1.le, hs.2.le⟩)
    have hξ_icc : ξ ∈ Set.Icc τm τt := ⟨hr.1.trans hξ_mem.1.le, hξ_mem.2.le⟩
    have hξ_ioo : ξ ∈ Set.Ioo 0 1 :=
      ⟨lt_of_lt_of_le hτm.1 hξ_icc.1, lt_of_le_of_lt hξ_icc.2 hτt.2⟩
    have hξ_dens := neg_log_tildeDensity_probFlow_schedule_le P₀ hd hT hC₀ hC₁ hStep_sm hC₂ ht₁
      ht₂ hx ⟨hτp_lt.le.trans hξ_icc.1, hξ_icc.2⟩
    have hξ_bd := htr_bd P₀ hd hT (by linarith) hξ_ioo (hτm_lb.trans hξ_icc.1) hξ_dens
    have hξ_prod : τt * (1 - τt) / 2 ≤ ξ * (1 - ξ) := by
      have : τt / 2 ≤ ξ := by linarith [hτm_half, hξ_icc.1]
      have : 1 - τt ≤ 1 - ξ := by linarith [hξ_icc.2]
      nlinarith [hτt.1, h1τt]
    have hξ_le : |traceTildeJDeriv P₀ ξ (probFlow P₀ τt ξ x)| ≤ M_tr := by
      have hfrac : 2 * C₂ * d * Real.log T / (ξ * (1 - ξ)) ≤
          4 * C₂ * d * Real.log T / (τt * (1 - τt)) := by
        calc 2 * C₂ * d * Real.log T / (ξ * (1 - ξ))
            ≤ 2 * C₂ * d * Real.log T / (τt * (1 - τt) / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hξ_prod
          _ = 4 * C₂ * d * Real.log T / (τt * (1 - τt)) := by
              field_simp [hτt.1.ne', h1τt.ne']; ring
      exact hξ_bd.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by have := hξ_ioo.1; have := sub_pos.mpr hξ_ioo.2; positivity) hfrac 2)
        hCtr_pos.le)
    have hsub_eq : f τt - f r = traceTildeJDeriv P₀ ξ (probFlow P₀ τt ξ x) * (τt - r) :=
      ((eq_div_iff (sub_pos.mpr hr_lt).ne').mp hξ_eq).symm
    have hf_τt : f τt = LinearMap.trace ℝ E (tildeJ P₀ τt x) := by
      dsimp only [f]; rw [probFlow_init P₀ hτt.2]
    rw [← hf_τt]
    change |f τt - f r| ≤ M_tr * (τt - τm)
    rw [hsub_eq, abs_mul, abs_of_pos (sub_pos.mpr hr_lt)]
    exact mul_le_mul hξ_le (by linarith [hr.1]) (sub_nonneg.mpr hr_lt.le) hM_tr_nn
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2 : ℝ) * |∫ r in τm..τt, (LinearMap.trace ℝ E (tildeJ P₀ τt x) -
        LinearMap.trace ℝ E (tildeJ P₀ r (probFlow P₀ τt r x)))|
      ≤ (1 / 2 : ℝ) * (M_tr * (τt - τm) * |τt - τm|) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
        rw [Set.uIoc_of_le hτm_lt.le] at hr
        rw [Real.norm_eq_abs]
        exact htr_diff r ⟨hr.1.le, hr.2⟩
    _ = (1 / 2) * M_tr * (τt - τm) ^ 2 := by rw [abs_of_pos (sub_pos.mpr hτm_lt)]; ring
    _ ≤ (1 / 2) * M_tr * (2 * (1 - τt) * (1 - a)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hτm_lt.le) hdiff_le 2)
          (by positivity)
    _ = 2 * Ctr * (4 * C₂) ^ 2 * ((1 - a) * (d : ℝ) * Real.log T / τt) ^ 2 := by
        dsimp only [M_tr]; field_simp [hτt.1.ne', h1τt.ne']

open scoped Matrix.Norms.Frobenius in
private lemma abs_log_det_yStarMid_sub_probFlow_le {C₀ C₁ C₂ : ℝ} (hC₀ : 1 ≤ C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hC₂ : 1 ≤ C₂) :
    ∃ (c_sm C_B : ℝ), 0 < c_sm ∧ 0 < C_B ∧
      ∀ {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
        {t : ℕ} {x : EuclideanSpace ℝ (Fin d)},
        1 ≤ d → 2 ≤ T → 2 ≤ t → t ≤ T →
        C₁ * Real.log T / T ≤ 1 / 4 →
        (1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t ≤ c_sm →
        -Real.log (tildeDensity P₀ (tau T C₀ C₁ t) x) ≤ C₂ * d * Real.log T →
        0 < LinearMap.det (fderiv ℝ (yStarMid P₀ T C₀ C₁ t) x :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ∧
        |Real.log (LinearMap.det (fderiv ℝ (yStarMid P₀ T C₀ C₁ t) x :
            EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) -
          Real.log (LinearMap.det (fderiv ℝ
            (probFlow P₀ (tau T C₀ C₁ t) (tauMid T C₀ C₁ t)) x :
            EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))| ≤
          C_B * ((1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t) ^ 2 := by
  have hC₀_pos : 0 < C₀ := by linarith
  have hC₁_pos : 0 < C₁ := by linarith
  obtain ⟨C_B2, hCB2_pos, hB2_bd⟩ := abs_integral_trace_sub_le hC₀ hC₁ hC₂
  set c₁ := 2 * C₁ + 1
  have hc₁_nn : 0 ≤ c₁ := by dsimp only [c₁]; linarith
  set K_frob : ℝ := (2 * c₁ + 32) * C₂
  have hKf_pos : 0 < K_frob := by dsimp only [K_frob]; positivity
  set c_sm : ℝ := min (256 * (2 * C₁ + 21))⁻¹ (2 * K_frob)⁻¹
  refine ⟨c_sm, 2 * K_frob ^ 2 + C_B2, by dsimp only [c_sm]; positivity, by positivity,
    fun {d T} P₀ _ {t} {x} hd hT ht₁ ht₂ hStep4 hδ_sm hx ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  have hStep : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  set τt := tau T C₀ C₁ t; set τm := tauMid T C₀ C₁ t; set a := alpha T C₀ C₁ t
  set δs := (1 - a) * (d : ℝ) * Real.log T / τt; set δ := (τt - τm) / 2
  have hStep_sm : 2 * C₁ * Real.log T / T ≤ (32 * (2 * C₁ + 21))⁻¹ := by
    have h4 := step_le_of_delta_step hd hT hC₀ hC₁ hStep4 ht₁ ht₂
    have hsm1 : δs ≤ (256 * (2 * C₁ + 21))⁻¹ := hδ_sm.trans (min_le_left _ _)
    calc 2 * C₁ * Real.log T / T = 2 * (C₁ * Real.log T / T) := by ring
      _ ≤ 8 * (256 * (2 * C₁ + 21))⁻¹ := by linarith
      _ = (32 * (2 * C₁ + 21))⁻¹ := by
          field_simp [(by linarith : (0 : ℝ) < 2 * C₁ + 21).ne']; ring
  have ha_half : 1 / 2 < a := alpha_gt_half hT hC₀_pos hC₁ hStep t
  have ha_pos : 0 < a := by linarith
  have hτt : τt ∈ Set.Ioo 0 1 :=
    ⟨tau_pos hT hC₀_pos hC₁ hStep t, tau_lt_one hT hC₀_pos hC₁ hStep t⟩
  have hτm_lt : τm < τt := tauMid_lt_tau hT hC₀_pos hC₁ hStep ht₁ ht₂
  have hτm : τm ∈ Set.Ioo 0 1 :=
    ⟨by linarith [hτt.1, tauMid_ge_half_tau hT hC₀_pos hC₁ hStep ht₁], hτm_lt.trans hτt.2⟩
  have h1τt : 0 < 1 - τt := sub_pos.mpr hτt.2
  have hτt_lb : (T : ℝ) ^ (-c₁) ≤ τt := tau_rpow_lb hT hC₀ hC₁ hStep t
  obtain ⟨_, hdiff_eq, hdiff_le⟩ := schedule_midpoint_identities hT hC₀_pos hC₁ hStep ht₁
  have hδ_eq : δ = (1 - a) * (1 - τt) / (2 * a) := by
    dsimp only [δ]; rw [show τt - τm = (1 - τt) * (1 - a) / a from hdiff_eq]; ring
  have hδ_nn : 0 ≤ δ := by dsimp only [δ]; linarith
  have hδ_le : δ ≤ (1 - a) * (1 - τt) := by dsimp only [δ]; linarith
  let M : Matrix (Fin d) (Fin d) ℝ :=
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (tildeJ P₀ τt x)
  have hM_frob : ‖M‖ ≤ K_frob * (d * Real.log T) / (τt * (1 - τt)) := by
    simpa only [K_frob, mul_assoc] using
      frobenius_tildeJ_le_of_neg_log_density P₀ hd hT hc₁_nn hC₂ hτt hτt_lb hx
  have hδM_le : δ * ‖M‖ ≤ K_frob * δs := by
    have h1a_nn : 0 ≤ 1 - a := sub_nonneg.mpr (alpha_le_one hT hC₀_pos hC₁ hStep t)
    calc δ * ‖M‖ ≤ ((1 - a) * (1 - τt)) * (K_frob * (d * Real.log T) / (τt * (1 - τt))) :=
          mul_le_mul hδ_le hM_frob (norm_nonneg M) (by positivity)
      _ = K_frob * δs := by dsimp only [δs]; field_simp [hτt.1.ne', h1τt.ne']
  have hδM_half : δ * ‖M‖ ≤ 1 / 2 := by
    calc δ * ‖M‖ ≤ K_frob * (2 * K_frob)⁻¹ :=
          hδM_le.trans (mul_le_mul_of_nonneg_left (hδ_sm.trans (min_le_right _ _)) hKf_pos.le)
      _ = 1 / 2 := by field_simp [hKf_pos.ne']
  obtain ⟨hdetM_pos, hB1⟩ :=
    log_det_one_add_smul_sub_trace_le (isHermitian_tildeJ_mat P₀ hτt x) hδ_nn hδM_half
  have hfd_psi : fderiv ℝ (yStarMid P₀ T C₀ C₁ t) x =
      (√a)⁻¹ • Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 + δ • M) := by
    have hfd : HasFDerivAt (yStarMid P₀ T C₀ C₁ t)
        ((√a)⁻¹ • (ContinuousLinearMap.id ℝ E +
          ((1 - a) / (2 * a)) • tildeJacobian P₀ τt x)) x := by
      have h1 := ((hasFDerivAt_id x).add
        (((contDiff_tildeScore P₀ hτt).differentiable (by simp) x).hasFDerivAt.const_smul
          ((1 - a) / (2 * a)))).const_smul (√a)⁻¹
      rw [← tildeJacobian_def] at h1
      exact h1.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ yStarMid_def P₀ T C₀ C₁ t y)
    rw [hfd.fderiv]; congr 1
    rw [map_add, map_one, map_smul, StarAlgEquiv.apply_symm_apply, tildeJ_def, smul_smul, hδ_eq]
    congr 1; congr 1; field_simp [h1τt.ne', ha_pos.ne']
  have hdet_psi : LinearMap.det (fderiv ℝ (yStarMid P₀ T C₀ C₁ t) x : E →ₗ[ℝ] E) =
      (√a)⁻¹ ^ d * (1 + δ • M).det := by
    rw [hfd_psi, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
      finrank_euclideanSpace_fin]
    congr 1; exact Matrix.det_toEuclideanCLM (𝕜 := ℝ) (1 + δ • M)
  have hdet_phi := det_fderiv_probFlow_mid_eq P₀ hT hC₀_pos hC₁ hStep ht₁ ht₂ x
  have hsa_pos : 0 < (√a)⁻¹ ^ d := pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr ha_pos)) d
  have htr_c : ContinuousOn (fun r ↦ LinearMap.trace ℝ E
      (tildeJ P₀ r (probFlow P₀ τt r x))) (Set.uIcc τm τt) := by
    let bE := EuclideanSpace.basisFun (Fin d) ℝ
    have htr_cont : Continuous fun T : E →L[ℝ] E ↦ LinearMap.trace ℝ E (T : E →ₗ[ℝ] E) := by
      rw [show (fun T : E →L[ℝ] E ↦ LinearMap.trace ℝ E (T : E →ₗ[ℝ] E)) =
        fun T ↦ ∑ i : Fin d, ⟪bE i, T (bE i)⟫ from funext fun T ↦
          LinearMap.trace_eq_sum_inner (T : E →ₗ[ℝ] E) bE]; fun_prop
    exact htr_cont.comp_continuousOn ((continuousOn_tildeJ_probFlow P₀ hτt x).mono
      (by rw [Set.uIcc_of_le hτm_lt.le]
          exact fun r hr ↦ ⟨lt_of_lt_of_le hτm.1 hr.1, lt_of_le_of_lt hr.2 hτt.2⟩))
  have hlog_sub : Real.log (LinearMap.det (fderiv ℝ (yStarMid P₀ T C₀ C₁ t) x : E →ₗ[ℝ] E)) -
      Real.log (LinearMap.det (fderiv ℝ (probFlow P₀ τt τm) x : E →ₗ[ℝ] E)) =
      (Real.log (1 + δ • M).det - δ * M.trace) +
      (1 / 2) * ∫ r in τm..τt, (LinearMap.trace ℝ E (tildeJ P₀ τt x) -
        LinearMap.trace ℝ E (tildeJ P₀ r (probFlow P₀ τt r x))) := by
    rw [hdet_psi, hdet_phi, Real.log_mul hsa_pos.ne' hdetM_pos.ne',
      Real.log_mul hsa_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
      intervalIntegral.integral_sub intervalIntegrable_const htr_c.intervalIntegrable,
      intervalIntegral.integral_const, smul_eq_mul, trace_tildeJ_mat_eq P₀ τt x]
    dsimp only [δ]; ring
  have hB1_le : |Real.log (1 + δ • M).det - δ * M.trace| ≤ 2 * K_frob ^ 2 * δs ^ 2 := by
    calc |Real.log (1 + δ • M).det - δ * M.trace| ≤ 2 * (δ * ‖M‖) ^ 2 := by
          linarith [show 2 * δ ^ 2 * ‖M‖ ^ 2 = 2 * (δ * ‖M‖) ^ 2 by ring]
      _ ≤ 2 * (K_frob * δs) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hδ_nn (norm_nonneg M)) hδM_le 2)
            (by norm_num)
      _ = 2 * K_frob ^ 2 * δs ^ 2 := by ring
  refine ⟨by rw [hdet_psi]; exact mul_pos hsa_pos hdetM_pos, ?_⟩
  rw [hlog_sub]
  exact (abs_add_le _ _).trans ((add_le_add hB1_le (hB2_bd P₀ hd hT ht₁ ht₂ hStep_sm hx)).trans_eq
    (by ring))

end PointwiseBounds

/-! ### 2. Main one-step deterministic midpoint TV bound -/

section MainBound

/-- One-step deterministic midpoint total-variation bound comparing the pushforward of
`tildeLaw P₀ (tau T C₀ C₁ t)` under `yStarMid P₀ T C₀ C₁ t` against
`tildeLaw P₀ (tauMid T C₀ C₁ t)` (`[li2024sharp, Lemma 4]`). -/
theorem probTvDist_yStarMid_le
    {C₀ C₁ C_R : ℝ} (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) (hC_R : 0 ≤ C_R) :
    ∃ C > 0, ∀ (d T : ℕ) (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
      {t : ℕ},
      2 ≤ T → 2 ≤ t → t ≤ T →
      C₁ * Real.log T / T ≤ 1 / 4 →
      MomentAssumption P₀ T C_R →
      probTvDist
        ((tildeLaw P₀ (tau T C₀ C₁ t)).map (yStarMid P₀ T C₀ C₁ t))
        (tildeLaw P₀ (tauMid T C₀ C₁ t)) ≤
        C * ((1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 2 := by
  have hC₀_pos : 0 < C₀ := by linarith
  have hC₁_pos : 0 < C₁ := by linarith
  set c_R : ℝ := (C_R + 20) / 4; set C₃ : ℝ := 10; set C₂ : ℝ := 2 * c_R + 2 * C₃ + 30
  have hc_R_nn : 0 ≤ c_R := by dsimp only [c_R]; linarith
  have hc_R_ge : C_R + 20 ≤ 4 * c_R := by dsimp only [c_R]; linarith
  have hC₂_ge1 : 1 ≤ C₂ := by dsimp only [C₂, C₃, c_R]; linarith
  obtain ⟨cA, C_A, hcA_pos, hCA_pos, hA_bd⟩ :=
    abs_log_density_yStarMid_sub_probFlow_le hC₀ hC₁ hC₂_ge1
  obtain ⟨cB, C_B, hcB_pos, hCB_pos, hB_bd⟩ := abs_log_det_yStarMid_sub_probFlow_le hC₀ hC₁ hC₂_ge1
  set c_inj1 : ℝ := (8 * √2 * (√(2 * (2 * C₁ + 1) + 6) + 2 * √8) ^ 2)⁻¹
  set c_inj2 : ℝ := (4 * (2 * (2 * C₁ + 1) + 32) * C₂)⁻¹
  set c_small : ℝ := min (min cA cB) (min c_inj1 c_inj2)
  have hc_small_pos : 0 < c_small := by dsimp only [c_small, c_inj1, c_inj2]; positivity
  set C : ℝ := max (c_small⁻¹ ^ 2) (12 + C_A + C_B)
  refine ⟨C, by dsimp only [C]; positivity, fun d T P₀ _ {t} hT ht₁ ht₂ hStep4 hMom ↦ ?_⟩
  let E_sp := EuclideanSpace ℝ (Fin d)
  have hStep : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  set τt := tau T C₀ C₁ t; set τm := tauMid T C₀ C₁ t; set a := alpha T C₀ C₁ t
  set δs := (1 - a) * (d : ℝ) * Real.log T / τt
  rw [(tau_def T C₀ C₁ t).symm]
  have hτt : τt ∈ Set.Ioo 0 1 :=
    ⟨tau_pos hT hC₀_pos hC₁ hStep t, tau_lt_one hT hC₀_pos hC₁ hStep t⟩
  have hτm_lt : τm < τt := tauMid_lt_tau hT hC₀_pos hC₁ hStep ht₁ ht₂
  have hτm : τm ∈ Set.Ioo 0 1 :=
    ⟨by linarith [hτt.1, tauMid_ge_half_tau hT hC₀_pos hC₁ hStep ht₁], hτm_lt.trans hτt.2⟩
  have hψ_diff : Differentiable ℝ (yStarMid P₀ T C₀ C₁ t) := fun x ↦ by
    have h := ((differentiableAt_id).add (((contDiff_tildeScore P₀ hτt).differentiable
      (by simp) x).const_smul ((1 - a) / (2 * a)))).const_smul (√a)⁻¹
    exact h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ yStarMid_def P₀ T C₀ C₁ t y)
  have hμ_prob : IsProbabilityMeasure ((tildeLaw P₀ τt).map (yStarMid P₀ T C₀ C₁ t)) :=
    ⟨by rw [Measure.map_apply hψ_diff.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hEq : (tildeLaw P₀ τt).map (yStarMid P₀ T C₀ C₁ t) = tildeLaw P₀ τm := by
      ext s _
      by_cases hs : s.Nonempty
      · have hs_u : s = Set.univ := Set.eq_univ_of_forall fun y ↦ by
          rcases hs with ⟨z, hz⟩; rwa [Subsingleton.elim y z]
        rw [hs_u, measure_univ, measure_univ]
      · rw [Set.not_nonempty_iff_eq_empty.mp hs, measure_empty, measure_empty]
    rw [hEq, probTvDist_self]; positivity
  by_cases hbig : c_small ≤ δs
  · calc probTvDist ((tildeLaw P₀ τt).map (yStarMid P₀ T C₀ C₁ t)) (tildeLaw P₀ τm)
        ≤ 1 := probTvDist_le_one _ _
      _ = c_small⁻¹ ^ 2 * c_small ^ 2 := by field_simp [hc_small_pos.ne']
      _ ≤ c_small⁻¹ ^ 2 * δs ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc_small_pos.le hbig 2) (sq_nonneg _)
      _ ≤ C * δs ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  push Not at hbig
  have hδ_le : δs ≤ c_small := hbig.le
  let E := typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t
  have hψ_inj : Set.InjOn (yStarMid P₀ T C₀ C₁ t) E :=
    yStarMid_injOn_of_small P₀ hd hT hC₀ hC₁ hC₂_ge1 hStep4
      (hδ_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hδ_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  let ε : ℝ := (C_A + C_B) * δs ^ 2
  have hratio : ∀ x ∈ E, (1 - ε) * tildeDensity P₀ τt x ≤
      tildeDensity P₀ τm (yStarMid P₀ T C₀ C₁ t x) *
        |LinearMap.det (fderiv ℝ (yStarMid P₀ T C₀ C₁ t) x : E_sp →ₗ[ℝ] E_sp)| := by
    intro x hx
    have hx_d := ((mem_typicalSet_iff P₀ T C₀ C₁ C₂ C₃ c_R t x).mp hx).1
    have hA := hA_bd P₀ hd hT ht₁ ht₂ hStep4
      (hδ_le.trans ((min_le_left _ _).trans (min_le_left _ _))) hx_d
    obtain ⟨hdet_psi_pos, hB⟩ := hB_bd P₀ hd hT ht₁ ht₂ hStep4
      (hδ_le.trans ((min_le_left _ _).trans (min_le_right _ _))) hx_d
    have hdet_phi_pos := det_fderiv_probFlow_pos P₀ hτt hτm x
    have hcov := tildeDensity_comp_probFlow_mul_abs_det P₀ hτt hτm x
    rw [abs_of_pos hdet_phi_pos] at hcov
    have hp_t := tildeDensity_pos P₀ hτt x
    have hp_phi := tildeDensity_pos P₀ hτm (probFlow P₀ τt τm x)
    have hp_psi := tildeDensity_pos P₀ hτm (yStarMid P₀ T C₀ C₁ t x)
    have hlog_ge : -ε ≤ Real.log (tildeDensity P₀ τm (yStarMid P₀ T C₀ C₁ t x) *
        LinearMap.det (fderiv ℝ (yStarMid P₀ T C₀ C₁ t) x : E_sp →ₗ[ℝ] E_sp)) -
        Real.log (tildeDensity P₀ τt x) := by
      rw [← hcov, Real.log_mul hp_psi.ne' hdet_psi_pos.ne',
        Real.log_mul hp_phi.ne' hdet_phi_pos.ne']
      dsimp only [ε]; linarith [(abs_le.mp hA).1, (abs_le.mp hB).1]
    have hexp_ge : 1 - ε ≤ tildeDensity P₀ τm (yStarMid P₀ T C₀ C₁ t x) *
        LinearMap.det (fderiv ℝ (yStarMid P₀ T C₀ C₁ t) x : E_sp →ₗ[ℝ] E_sp) /
        tildeDensity P₀ τt x := by
      calc 1 - ε = -ε + 1 := by ring
        _ ≤ Real.exp (-ε) := Real.add_one_le_exp (-ε)
        _ ≤ Real.exp (Real.log (tildeDensity P₀ τm (yStarMid P₀ T C₀ C₁ t x) *
              LinearMap.det (fderiv ℝ (yStarMid P₀ T C₀ C₁ t) x : E_sp →ₗ[ℝ] E_sp)) -
              Real.log (tildeDensity P₀ τt x)) := Real.exp_le_exp.mpr hlog_ge
        _ = tildeDensity P₀ τm (yStarMid P₀ T C₀ C₁ t x) *
              LinearMap.det (fderiv ℝ (yStarMid P₀ T C₀ C₁ t) x : E_sp →ₗ[ℝ] E_sp) /
              tildeDensity P₀ τt x := by
            rw [Real.exp_sub, Real.exp_log (mul_pos hp_psi hdet_psi_pos), Real.exp_log hp_t]
    rw [abs_of_pos hdet_psi_pos]
    exact (le_div_iff₀ hp_t).mp hexp_ge
  have htv := probTvDist_map_le_of_density_ratio P₀ hτt hτm (by dsimp only [ε]; positivity)
    hψ_diff (measurableSet_typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t) hψ_inj hratio
  have htail_real : (tildeLaw P₀ τt).real Eᶜ ≤ 3 * (T : ℝ) ^ (-(20 : ℝ)) := by
    have htail_enn := tildeLaw_not_mem_typicalSet_le P₀ hd hT hC₀ hC₁ hStep hMom hc_R_nn hc_R_ge
      (le_refl C₃) (le_refl C₂) t
    have hfin : (3 : ℝ≥0∞) * ENNReal.ofReal ((T : ℝ) ^ (-(20 : ℝ))) ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
    rw [Measure.real]
    exact (ENNReal.toReal_mono hfin htail_enn).trans_eq <| by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (Nat.cast_nonneg T) _)]
  have htail_δ : 3 * (T : ℝ) ^ (-(20 : ℝ)) ≤ 12 * δs ^ 2 := by
    have hT_pos : (0 : ℝ) < T := by positivity
    have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
    have hinv_le : (T : ℝ)⁻¹ ≤ 2 * δs := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hlog : 1 / 2 ≤ Real.log T := log_ge_half hT
      have h1_le : (1 : ℝ) ≤ 2 * (d : ℝ) * Real.log T := by nlinarith
      calc (T : ℝ)⁻¹ ≤ (1 - a) / τt := one_sub_alpha_div_tau_ge_inv_T hT hC₀ hC₁ hStep ht₁ ht₂
        _ ≤ ((1 - a) / τt) * (2 * (d : ℝ) * Real.log T) := by
            conv_lhs => rw [← mul_one ((1 - a) / τt)]
            exact mul_le_mul_of_nonneg_left h1_le (div_nonneg (sub_nonneg.mpr
              (alpha_le_one hT hC₀_pos hC₁ hStep t)) hτt.1.le)
        _ = 2 * δs := by dsimp only [δs]; ring
    have hrpow_le : (T : ℝ) ^ (-(20 : ℝ)) ≤ ((T : ℝ)⁻¹) ^ 2 :=
      (Real.rpow_le_rpow_of_exponent_le hT_ge1
        (by norm_num : -(20 : ℝ) ≤ -(2 : ℝ))).trans_eq <| by
        rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hT_pos.le,
          Real.rpow_natCast, inv_pow]
    calc 3 * (T : ℝ) ^ (-(20 : ℝ)) ≤ 3 * (2 * δs) ^ 2 :=
          mul_le_mul_of_nonneg_left (hrpow_le.trans
            (pow_le_pow_left₀ (inv_nonneg.mpr hT_pos.le) hinv_le 2)) (by norm_num)
      _ = 12 * δs ^ 2 := by ring
  calc probTvDist ((tildeLaw P₀ τt).map (yStarMid P₀ T C₀ C₁ t)) (tildeLaw P₀ τm)
      ≤ (12 + C_A + C_B) * δs ^ 2 := by linarith
    _ ≤ C * δs ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end MainBound

end

end Papers.arxiv_2410_23285
