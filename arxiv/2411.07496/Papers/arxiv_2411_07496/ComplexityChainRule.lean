module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "ADMM for Structured
   Fractional Minimization", arXiv:2411.07496, https://arxiv.org/abs/2411.07496. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07496.IterateBounds

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Papers.arxiv_2411_07496.MajorizationAndTrajectories

/-!
# Stepwise Criticality Residual Chain Rule for `FADMM` (`arXiv:2411.07496v2`)

Exact square-root limiting subdifferential chain rule, first-order optimality conditions for the
`x`-subproblem of `FADMM-D` and `FADMM-Q`, and stepwise criticality residual bounds
`Γ_1^t, Γ_2^t, Γ_3^t` used in the iteration-complexity proof of Ganzhao Yuan,
*ADMM for Structured Fractional Minimization* (`arXiv:2411.07496v2`).

## Main declarations

* `realSubdiff_sqrt_of_lipschitz`: square-root limiting subdifferential chain rule on arbitrary
  real inner product spaces without finite-dimensionality.
* `innerLimitingSubdiff_neg_grad_of_isMinOn_majObjD`,
  `innerLimitingSubdiff_neg_grad_of_isMinOn_majObjQ`: `x`-subproblem optimality for `δ`.
* `gamma1`, `gamma2`, `gamma3`, `denomQuotErrorConst`, `complexityInvConst`,
  `complexityStepConstD`, `complexityStepConstQ`: residuals and explicit `t`-independent constants.
* `critResidual_le_gamma1_add_gamma2_add_gamma3`, `critResidual_bound_FADMMD`,
  `critResidual_bound_FADMMQ`, `penaltySeq_zero_mul_norm_feasibility_le`,
  `penaltySeq_pred_mul_norm_feasibility_le_stepNormResidual`: stepwise residual bounds and
  feasibility terms for telescoping over `t = 1` and `2 ≤ t`.

## Source correspondence

Read against `main.tex` (`arXiv:2411.07496v2`):
* `main.tex:671–689`.
* `main.tex:1965–2023`.
* `main.tex:2038–2092`.
-/

public section
noncomputable section
namespace Papers.arxiv_2411_07496

open Filter Set Topology
open scoped ENNReal NNReal Pointwise InnerProductSpace Gradient

private lemma continuous_of_lipschitz_ccr {E : Type*} [NormedAddCommGroup E] {φ : E → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hlip : ∀ x y : E, |φ x - φ y| ≤ C * ‖x - y‖) : Continuous φ :=
  (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y ↦ by
    rw [Real.coe_toNNReal C hC, Real.dist_eq, dist_eq_norm]; exact hlip x y).continuous

/-! ### Square-Root Limiting Subdifferential Chain Rule (`main.tex:2053`) -/

section SqrtChainRule

private lemma smul_mem_frechetSubdiff_of_sqrt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {d : X → ℝ} {C_d : ℝ} (hCd : 0 ≤ C_d)
    (hd_lip : ∀ x x' : X, |d x - d x'| ≤ C_d * ‖x - x'‖) {u : X} (hu : 0 < d u)
    {ξ : X →L[ℝ] ℝ}
    (hξ : ξ ∈ VariationalAnalysis.frechetSubdiff (fun z ↦ (Real.sqrt (d z) : EReal)) u) :
    (2 * Real.sqrt (d u)) • ξ ∈ VariationalAnalysis.frechetSubdiff (fun z ↦ (d z : EReal)) u := by
  set s : ℝ := Real.sqrt (d u)
  have hs_pos : 0 < s := Real.sqrt_pos.2 hu; have h2s_pos : 0 < 2 * s := by positivity
  rw [VariationalAnalysis.mem_frechetSubdiff_iff] at hξ ⊢
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  have hpos : ∀ᶠ y in 𝓝 u, 0 < d y :=
    (continuous_of_lipschitz_ccr hCd hd_lip).continuousAt.eventually (Ioi_mem_nhds hu)
  refine (hpos.and (hξ.2.2 (ε / (2 * s)) (div_pos hε h2s_pos))).mono fun y ⟨hy_pos, hy_sub⟩ ↦ ?_
  rw [EReal.toReal_coe] at hy_sub
  have h1 := mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.1 hy_sub) h2s_pos.le
  have hmul : 2 * s ^ 2 + 2 * s * ξ (y - u) - ε * ‖y - u‖ ≤ 2 * s * Real.sqrt (d y) := by
    rwa [show 2 * s * (s + ξ (y - u) - ε / (2 * s) * ‖y - u‖) =
      2 * s ^ 2 + 2 * s * ξ (y - u) - ε * ‖y - u‖ by field_simp [hs_pos.ne']] at h1
  have hs2 : s ^ 2 = d u := Real.sq_sqrt hu.le
  rw [EReal.toReal_coe, EReal.coe_le_coe_iff, smul_apply, smul_eq_mul]
  linarith [hs2, Real.sq_sqrt hy_pos.le, sq_nonneg (Real.sqrt (d y) - s),
    show 2 * s * (Real.sqrt (d y) - s) + (Real.sqrt (d y) - s) ^ 2 =
      Real.sqrt (d y) ^ 2 - s ^ 2 by ring]

private lemma inv_smul_mem_frechetSubdiff_sqrt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {d : X → ℝ} {C_d : ℝ} (hCd : 0 ≤ C_d)
    (hd_lip : ∀ x x' : X, |d x - d x'| ≤ C_d * ‖x - x'‖) {u : X} (hu : 0 < d u)
    {η : X →L[ℝ] ℝ}
    (hη : η ∈ VariationalAnalysis.frechetSubdiff (fun z ↦ (d z : EReal)) u) :
    (1 / (2 * Real.sqrt (d u))) • η ∈
      VariationalAnalysis.frechetSubdiff (fun z ↦ (Real.sqrt (d z) : EReal)) u := by
  set s : ℝ := Real.sqrt (d u)
  have hs_pos : 0 < s := Real.sqrt_pos.2 hu; have h2s_pos : 0 < 2 * s := by positivity
  have h2s3_pos : 0 < 2 * s ^ 3 := by positivity
  rw [VariationalAnalysis.mem_frechetSubdiff_iff] at hη ⊢
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  have hpos : ∀ᶠ y in 𝓝 u, 0 < d y :=
    (continuous_of_lipschitz_ccr hCd hd_lip).continuousAt.eventually (Ioi_mem_nhds hu)
  have hquad_ev : ∀ᶠ y in 𝓝 u, C_d ^ 2 / (2 * s ^ 3) * ‖y - u‖ < ε / 2 :=
    ((by fun_prop : Continuous fun y : X ↦ C_d ^ 2 / (2 * s ^ 3) * ‖y - u‖).continuousAt
      ).eventually (Iio_mem_nhds (by simp [half_pos hε]))
  refine ((hpos.and (hη.2.2 (ε * s) (mul_pos hε hs_pos))).and hquad_ev).mono
    fun y ⟨⟨hy_pos, hy_sub⟩, hq_lt⟩ ↦ ?_
  rw [EReal.toReal_coe] at hy_sub
  have hy_r : d u + η (y - u) - ε * s * ‖y - u‖ ≤ d y := EReal.coe_le_coe_iff.1 hy_sub
  set sy : ℝ := Real.sqrt (d y)
  have hs2 : s ^ 2 = d u := Real.sq_sqrt hu.le; have hsy2 : sy ^ 2 = d y := Real.sq_sqrt hy_pos.le
  have hdiff_id : d y - d u = (sy - s) * (sy + s) := by
    linarith [show (sy - s) * (sy + s) = sy ^ 2 - s ^ 2 by ring]
  have hsy_s : |sy - s| * s ≤ C_d * ‖y - u‖ := by
    calc |sy - s| * s ≤ |sy - s| * (sy + s) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (d y)]) (abs_nonneg _)
      _ = |sy - s| * |sy + s| := by
          rw [abs_of_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg (d y)) hs_pos)]
      _ = |d y - d u| := by rw [← abs_mul, ← hdiff_id]
      _ ≤ C_d * ‖y - u‖ := hd_lip y u
  have hsq1 : (sy - s) ^ 2 * s ^ 2 ≤ (C_d * ‖y - u‖) ^ 2 := by
    simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hs_pos.le) hsy_s 2
  have hsq_le : (sy - s) ^ 2 / (2 * s) ≤ C_d ^ 2 / (2 * s ^ 3) * ‖y - u‖ ^ 2 :=
    (show (sy - s) ^ 2 / (2 * s) = ((sy - s) ^ 2 * s ^ 2) / (2 * s ^ 3) by
      field_simp [hs_pos.ne']).trans_le ((div_le_div_of_nonneg_right hsq1 h2s3_pos.le).trans_eq
        (by ring))
  have hrem : (sy - s) ^ 2 / (2 * s) ≤ (ε / 2) * ‖y - u‖ :=
    hsq_le.trans ((show C_d ^ 2 / (2 * s ^ 3) * ‖y - u‖ ^ 2 =
      (C_d ^ 2 / (2 * s ^ 3) * ‖y - u‖) * ‖y - u‖ by ring).trans_le
      (mul_le_mul_of_nonneg_right hq_lt.le (norm_nonneg _)))
  have hdiv : sy - s = (1 / (2 * s)) * (d y - d u) - (sy - s) ^ 2 / (2 * s) := by
    have hid : 2 * s * (sy - s) = (d y - d u) - (sy - s) ^ 2 := by
      linarith [show (sy - s) * (sy + s) = sy ^ 2 - s ^ 2 by ring]
    field_simp [h2s_pos.ne']; linarith
  have hη_sc : (1 / (2 * s)) * (η (y - u) - ε * s * ‖y - u‖) ≤ (1 / (2 * s)) * (d y - d u) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hε2 : (1 / (2 * s)) * (ε * s * ‖y - u‖) = (ε / 2) * ‖y - u‖ := by field_simp [hs_pos.ne']
  rw [EReal.toReal_coe, EReal.coe_le_coe_iff, smul_apply, smul_eq_mul]
  change s + (1 / (2 * s)) * η (y - u) - ε * ‖y - u‖ ≤ sy; linarith

/-- Exact limiting subdifferential chain rule `∂(√d)(x) = (1 / (2 √(d(x)))) ∂d(x)` at any
`x` with `d(x) > 0` for `C_d`-Lipschitz `d` on any real inner product space (`main.tex:2053`). -/
theorem realSubdiff_sqrt_of_lipschitz {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {d : X → ℝ} {C_d : ℝ} (hCd : 0 ≤ C_d)
    (hd_lip : ∀ x x' : X, |d x - d x'| ≤ C_d * ‖x - x'‖) {x : X} (hx : 0 < d x) :
    realSubdiff (fun z ↦ Real.sqrt (d z)) x = (1 / (2 * Real.sqrt (d x))) • realSubdiff d x := by
  set s : ℝ := Real.sqrt (d x)
  have hs_pos : 0 < s := Real.sqrt_pos.2 hx; have h2s_pos : 0 < 2 * s := by positivity
  have hcont : Continuous d := continuous_of_lipschitz_ccr hCd hd_lip
  ext v; constructor
  · intro hv
    rw [mem_realSubdiff_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff,
      VariationalAnalysis.mem_limitingSubdiff_iff] at hv
    rcases hv with ⟨_, _, u, η, hη, hu, _, hη_lim⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((hcont.continuousAt.tendsto.comp hu).eventually (Ioi_mem_nhds hx))
    have hidx : Tendsto (fun n : ℕ ↦ n + N) atTop atTop := tendsto_add_atTop_nat N
    have hd_lim : Tendsto (fun n ↦ d (u (n + N))) atTop (𝓝 (d x)) :=
      hcont.continuousAt.tendsto.comp (hu.comp hidx)
    refine ⟨(2 * s) • v, ?_, by
      dsimp only; rw [smul_smul, one_div_mul_cancel h2s_pos.ne', one_smul]⟩
    rw [mem_realSubdiff_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff,
      VariationalAnalysis.mem_limitingSubdiff_iff]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun n ↦ u (n + N),
      fun n ↦ (2 * Real.sqrt (d (u (n + N)))) • η (n + N),
      fun n ↦ smul_mem_frechetSubdiff_of_sqrt hCd hd_lip (hN _ (Nat.le_add_left N n)) (hη (n + N)),
      hu.comp hidx, by simpa only [EReal.toReal_coe] using hd_lim, ?_⟩
    rw [map_smul]
    exact (tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hd_lim)).smul
      (hη_lim.comp hidx)
  · rintro ⟨w, hw, rfl⟩
    rw [mem_realSubdiff_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff,
      VariationalAnalysis.mem_limitingSubdiff_iff] at hw ⊢
    rcases hw with ⟨_, _, u, η, hη, hu, _, hη_lim⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((hcont.continuousAt.tendsto.comp hu).eventually (Ioi_mem_nhds hx))
    have hidx : Tendsto (fun n : ℕ ↦ n + N) atTop atTop := tendsto_add_atTop_nat N
    have hsqrt_lim : Tendsto (fun n ↦ Real.sqrt (d (u (n + N)))) atTop (𝓝 s) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (hcont.continuousAt.tendsto.comp (hu.comp hidx))
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun n ↦ u (n + N),
      fun n ↦ (1 / (2 * Real.sqrt (d (u (n + N))))) • η (n + N),
      fun n ↦ inv_smul_mem_frechetSubdiff_sqrt hCd hd_lip (hN _ (Nat.le_add_left N n))
        (hη (n + N)),
      hu.comp hidx, by simpa only [EReal.toReal_coe] using hsqrt_lim, ?_⟩
    rw [map_smul]
    exact (tendsto_const_nhds.div (tendsto_const_nhds.mul hsqrt_lim) h2s_pos.ne').smul
      (hη_lim.comp hidx)

end SqrtChainRule

/-! ### First-Order Subproblem Optimality for `δ` (`eq:opt:dt:x` and `eq:opt:qt:x:opt:condi`) -/

section SubproblemOptimality

private lemma innerLimitingSubdiff_neg_grad_of_isMinOn_quad
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {δ : X → EReal} (hδ_bot : ∀ u : X, δ u ≠ ⊥)
    {v₀ c : ℝ} {x_t g_vec x_next : X} (hx_next : x_next ∈ effDom δ)
    (hmin : IsMinOn (fun u ↦ δ u +
      ((v₀ + ⟪u - x_t, g_vec⟫_ℝ + (c / 2) * ‖u - x_t‖ ^ 2 : ℝ) : EReal)) Set.univ x_next) :
    -(g_vec + c • (x_next - x_t)) ∈ VariationalAnalysis.innerLimitingSubdiff δ x_next := by
  let q : X → ℝ := fun u ↦ v₀ + ⟪u - x_t, g_vec⟫_ℝ + (c / 2) * ‖u - x_t‖ ^ 2
  have h0 : (0 : X →L[ℝ] ℝ) ∈
      VariationalAnalysis.frechetSubdiff (fun u ↦ δ u + (q u : EReal)) x_next :=
    VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
      (EReal.add_ne_bot_iff.2 ⟨hδ_bot x_next, EReal.coe_ne_bot _⟩)
      (EReal.add_lt_top (ne_top_of_mem_effDom hx_next) (EReal.coe_ne_top _)).ne
      (Eventually.of_forall fun u ↦ hmin (Set.mem_univ u))
  have hq1 : HasFDerivAt (fun u ↦ v₀ + ⟪u - x_t, g_vec⟫_ℝ) (innerSL ℝ g_vec) x_next := by
    rw [show (fun u ↦ v₀ + ⟪u - x_t, g_vec⟫_ℝ) =
        fun u ↦ innerSL ℝ g_vec u + (v₀ - ⟪x_t, g_vec⟫_ℝ) by
      ext u; rw [innerSL_apply_apply, inner_sub_left, real_inner_comm u g_vec]; ring]
    exact (innerSL ℝ g_vec).hasFDerivAt.add_const (v₀ - ⟪x_t, g_vec⟫_ℝ)
  have hq2 : HasFDerivAt (fun u ↦ (c / 2) * ‖u - x_t‖ ^ 2)
      (innerSL ℝ (c • (x_next - x_t))) x_next := by
    refine (((hasStrictFDerivAt_norm_sq (x_next - x_t)).hasFDerivAt.comp x_next
      ((hasFDerivAt_id x_next).sub_const x_t)).const_mul (c / 2)).congr_fderiv ?_
    ext dx; simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_smul_left, nsmul_eq_mul,
      smul_eq_mul, Nat.cast_ofNat]; ring
  have hq : HasFDerivAt q (innerSL ℝ (g_vec + c • (x_next - x_t))) x_next := by
    convert hq1.add hq2 using 1; ext dx; simp [innerSL_apply_apply]
  have hfr : -(g_vec + c • (x_next - x_t)) ∈ VariationalAnalysis.innerFrechetSubdiff δ x_next := by
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, map_neg]
    simpa only [zero_sub] using
      (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hq).1 h0
  exact VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff δ x_next hfr

/-- First-order optimality condition for the `x`-subproblem of `FADMM-D`.
-/
theorem innerLimitingSubdiff_neg_grad_of_isMinOn_majObjD
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y} {d : X → ℝ}
    {L_f W_d θ : ℝ} {y_t z_t : Y} {β_t lam_t : ℝ} {x_t ξ_g ξ_d x_next : X}
    (hδ_bot : ∀ u : X, δ u ≠ ⊥) (hx_next : x_next ∈ effDom δ)
    (hmin : IsMinOn (majObjD f δ g A d L_f W_d θ y_t z_t β_t lam_t x_t ξ_g ξ_d)
      Set.univ x_next) :
    -(lagSmoothGradX f A x_t y_t z_t β_t - ξ_g - lam_t • ξ_d +
        (θ * curvModulusD A L_f W_d β_t lam_t) • (x_next - x_t)) ∈
      VariationalAnalysis.innerLimitingSubdiff δ x_next := by
  have heq : (fun u ↦ δ u + ((lagSmooth f A x_t y_t z_t β_t - g x_t - lam_t * d x_t +
        ⟪u - x_t, lagSmoothGradX f A x_t y_t z_t β_t - ξ_g - lam_t • ξ_d⟫_ℝ +
        ((θ * curvModulusD A L_f W_d β_t lam_t) / 2) * ‖u - x_t‖ ^ 2 : ℝ) : EReal)) =
      majObjD f δ g A d L_f W_d θ y_t z_t β_t lam_t x_t ξ_g ξ_d := by
    ext u; rw [majObjD_def]; congr 2
    simp only [majSmooth_def, majConcave_def, majDenomD_def, curvModulusD_def, inner_sub_right,
      inner_smul_right]; ring
  rw [← heq] at hmin
  exact innerLimitingSubdiff_neg_grad_of_isMinOn_quad hδ_bot hx_next hmin

/-- First-order optimality condition for the `x`-subproblem of `FADMM-Q`. -/
theorem innerLimitingSubdiff_neg_grad_of_isMinOn_majObjQ
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y} {d : X → ℝ}
    {L_f W_d θ : ℝ} {y_t z_t : Y} {β_t α_next : ℝ} {x_t ξ_g ξ_sd x_next : X}
    (hδ_bot : ∀ u : X, δ u ≠ ⊥) (hx_next : x_next ∈ effDom δ)
    (hmin : IsMinOn (majObjQ f δ g A d L_f W_d θ y_t z_t β_t α_next x_t ξ_g ξ_sd)
      Set.univ x_next) :
    -(lagSmoothGradX f A x_t y_t z_t β_t - ξ_g - (2 / α_next) • ξ_sd +
        (θ * curvModulusQ A L_f W_d β_t α_next) • (x_next - x_t)) ∈
      VariationalAnalysis.innerLimitingSubdiff δ x_next := by
  have heq : (fun u ↦ δ u + ((lagSmooth f A x_t y_t z_t β_t - g x_t -
        (2 / α_next) * Real.sqrt (d x_t) +
        ⟪u - x_t, lagSmoothGradX f A x_t y_t z_t β_t - ξ_g - (2 / α_next) • ξ_sd⟫_ℝ +
        ((θ * curvModulusQ A L_f W_d β_t α_next) / 2) * ‖u - x_t‖ ^ 2 : ℝ) : EReal)) =
      majObjQ f δ g A d L_f W_d θ y_t z_t β_t α_next x_t ξ_g ξ_sd := by
    ext u; rw [majObjQ_def]; congr 2
    simp only [majSmooth_def, majConcave_def, majDenomQ_def, curvModulusQ_def, inner_sub_right,
      inner_smul_right]; ring
  rw [← heq] at hmin
  exact innerLimitingSubdiff_neg_grad_of_isMinOn_quad hδ_bot hx_next hmin

end SubproblemOptimality

/-! ### Residual Decomposition `Γ_1^t, Γ_2^t, Γ_3^t` and Explicit Complexity Constants -/

section ResidualDefs

/-- First residual component `Γ_1^t = dist(0, critStationaritySet ...)` (`main.tex:1967`). -/
def gamma1 {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (h : Y → ℝ) (d : X → ℝ)
    (x_plus x : X) (y z_plus : Y) : ℝ :=
  Metric.infDist (0 : X) (critStationaritySet f δ g A h d x_plus x y z_plus)

theorem gamma1_def {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (h : Y → ℝ) (d : X → ℝ)
    (x_plus x : X) (y z_plus : Y) :
    gamma1 f δ g A h d x_plus x y z_plus =
      Metric.infDist (0 : X) (critStationaritySet f δ g A h d x_plus x y z_plus) := by rfl

/-- Second residual component `Γ_2^t = ‖z^+ - z‖ + dist(0, ∂h(y̌^+) - z^+) + ‖A x^+ - y^+‖`
(`main.tex:1969`). -/
def gamma2 {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (A : X →L[ℝ] Y) (h : Y → ℝ) (x_plus : X) (y_check y_plus z_plus z : Y) : ℝ :=
  ‖z_plus - z‖ + Metric.infDist (0 : Y) (realSubdiff h y_check - {z_plus}) + ‖A x_plus - y_plus‖

theorem gamma2_def {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (A : X →L[ℝ] Y) (h : Y → ℝ) (x_plus : X) (y_check y_plus z_plus z : Y) :
    gamma2 A h x_plus y_check y_plus z_plus z = ‖z_plus - z‖ +
      Metric.infDist (0 : Y) (realSubdiff h y_check - {z_plus}) + ‖A x_plus - y_plus‖ := by rfl

/-- Third residual component `Γ_3^t = ‖y^+ - y̌^+‖ + ‖x^+ - x‖ + ‖y̌^+ - y‖` (`main.tex:1971`). -/
def gamma3 {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (x_plus x : X) (y_plus y_check y : Y) : ℝ :=
  ‖y_plus - y_check‖ + ‖x_plus - x‖ + ‖y_check - y‖

theorem gamma3_def {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (x_plus x : X) (y_plus y_check y : Y) :
    gamma3 x_plus x y_plus y_check y = ‖y_plus - y_check‖ + ‖x_plus - x‖ + ‖y_check - y‖ := by rfl

/-- Residual splitting `crit(x^+, x, y̌^+, y, z^+, z) ≤ Γ_1^t + Γ_2^t + Γ_3^t` (`main.tex:2096`).
-/
theorem critResidual_le_gamma1_add_gamma2_add_gamma3
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (h : Y → ℝ) (d : X → ℝ)
    (x_plus x : X) (y_plus y_check y z_plus z : Y) :
    critResidual f δ g A h d x_plus x y_check y z_plus z ≤
      gamma1 f δ g A h d x_plus x y z_plus + gamma2 A h x_plus y_check y_plus z_plus z +
        gamma3 x_plus x y_plus y_check y := by
  rw [critResidual_def, gamma1_def, gamma2_def, gamma3_def]
  have htri : ‖A x_plus - y_check‖ ≤ ‖A x_plus - y_plus‖ + ‖y_plus - y_check‖ := by
    rw [show A x_plus - y_check = (A x_plus - y_plus) + (y_plus - y_check) by abel]
    exact norm_add_le _ _
  linarith

/-- Coefficient of `1 / β^t` in the multiplier-quotient discrepancy `‖(λ^t - φ^t) ξ_d‖`
(`main.tex:1990, 2057`). -/
def denomQuotErrorConst (C_d C_h ξ χ d_low z_up : ℝ) : ℝ :=
  C_d * (2 * (1 + ξ) * z_up ^ 2 + 2 * (1 + ξ) ^ 2 * z_up ^ 2 + (χ / 2) * C_h ^ 2) / d_low

theorem denomQuotErrorConst_def (C_d C_h ξ χ d_low z_up : ℝ) :
    denomQuotErrorConst C_d C_h ξ χ d_low z_up = C_d *
      (2 * (1 + ξ) * z_up ^ 2 + 2 * (1 + ξ) ^ 2 * z_up ^ 2 + (χ / 2) * C_h ^ 2) / d_low := by rfl

theorem denomQuotErrorConst_nonneg {C_d C_h ξ χ d_low : ℝ} (hCd : 0 ≤ C_d) (hξ : 0 ≤ ξ)
    (hχ : 0 ≤ χ) (hd_low : 0 < d_low) (z_up : ℝ) :
    0 ≤ denomQuotErrorConst C_d C_h ξ χ d_low z_up := by
  rw [denomQuotErrorConst_def]; positivity

/-- Uniform coefficient multiplying `1 / β^t` in the stepwise criticality residual bound
(`main.tex:2004, 2020, 2072, 2089`). -/
def complexityInvConst (C_d C_h ξ χ d_low z_up : ℝ) : ℝ :=
  denomQuotErrorConst C_d C_h ξ χ d_low z_up + 2 * χ * C_h

theorem complexityInvConst_def (C_d C_h ξ χ d_low z_up : ℝ) :
    complexityInvConst C_d C_h ξ χ d_low z_up =
      denomQuotErrorConst C_d C_h ξ χ d_low z_up + 2 * χ * C_h := by rfl

theorem complexityInvConst_nonneg {C_d C_h ξ χ d_low : ℝ} (hCd : 0 ≤ C_d) (hCh : 0 ≤ C_h)
    (hξ : 0 ≤ ξ) (hχ : 0 ≤ χ) (hd_low : 0 < d_low) (z_up : ℝ) :
    0 ≤ complexityInvConst C_d C_h ξ χ d_low z_up := by
  rw [complexityInvConst_def]
  have h1 := denomQuotErrorConst_nonneg (C_h := C_h) hCd hξ hχ hd_low z_up; positivity

/-- Uniform coefficient multiplying `stepNormResidual A x y (penaltySeq β₀ ξ p) t` in the
stepwise criticality residual bound for `FADMM-D` (`main.tex:2004, 2011, 2020`). -/
def complexityStepConstD {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (L_f W_d β₀ ξ θ z_up d_low d_up F_up : ℝ) : ℝ :=
  max (β₀⁻¹ + L_f / β₀ + θ * ellUpD A L_f W_d β₀ ξ z_up d_low d_up F_up) (1 + β₀⁻¹ + ‖A‖)

theorem complexityStepConstD_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (L_f W_d β₀ ξ θ z_up d_low d_up F_up : ℝ) :
    complexityStepConstD A L_f W_d β₀ ξ θ z_up d_low d_up F_up = max
      (β₀⁻¹ + L_f / β₀ + θ * ellUpD A L_f W_d β₀ ξ z_up d_low d_up F_up) (1 + β₀⁻¹ + ‖A‖) := by rfl

theorem complexityStepConstD_nonneg {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (L_f W_d : ℝ) {β₀ : ℝ}
    (hβ₀ : 0 < β₀) (ξ θ z_up d_low d_up F_up : ℝ) :
    0 ≤ complexityStepConstD A L_f W_d β₀ ξ θ z_up d_low d_up F_up := by
  rw [complexityStepConstD_def]; exact le_trans (by positivity) (le_max_right _ _)

/-- Uniform coefficient multiplying `stepNormResidual A x y (penaltySeq β₀ ξ p) t` in the
stepwise criticality residual bound for `FADMM-Q` (`main.tex:2072, 2079, 2089`). -/
def complexityStepConstQ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (y₀ : Y) (L_f W_d β₀ ξ θ z_up x_up d_low d_up F_up : ℝ) : ℝ :=
  max (β₀⁻¹ + L_f / β₀ + θ * ellUpQ A y₀ L_f W_d β₀ ξ z_up x_up d_low d_up F_up)
    (1 + β₀⁻¹ + ‖A‖)

theorem complexityStepConstQ_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (y₀ : Y) (L_f W_d β₀ ξ θ z_up x_up d_low d_up F_up : ℝ) :
    complexityStepConstQ A y₀ L_f W_d β₀ ξ θ z_up x_up d_low d_up F_up = max
      (β₀⁻¹ + L_f / β₀ + θ * ellUpQ A y₀ L_f W_d β₀ ξ z_up x_up d_low d_up F_up)
      (1 + β₀⁻¹ + ‖A‖) := by rfl

theorem complexityStepConstQ_nonneg {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (y₀ : Y) (L_f W_d : ℝ) {β₀ : ℝ}
    (hβ₀ : 0 < β₀) (ξ θ z_up x_up d_low d_up F_up : ℝ) :
    0 ≤ complexityStepConstQ A y₀ L_f W_d β₀ ξ θ z_up x_up d_low d_up F_up := by
  rw [complexityStepConstQ_def]; exact le_trans (by positivity) (le_max_right _ _)

end ResidualDefs

/-! ### Stepwise Residual Bounds and Feasibility Telescoping Helpers -/

section FeasibilityHelpers

/-- Initial-step feasibility term bound `β^0 ‖A x^1 - y^1‖ ≤ 2 z̄` (`t = 1` case for telescoping).
-/
theorem penaltySeq_zero_mul_norm_feasibility_le {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {h : Y → ℝ} (hconv_h : ConvexOn ℝ Set.univ h) {C_h : ℝ} (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    {β₀ ξ θ p χ : ℝ} (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {x : ℕ → X} {y z : ℕ → Y}
    (hy_min : ∀ t : ℕ, IsMinOn (fun y' ↦ Optimization.nesterovSmooth h (smoothSeq β₀ ξ p χ t) y' +
      (penaltySeq β₀ ξ p t / 2) *
        ‖y' - yCenter A (x (t + 1)) (y t) (z t) (penaltySeq β₀ ξ p t)‖ ^ 2) Set.univ (y (t + 1)))
    (hz_upd : ∀ t : ℕ,
      z (t + 1) = z t + penaltySeq β₀ ξ p t • (A (x (t + 1)) - y (t + 1))) :
    penaltySeq β₀ ξ p 0 * ‖A (x 1) - y 1‖ ≤ 2 * dualBound (z 0) C_h := by
  have hβ := penaltySeq_pos hβ₀ (isAdmissibleSchedule_def _ _ _ _ ▸ hsched).1.le p 0
  have hz0 : penaltySeq β₀ ξ p 0 • (A (x 1) - y 1) = z 1 - z 0 := by rw [hz_upd 0]; abel
  calc penaltySeq β₀ ξ p 0 * ‖A (x 1) - y 1‖
      = ‖z 1 - z 0‖ := by rw [← hz0, norm_smul, Real.norm_of_nonneg hβ.le]
    _ ≤ ‖z 1‖ + ‖z 0‖ := norm_sub_le _ _
    _ ≤ 2 * dualBound (z 0) C_h := by
          linarith [norm_z_le_dualBound hconv_h hC hlip hsched hβ₀ hy_min hz_upd 1,
            norm_z_le_dualBound hconv_h hC hlip hsched hβ₀ hy_min hz_upd 0]

/-- For `2 ≤ t`, the delayed feasibility term `β^{t-1} ‖A x^t - y^t‖` is bounded by
`stepNormResidual A x y β (t - 1)`. -/
theorem penaltySeq_pred_mul_norm_feasibility_le_stepNormResidual {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (x : ℕ → X) (y : ℕ → Y) {β₀ ξ p : ℝ} (hβ₀ : 0 ≤ β₀) (hξ : 0 ≤ ξ)
    {t : ℕ} (ht : 2 ≤ t) :
    penaltySeq β₀ ξ p (t - 1) * ‖A (x t) - y t‖ ≤
      stepNormResidual A x y (penaltySeq β₀ ξ p) (t - 1) := by
  have ht1 : (t - 1) + 1 = t := by omega
  have hβ_nn := le_trans hβ₀ (penaltySeq_ge_initial hβ₀ hξ p (t - 1))
  rw [stepNormResidual_def, ht1]
  exact mul_le_mul_of_nonneg_left
    (by linarith [norm_nonneg (x t - x (t - 1)), norm_nonneg (y t - y (t - 1))]) hβ_nn

private lemma gamma2_gamma3_bounds {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {h : Y → ℝ}
    (hconv_h : ConvexOn ℝ Set.univ h) {C_h : ℝ} (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    {β₀ ξ θ p χ : ℝ} (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {x : ℕ → X} {y z : ℕ → Y}
    (hy_min : ∀ t : ℕ, IsMinOn (fun y' ↦ Optimization.nesterovSmooth h (smoothSeq β₀ ξ p χ t) y' +
      (penaltySeq β₀ ξ p t / 2) *
        ‖y' - yCenter A (x (t + 1)) (y t) (z t) (penaltySeq β₀ ξ p t)‖ ^ 2) Set.univ (y (t + 1)))
    (hz_upd : ∀ t : ℕ,
      z (t + 1) = z t + penaltySeq β₀ ξ p t • (A (x (t + 1)) - y (t + 1))) (t : ℕ) :
    let β_t := penaltySeq β₀ ξ p t
    let μ_t := smoothSeq β₀ ξ p χ t
    let y_check := yProxCheck h (yCenter A (x (t + 1)) (y t) (z t) β_t) β_t μ_t
    (realSubdiff h y_check).Nonempty ∧
    gamma2 A h (x (t + 1)) y_check (y (t + 1)) (z (t + 1)) (z t) ≤
      (1 + β₀⁻¹) * (β_t * ‖A (x (t + 1)) - y (t + 1)‖) ∧
    gamma3 (x (t + 1)) (x t) (y (t + 1)) y_check (y t) ≤
      (2 * χ * C_h) / β_t + β₀⁻¹ * (β_t * (‖x (t + 1) - x t‖ + ‖y (t + 1) - y t‖)) := by
  intro β_t μ_t y_check
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  have hβ := penaltySeq_pos hβ₀ hsc.1.le p t
  have hinv_le : β_t⁻¹ ≤ β₀⁻¹ := inv_anti₀ hβ₀ (penaltySeq_ge_initial hβ₀.le hsc.1.le p t)
  obtain ⟨_, _, _, hz_mem, hy_prox⟩ := lemma_zz hconv_h hC hlip hsched hβ₀ hy_min hz_upd t
  have hinf0 : Metric.infDist (0 : Y) (realSubdiff h y_check - {z (t + 1)}) = 0 :=
    Metric.infDist_zero_of_mem
      (mem_sub.2 ⟨z (t + 1), hz_mem, z (t + 1), mem_singleton _, sub_self _⟩)
  have hz_diff : ‖z (t + 1) - z t‖ = β_t * ‖A (x (t + 1)) - y (t + 1)‖ := by
    rw [show z (t + 1) - z t = β_t • (A (x (t + 1)) - y (t + 1)) by rw [hz_upd t]; abel,
      norm_smul, Real.norm_of_nonneg hβ.le]
  have hscale_le (r : ℝ) (hr : 0 ≤ r) : r ≤ β₀⁻¹ * (β_t * r) :=
    (by rw [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] : r = β_t⁻¹ * (β_t * r)).trans_le
      (mul_le_mul_of_nonneg_right hinv_le (mul_nonneg hβ.le hr))
  have hy_tri : ‖y_check - y t‖ ≤ ‖y (t + 1) - y_check‖ + ‖y (t + 1) - y t‖ := by
    rw [show y_check - y t = -(y (t + 1) - y_check) + (y (t + 1) - y t) by abel]
    exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
  have hμC : μ_t * C_h = χ * C_h / β_t := by dsimp [μ_t]; rw [smoothSeq_def]; ring
  refine ⟨⟨z (t + 1), hz_mem⟩, ?_, ?_⟩
  · rw [gamma2_def, hinf0, add_zero, hz_diff]
    linarith [hscale_le ‖A (x (t + 1)) - y (t + 1)‖ (norm_nonneg _)]
  · rw [gamma3_def]
    linarith [hy_prox, hμC, hy_tri, hscale_le ‖x (t + 1) - x t‖ (norm_nonneg _),
      hscale_le ‖y (t + 1) - y t‖ (norm_nonneg _),
      show 2 * (μ_t * C_h) = 2 * χ * C_h / β_t by rw [hμC]; ring]

end FeasibilityHelpers

section ResidualBounds

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma gamma1_quot_diff_bound {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {C_h C_d β₀ ξ θ p χ d_low d_up F_low F_up : ℝ}
    (hconv_h : ConvexOn ℝ Set.univ h) (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hCd : 0 ≤ C_d) (hd_lip : ∀ u v : X, |d u - d v| ≤ C_d * ‖u - v‖)
    (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {x : ℕ → X} {y z : ℕ → Y}
    (hbd : IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up)
    (hy_min : ∀ t : ℕ, IsMinOn (fun y' ↦ Optimization.nesterovSmooth h (smoothSeq β₀ ξ p χ t) y' +
      (penaltySeq β₀ ξ p t / 2) *
        ‖y' - yCenter A (x (t + 1)) (y t) (z t) (penaltySeq β₀ ξ p t)‖ ^ 2) Set.univ (y (t + 1)))
    (hz_upd : ∀ t : ℕ,
      z (t + 1) = z t + penaltySeq β₀ ξ p t • (A (x (t + 1)) - y (t + 1)))
    {t : ℕ} (ht : 1 ≤ t) {ξ_d : X} (hξd : ξ_d ∈ realSubdiff d (x t)) :
    ‖(modAugLagD f δ g A h d (x t) (y t) (z t) (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t) -
        liftedQuotient f δ g h d (x t) (y t)) • ξ_d‖ ≤
      denomQuotErrorConst C_d C_h ξ χ d_low (dualBound (z 0) C_h) / penaltySeq β₀ ξ p t := by
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  have hbd' := hbd; rw [isBoundedTrajectoryObjective_def] at hbd'
  have hχ : 0 < χ := lt_of_le_of_lt (by positivity) hsc.2.2.2
  obtain ⟨k, hk⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  set β_t := penaltySeq β₀ ξ p t; set β_prev := penaltySeq β₀ ξ p k
  set μ_t := smoothSeq β₀ ξ p χ t; set z_up := dualBound (z 0) C_h
  have hβ := penaltySeq_pos hβ₀ hsc.1.le p t; have hβp := penaltySeq_pos hβ₀ hsc.1.le p k
  have hz_bd := norm_z_le_dualBound hconv_h hC hlip hsched hβ₀ hy_min hz_upd
  have hAx_eq : A (x t) - y t = β_prev⁻¹ • (z t - z k) := by
    have h1 := congrArg (β_prev⁻¹ • ·)
      (show z t - z k = β_prev • (A (x t) - y t) by rw [hk, hz_upd k]; abel)
    rw [inv_smul_smul₀ hβp.ne'] at h1; exact h1.symm
  have hinv : β_prev⁻¹ ≤ (1 + ξ) / β_t := by
    rw [inv_eq_one_div, div_le_div_iff₀ hβp hβ]
    have h1 := penaltySeq_succ_le hβ₀.le hsc.1.le hsc.2.2.1 k; rw [← hk] at h1; linarith
  have hz_sub : ‖z t - z k‖ ≤ 2 * z_up :=
    (norm_sub_le _ _).trans (by linarith [hz_bd t, hz_bd k])
  have hAx : ‖A (x t) - y t‖ ≤ 2 * (1 + ξ) * z_up / β_t := by
    rw [hAx_eq, norm_smul, Real.norm_of_nonneg (inv_pos.2 hβp).le]
    exact (mul_le_mul hinv hz_sub (norm_nonneg _)
      (by have := hsc.1; positivity)).trans_eq (by ring)
  have hzu_nn : 0 ≤ z_up :=
    (norm_nonneg (z 0)).trans (by dsimp [z_up]; rw [dualBound_def]; exact le_max_left _ _)
  have hinner : |⟪A (x t) - y t, z t⟫_ℝ| ≤ 2 * (1 + ξ) * z_up ^ 2 / β_t :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul hAx (hz_bd t) (norm_nonneg _)
      (by have := hsc.1; positivity)).trans_eq (by ring))
  have hquad : (β_t / 2) * ‖A (x t) - y t‖ ^ 2 ≤ 2 * (1 + ξ) ^ 2 * z_up ^ 2 / β_t :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hAx 2)
      (by positivity : 0 ≤ β_t / 2)).trans_eq (by field_simp [hβ.ne'])
  have hsm_le : |Optimization.nesterovSmooth h μ_t (y t) - h (y t)| ≤
      (χ / 2) * C_h ^ 2 / β_t := by
    rw [abs_sub_comm, abs_of_nonneg (Optimization.sub_nesterovSmooth_nonneg hconv_h
      (continuous_of_lipschitz_ccr hC hlip) (smoothSeq_pos hsched hβ₀ t) (y t))]
    exact (Optimization.sub_nesterovSmooth_le hconv_h hC hlip (smoothSeq_pos hsched hβ₀ t)
      (y t)).trans_eq (by rw [smoothSeq_def]; ring)
  have hd_ge := (hbd'.2.2 t).2.1; have hd_pos : 0 < d (x t) := lt_of_lt_of_le hbd'.1 hd_ge
  have hdiff_eq : modAugLagD f δ g A h d (x t) (y t) (z t) β_t μ_t -
      liftedQuotient f δ g h d (x t) (y t) =
      (⟪A (x t) - y t, z t⟫_ℝ + (β_t / 2) * ‖A (x t) - y t‖ ^ 2 +
        (Optimization.nesterovSmooth h μ_t (y t) - h (y t))) / d (x t) := by
    rw [modAugLagD_def, modAugNumReal_def, lagSmooth_def, liftedQuotient_def]; ring
  set N_up := 2 * (1 + ξ) * z_up ^ 2 + 2 * (1 + ξ) ^ 2 * z_up ^ 2 + (χ / 2) * C_h ^ 2
  have hN_nn : 0 ≤ N_up := by have := hsc.1; positivity
  have hnum_abs : |⟪A (x t) - y t, z t⟫_ℝ + (β_t / 2) * ‖A (x t) - y t‖ ^ 2 +
      (Optimization.nesterovSmooth h μ_t (y t) - h (y t))| ≤ N_up / β_t := by
    have htr : |⟪A (x t) - y t, z t⟫_ℝ + (β_t / 2) * ‖A (x t) - y t‖ ^ 2 +
        (Optimization.nesterovSmooth h μ_t (y t) - h (y t))| ≤
        |⟪A (x t) - y t, z t⟫_ℝ| + |(β_t / 2) * ‖A (x t) - y t‖ ^ 2| +
        |Optimization.nesterovSmooth h μ_t (y t) - h (y t)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    rw [abs_of_nonneg (by positivity : 0 ≤ (β_t / 2) * ‖A (x t) - y t‖ ^ 2)] at htr
    linarith [htr, show N_up / β_t = 2 * (1 + ξ) * z_up ^ 2 / β_t +
      2 * (1 + ξ) ^ 2 * z_up ^ 2 / β_t + (χ / 2) * C_h ^ 2 / β_t by dsimp [N_up]; ring]
  have hquot_abs : |modAugLagD f δ g A h d (x t) (y t) (z t) β_t μ_t -
      liftedQuotient f δ g h d (x t) (y t)| ≤ N_up / (d_low * β_t) := by
    rw [hdiff_eq, abs_div, abs_of_pos hd_pos]
    exact ((div_le_div_of_nonneg_right hnum_abs hd_pos.le).trans
      (div_le_div_of_nonneg_left (div_nonneg hN_nn hβ.le) hbd'.1 hd_ge)).trans_eq (by ring)
  rw [norm_smul, Real.norm_eq_abs, denomQuotErrorConst_def]
  exact (mul_le_mul hquot_abs (norm_le_of_mem_realSubdiff_of_lipschitz hCd hd_lip hξd)
    (norm_nonneg _) (div_nonneg hN_nn (mul_pos hbd'.1 hβ).le)).trans_eq (by ring)

private lemma critResidual_step_combine {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {L_f C_h C_d β₀ ξ θ p χ d_low d_up F_low F_up ℓ_t ℓ_up : ℝ}
    (hf : IsLSmooth f L_f) (hconv_h : ConvexOn ℝ Set.univ h) (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hCd : 0 ≤ C_d) (hd_lip : ∀ u v : X, |d u - d v| ≤ C_d * ‖u - v‖)
    (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {x : ℕ → X} {y z : ℕ → Y}
    (hbd : IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up)
    (hy_min : ∀ t : ℕ, IsMinOn (fun y' ↦ Optimization.nesterovSmooth h (smoothSeq β₀ ξ p χ t) y' +
      (penaltySeq β₀ ξ p t / 2) *
        ‖y' - yCenter A (x (t + 1)) (y t) (z t) (penaltySeq β₀ ξ p t)‖ ^ 2) Set.univ (y (t + 1)))
    (hz_upd : ∀ t : ℕ,
      z (t + 1) = z t + penaltySeq β₀ ξ p t • (A (x (t + 1)) - y (t + 1)))
    {t : ℕ} (ht : 1 ≤ t) {ξ_g ξ_d : X} (hξg : ξ_g ∈ realSubdiff g (x t))
    (hξd : ξ_d ∈ realSubdiff d (x t)) (hℓ_nn : 0 ≤ ℓ_t) (hℓ_le : ℓ_t ≤ penaltySeq β₀ ξ p t * ℓ_up)
    (hξδ : -(lagSmoothGradX f A (x t) (y t) (z t) (penaltySeq β₀ ξ p t) - ξ_g -
        modAugLagD f δ g A h d (x t) (y t) (z t) (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t) •
          ξ_d + (θ * ℓ_t) • (x (t + 1) - x t)) ∈
      VariationalAnalysis.innerLimitingSubdiff δ (x (t + 1))) :
    let β_t := penaltySeq β₀ ξ p t
    let y_check := yProxCheck h (yCenter A (x (t + 1)) (y t) (z t) β_t) β_t (smoothSeq β₀ ξ p χ t)
    (realSubdiff h y_check).Nonempty ∧
    (critStationaritySet f δ g A h d (x (t + 1)) (x t) (y t) (z (t + 1))).Nonempty ∧
    critResidual f δ g A h d (x (t + 1)) (x t) y_check (y t) (z (t + 1)) (z t) ≤
      max (β₀⁻¹ + L_f / β₀ + θ * ℓ_up) (1 + β₀⁻¹ + ‖A‖) *
          stepNormResidual A x y (penaltySeq β₀ ξ p) t +
        (1 + ξ) * ‖A‖ * (penaltySeq β₀ ξ p (t - 1) * ‖A (x t) - y t‖) +
        complexityInvConst C_d C_h ξ χ d_low (dualBound (z 0) C_h) / β_t := by
  intro β_t y_check
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  have hL := (isLSmooth_iff.1 hf).1; have hf_lip := (isLSmooth_iff.1 hf).2.2
  set β_prev := penaltySeq β₀ ξ p (t - 1); set μ_t := smoothSeq β₀ ξ p χ t
  set lam_eff := modAugLagD f δ g A h d (x t) (y t) (z t) β_t μ_t
  set φ_t := liftedQuotient f δ g h d (x t) (y t)
  set ξ_δ := -(lagSmoothGradX f A (x t) (y t) (z t) β_t - ξ_g - lam_eff • ξ_d +
    (θ * ℓ_t) • (x (t + 1) - x t))
  set r₁ := ξ_δ + ∇ f (x (t + 1)) - ξ_g + A.adjoint (z (t + 1)) - φ_t • ξ_d
  have hr₁_mem : r₁ ∈ critStationaritySet f δ g A h d (x (t + 1)) (x t) (y t) (z (t + 1)) := by
    rw [critStationaritySet_def]
    exact sub_mem_sub (add_mem_add (sub_mem_sub (add_mem_add hξδ (mem_singleton _)) hξg)
      (mem_singleton _)) (smul_mem_smul_set hξd)
  have hinf := (Metric.infDist_le_dist_of_mem hr₁_mem (x := (0 : X))).trans_eq (dist_zero_left r₁)
  have hr₁_eq : r₁ = (lam_eff - φ_t) • ξ_d + (∇ f (x (t + 1)) - ∇ f (x t)) +
      A.adjoint (z (t + 1) - z t) - (θ * ℓ_t) • (x (t + 1) - x t) -
      β_t • A.adjoint (A (x t) - y t) := by
    dsimp [r₁, ξ_δ]
    rw [lagSmoothGradX_def, sub_smul,
      show A.adjoint (z (t + 1) - z t) = A.adjoint (z (t + 1)) - A.adjoint (z t) from
        map_sub _ _ _]
    abel
  have htri : ‖r₁‖ ≤ ‖(lam_eff - φ_t) • ξ_d‖ + ‖∇ f (x (t + 1)) - ∇ f (x t)‖ +
      ‖A.adjoint (z (t + 1) - z t)‖ + ‖(θ * ℓ_t) • (x (t + 1) - x t)‖ +
      ‖β_t • A.adjoint (A (x t) - y t)‖ := by
    rw [hr₁_eq]
    exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
      (add_le_add (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
        le_rfl) le_rfl)
  have h1 := gamma1_quot_diff_bound hconv_h hC hlip hCd hd_lip hsched hβ₀ hbd hy_min hz_upd ht hξd
  have hβ_ge := penaltySeq_ge_initial hβ₀.le hsc.1.le p t
  have hβ_pos := penaltySeq_pos hβ₀ hsc.1.le p t
  have hadj : ‖A.adjoint‖ = ‖A‖ := LinearIsometryEquiv.norm_map _ A
  have h2 : ‖∇ f (x (t + 1)) - ∇ f (x t)‖ ≤ (L_f / β₀) * (β_t * ‖x (t + 1) - x t‖) := by
    calc ‖∇ f (x (t + 1)) - ∇ f (x t)‖ ≤ L_f * ‖x (t + 1) - x t‖ := hf_lip _ _
      _ = (L_f / β₀) * (β₀ * ‖x (t + 1) - x t‖) := by field_simp [hβ₀.ne']
      _ ≤ (L_f / β₀) * (β_t * ‖x (t + 1) - x t‖) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hβ_ge (norm_nonneg _)) (div_nonneg hL hβ₀.le)
  have h3 : ‖A.adjoint (z (t + 1) - z t)‖ ≤ ‖A‖ * (β_t * ‖A (x (t + 1)) - y (t + 1)‖) := by
    have hop : ‖A.adjoint (A (x (t + 1)) - y (t + 1))‖ ≤ ‖A‖ * ‖A (x (t + 1)) - y (t + 1)‖ :=
      (A.adjoint.le_opNorm _).trans_eq (by rw [hadj])
    rw [show z (t + 1) - z t = β_t • (A (x (t + 1)) - y (t + 1)) by rw [hz_upd t]; abel,
      map_smul, norm_smul, Real.norm_of_nonneg hβ_pos.le]
    exact (mul_le_mul_of_nonneg_left hop hβ_pos.le).trans_eq (by ring)
  have h4 : ‖(θ * ℓ_t) • (x (t + 1) - x t)‖ ≤ (θ * ℓ_up) * (β_t * ‖x (t + 1) - x t‖) := by
    have hθ_pos : 0 < θ := lt_trans zero_lt_one hsc.2.1
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hθ_pos.le hℓ_nn)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ_le hθ_pos.le)
      (norm_nonneg _)).trans_eq (by ring)
  have h5 : ‖β_t • A.adjoint (A (x t) - y t)‖ ≤ (1 + ξ) * ‖A‖ * (β_prev * ‖A (x t) - y t‖) := by
    have hsucc : β_t ≤ (1 + ξ) * β_prev := by
      have hs := penaltySeq_succ_le hβ₀.le hsc.1.le hsc.2.2.1 (t - 1)
      rwa [show (t - 1) + 1 = t by omega] at hs
    have hop : ‖A.adjoint (A (x t) - y t)‖ ≤ ‖A‖ * ‖A (x t) - y t‖ :=
      (A.adjoint.le_opNorm _).trans_eq (by rw [hadj])
    rw [norm_smul, Real.norm_of_nonneg hβ_pos.le]
    exact ((mul_le_mul_of_nonneg_left hop hβ_pos.le).trans (mul_le_mul_of_nonneg_right hsucc
      (mul_nonneg (norm_nonneg A) (norm_nonneg _)))).trans_eq (by ring)
  obtain ⟨hy_ne, hΓ2, hΓ3⟩ := gamma2_gamma3_bounds hconv_h hC hlip hsched hβ₀ hy_min hz_upd t
  have hres := critResidual_le_gamma1_add_gamma2_add_gamma3 f δ g A h d (x (t + 1)) (x t)
    (y (t + 1)) y_check (y t) (z (t + 1)) (z t)
  set C_s := max (β₀⁻¹ + L_f / β₀ + θ * ℓ_up) (1 + β₀⁻¹ + ‖A‖)
  have hm1 := mul_le_mul_of_nonneg_right
    (le_max_left (β₀⁻¹ + L_f / β₀ + θ * ℓ_up) (1 + β₀⁻¹ + ‖A‖))
    (mul_nonneg hβ_pos.le (norm_nonneg (x (t + 1) - x t)))
  have hm2 := mul_le_mul_of_nonneg_right (show β₀⁻¹ ≤ C_s by
    dsimp [C_s]; linarith [norm_nonneg A, le_max_right (β₀⁻¹ + L_f / β₀ + θ * ℓ_up)
      (1 + β₀⁻¹ + ‖A‖)]) (mul_nonneg hβ_pos.le (norm_nonneg (y (t + 1) - y t)))
  have hm3 := mul_le_mul_of_nonneg_right (show ‖A‖ + (1 + β₀⁻¹) ≤ C_s by
    dsimp [C_s]; linarith [le_max_right (β₀⁻¹ + L_f / β₀ + θ * ℓ_up) (1 + β₀⁻¹ + ‖A‖)])
    (mul_nonneg hβ_pos.le (norm_nonneg (A (x (t + 1)) - y (t + 1))))
  have hstep : (L_f / β₀ + θ * ℓ_up + β₀⁻¹) * (β_t * ‖x (t + 1) - x t‖) +
        β₀⁻¹ * (β_t * ‖y (t + 1) - y t‖) +
        (‖A‖ + (1 + β₀⁻¹)) * (β_t * ‖A (x (t + 1)) - y (t + 1)‖) ≤
      C_s * stepNormResidual A x y (penaltySeq β₀ ξ p) t := by
    rw [stepNormResidual_def]; linarith
  have hinv_eq : denomQuotErrorConst C_d C_h ξ χ d_low (dualBound (z 0) C_h) / β_t +
      2 * χ * C_h / β_t = complexityInvConst C_d C_h ξ χ d_low (dualBound (z 0) C_h) / β_t := by
    rw [complexityInvConst_def]; ring
  refine ⟨hy_ne, ⟨r₁, hr₁_mem⟩, ?_⟩
  rw [gamma1_def] at hres; linarith

/-- Stepwise criticality residual bound for `FADMM-D` (`main.tex:1979–2022, 2096`). -/
theorem critResidual_bound_FADMMD {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {L_f C_h C_d W_d β₀ ξ θ p χ d_low d_up F_low F_up : ℝ}
    (hδ_bot : ∀ u : X, δ u ≠ ⊥) (hf : IsLSmooth f L_f) (hconv_h : ConvexOn ℝ Set.univ h)
    (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hd : IsDenomRegularD d C_d W_d) (hA : A ≠ 0)
    (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {x : ℕ → X} {y z : ℕ → Y} {lam : ℕ → ℝ}
    (htraj : IsFADMMDTrajectory f δ g A h d L_f W_d β₀ ξ θ p χ x y z lam)
    (hbd : IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up)
    (hpen : IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) C_h)) F_low d_low)
    {t : ℕ} (ht : 1 ≤ t) :
    let β_t := penaltySeq β₀ ξ p t
    let μ_t := smoothSeq β₀ ξ p χ t
    let y_check := yProxCheck h (yCenter A (x (t + 1)) (y t) (z t) β_t) β_t μ_t
    let z_up := dualBound (z 0) C_h
    x (t + 1) ∈ effDom δ ∧ (realSubdiff h y_check).Nonempty ∧
    (critStationaritySet f δ g A h d (x (t + 1)) (x t) (y t) (z (t + 1))).Nonempty ∧
    critResidual f δ g A h d (x (t + 1)) (x t) y_check (y t) (z (t + 1)) (z t) ≤
      complexityStepConstD A L_f W_d β₀ ξ θ z_up d_low d_up F_up *
          stepNormResidual A x y (penaltySeq β₀ ξ p) t +
        (1 + ξ) * ‖A‖ * (penaltySeq β₀ ξ p (t - 1) * ‖A (x t) - y t‖) +
        complexityInvConst C_d C_h ξ χ d_low z_up / β_t := by
  intro β_t μ_t y_check z_up
  have htr := htraj; rw [isFADMMDTrajectory_def] at htr
  have hd' := hd; rw [isDenomRegularD_def] at hd'
  have hbd' := hbd; rw [isBoundedTrajectoryObjective_def] at hbd'
  have hy_min := fun k ↦ (htr k).2.2.1; have hz_upd := fun k ↦ (htr k).2.2.2
  obtain ⟨hlam_t, ⟨ξ_g, hξg, ξ_d, hξd, hxmin⟩, _, _⟩ := htr t
  have hx_dom : x t ∈ effDom δ := (mem_effDom_fractionalObj_iff.1 (hbd'.2.2 t).1).1
  have hx_next : x (t + 1) ∈ effDom δ :=
    mem_effDom_of_isMinOn_add_coe hx_dom (by
      rwa [show (fun u ↦ δ u + _) = majObjD f δ g A d L_f W_d θ (y t) (z t) β_t (lam t)
        (x t) ξ_g ξ_d from funext fun u ↦ (majObjD_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u).symm])
  have hξδ := innerLimitingSubdiff_neg_grad_of_isMinOn_majObjD hδ_bot hx_next hxmin
  obtain ⟨_, _, _, hellL, _, hcurv_ge, hcurv_le⟩ := lemma_beta_beta_D hδ_bot
    (isLSmooth_iff.1 hf).1 hd'.2.1 hconv_h hC hlip hA hsched hβ₀ htraj hbd hpen ht
  have hβ_pos := penaltySeq_pos hβ₀ (isAdmissibleSchedule_def _ _ _ _ ▸ hsched).1.le p t
  have hcurv_nn : 0 ≤ curvModulusD A L_f W_d β_t (lam t) := (mul_pos hβ_pos hellL).le.trans hcurv_ge
  rw [hlam_t] at hcurv_nn hcurv_le hξδ; rw [complexityStepConstD_def]
  exact ⟨hx_next, critResidual_step_combine hf hconv_h hC hlip hd'.1 hd'.2.2.1 hsched hβ₀ hbd
    hy_min hz_upd ht hξg hξd hcurv_nn hcurv_le hξδ⟩

/-- Stepwise criticality residual bound for `FADMM-Q` (`main.tex:2044–2092, 2096`). -/
theorem critResidual_bound_FADMMQ {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {L_f C_h C_d W_d x_up β₀ ξ θ p χ d_low d_up F_low F_up : ℝ}
    (hδ_bot : ∀ u : X, δ u ≠ ⊥) (hf : IsLSmooth f L_f)
    (hdom : IsBoundedEffectiveDomain (fractionalObj f δ g A h d) x_up)
    (hconv_h : ConvexOn ℝ Set.univ h) (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hd : IsDenomRegularQ d C_d W_d) (hA : A ≠ 0)
    (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {α : ℕ → ℝ} {x : ℕ → X} {y z : ℕ → Y}
    (htraj : IsFADMMQTrajectory f δ g A h d L_f W_d β₀ ξ θ p χ α x y z)
    (hbd : IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up)
    (hpen : IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) C_h)) F_low d_low)
    {t : ℕ} (ht : 1 ≤ t) :
    let β_t := penaltySeq β₀ ξ p t
    let μ_t := smoothSeq β₀ ξ p χ t
    let y_check := yProxCheck h (yCenter A (x (t + 1)) (y t) (z t) β_t) β_t μ_t
    let z_up := dualBound (z 0) C_h
    x (t + 1) ∈ effDom δ ∧ (realSubdiff h y_check).Nonempty ∧
    (critStationaritySet f δ g A h d (x (t + 1)) (x t) (y t) (z (t + 1))).Nonempty ∧
    critResidual f δ g A h d (x (t + 1)) (x t) y_check (y t) (z (t + 1)) (z t) ≤
      complexityStepConstQ A (y 0) L_f W_d β₀ ξ θ z_up x_up d_low d_up F_up *
          stepNormResidual A x y (penaltySeq β₀ ξ p) t +
        (1 + ξ) * ‖A‖ * (penaltySeq β₀ ξ p (t - 1) * ‖A (x t) - y t‖) +
        complexityInvConst C_d C_h ξ χ d_low z_up / β_t := by
  intro β_t μ_t y_check z_up
  have htr := htraj; rw [isFADMMQTrajectory_def] at htr
  have hd' := hd; rw [isDenomRegularQ_def] at hd'
  have hbd' := hbd; rw [isBoundedTrajectoryObjective_def] at hbd'
  have hy_min := fun k ↦ (htr k).2.2.1; have hz_upd := fun k ↦ (htr k).2.2.2
  obtain ⟨hα_t, ⟨ξ_g, hξg, ξ_sd, hξsd, hxmin⟩, _, _⟩ := htr t
  have hx_dom : x t ∈ effDom δ := (mem_effDom_fractionalObj_iff.1 (hbd'.2.2 t).1).1
  have hx_next : x (t + 1) ∈ effDom δ :=
    mem_effDom_of_isMinOn_add_coe hx_dom (by
      rwa [show (fun u ↦ δ u + _) = majObjQ f δ g A d L_f W_d θ (y t) (z t) β_t (α (t + 1))
        (x t) ξ_g ξ_sd from funext fun u ↦ (majObjQ_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u).symm])
  have hd_pos : 0 < d (x t) := lt_of_lt_of_le hbd'.1 (hbd'.2.2 t).2.1
  have hξsd_mem : ξ_sd ∈ (1 / (2 * Real.sqrt (d (x t)))) • realSubdiff d (x t) := by
    rw [← realSubdiff_sqrt_of_lipschitz hd'.1 hd'.2.2.1 hd_pos]; exact hξsd
  obtain ⟨ξ_d, hξd, hξ_eq⟩ := hξsd_mem
  have hU_pos := modAugNumReal_pos hδ_bot hconv_h hC hlip hsched hβ₀ hbd hpen hy_min hz_upd t
  have hscale : (2 / α (t + 1)) • ξ_sd =
      modAugLagD f δ g A h d (x t) (y t) (z t) β_t μ_t • ξ_d := by
    rw [← hξ_eq, smul_smul, hα_t, modAugLagD_def]; congr 1
    have hsq_ne : Real.sqrt (d (x t)) ≠ 0 := (Real.sqrt_pos.2 hd_pos).ne'
    calc (2 / (Real.sqrt (d (x t)) / modAugNumReal f δ g A h (x t) (y t) (z t) β_t μ_t)) *
          (1 / (2 * Real.sqrt (d (x t))))
        = modAugNumReal f δ g A h (x t) (y t) (z t) β_t μ_t /
            (Real.sqrt (d (x t)) * Real.sqrt (d (x t))) := by field_simp [hsq_ne, hU_pos.ne']
      _ = modAugNumReal f δ g A h (x t) (y t) (z t) β_t μ_t / d (x t) := by
          rw [Real.mul_self_sqrt hd_pos.le]
  have hξδ := innerLimitingSubdiff_neg_grad_of_isMinOn_majObjQ hδ_bot hx_next hxmin
  rw [hscale] at hξδ
  obtain ⟨_, _, _, hellL, _, _, _, hcurv_ge, hcurv_le⟩ := lemma_beta_beta_Q hδ_bot
    (isLSmooth_iff.1 hf).1 hd'.2.1 hdom hconv_h hC hlip hA hsched hβ₀ htraj hbd hpen ht
  have hβ_pos := penaltySeq_pos hβ₀ (isAdmissibleSchedule_def _ _ _ _ ▸ hsched).1.le p t
  have hcurv_nn : 0 ≤ curvModulusQ A L_f W_d β_t (α (t + 1)) :=
    (mul_pos hβ_pos hellL).le.trans hcurv_ge
  rw [complexityStepConstQ_def]
  exact ⟨hx_next, critResidual_step_combine hf hconv_h hC hlip hd'.1 hd'.2.2.1 hsched hβ₀ hbd
    hy_min hz_upd ht hξg hξd hcurv_nn hcurv_le hξδ⟩

end ResidualBounds

end Papers.arxiv_2411_07496
end
