module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Quiriny, Václav Kučera, Jonathan
   Lambrechts, Nicolas Moës, Jean-François Remacle, "The Tempered Finite Element Method",
   arXiv:2411.17564 (v2), https://arxiv.org/abs/2411.17564. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17564.BrokenMortarBridge

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Broken Green Identity (`lem:cont_sol`) and Trapezoidal Quadrature (`lem:quadrature`)

This module formalizes Lemmas 9 (`lem_cont_sol`) and 10 (`lem_quadrature`) in
Appendix B of `arXiv:2411.17564v2` under standard Lean axioms:

1. **Continuous weak-solution broken Green identity (`lem_cont_sol`)**: mollified `W^{2,∞}` cellwise
   divergence theorem on each triangle, cancellation on interior facets via `w2InfGradRep` trace
   equality across subdomains, and assembly of the interface normal flux integral along `Γ`.
2. **Composite trapezoidal quadrature upper bound (`lem_quadrature_segment`, `lem_quadrature`,
   `lem_quadrature_jumpParam`)**: exact piecewise quadratic integral and upper bound
   `∫_0^L g^2 ≤ δ ∑_{i=1}^N g(i δ)^2`.

## Main declarations

* `Papers.«arxiv-2411.17564».lem_cont_sol`.
* `Papers.«arxiv-2411.17564».lem_quadrature_segment`, `lem_quadrature`, `lem_quadrature_jumpParam`.

## Source correspondence

* `main.tex` (`arXiv:2411.17564v2`):
  Appendix B (Lemma 9 and Lemma 10).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_17564

open Bornology ContinuousLinearMap Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient NNReal RealInnerProductSpace
  Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace

/-! ### 1. Continuous Weak-Solution Broken Green Identity (Lemma 9, `\label{lem:cont_sol}`) -/

section BrokenGreenIdentity

private def traceEuc2CLM : (Euc[2] →L[ℝ] Euc[2]) →L[ℝ] ℝ :=
  ∑ c : Fin 2, (EuclideanSpace.proj c).comp
    (ContinuousLinearMap.apply ℝ Euc[2] (EuclideanSpace.single c 1))

private lemma trace_toLinearMap_eq_traceEuc2CLM (L : Euc[2] →L[ℝ] Euc[2]) :
    LinearMap.trace ℝ Euc[2] L.toLinearMap = traceEuc2CLM L := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [LinearMap.trace_eq_sum_inner _ b, traceEuc2CLM, sum_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

private lemma setIntegral_simplex_w2Inf_green_poly (T : MeshSimplex[2])
    (u_T : TauCeti.Wkp volume (FiniteElement.simplexOpenInterior T) ∞ 2)
    (p : Module.polyFunSubmodule Euc[2] 1) :
    (∫ x in T.closedInterior,
      ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u_T) x, gradient (p : Euc[2] → ℝ) x⟫) +
    (∫ x in T.closedInterior,
      LinearMap.trace ℝ Euc[2] (TauCeti.Wkp.iteratedGradient 1 u_T x).toLinearMap *
        (p : Euc[2] → ℝ) x) =
    ∑ i : Fin 3, ∫ x in FiniteElement.simplexFace T i,
      ⟪FiniteElement.w2InfGradRep T u_T x, FiniteElement.simplexOutwardNormal T i⟫ *
        (p : Euc[2] → ℝ) x ∂μHE[2 - 1] := by
  obtain ⟨G_ext, hG_lip, hG_eq⟩ :=
    (FiniteElement.lipschitzOnWith_w2InfGradRep T u_T).extend_finite_dimension
  let K_nn : ℝ≥0 := lipschitzExtensionConstant Euc[2] * ‖TauCeti.Wkp.iteratedGradient 1 u_T‖₊
  let ρ : ℕ → ContDiffBump (0 : Euc[2]) := ContDiffBump.shrinking one_pos
  let Φ : ℕ → Euc[2] → Euc[2] := fun n ↦ (ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] G_ext
  have hp_cd : ContDiff ℝ (⊤ : ℕ∞) (p : Euc[2] → ℝ) :=
    (FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule p.2).contDiff
  have hΦ_cd (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (Φ n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (ρ n).contDiff_normed hG_lip.continuous.locallyIntegrable
  have hstep (n : ℕ) :
      (∫ x in T.closedInterior, ⟪Φ n x, gradient (p : Euc[2] → ℝ) x⟫) +
      (∫ x in T.closedInterior, traceEuc2CLM (fderiv ℝ (Φ n) x) * (p : Euc[2] → ℝ) x) =
      ∑ i : Fin 3, ∫ x in FiniteElement.simplexFace T i,
        ⟪Φ n x, FiniteElement.simplexOutwardNormal T i⟫ * (p : Euc[2] → ℝ) x ∂μHE[2 - 1] := by
    have hsm : ContDiff ℝ 1 (fun x ↦ (p : Euc[2] → ℝ) x • Φ n x) :=
      (hp_cd.smul (hΦ_cd n)).of_le (by simp)
    have hgg := FiniteElement.setIntegral_simplex_closedInterior_trace_fderiv T hsm
    have hlhs (x : Euc[2]) :
        LinearMap.trace ℝ Euc[2] (fderiv ℝ (fun y ↦ (p : Euc[2] → ℝ) y • Φ n y) x).toLinearMap =
          ⟪Φ n x, gradient (p : Euc[2] → ℝ) x⟫ +
            traceEuc2CLM (fderiv ℝ (Φ n) x) * (p : Euc[2] → ℝ) x := by
      have hdp := ((hp_cd.of_le (by simp) : ContDiff ℝ 1 _).differentiable one_ne_zero x
        ).hasGradientAt.hasFDerivAt
      have hdΦ := ((hΦ_cd n).of_le (by simp) : ContDiff ℝ 1 _).differentiable one_ne_zero x
        |>.hasFDerivAt
      change LinearMap.trace ℝ Euc[2] (fderiv ℝ ((p : Euc[2] → ℝ) • Φ n) x).toLinearMap = _
      rw [(hdp.smul hdΦ).fderiv, ContinuousLinearMap.toLinearMap_add, map_add]
      have h1 : LinearMap.trace ℝ Euc[2]
          (((p : Euc[2] → ℝ) x • fderiv ℝ (Φ n) x : Euc[2] →L[ℝ] Euc[2]).toLinearMap) =
          traceEuc2CLM (fderiv ℝ (Φ n) x) * (p : Euc[2] → ℝ) x := by
        change LinearMap.trace ℝ Euc[2] ((p : Euc[2] → ℝ) x • (fderiv ℝ (Φ n) x).toLinearMap) = _
        rw [map_smul, smul_eq_mul, trace_toLinearMap_eq_traceEuc2CLM, mul_comm]
      have h2 : LinearMap.trace ℝ Euc[2]
          (((InnerProductSpace.toDual ℝ Euc[2] (gradient (p : Euc[2] → ℝ) x)).smulRight
            (Φ n x)).toLinearMap) = ⟪Φ n x, gradient (p : Euc[2] → ℝ) x⟫ := by
        let b := EuclideanSpace.basisFun (Fin 2) ℝ
        rw [LinearMap.trace_eq_sum_inner _ b]
        simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
          InnerProductSpace.toDual_apply_apply, real_inner_smul_right]
        rw [OrthonormalBasis.sum_inner_mul_inner b (gradient (p : Euc[2] → ℝ) x) (Φ n x),
          real_inner_comm]
      rw [h1, h2, add_comm]
    simp_rw [hlhs] at hgg
    have hi1 : IntegrableOn (fun x ↦ ⟪Φ n x, gradient (p : Euc[2] → ℝ) x⟫)
        T.closedInterior volume :=
      ((hΦ_cd n).continuous.inner ((hp_cd.of_le (by simp) : ContDiff ℝ 1 _
        ).continuous_gradient one_ne_zero)).continuousOn.integrableOn_compact
        (FiniteElement.isCompact_closedInterior T)
    have hi2 : IntegrableOn (fun x ↦ traceEuc2CLM (fderiv ℝ (Φ n) x) * (p : Euc[2] → ℝ) x)
        T.closedInterior volume :=
      ((traceEuc2CLM.continuous.comp ((hΦ_cd n).continuous_fderiv (by simp))).mul
        hp_cd.continuous).continuousOn.integrableOn_compact
        (FiniteElement.isCompact_closedInterior T)
    rw [integral_add hi1 hi2] at hgg
    refine hgg.trans (Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (.of_forall fun x ↦ ?_))
    change ⟪(p : Euc[2] → ℝ) x • Φ n x, FiniteElement.simplexOutwardNormal T i⟫ = _
    rw [real_inner_smul_left]; ring
  have hunif : TendstoUniformly Φ G_ext atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution
      (ContDiffBump.tendsto_rOut_shrinking one_pos) hG_lip.uniformContinuous
  obtain ⟨M_p, hM_p⟩ := (FiniteElement.isCompact_closedInterior T).exists_bound_of_continuousOn
    hp_cd.continuous.continuousOn
  obtain ⟨M_gp, hM_gp⟩ := (FiniteElement.isCompact_closedInterior T).exists_bound_of_continuousOn
    ((hp_cd.of_le (by simp) : ContDiff ℝ 1 _).continuous_gradient one_ne_zero).continuousOn
  obtain ⟨M_G, hM_G⟩ := (FiniteElement.isCompact_closedInterior T).exists_bound_of_continuousOn
    hG_lip.continuous.continuousOn
  have hMG_nn : 0 ≤ M_G + 1 := by
    linarith [norm_nonneg (G_ext (T.points 0)), hM_G (T.points 0) (T.point_mem_closedInterior 0)]
  have hΦ_bdd_cl : ∀ᶠ n in atTop, ∀ x ∈ T.closedInterior, ‖Φ n x‖ ≤ M_G + 1 := by
    filter_upwards [Metric.tendstoUniformly_iff.mp hunif 1 one_pos] with n hn x hx
    have hd : ‖Φ n x - G_ext x‖ < 1 := by simpa [dist_eq_norm, norm_sub_rev] using hn x
    linarith [norm_sub_norm_le (Φ n x) (G_ext x), hM_G x hx]
  have hlim_rhs : Tendsto (fun n ↦ ∑ i : Fin 3, ∫ x in FiniteElement.simplexFace T i,
        ⟪Φ n x, FiniteElement.simplexOutwardNormal T i⟫ * (p : Euc[2] → ℝ) x ∂μHE[2 - 1]) atTop
      (𝓝 (∑ i : Fin 3, ∫ x in FiniteElement.simplexFace T i,
        ⟪FiniteElement.w2InfGradRep T u_T x, FiniteElement.simplexOutwardNormal T i⟫ *
          (p : Euc[2] → ℝ) x ∂μHE[2 - 1])) := by
    have h_i (i : Fin 3) : Tendsto (fun n ↦ ∫ x in FiniteElement.simplexFace T i,
          ⟪Φ n x, FiniteElement.simplexOutwardNormal T i⟫ * (p : Euc[2] → ℝ) x ∂μHE[2 - 1]) atTop
        (𝓝 (∫ x in FiniteElement.simplexFace T i,
          ⟪FiniteElement.w2InfGradRep T u_T x, FiniteElement.simplexOutwardNormal T i⟫ *
            (p : Euc[2] → ℝ) x ∂μHE[2 - 1])) := by
      have : IsFiniteMeasure ((μHE[2 - 1]).restrict (FiniteElement.simplexFace T i)) :=
        ⟨by simp [FiniteElement.euclideanHausdorffMeasure_simplexFace_lt_top T i]⟩
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (M_G + 1) * M_p)
        (.of_forall fun n ↦
          (((hΦ_cd n).continuous.inner continuous_const).mul hp_cd.continuous).aestronglyMeasurable)
        ?_ (integrable_const _) ?_
      · filter_upwards [hΦ_bdd_cl] with n hn
        refine (ae_restrict_iff' (FiniteElement.measurableSet_simplexFace T i)).mpr
          (.of_forall fun x hx ↦ ?_)
        have hxT := (FiniteElement.mem_simplexFace_iff.mp hx).1
        rw [Real.norm_eq_abs, abs_mul]
        calc |⟪Φ n x, FiniteElement.simplexOutwardNormal T i⟫| * |(p : Euc[2] → ℝ) x|
            ≤ (‖Φ n x‖ * ‖FiniteElement.simplexOutwardNormal T i‖) * ‖(p : Euc[2] → ℝ) x‖ :=
              mul_le_mul (abs_real_inner_le_norm _ _) (by rw [Real.norm_eq_abs]) (abs_nonneg _)
                (by positivity)
          _ ≤ (M_G + 1) * M_p := by
              rw [FiniteElement.norm_simplexOutwardNormal, mul_one]
              exact mul_le_mul (hn x hxT) (hM_p x hxT) (norm_nonneg _) hMG_nn
      · refine (ae_restrict_iff' (FiniteElement.measurableSet_simplexFace T i)).mpr
          (.of_forall fun x hx ↦ ?_)
        rw [hG_eq (FiniteElement.mem_simplexFace_iff.mp hx).1]
        exact ((hunif.tendsto_at x).inner tendsto_const_nhds).mul tendsto_const_nhds
    simp only [Fin.sum_univ_three]
    exact ((h_i 0).add (h_i 1)).add (h_i 2)
  have hlim_lhs1 : Tendsto
      (fun n ↦ ∫ x in T.closedInterior, ⟪Φ n x, gradient (p : Euc[2] → ℝ) x⟫) atTop
      (𝓝 (∫ x in T.closedInterior,
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u_T) x, gradient (p : Euc[2] → ℝ) x⟫)) := by
    have : IsFiniteMeasure (volume.restrict T.closedInterior) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact (FiniteElement.isCompact_closedInterior T).measure_lt_top⟩
    have hcongr : (∫ x in T.closedInterior, ⟪G_ext x, gradient (p : Euc[2] → ℝ) x⟫) =
        ∫ x in T.closedInterior,
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u_T) x, gradient (p : Euc[2] → ℝ) x⟫ := by
      rw [← Measure.restrict_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T)]
      refine integral_congr_ae ?_
      filter_upwards [FiniteElement.w2InfGradRep_ae_eq T u_T,
        ae_restrict_mem isOpen_interior.measurableSet] with x hx1 hx_mem
      rw [← hG_eq (interior_subset hx_mem), ← hx1]
    rw [← hcongr]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (M_G + 1) * M_gp)
      (.of_forall fun n ↦ ((hΦ_cd n).continuous.inner
        ((hp_cd.of_le (by simp) : ContDiff ℝ 1 _).continuous_gradient
          one_ne_zero)).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [hΦ_bdd_cl] with n hn
      refine (ae_restrict_iff' (FiniteElement.isClosed_closedInterior T).measurableSet).mpr
        (.of_forall fun x hx ↦ ?_)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hn x hx) (hM_gp x hx) (norm_nonneg _) hMG_nn)
    · exact (ae_restrict_iff' (FiniteElement.isClosed_closedInterior T).measurableSet).mpr
        (.of_forall fun x _ ↦ (hunif.tendsto_at x).inner tendsto_const_nhds)
  have hlim_lhs2 : Tendsto
      (fun n ↦ ∫ x in T.closedInterior, traceEuc2CLM (fderiv ℝ (Φ n) x) * (p : Euc[2] → ℝ) x) atTop
      (𝓝 (∫ x in T.closedInterior,
        LinearMap.trace ℝ Euc[2] (TauCeti.Wkp.iteratedGradient 1 u_T x).toLinearMap *
          (p : Euc[2] → ℝ) x)) := by
    have : IsFiniteMeasure (volume.restrict T.closedInterior) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact (FiniteElement.isCompact_closedInterior T).measure_lt_top⟩
    let H_ind : Euc[2] → Euc[2] →L[ℝ] Euc[2] :=
      (interior T.closedInterior).indicator (TauCeti.Wkp.iteratedGradient 1 u_T)
    have hH_memLp : MemLp H_ind (⊤ : ℝ≥0∞) volume :=
      (memLp_indicator_iff_restrict isOpen_interior.measurableSet.nullMeasurableSet).mpr
        (Lp.memLp (TauCeti.Wkp.iteratedGradient 1 u_T))
    have hweak : TauCeti.HasWeakFDerivOn volume (FiniteElement.simplexOpenInterior T)
        G_ext H_ind := by
      have h0 : TauCeti.HasWeakFDerivOn volume (FiniteElement.simplexOpenInterior T)
          (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u_T))
          (TauCeti.Wkp.iteratedGradient 1 u_T) := by
        rw [TauCeti.Wkp.gradient_firstOrder_one u_T]
        exact TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u_T
      refine (h0.congr_ae ?_).congr_ae_deriv ?_
      · filter_upwards [FiniteElement.w2InfGradRep_ae_eq T u_T,
          ae_restrict_mem isOpen_interior.measurableSet] with x hx1 hx_mem
        exact hx1.trans (hG_eq (interior_subset hx_mem))
      · filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx_mem
        exact (indicator_of_mem hx_mem _).symm
    have hae_conv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (ContDiffBump.tendsto_rOut_shrinking one_pos)
      (.of_forall fun n ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn one_pos n).le)
      (hH_memLp.locallyIntegrable le_top)
    have hcongr : (∫ x in T.closedInterior, traceEuc2CLM (H_ind x) * (p : Euc[2] → ℝ) x) =
        ∫ x in T.closedInterior,
          LinearMap.trace ℝ Euc[2] (TauCeti.Wkp.iteratedGradient 1 u_T x).toLinearMap *
            (p : Euc[2] → ℝ) x := by
      rw [← Measure.restrict_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T)]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx_mem
      dsimp only [H_ind]; rw [indicator_of_mem hx_mem, trace_toLinearMap_eq_traceEuc2CLM]
    rw [← hcongr]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ ‖traceEuc2CLM‖ * (K_nn : ℝ) * M_p)
      (.of_forall fun n ↦ ((traceEuc2CLM.continuous.comp ((hΦ_cd n).continuous_fderiv
        (by simp))).mul hp_cd.continuous).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · refine .of_forall fun n ↦ (ae_restrict_iff'
        (FiniteElement.isClosed_closedInterior T).measurableSet).mpr (.of_forall fun x hx ↦ ?_)
      have hf_le : ‖fderiv ℝ (Φ n) x‖ ≤ (K_nn : ℝ) :=
        norm_fderiv_le_of_lipschitz ℝ (hG_lip.normed_convolution (ρ n))
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (traceEuc2CLM.le_opNorm _) (norm_nonneg _)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hf_le (norm_nonneg _)) (hM_p x hx)
          (norm_nonneg _) (by positivity))
    · rw [← Measure.restrict_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T)]
      filter_upwards [ae_restrict_of_ae hae_conv,
        ae_restrict_mem isOpen_interior.measurableSet] with x hx_lim hx_mem
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_mem
      have hev : ∀ᶠ n in atTop, fderiv ℝ (Φ n) x =
          ((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] H_ind) x := by
        filter_upwards [(ContDiffBump.tendsto_rOut_shrinking one_pos).eventually
          (gt_mem_nhds hr_pos)] with n hn
        dsimp only [Φ]
        rw [← convolution_flip, hweak.fderiv_convolution_right hG_lip.continuous.locallyIntegrable
          (hH_memLp.locallyIntegrable le_top) _ (ρ n).contDiff_normed
          (ρ n).hasCompactSupport_normed x ?_, convolution_flip]
        intro y hy
        rw [(ρ n).tsupport_normed_eq, mem_closedBall, dist_zero_right] at hy
        exact hr_sub (by rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith)
      exact ((traceEuc2CLM.continuous.tendsto _ |>.comp hx_lim).congr'
        (hev.mono fun n hn ↦ by dsimp only [Function.comp_def]; rw [hn])).mul tendsto_const_nhds
  exact tendsto_nhds_unique ((hlim_lhs1.add hlim_lhs2).congr fun n ↦ hstep n) hlim_rhs

private lemma neg_trace_iteratedGradient_ae_eq_rhs (M : MortarInterfaceMesh)
    (f : Lp ℝ 2 (volume.restrict M.Ω)) (u : TauCeti.Wkp volume M.openDomain ∞ 2)
    (u₀ : TauCeti.w1p0Submodule volume M.openDomain 2)
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict M.Ω] TauCeti.W1p.value u₀.1)
    (hsol : IsWeakPoissonSolution M.openDomain f u₀) :
    (fun x ↦ -LinearMap.trace ℝ Euc[2] (TauCeti.Wkp.iteratedGradient 1 u x).toLinearMap)
      =ᵐ[volume.restrict M.Ω] (f : Euc[2] → ℝ) := by
  have : IsFiniteMeasure (volume.restrict (M.openDomain : Set Euc[2])) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact M.isBounded.measure_lt_top⟩
  let G := TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)
  let H := TauCeti.Wkp.iteratedGradient 1 u
  have hval_ae : (TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 u) : Euc[2] → ℝ)
      =ᵐ[volume.restrict M.Ω] TauCeti.W1p.value u₀.1 := by
    simpa [TauCeti.Wkp.value_firstOrder] using hu
  have hgrad_ae : (G : Euc[2] → Euc[2]) =ᵐ[volume.restrict M.Ω] TauCeti.W1p.gradient u₀.1 :=
    (((TauCeti.W1p.hasWeakFDerivOn (TauCeti.Wkp.firstOrder 1 u)).congr_ae hval_ae).ae_eq
      (TauCeti.W1p.hasWeakFDerivOn u₀.1)).mono fun _ hx ↦
        (InnerProductSpace.toDual ℝ Euc[2]).injective hx
  have hGH : TauCeti.HasWeakFDerivOn volume M.openDomain G H := by
    dsimp only [G, H]; rw [TauCeti.Wkp.gradient_firstOrder_one u]
    exact TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u
  have htr_mem : MemLp (fun x ↦ traceEuc2CLM (H x)) 2
      (volume.restrict (M.openDomain : Set Euc[2])) :=
    (traceEuc2CLM.comp_memLp' (Lp.memLp H)).mono_exponent le_top
  let trLp : Lp ℝ 2 (volume.restrict (M.openDomain : Set Euc[2])) := htr_mem.toLp _
  let f' : Lp ℝ 2 (volume.restrict (M.openDomain : Set Euc[2])) := f
  let Φ_lin : TauCeti.W1p volume M.openDomain 2 →L[ℝ] ℝ :=
    (innerSL ℝ (trLp + f')).comp TauCeti.W1p.valueL
  have htest (φ : 𝓓(M.openDomain, ℝ)) :
      Φ_lin (TauCeti.W1p.ofTestFunctionₗ volume M.openDomain 2 φ) = 0 := by
    dsimp only [Φ_lin, ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply,
      innerSL_apply_apply]
    rw [inner_add_left, L2.inner_def, L2.inner_def]
    have hi_f : (∫ x in M.Ω,
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume M.openDomain 2 φ) x * f x) =
        ∫ x in M.Ω, ⟪G x, gradient (φ : Euc[2] → ℝ) x⟫ := by
      have hp := hsol ⟨TauCeti.W1p.ofTestFunctionₗ volume M.openDomain 2 φ,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
      have h1 : (∫ x in M.Ω,
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume M.openDomain 2 φ) x * f x) =
          ∫ x in M.Ω, f x *
            TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume M.openDomain 2 φ) x :=
        integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
      have h2 : (∫ x in M.Ω, ⟪TauCeti.W1p.gradient u₀.1 x,
          TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume M.openDomain 2 φ) x⟫) =
          ∫ x in M.Ω, ⟪G x, gradient (φ : Euc[2] → ℝ) x⟫ := by
        have hgt := TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := M.openDomain)
          2 φ
        rw [← TauCeti.W1p.gradient_ofTestFunctionₗ] at hgt
        refine integral_congr_ae ?_
        filter_upwards [hgrad_ae, hgt] with x hx1 hx2
        rw [← hx1, hx2]
      exact h1.trans (hp.symm.trans h2)
    have hi_tr : (∫ x in M.Ω,
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume M.openDomain 2 φ) x * trLp x) =
        -∫ x in M.Ω, ⟪G x, gradient (φ : Euc[2] → ℝ) x⟫ := by
      have hw := hGH.integral_inner_gradient_eq_neg_integral_smul_trace φ
      have hcongr1 : (∫ x in M.Ω,
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume M.openDomain 2 φ) x * trLp x) =
          ∫ x, (φ : Euc[2] → ℝ) x • LinearMap.trace ℝ Euc[2] (H x : Euc[2] →ₗ[ℝ] Euc[2]) := by
        rw [← integral_indicator M.isOpen.measurableSet]
        refine integral_congr_ae ?_
        have hind_eq : M.Ω.indicator (fun x ↦
            TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume M.openDomain 2 φ) x * trLp x)
            =ᵐ[volume] M.Ω.indicator (fun x ↦ (φ : Euc[2] → ℝ) x * traceEuc2CLM (H x)) := by
          rw [← ae_eq_restrict_iff_indicator_ae_eq M.isOpen.measurableSet]
          filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume)
            (Omega := M.openDomain) (p := 2) φ, htr_mem.coeFn_toLp] with x hx1 hx2
          dsimp only [trLp]; rw [hx1, hx2]
        refine hind_eq.trans (.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ M.Ω
        · change M.Ω.indicator (fun x ↦ (φ : Euc[2] → ℝ) x * traceEuc2CLM (H x)) x =
            (φ : Euc[2] → ℝ) x • LinearMap.trace ℝ Euc[2] (H x : Euc[2] →ₗ[ℝ] Euc[2])
          rw [indicator_of_mem hx, trace_toLinearMap_eq_traceEuc2CLM, smul_eq_mul]
        · change M.Ω.indicator (fun x ↦ (φ : Euc[2] → ℝ) x * traceEuc2CLM (H x)) x =
            (φ : Euc[2] → ℝ) x • LinearMap.trace ℝ Euc[2] (H x : Euc[2] →ₗ[ℝ] Euc[2])
          have hφ0 : (φ : Euc[2] → ℝ) x = 0 :=
            (notMem_tsupport_iff_eventuallyEq.mp fun ht ↦ hx (φ.tsupport_subset ht)).eq_of_nhds
          rw [indicator_of_notMem hx, hφ0, zero_smul]
      have hcongr2 : (∫ x, ⟪gradient (φ : Euc[2] → ℝ) x, G x⟫) =
          ∫ x in M.Ω, ⟪G x, gradient (φ : Euc[2] → ℝ) x⟫ := by
        rw [← integral_indicator M.isOpen.measurableSet]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ M.Ω
        · rw [indicator_of_mem hx, real_inner_comm]
        · have hzero : (φ : Euc[2] → ℝ) =ᶠ[𝓝 x] 0 :=
            notMem_tsupport_iff_eventuallyEq.mp fun ht ↦ hx (φ.tsupport_subset ht)
          have hgr0 : gradient (φ : Euc[2] → ℝ) x = 0 := by
            change (InnerProductSpace.toDual ℝ Euc[2]).symm (fderiv ℝ (φ : Euc[2] → ℝ) x) = 0
            rw [hzero.fderiv_eq, fderiv_zero, Pi.zero_apply, map_zero]
          change ⟪gradient (φ : Euc[2] → ℝ) x, G x⟫ =
            M.Ω.indicator (fun x ↦ ⟪G x, gradient (φ : Euc[2] → ℝ) x⟫) x
          rw [indicator_of_notMem hx, hgr0, inner_zero_left]
      rw [hcongr1, ← hcongr2, hw, neg_neg]
    have hcomm_tr : (∫ x in (M.openDomain : Set Euc[2]),
        ⟪(trLp : Euc[2] → ℝ) x,
          (TauCeti.W1p.valueL (TauCeti.W1p.ofTestFunctionₗ volume M.openDomain 2 φ) :
            Euc[2] → ℝ) x⟫) =
        ∫ x in M.Ω,
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume M.openDomain 2 φ) x * trLp x :=
      integral_congr_ae (.of_forall fun x ↦ by
        change ⟪(trLp : Euc[2] → ℝ) x,
          (TauCeti.W1p.valueL (TauCeti.W1p.ofTestFunctionₗ volume M.openDomain 2 φ) :
            Euc[2] → ℝ) x⟫ =
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume M.openDomain 2 φ) x * trLp x
        rw [TauCeti.W1p.valueL_apply, RCLike.inner_apply, conj_trivial, mul_comm])
    have hcomm_f : (∫ x in (M.openDomain : Set Euc[2]),
        ⟪(f' : Euc[2] → ℝ) x,
          (TauCeti.W1p.valueL (TauCeti.W1p.ofTestFunctionₗ volume M.openDomain 2 φ) :
            Euc[2] → ℝ) x⟫) =
        ∫ x in M.Ω,
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume M.openDomain 2 φ) x * f x :=
      integral_congr_ae (.of_forall fun x ↦ by
        change ⟪(f' : Euc[2] → ℝ) x,
          (TauCeti.W1p.valueL (TauCeti.W1p.ofTestFunctionₗ volume M.openDomain 2 φ) :
            Euc[2] → ℝ) x⟫ =
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume M.openDomain 2 φ) x *
            (f' : Euc[2] → ℝ) x
        rw [TauCeti.W1p.valueL_apply, RCLike.inner_apply, conj_trivial, mul_comm])
    rw [hcomm_tr, hcomm_f]
    linarith
  have hw0 : ∀ v ∈ TauCeti.w1p0Submodule volume M.openDomain 2, Φ_lin v = 0 :=
    fun v hv ↦ TauCeti.w1p0Submodule_subset_of_isClosed
      (isClosed_eq Φ_lin.continuous continuous_const) htest hv
  have horth :
      Set.range (TauCeti.W1p0.valueL (mu := volume) (Omega := M.openDomain) (p := 2)) ⊆
      {y : Lp ℝ 2 (volume.restrict (M.openDomain : Set Euc[2])) |
        innerSL ℝ (trLp + f') y = 0} := by
    rintro _ ⟨v, rfl⟩
    change innerSL ℝ (trLp + f') (TauCeti.W1p0.valueL v) = 0
    rw [TauCeti.W1p0.valueL_apply]
    simpa only [Φ_lin, ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply] using hw0 v.1 v.2
  have hcl : trLp + f' ∈ {y : Lp ℝ 2 (volume.restrict (M.openDomain : Set Euc[2])) |
      innerSL ℝ (trLp + f') y = 0} := by
    have hd :=
      (TauCeti.W1p0.denseRange_valueL_two (mu := volume) (Omega := M.openDomain)).closure_eq
    exact closure_minimal horth
      (isClosed_eq (innerSL ℝ (trLp + f')).continuous continuous_const)
      (hd.symm ▸ mem_univ _)
  have htr_eq : trLp = -f' := eq_neg_of_add_eq_zero_left (inner_self_eq_zero.mp hcl)
  filter_upwards [htr_mem.coeFn_toLp, Lp.coeFn_neg f'] with x hx1 hx2
  rw [trace_toLinearMap_eq_traceEuc2CLM]
  have hval : (trLp : Euc[2] → ℝ) x =
      (-f' : Lp ℝ 2 (volume.restrict (M.openDomain : Set Euc[2]))) x :=
    congrArg (fun z : Lp ℝ 2 (volume.restrict (M.openDomain : Set Euc[2])) ↦
      (z : Euc[2] → ℝ) x) htr_eq
  change -traceEuc2CLM (H x) = (f' : Euc[2] → ℝ) x
  linarith [show (trLp : Euc[2] → ℝ) x = traceEuc2CLM (H x) from hx1,
    show (-f' : Lp ℝ 2 (volume.restrict (M.openDomain : Set Euc[2]))) x = -(f' : Euc[2] → ℝ) x
      from hx2]

private lemma subdomain_green_identity (M : MortarInterfaceMesh)
    (f : Lp ℝ 2 (volume.restrict M.Ω)) (u : TauCeti.Wkp volume M.openDomain ∞ 2)
    (u₀ : TauCeti.w1p0Submodule volume M.openDomain 2)
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict M.Ω] TauCeti.W1p.value u₀.1)
    (hsol : IsWeakPoissonSolution M.openDomain f u₀)
    {U : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
    (hmesh : IsConformingSimplicialMesh U mesh) (hU_sub : U ⊆ M.Ω) {sign : ℝ}
    (hsign : sign = 1 ∨ sign = -1) (hU_side : ∀ z ∈ U, sign * ⟪z - M.x₀, M.n_Γ⟫ < 0)
    (hcov_int : (⋃ b ∈ mortarIntFacets U mesh M.gamma,
      FiniteElement.simplexFace b.1 b.2) = M.gamma)
    (hedges_int : ∀ b ∈ mortarIntFacets U mesh M.gamma,
      ∃ a c : Fin (M.N + 2), a < c ∧ c.1 ≤ a.1 + 2 ∧
        FiniteElement.simplexFace b.1 b.2 = segment ℝ (M.node a) (M.node c))
    (v_fe : FiniteElement.ConformingScalarFE hmesh.toConformingMesh 1)
    (hv_ext : v_fe ∈ FiniteElement.zeroOnFacetsScalarSubmodule hmesh.toConformingMesh 1
      (mortarExtFacets U mesh M.gamma)) :
    (∫ x in U, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, v_fe.grad x⟫) -
    (∫ x in U, (f : Euc[2] → ℝ) x * v_fe x) =
    sign * ∫ s in (0 : ℝ)..M.L,
      ⟪mortarInterfaceGrad M u s, M.n_Γ⟫ * v_fe (M.x₀ + s • M.t_Γ) := by
  have : IsFiniteMeasure (volume.restrict (M.openDomain : Set Euc[2])) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact M.isBounded.measure_lt_top⟩
  let G := TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)
  have htr_f := neg_trace_iteratedGradient_ae_eq_rhs M f u u₀ hu hsol
  have hi_grad : IntegrableOn (fun x ↦ ⟪G x, v_fe.grad x⟫) U volume :=
    MeasureTheory.MemLp.integrable_inner
      (((Lp.memLp G).mono_exponent le_top).mono_measure (Measure.restrict_mono hU_sub le_rfl))
      (FiniteElement.memLp_piecewiseGrad hmesh.toConformingMesh v_fe.toSubmoduleLM)
  have hi_rhs : IntegrableOn (fun x ↦ (f : Euc[2] → ℝ) x * v_fe x) U volume :=
    FiniteElement.integrableOn_mul_of_memLp
      ((Lp.memLp f).mono_measure (Measure.restrict_mono hU_sub le_rfl))
      (FiniteElement.memLp_scalarFE_value hmesh.toConformingMesh v_fe)
  rw [hmesh.setIntegral_eq_sum_closedInterior hi_grad,
    hmesh.setIntegral_eq_sum_closedInterior hi_rhs, ← Finset.sum_sub_distrib]
  let _ : DecidablePred (fun T : MeshSimplex[2] ↦ T ∈ mesh) := fun _ ↦ Classical.dec _
  let faceTerm (b : MeshSimplex[2] × Fin 3) : ℝ :=
    if hT : b.1 ∈ mesh then
      ∫ x in FiniteElement.simplexFace b.1 b.2,
        ⟪FiniteElement.w2InfGradRep b.1 (cellW2Inf ((hmesh.interior_subset hT).trans hU_sub) u) x,
          FiniteElement.simplexOutwardNormal b.1 b.2⟫ * v_fe x ∂μHE[2 - 1]
    else 0
  have hcell_eq (T : MeshSimplex[2]) (hT : T ∈ mesh) :
      (∫ x in T.closedInterior, ⟪G x, v_fe.grad x⟫) -
      (∫ x in T.closedInterior, (f : Euc[2] → ℝ) x * v_fe x) =
      ∑ i : Fin 3, faceTerm (T, i) := by
    have hT_Ω : interior T.closedInterior ⊆ M.Ω := (hmesh.interior_subset hT).trans hU_sub
    let p_T := FiniteElement.localPolyRep hT v_fe.toSubmoduleLM
    have hgreen := setIntegral_simplex_w2Inf_green_poly T (cellW2Inf hT_Ω u) p_T
    have hc1 : (∫ x in T.closedInterior, ⟪G x, v_fe.grad x⟫) =
        ∫ x in T.closedInterior,
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (cellW2Inf hT_Ω u)) x,
            gradient (p_T : Euc[2] → ℝ) x⟫ := by
      have hg_ae : (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (cellW2Inf hT_Ω u)) :
          Euc[2] → Euc[2]) =ᵐ[volume.restrict T.closedInterior] G := by
        rw [← Measure.restrict_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T),
          TauCeti.Wkp.gradient_firstOrder_one]
        dsimp only [G]
        rw [cellW2Inf_def, TauCeti.Wkp.gradient_firstOrder_one,
          TauCeti.Wkp.lowerOrder_restrictL (hU := hT_Ω) 1 u]
        exact TauCeti.Wkp.iteratedGradient_restrictL_ae (hU := hT_Ω) 0 (TauCeti.Wkp.lowerOrder 1 u)
      refine integral_congr_ae ?_
      filter_upwards [hg_ae,
        hmesh.toConformingMesh.piecewiseGrad_ae_eq_on_closedInterior hT v_fe.toSubmoduleLM]
        with x hx1 hx2
      rw [hx1]; congr 1
    have hc2 : -(∫ x in T.closedInterior, (f : Euc[2] → ℝ) x * v_fe x) =
        ∫ x in T.closedInterior,
          LinearMap.trace ℝ Euc[2]
            (TauCeti.Wkp.iteratedGradient 1 (cellW2Inf hT_Ω u) x).toLinearMap *
            (p_T : Euc[2] → ℝ) x := by
      rw [← integral_neg,
        ← Measure.restrict_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T)]
      have hrl : (TauCeti.Wkp.iteratedGradient 1 (cellW2Inf hT_Ω u) :
          Euc[2] → TauCeti.IteratedGradient Euc[2] 1) =ᵐ[
          volume.restrict (FiniteElement.simplexOpenInterior T : Set Euc[2])]
          TauCeti.Wkp.iteratedGradient 1 u := by
        rw [cellW2Inf_def]; exact TauCeti.Wkp.iteratedGradient_restrictL_ae (hU := hT_Ω) 1 u
      refine integral_congr_ae ?_
      filter_upwards [hrl, ae_restrict_of_ae_restrict_of_subset hT_Ω htr_f,
        ae_restrict_mem isOpen_interior.measurableSet] with x hx1 hx2 hx_mem
      have hp_eq : v_fe x = (p_T : Euc[2] → ℝ) x :=
        FiniteElement.eqOn_localPolyRep hT v_fe.toSubmoduleLM (interior_subset hx_mem)
      change -((f : Euc[2] → ℝ) x * v_fe x) = _
      have hx1' : (TauCeti.Wkp.iteratedGradient 1 (cellW2Inf hT_Ω u) x :
          Euc[2] →L[ℝ] Euc[2]) = TauCeti.Wkp.iteratedGradient 1 u x := hx1
      rw [hx1', ← hx2, hp_eq]; ring
    have hc3 : (∑ i : Fin 3, ∫ x in FiniteElement.simplexFace T i,
        ⟪FiniteElement.w2InfGradRep T (cellW2Inf hT_Ω u) x,
          FiniteElement.simplexOutwardNormal T i⟫ * (p_T : Euc[2] → ℝ) x ∂μHE[2 - 1]) =
        ∑ i : Fin 3, faceTerm (T, i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [faceTerm]; simp only [hT, ↓reduceDIte]
      refine setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace T i) fun x hx ↦ ?_
      have hp_eq : v_fe x = (p_T : Euc[2] → ℝ) x :=
        FiniteElement.eqOn_localPolyRep hT v_fe.toSubmoduleLM
          (FiniteElement.mem_simplexFace_iff.mp hx).1
      change _ * (p_T : Euc[2] → ℝ) x = _ * v_fe x
      rw [hp_eq]
    linarith
  rw [Finset.sum_congr rfl hcell_eq,
    FiniteElement.sum_mesh_facets_eq_boundary_add_interior U mesh faceTerm,
    (isBoundaryFacetPartition_mortar U mesh M.gamma).sum_boundary_eq_dirichlet_add_neumann
      faceTerm]
  have hint_zero : ∑ p ∈ FiniteElement.interiorMeshFacets U mesh, faceTerm p = 0 := by
    let hm := hmesh.toConformingMesh
    have hbij : ∑ p ∈ FiniteElement.interiorMeshFacets U mesh, faceTerm (hm.interiorPartner p) =
        ∑ p ∈ FiniteElement.interiorMeshFacets U mesh, faceTerm p :=
      Finset.sum_nbij hm.interiorPartner (fun _ hp ↦ (hm.interiorPartner_spec hp).1)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ by
          have := congrArg hm.interiorPartner heq
          rwa [hm.interiorPartner_interiorPartner hp₁, hm.interiorPartner_interiorPartner hp₂]
            at this)
        (fun q hq ↦ ⟨hm.interiorPartner q, (hm.interiorPartner_spec hq).1,
          hm.interiorPartner_interiorPartner hq⟩) fun _ _ ↦ rfl
    have h2S : (∑ p ∈ FiniteElement.interiorMeshFacets U mesh, faceTerm p) +
        (∑ p ∈ FiniteElement.interiorMeshFacets U mesh, faceTerm p) = 0 := by
      nth_rw 1 [← hbij]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      obtain ⟨hq, hface_eq, hnorm_eq⟩ := hm.interiorPartner_spec hp
      have hp_T : p.1 ∈ mesh := (FiniteElement.mem_interiorMeshFacets_iff.mp hp).1
      have hq_T : (hm.interiorPartner p).1 ∈ mesh :=
        (FiniteElement.mem_interiorMeshFacets_iff.mp hq).1
      have hopen_U : FiniteElement.openSimplexFace p.1 p.2 ⊆ U :=
        (hm.facet_dichotomy hp_T p.2).resolve_left
          (FiniteElement.mem_interiorMeshFacets_iff.mp hp).2 |>.1
      dsimp only [faceTerm]
      simp only [hq_T, hp_T, ↓reduceDIte, ← hface_eq, hnorm_eq]
      have hint_face (T : MeshSimplex[2]) (hT : T ∈ mesh) (S : Set Euc[2])
          (hS_sub : S ⊆ T.closedInterior) (hS_cpt : IsCompact S) (hS_m : MeasurableSet S)
          (hS_fin : μHE[2 - 1] S < (⊤ : ℝ≥0∞)) (ν : Euc[2]) :
          IntegrableOn (fun x ↦
            ⟪FiniteElement.w2InfGradRep T (cellW2Inf ((hmesh.interior_subset hT).trans hU_sub) u) x,
              ν⟫ * v_fe x) S μHE[2 - 1] := by
        have : IsFiniteMeasure ((μHE[2 - 1]).restrict S) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hS_fin⟩
        have hc : ContinuousOn (fun x ↦
            ⟪FiniteElement.w2InfGradRep T (cellW2Inf ((hmesh.interior_subset hT).trans hU_sub) u) x,
              ν⟫ * v_fe x) S :=
          (((FiniteElement.continuousOn_w2InfGradRep T _).mono hS_sub).inner
            continuousOn_const).mul
            (v_fe.continuousOn_closure.mono (hS_sub.trans (hmesh.closedInterior_subset_closure hT)))
        obtain ⟨C, hC⟩ := hS_cpt.exists_bound_of_continuousOn hc
        exact MeasureTheory.Integrable.of_bound (hc.aestronglyMeasurable hS_m) C
          ((ae_restrict_iff' hS_m).mpr (.of_forall hC))
      have hi_q := hint_face (hm.interiorPartner p).1 hq_T (FiniteElement.simplexFace p.1 p.2)
        (hface_eq ▸ inter_subset_left) (FiniteElement.isCompact_simplexFace p.1 p.2)
        (FiniteElement.measurableSet_simplexFace p.1 p.2)
        (FiniteElement.euclideanHausdorffMeasure_simplexFace_lt_top p.1 p.2)
        (-FiniteElement.simplexOutwardNormal p.1 p.2)
      have hi_p := hint_face p.1 hp_T (FiniteElement.simplexFace p.1 p.2)
        inter_subset_left (FiniteElement.isCompact_simplexFace p.1 p.2)
        (FiniteElement.measurableSet_simplexFace p.1 p.2)
        (FiniteElement.euclideanHausdorffMeasure_simplexFace_lt_top p.1 p.2)
        (FiniteElement.simplexOutwardNormal p.1 p.2)
      rw [← integral_add hi_q hi_p]
      have hae_open : ∀ᵐ x ∂(μHE[2 - 1]).restrict (FiniteElement.simplexFace p.1 p.2),
          x ∈ FiniteElement.openSimplexFace p.1 p.2 := by
        rw [eventually_iff, MeasureTheory.mem_ae_iff, Measure.restrict_apply'
          (FiniteElement.measurableSet_simplexFace p.1 p.2), Set.inter_comm]
        exact FiniteElement.euclideanHausdorffMeasure_simplexFace_diff_openSimplexFace_eq_zero
          p.1 p.2
      have hzero_ae : (fun x ↦
          ⟪FiniteElement.w2InfGradRep (hm.interiorPartner p).1
            (cellW2Inf ((hmesh.interior_subset hq_T).trans hU_sub) u) x,
            -FiniteElement.simplexOutwardNormal p.1 p.2⟫ * v_fe x +
          ⟪FiniteElement.w2InfGradRep p.1
            (cellW2Inf ((hmesh.interior_subset hp_T).trans hU_sub) u) x,
            FiniteElement.simplexOutwardNormal p.1 p.2⟫ * v_fe x)
          =ᵐ[(μHE[2 - 1]).restrict (FiniteElement.simplexFace p.1 p.2)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae_open] with x hx_open
        have hx_face : x ∈ FiniteElement.simplexFace p.1 p.2 := by
          rw [FiniteElement.mem_simplexFace_iff]
          obtain ⟨hb0, hbpos⟩ := FiniteElement.mem_openSimplexFace_iff.mp hx_open
          refine ⟨(FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg _ _).mpr
            fun j ↦ ?_, hb0⟩
          by_cases hj : j = p.2
          · subst hj; exact hb0.ge
          · exact (hbpos j hj).le
        have hgeq := w2InfGradRep_cellW2Inf_eq_of_mem_Ω M u
          ((hmesh.interior_subset hq_T).trans hU_sub)
          ((hmesh.interior_subset hp_T).trans hU_sub)
          (FiniteElement.mem_simplexFace_iff.mp (hface_eq ▸ hx_face)).1
          (FiniteElement.mem_simplexFace_iff.mp hx_face).1 (hU_sub (hopen_U hx_open))
        change ⟪FiniteElement.w2InfGradRep (hm.interiorPartner p).1 _ x,
            -FiniteElement.simplexOutwardNormal p.1 p.2⟫ * v_fe x + _ = 0
        rw [hgeq, inner_neg_right]; ring
      exact (integral_congr_ae hzero_ae).trans (MeasureTheory.integral_zero _ _)
    linarith
  have hext_zero : ∑ b ∈ mortarExtFacets U mesh M.gamma, faceTerm b = 0 := by
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hb_T : b.1 ∈ mesh :=
      (FiniteElement.mem_boundaryMeshFacets_iff.mp (mem_mortarExtFacets_iff.mp hb).1).1
    dsimp only [faceTerm]; simp only [hb_T, ↓reduceDIte]
    have h0 : Set.EqOn (fun x ↦
        ⟪FiniteElement.w2InfGradRep b.1 (cellW2Inf ((hmesh.interior_subset hb_T).trans hU_sub) u) x,
          FiniteElement.simplexOutwardNormal b.1 b.2⟫ * v_fe x) (fun _ ↦ (0 : ℝ))
        (FiniteElement.simplexFace b.1 b.2) := fun x hx ↦ by
      change _ * v_fe x = 0; rw [hv_ext b hb x hx, mul_zero]
    exact (setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace b.1 b.2) h0).trans
      (MeasureTheory.integral_zero _ _)
  rw [hint_zero, hext_zero, zero_add, add_zero]
  let g_vec (x : Euc[2]) : ℝ :=
    sign * (⟪mortarInterfaceGrad M u ⟪x - M.x₀, M.t_Γ⟫, M.n_Γ⟫ * v_fe x)
  have hface_int_eq (b : MeshSimplex[2] × Fin 3) (hb : b ∈ mortarIntFacets U mesh M.gamma) :
      faceTerm b = ∫ x in FiniteElement.simplexFace b.1 b.2, g_vec x ∂μHE[2 - 1] := by
    have hb_T : b.1 ∈ mesh :=
      (FiniteElement.mem_boundaryMeshFacets_iff.mp (mem_mortarIntFacets_iff.mp hb).1).1
    obtain ⟨a, c, hac, _, hface⟩ := hedges_int b hb
    have hnorm := simplexOutwardNormal_mortarIntFacet hmesh hsign hU_side hb_T hac hface
    dsimp only [faceTerm]; simp only [hb_T, ↓reduceDIte]
    refine setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace b.1 b.2) fun x hx ↦ ?_
    rw [hface, node_segment_eq_image_Icc M hac.le] at hx
    rcases hx with ⟨s, hs, rfl⟩
    have ha0 : 0 ≤ M.nodeParam a := mul_nonneg (Nat.cast_nonneg _) (half_pos M.h_pos).le
    have hcL : M.nodeParam c ≤ M.L := by
      rw [M.nodeParam_def, M.L_def, M.L_eq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ c.2)
        (half_pos M.h_pos).le
    have hsub_ac : ∀ r ∈ Set.Icc (M.nodeParam a) (M.nodeParam c),
        M.x₀ + r • M.t_Γ ∈ b.1.closedInterior := fun r hr ↦ by
      have hm : M.x₀ + r • M.t_Γ ∈ FiniteElement.simplexFace b.1 b.2 := by
        rw [hface, node_segment_eq_image_Icc M hac.le]; exact ⟨r, hr, rfl⟩
      exact (FiniteElement.mem_simplexFace_iff.mp hm).1
    have hgrad_s := mortarInterfaceGrad_eq_w2InfGradRep_on_Icc M u
      ((hmesh.interior_subset hb_T).trans hU_sub) ha0
      (mul_lt_mul_of_pos_right (by exact_mod_cast hac) (half_pos M.h_pos)) hcL hsub_ac s hs
    have hproj : ⟪(M.x₀ + s • M.t_Γ) - M.x₀, M.t_Γ⟫ = s := by
      rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, M.norm_t_Γ,
        one_pow, mul_one]
    dsimp only [g_vec]
    rw [hnorm, hproj, hgrad_s, real_inner_smul_right]; ring
  rw [Finset.sum_congr rfl hface_int_eq]
  have hg_cont : ContinuousOn g_vec M.gamma := by
    have hproj_maps : Set.MapsTo (fun x : Euc[2] ↦ ⟪x - M.x₀, M.t_Γ⟫) M.gamma (Set.Icc 0 M.L) := by
      rw [M.gamma_eq_image_Icc]; rintro _ ⟨s, hs, rfl⟩
      simpa [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        M.norm_t_Γ] using hs
    have hv_maps : Set.MapsTo id M.gamma (closure U) := fun x hx ↦ by
      rcases mem_iUnion₂.mp (hcov_int.symm ▸ hx) with ⟨b, hb, hxb⟩
      exact hmesh.closedInterior_subset_closure
        ((FiniteElement.mem_boundaryMeshFacets_iff.mp (mem_mortarIntFacets_iff.mp hb).1).1)
        (FiniteElement.mem_simplexFace_iff.mp hxb).1
    exact continuousOn_const.mul
      ((((continuousOn_mortarInterfaceGrad M u).comp
        (((continuous_id.sub continuous_const).inner continuous_const).continuousOn)
        hproj_maps).inner continuousOn_const).mul
        (v_fe.continuousOn_closure.comp continuousOn_id hv_maps))
  have hint_union : IntegrableOn g_vec
      (⋃ b ∈ mortarIntFacets U mesh M.gamma, FiniteElement.simplexFace b.1 b.2) μHE[2 - 1] := by
    rw [integrableOn_finset_iUnion]
    intro b hb
    have : IsFiniteMeasure ((μHE[2 - 1]).restrict (FiniteElement.simplexFace b.1 b.2)) :=
      ⟨by simp [FiniteElement.euclideanHausdorffMeasure_simplexFace_lt_top b.1 b.2]⟩
    have hc : ContinuousOn g_vec (FiniteElement.simplexFace b.1 b.2) :=
      hg_cont.mono (mem_mortarIntFacets_iff.mp hb).2
    obtain ⟨C, hC⟩ := (FiniteElement.isCompact_simplexFace b.1 b.2).exists_bound_of_continuousOn hc
    exact MeasureTheory.Integrable.of_bound
      (hc.aestronglyMeasurable (FiniteElement.measurableSet_simplexFace b.1 b.2)) C
      ((ae_restrict_iff' (FiniteElement.measurableSet_simplexFace b.1 b.2)).mpr (.of_forall hC))
  have hbiUnion : ∑ b ∈ mortarIntFacets U mesh M.gamma,
      ∫ x in FiniteElement.simplexFace b.1 b.2, g_vec x ∂μHE[2 - 1] =
      ∫ x in ⋃ b ∈ mortarIntFacets U mesh M.gamma, FiniteElement.simplexFace b.1 b.2,
        g_vec x ∂μHE[2 - 1] :=
    (TauCeti.MeasureTheory.integral_biUnion_finset₀ (mortarIntFacets U mesh M.gamma)
      (fun b₁ hb₁ b₂ hb₂ hne ↦ hmesh.toConformingMesh.aeDisjoint_boundaryMeshFacets
        (mem_mortarIntFacets_iff.mp hb₁).1 (mem_mortarIntFacets_iff.mp hb₂).1 hne)
      (fun b _ ↦ (FiniteElement.measurableSet_simplexFace b.1 b.2).nullMeasurableSet)
      hint_union).symm
  rw [hbiUnion, hcov_int, M.gamma_eq_image_Icc,
    setIntegral_segment_hausdorff_eq_intervalIntegral M (M.L_def ▸ M.L_pos).le]
  dsimp only [g_vec]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hproj : ⟪(M.x₀ + s • M.t_Γ) - M.x₀, M.t_Γ⟫ = s := by
    rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, M.norm_t_Γ,
      one_pow, mul_one]
  exact congrArg (fun r ↦ ⟪mortarInterfaceGrad M u r, M.n_Γ⟫ * v_fe (M.x₀ + s • M.t_Γ)) hproj

/-- **Continuous weak-solution broken Green identity** on `Ω \ Γ` against any test function
`v_h ∈ BrokenMortarP1Space M`. -/
theorem lem_cont_sol (M : MortarInterfaceMesh) (f : Lp ℝ 2 (volume.restrict M.Ω))
    (u : TauCeti.Wkp volume M.openDomain ∞ 2)
    (u₀ : TauCeti.w1p0Submodule volume M.openDomain 2)
    (hu : (TauCeti.Wkp.value 2 u : Euc[2] → ℝ) =ᵐ[volume.restrict M.Ω] TauCeti.W1p.value u₀.1)
    (hsol : IsWeakPoissonSolution M.openDomain f u₀) (Dtilde : ℝ)
    (v_h : BrokenMortarP1Space M) :
    (∫ x in M.Ω_minus,
      ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, v_h.minus.1.grad x⟫) +
    (∫ x in M.Ω_plus,
      ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, v_h.plus.1.grad x⟫) -
    (∫ s in (0 : ℝ)..M.L, ⟪mortarInterfaceGrad M u s, M.n_Γ⟫ * v_h.jumpParam s) +
    Dtilde * (M.h / 2) *
      ∑ i : Fin M.N,
        interfaceJumpFun M.n_Γ (mortarLipschitzRep M u u₀ hu) (M.node (M.intNodeIdx i)) *
          v_h.jumpAtNode (M.intNodeIdx i) =
    mortarRhsForm M f v_h := by
  have hm := subdomain_green_identity M f u u₀ hu hsol M.hmesh_minus M.Ω_minus_subset
    (Or.inl rfl) (fun z hz ↦ by rw [one_mul]; exact (M.Ω_minus_eq ▸ hz).2)
    (M.gamma_def ▸ M.iUnion_intFacets_minus)
    (fun b hb ↦ by
      simpa only [MortarInterfaceMesh.gamma_def, MortarInterfaceMesh.node_def,
        MortarInterfaceMesh.nodeParam_def, MortarInterfaceMesh.t_Γ_def,
        MortarInterfaceMesh.L_def, smul_smul, mul_assoc] using M.intFacets_minus_edges b hb)
    v_h.minus.1 v_h.minus.2
  have hp := subdomain_green_identity M f u u₀ hu hsol M.hmesh_plus M.Ω_plus_subset
    (Or.inr rfl) (fun z hz ↦ by linarith [(M.Ω_plus_eq ▸ hz).2])
    (M.gamma_def ▸ M.iUnion_intFacets_plus)
    (fun b hb ↦ by
      simpa only [MortarInterfaceMesh.gamma_def, MortarInterfaceMesh.node_def,
        MortarInterfaceMesh.nodeParam_def, MortarInterfaceMesh.t_Γ_def,
        MortarInterfaceMesh.L_def, smul_smul, mul_assoc] using M.intFacets_plus_edges b hb)
    v_h.plus.1 v_h.plus.2
  have hpath : Continuous (fun s : ℝ ↦ M.x₀ + s • M.t_Γ) := by fun_prop
  have hL0 : 0 ≤ M.L := (M.L_def ▸ M.L_pos).le
  have hmaps_side : ∀ {U : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
      (hmesh : IsConformingSimplicialMesh U mesh),
      (⋃ b ∈ mortarIntFacets U mesh M.gamma, FiniteElement.simplexFace b.1 b.2) = M.gamma →
      Set.MapsTo (fun s : ℝ ↦ M.x₀ + s • M.t_Γ) (Set.Icc 0 M.L) (closure U) := by
    intro U mesh hmesh hcov s hs
    have hx : M.x₀ + s • M.t_Γ ∈ M.gamma := by rw [M.gamma_eq_image_Icc]; exact ⟨s, hs, rfl⟩
    rcases mem_iUnion₂.mp (hcov.symm ▸ hx) with ⟨b, hb, hxb⟩
    exact hmesh.closedInterior_subset_closure
      ((FiniteElement.mem_boundaryMeshFacets_iff.mp (mem_mortarIntFacets_iff.mp hb).1).1)
      (FiniteElement.mem_simplexFace_iff.mp hxb).1
  have hi_m : IntervalIntegrable
      (fun s ↦ ⟪mortarInterfaceGrad M u s, M.n_Γ⟫ * v_h.minus.1 (M.x₀ + s • M.t_Γ))
      volume 0 M.L := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hL0]
    exact ((continuousOn_mortarInterfaceGrad M u).inner continuousOn_const).mul
      (v_h.minus.1.continuousOn_closure.comp hpath.continuousOn
        (hmaps_side M.hmesh_minus (M.gamma_def ▸ M.iUnion_intFacets_minus)))
  have hi_p : IntervalIntegrable
      (fun s ↦ ⟪mortarInterfaceGrad M u s, M.n_Γ⟫ * v_h.plus.1 (M.x₀ + s • M.t_Γ))
      volume 0 M.L := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hL0]
    exact ((continuousOn_mortarInterfaceGrad M u).inner continuousOn_const).mul
      (v_h.plus.1.continuousOn_closure.comp hpath.continuousOn
        (hmaps_side M.hmesh_plus (M.gamma_def ▸ M.iUnion_intFacets_plus)))
  have hint_sub : (∫ s in (0 : ℝ)..M.L, ⟪mortarInterfaceGrad M u s, M.n_Γ⟫ * v_h.jumpParam s) =
      (∫ s in (0 : ℝ)..M.L,
        ⟪mortarInterfaceGrad M u s, M.n_Γ⟫ * v_h.minus.1 (M.x₀ + s • M.t_Γ)) -
      (∫ s in (0 : ℝ)..M.L,
        ⟪mortarInterfaceGrad M u s, M.n_Γ⟫ * v_h.plus.1 (M.x₀ + s • M.t_Γ)) := by
    rw [← intervalIntegral.integral_sub hi_m hi_p]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [BrokenMortarP1Space.jumpParam_def, BrokenMortarP1Space.traceMinus_def,
      BrokenMortarP1Space.tracePlus_def]
    ring
  have hjump_u : ∑ i : Fin M.N,
      interfaceJumpFun M.n_Γ (mortarLipschitzRep M u u₀ hu) (M.node (M.intNodeIdx i)) *
        v_h.jumpAtNode (M.intNodeIdx i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [interfaceJumpFun_eq_zero_of_continuous (continuous_mortarLipschitzRep M u u₀ hu),
        zero_mul]
  rw [hjump_u, mul_zero, add_zero, mortarRhsForm_def, hint_sub]
  linarith

end BrokenGreenIdentity

/-! ### 2. Composite Trapezoidal Quadrature Upper Bound (Lemma 10, `\label{lem:quadrature}`) -/

section QuadratureUpperBound

/-- Exact single-segment integral and quadratic trapezoidal upper bound on `[a, a + δ]`. -/
theorem lem_quadrature_segment {a δ : ℝ} (hδ : 0 ≤ δ) {g : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, g (a + t * δ) = (1 - t) * g a + t * g (a + δ)) :
    (∫ s in a..(a + δ), g s ^ 2 =
      (δ / 3) * g a ^ 2 + (δ / 3) * g a * g (a + δ) + (δ / 3) * g (a + δ) ^ 2) ∧
    ∫ s in a..(a + δ), g s ^ 2 ≤ (δ / 2) * g a ^ 2 + (δ / 2) * g (a + δ) ^ 2 := by
  have heq : ∫ s in a..(a + δ), g s ^ 2 =
      (δ / 3) * g a ^ 2 + (δ / 3) * g a * g (a + δ) + (δ / 3) * g (a + δ) ^ 2 := by
    rcases eq_or_lt_of_le hδ with rfl | hδ_pos
    · simp
    · have hchg := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
        (fun s ↦ g s ^ 2) hδ_pos.ne' a
      have hcongr : ∫ t in (0 : ℝ)..1, g (δ * t + a) ^ 2 =
          ∫ t in (0 : ℝ)..1,
            (g a ^ 2 + 2 * g a * (g (a + δ) - g a) * t + (g (a + δ) - g a) ^ 2 * t ^ 2) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at ht
        rw [show δ * t + a = a + t * δ by ring, hg t ht]; ring
      let F (x : ℝ) : ℝ :=
        g a ^ 2 * x + g a * (g (a + δ) - g a) * x ^ 2 + ((g (a + δ) - g a) ^ 2 / 3) * x ^ 3
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F
          (g a ^ 2 + 2 * g a * (g (a + δ) - g a) * t + (g (a + δ) - g a) ^ 2 * t ^ 2) t := by
        intro t _
        have hd1 : HasDerivAt (fun x : ℝ ↦ g a ^ 2 * x) (g a ^ 2) t := by
          simpa using (hasDerivAt_id t).const_mul (g a ^ 2)
        have hd2 : HasDerivAt (fun x : ℝ ↦ g a * (g (a + δ) - g a) * x ^ 2)
            (g a * (g (a + δ) - g a) * (2 * t)) t := by
          simpa [pow_one] using (hasDerivAt_pow 2 t).const_mul (g a * (g (a + δ) - g a))
        have hd3 : HasDerivAt (fun x : ℝ ↦ ((g (a + δ) - g a) ^ 2 / 3) * x ^ 3)
            (((g (a + δ) - g a) ^ 2 / 3) * (3 * t ^ 2)) t := by
          simpa using (hasDerivAt_pow 3 t).const_mul ((g (a + δ) - g a) ^ 2 / 3)
        convert (hd1.add hd2).add hd3 using 1; ring
      have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      rw [show δ * 0 + a = a by ring, show δ * 1 + a = a + δ by ring, hcongr, heval,
        smul_eq_mul] at hchg
      have hmul := congrArg (δ * ·) hchg
      dsimp only [F] at hmul
      rw [← mul_assoc, mul_inv_cancel₀ hδ_pos.ne', one_mul] at hmul
      linarith
  exact ⟨heq, by rw [heq]; nlinarith [sq_nonneg (g a - g (a + δ))]⟩

/-- **Composite trapezoidal upper bound for squared piecewise-affine functions** vanishing at the
endpoints `0` and `(N + 1) * δ`. -/
theorem lem_quadrature {N : ℕ} {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ}
    (hg : IsPiecewiseAffineOnPartition N δ g) (hg0 : g 0 = 0)
    (hgL : g (((N + 1 : ℕ) : ℝ) * δ) = 0) :
    ∫ s in (0 : ℝ)..(((N + 1 : ℕ) : ℝ) * δ), g s ^ 2 ≤
      δ * ∑ i : Fin N, g ((i.succ : ℝ) * δ) ^ 2 := by
  have hint : IntervalIntegrable (fun s ↦ g s ^ 2) volume 0 (((N + 1 : ℕ) : ℝ) * δ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (mul_nonneg (Nat.cast_nonneg _) hδ.le)]
    exact hg.1.pow 2
  have hsum_int : ∫ s in (0 : ℝ)..(((N + 1 : ℕ) : ℝ) * δ), g s ^ 2 =
      ∑ k : Fin (N + 1), ∫ s in ((k : ℝ) * δ)..(((k : ℝ) + 1) * δ), g s ^ 2 := by
    have hsplit := intervalIntegral.sum_integral_adjacent_intervals (f := fun s ↦ g s ^ 2)
      (μ := volume) (a := fun k : ℕ ↦ (k : ℝ) * δ) (n := N + 1) fun k hk ↦ by
      refine hint.mono_set (Set.uIcc_subset_uIcc ?_ ?_) <;>
        rw [Set.uIcc_of_le (mul_nonneg (Nat.cast_nonneg _) hδ.le)] <;>
        refine ⟨mul_nonneg (Nat.cast_nonneg _) hδ.le, mul_le_mul_of_nonneg_right ?_ hδ.le⟩ <;>
        exact_mod_cast (by omega)
    simp only [Nat.cast_zero, zero_mul] at hsplit
    rw [← hsplit, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl
  rw [hsum_int]
  have hseg_le (k : Fin (N + 1)) :
      ∫ s in ((k : ℝ) * δ)..(((k : ℝ) + 1) * δ), g s ^ 2 ≤
        (δ / 2) * g ((k : ℝ) * δ) ^ 2 + (δ / 2) * g (((k : ℝ) + 1) * δ) ^ 2 := by
    have heq : ((k : ℝ) + 1) * δ = (k : ℝ) * δ + δ := by ring
    rw [heq]
    exact (lem_quadrature_segment hδ.le fun t ht ↦ by rw [← heq]; exact hg.2 k t ht).2
  calc ∑ k : Fin (N + 1), ∫ s in ((k : ℝ) * δ)..(((k : ℝ) + 1) * δ), g s ^ 2
      ≤ ∑ k : Fin (N + 1),
          ((δ / 2) * g ((k : ℝ) * δ) ^ 2 + (δ / 2) * g (((k : ℝ) + 1) * δ) ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ hseg_le k
    _ = (δ / 2) * (∑ k : Fin (N + 1), g ((k : ℝ) * δ) ^ 2 +
          ∑ k : Fin (N + 1), g (((k : ℝ) + 1) * δ) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    _ = δ * ∑ i : Fin N, g ((i.succ : ℝ) * δ) ^ 2 := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        simp only [Fin.val_zero, Nat.cast_zero, zero_mul, hg0, sq, mul_zero, zero_add,
          Fin.val_succ, Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
        rw [show (((N : ℝ) + 1) * δ) = (((N + 1 : ℕ) : ℝ) * δ) by push_cast; ring, hgL]; ring

/-- Specialization of `lem_quadrature` to `v_h.jumpParam` on `MortarInterfaceMesh`. -/
theorem lem_quadrature_jumpParam (M : MortarInterfaceMesh) (v_h : BrokenMortarP1Space M) :
    ∫ s in (0 : ℝ)..M.L, v_h.jumpParam s ^ 2 ≤
      (M.h / 2) * ∑ i : Fin M.N, v_h.jumpAtNode (M.intNodeIdx i) ^ 2 := by
  have h0 : v_h.jumpParam 0 = 0 := by
    have hz := v_h.jumpAtNode_zero
    rwa [v_h.jumpAtNode_eq_jumpParam, M.nodeParam_zero] at hz
  have h := lem_quadrature (half_pos M.h_pos) v_h.isPiecewiseAffineOnPartition_jumpParam h0
    (by rw [← M.L_eq, ← M.L_def, ← M.nodeParam_last, ← v_h.jumpAtNode_eq_jumpParam,
      v_h.jumpAtNode_last])
  rw [← M.L_eq, ← M.L_def] at h
  refine h.trans_eq (congrArg ((M.h / 2) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [v_h.jumpAtNode_eq_jumpParam, M.nodeParam_def, M.val_intNodeIdx, Fin.val_succ]

end QuadratureUpperBound

end Papers.arxiv_2411_17564

end
