module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph W. Jerome, "Linear Reduction and
   Homotopy Control for Steady Drift-Diffusion Systems in Narrow Convex Domains",
   arXiv:2412.01918 (v1), https://arxiv.org/abs/2412.01918. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01918.ConvexDirichletRegularity
public import Papers.arxiv_2412_01918.ConvexDirichletCylinderAvg

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.W1p.CompactSupport

/-!
# Two-Dimensional Convex Dirichlet Poisson $H^2$ Regularity and Laplacian Isomorphism
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Real TopologicalSpace

namespace Papers.arxiv_2412_01918

section TwoDimensionalRegularity

private lemma integral_grad_third_cos_eq_value_sin
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {V : TauCeti.W1p volume (cylOpens Omega) 2}
    (hV : V ∈ TauCeti.w1p0Submodule volume (cylOpens Omega) 2)
    (φ : 𝓓(Omega, ℝ)) :
    ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
      ⟪TauCeti.W1p.gradient V x, cylThirdVec⟫_ℝ * (φ (cylProj x) * Real.cos (x 2)) =
    ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
      TauCeti.W1p.value V x * (φ (cylProj x) * Real.sin (x 2)) := by
  let μ₁ := volume.restrict (Ioo (0 : ℝ) Real.pi)
  let μ₂ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  let μ₃ := volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3)))
  have hmp : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ cylPoint p.1 p.2)
      (μ₂.prod μ₁) μ₃ := measurePreserving_cylOpens (Omega := Omega)
  have hcyl_bdd := cylOpens_isBounded hne hbdd
  have : IsFiniteMeasure μ₃ := ⟨by
    simp only [μ₃, Measure.restrict_apply_univ]
    exact hcyl_bdd.measure_lt_top⟩
  obtain ⟨M₀, hM₀⟩ := φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    φ.contDiff.continuous.continuousOn
  have hφ_bdd : ∀ y : EuclideanSpace ℝ (Fin 2), |φ y| ≤ max M₀ 0 := fun y ↦ by
    by_cases hy : y ∈ tsupport φ
    · exact le_trans (by simpa [Real.norm_eq_abs] using hM₀ y hy) (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy]
      simp
  let wCos : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ φ (cylProjCLM x) * Real.cos (x 2)
  let wSin : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ φ (cylProjCLM x) * Real.sin (x 2)
  have hwCos_mem : MemLp wCos 2 μ₃ := by
    refine (memLp_const (max M₀ 0)).mono'
      ((φ.contDiff.continuous.comp cylProjCLM.continuous).mul
        (Real.continuous_cos.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hφ_bdd _) (Real.abs_cos_le_one _) (abs_nonneg _) (le_max_right _ _)).trans_eq
      (mul_one _)
  have hwSin_mem : MemLp wSin 2 μ₃ := by
    refine (memLp_const (max M₀ 0)).mono'
      ((φ.contDiff.continuous.comp cylProjCLM.continuous).mul
        (Real.continuous_sin.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hφ_bdd _) (Real.abs_sin_le_one _) (abs_nonneg _) (le_max_right _ _)).trans_eq
      (mul_one _)
  let G3 : TauCeti.W1p volume (cylOpens Omega) 2 →L[ℝ] Lp ℝ 2 μ₃ :=
    ((innerSL ℝ cylThirdVec).compLpL 2 μ₃).comp
      (TauCeti.W1p.gradientL (mu := volume) (Omega := cylOpens Omega) (p := 2))
  let L : TauCeti.W1p volume (cylOpens Omega) 2 →L[ℝ] ℝ :=
    (innerSL ℝ (hwCos_mem.toLp wCos)).comp G3
  let R : TauCeti.W1p volume (cylOpens Omega) 2 →L[ℝ] ℝ :=
    (innerSL ℝ (hwSin_mem.toLp wSin)).comp
      (TauCeti.W1p.valueL (mu := volume) (Omega := cylOpens Omega) (p := 2))
  have hL_eq : ∀ W : TauCeti.W1p volume (cylOpens Omega) 2,
      L W = ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
        ⟪TauCeti.W1p.gradient W x, cylThirdVec⟫_ℝ * (φ (cylProj x) * Real.cos (x 2)) := fun W ↦ by
    simp only [L, G3, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      L2.inner_def, RCLike.inner_apply, conj_trivial]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLpL
      (innerSL ℝ cylThirdVec) (TauCeti.W1p.gradient W), MemLp.coeFn_toLp hwCos_mem] with x hx1 hx2
    rw [TauCeti.W1p.gradientL_apply, hx1, hx2, innerSL_apply_apply, real_inner_comm]
    simp [wCos, mul_comm]
  have hR_eq : ∀ W : TauCeti.W1p volume (cylOpens Omega) 2,
      R W = ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
        TauCeti.W1p.value W x * (φ (cylProj x) * Real.sin (x 2)) := fun W ↦ by
    simp only [R, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      L2.inner_def, RCLike.inner_apply, conj_trivial]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hwSin_mem] with x hx
    rw [hx, TauCeti.W1p.valueL_apply]
    simp [wSin, mul_comm]
  rw [← hL_eq V, ← hR_eq V]
  refine TauCeti.w1p0Submodule_subset_of_isClosed (isClosed_eq L.continuous R.continuous)
    (fun Φ ↦ ?_) hV
  change L _ = R _
  rw [hL_eq, hR_eq]
  have hemb := measurableEmbedding_cylPoint
  have hLΦ :
      ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
        ⟪TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume (cylOpens Omega) 2 Φ) x,
          cylThirdVec⟫_ℝ * (φ (cylProj x) * Real.cos (x 2)) =
      ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        φ y * ∫ t in Ioo (0 : ℝ) Real.pi,
          fderiv ℝ Φ (cylPoint y t) cylThirdVec * Real.cos t := by
    let F₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
      fderiv ℝ Φ x cylThirdVec * (φ (cylProjCLM x) * Real.cos (x 2))
    have hcongr1 :
        ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
          ⟪TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume (cylOpens Omega) 2 Φ) x,
            cylThirdVec⟫_ℝ * (φ (cylProj x) * Real.cos (x 2)) =
        ∫ x, F₁ x ∂μ₃ := by
      refine integral_congr_ae ?_
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae
        (mu := volume) (Omega := cylOpens Omega) 2 Φ] with x hx
      rw [hx]
      have hgrad_fd : ⟪gradient (Φ : EuclideanSpace ℝ (Fin 3) → ℝ) x, cylThirdVec⟫_ℝ =
          fderiv ℝ Φ x cylThirdVec := by
        change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
          (fderiv ℝ (Φ : EuclideanSpace ℝ (Fin 3) → ℝ) x), cylThirdVec⟫_ℝ = _
        rw [InnerProductSpace.toDual_symm_apply]
      rw [hgrad_fd]
      simp [F₁]
    have hF₁_int : Integrable F₁ μ₃ := by
      have hcd : Continuous F₁ :=
        ((Φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).mul
          ((φ.contDiff.continuous.comp cylProjCLM.continuous).mul
            (Real.continuous_cos.comp
              (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
                EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous))
      exact hcd.continuousOn.integrableOn_compact hcyl_bdd.isCompact_closure |>.mono_set
        subset_closure
    refine hcongr1.trans ((hmp.integral_comp hemb F₁).symm.trans
      ((MeasureTheory.integral_prod _ ((hmp.integrable_comp_emb hemb).2 hF₁_int)).trans ?_))
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [Function.comp_apply]
    have hsl : ∀ t : ℝ, F₁ (cylPoint y t) =
        φ y * (fderiv ℝ Φ (cylPoint y t) cylThirdVec * Real.cos t) := fun t ↦ by
      simp only [F₁, cylProjCLM_apply, cylProj_cylPoint, cylPoint_two]
      ring
    simp_rw [hsl]
    rw [integral_const_mul]
  have hRΦ :
      ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume (cylOpens Omega) 2 Φ) x *
          (φ (cylProj x) * Real.sin (x 2)) =
      ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        φ y * ∫ t in Ioo (0 : ℝ) Real.pi, Φ (cylPoint y t) * Real.sin t := by
    let F₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
      Φ x * (φ (cylProjCLM x) * Real.sin (x 2))
    have hcongr2 :
        ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume (cylOpens Omega) 2 Φ) x *
            (φ (cylProj x) * Real.sin (x 2)) =
        ∫ x, F₂ x ∂μ₃ := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae
        (mu := volume) (Omega := cylOpens Omega) (p := 2) Φ] with x hx
      rw [hx]
      simp [F₂]
    have hF₂_int : Integrable F₂ μ₃ := by
      have hcd : Continuous F₂ :=
        Φ.contDiff.continuous.mul
          ((φ.contDiff.continuous.comp cylProjCLM.continuous).mul
            (Real.continuous_sin.comp
              (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
                EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous))
      exact hcd.continuousOn.integrableOn_compact hcyl_bdd.isCompact_closure |>.mono_set
        subset_closure
    refine hcongr2.trans ((hmp.integral_comp hemb F₂).symm.trans
      ((MeasureTheory.integral_prod _ ((hmp.integrable_comp_emb hemb).2 hF₂_int)).trans ?_))
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [Function.comp_apply]
    have hsl : ∀ t : ℝ, F₂ (cylPoint y t) =
        φ y * (Φ (cylPoint y t) * Real.sin t) := fun t ↦ by
      simp only [F₂, cylProjCLM_apply, cylProj_cylPoint, cylPoint_two]
      ring
    simp_rw [hsl]
    rw [integral_const_mul]
  rw [hLΦ, hRΦ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  congr 1
  have hcont_line : Continuous (fun s : ℝ ↦ cylPoint y s) := by
    have heq : (fun s : ℝ ↦ cylPoint y s) = fun s ↦ cylEmbedCLM y + s • cylThirdVec :=
      funext fun s ↦ cylPoint_eq_embed_add_third y s
    rw [heq]; fun_prop
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le,
    ← sub_eq_zero, ← intervalIntegral.integral_sub]
  · have hder : ∀ t ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun s : ℝ ↦ Φ (cylPoint y s) * Real.cos s)
          (fderiv ℝ Φ (cylPoint y t) cylThirdVec * Real.cos t -
            Φ (cylPoint y t) * Real.sin t) t := fun t _ ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ cylPoint y s) cylThirdVec t := by
        have heq : (fun s : ℝ ↦ cylPoint y s) = fun s ↦ cylEmbedCLM y + s • cylThirdVec :=
          funext fun s ↦ cylPoint_eq_embed_add_third y s
        rw [heq]
        simpa using ((hasDerivAt_id t).smul_const cylThirdVec).const_add (cylEmbedCLM y)
      have hΦt : HasDerivAt (fun s : ℝ ↦ Φ (cylPoint y s))
          (fderiv ℝ Φ (cylPoint y t) cylThirdVec) t :=
        (Φ.contDiff.differentiable (by simp) (cylPoint y t)).hasFDerivAt.comp_hasDerivAt t hline
      have hm := hΦt.mul (Real.hasDerivAt_cos t)
      convert hm using 1
      ring
    have hint_diff : IntervalIntegrable
        (fun t ↦ fderiv ℝ Φ (cylPoint y t) cylThirdVec * Real.cos t -
          Φ (cylPoint y t) * Real.sin t) volume 0 Real.pi :=
      ((((Φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).comp
          hcont_line).mul Real.continuous_cos).intervalIntegrable _ _ |>.sub
        (((Φ.contDiff.continuous.comp hcont_line).mul Real.continuous_sin).intervalIntegrable _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_diff]
    have h0_not : cylPoint y 0 ∉ tsupport Φ := fun hm ↦ by
      have h0 := (mem_cylOpens_iff.1 (Φ.tsupport_subset hm)).2.1
      rw [cylPoint_two] at h0
      exact lt_irrefl (0 : ℝ) h0
    have hpi_not : cylPoint y Real.pi ∉ tsupport Φ := fun hm ↦ by
      have hpi := (mem_cylOpens_iff.1 (Φ.tsupport_subset hm)).2.2
      rw [cylPoint_two] at hpi
      exact lt_irrefl Real.pi hpi
    rw [image_eq_zero_of_notMem_tsupport h0_not,
      image_eq_zero_of_notMem_tsupport hpi_not]
    ring
  · exact ((((Φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).comp
      hcont_line).mul Real.continuous_cos).intervalIntegrable _ _
  · exact ((Φ.contDiff.continuous.comp hcont_line).mul Real.continuous_sin).intervalIntegrable _ _

private lemma norm_cylProjCLM_le_one : ‖cylProjCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, cylProjCLM_apply]
  have hsq : ‖cylProj v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have hxy : ‖cylProj v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, cylProj_zero, cylProj_one]
    rw [hxy, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    nlinarith [sq_nonneg ‖v 2‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private def restrictHCLM :
    (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) →L[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ (cylProjCLM.comp B).comp cylEmbedCLM
      map_add' := fun B₁ B₂ ↦ by ext v; simp
      map_smul' := fun c B ↦ by ext v; simp }
    1
    fun B ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      calc ‖cylProjCLM (B (cylEmbedCLM v))‖
          ≤ ‖cylProjCLM‖ * ‖B (cylEmbedCLM v)‖ := cylProjCLM.le_opNorm _
        _ ≤ 1 * (‖B‖ * ‖cylEmbedCLM v‖) :=
            mul_le_mul norm_cylProjCLM_le_one (B.le_opNorm _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (‖B‖ * (1 * ‖v‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ((cylEmbedCLM.le_opNorm v).trans
                (mul_le_mul_of_nonneg_right cylEmbedCLM_opNorm_le_one (norm_nonneg _)))
                (norm_nonneg _))
              zero_le_one
        _ = ‖B‖ * ‖v‖ := by ring

private lemma norm_restrictHCLM_le_one : ‖restrictHCLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma exists_avgSin_zeroTraceW2p
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (Wtilde : TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume (cylOpens Omega) 2) :
    ∃ W : TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2,
      TauCeti.Wkp.firstOrder 1 (W : TauCeti.Wkp volume Omega 2 2) =
        avgSinW1pVal hbdd
          (TauCeti.Wkp.firstOrder 1 (Wtilde : TauCeti.Wkp volume (cylOpens Omega) 2 2)) ∧
      ‖W‖ ≤ ‖Wtilde‖ := by
  let μ₃ := volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3)))
  have : IsFiniteMeasure μ₃ := ⟨by
    simp only [μ₃, Measure.restrict_apply_univ]
    by_cases hne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty
    · exact (cylOpens_isBounded hne hbdd).measure_lt_top
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hempty : (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))) = ∅ := by
        ext x
        simp only [mem_empty_iff_false, iff_false]
        intro hx
        have hmem := (mem_cylOpens_iff.1 hx).1
        rw [hne] at hmem
        exact hmem
      simp [hempty]⟩
  let Wtilde_raw : TauCeti.Wkp volume (cylOpens Omega) 2 2 := Wtilde
  let V : TauCeti.W1p volume (cylOpens Omega) 2 := TauCeti.Wkp.firstOrder 1 Wtilde_raw
  have hV_mem : V ∈ TauCeti.w1p0Submodule volume (cylOpens Omega) 2 := by
    have hm := TauCeti.PDE.DirichletW2p.mem_zeroTraceW2pSubmodule.1 Wtilde.2
    simpa [V] using hm
  let w₁ : TauCeti.W1p volume Omega 2 := avgSinW1pVal hbdd V
  have hw₁_mem : w₁ ∈ TauCeti.w1p0Submodule volume Omega 2 :=
    mem_w1p0Submodule_avgSinVal hbdd hV_mem
  let H₃ : Lp (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) 2 μ₃ :=
    TauCeti.Wkp.iteratedGradient 1 Wtilde_raw
  let restrictH := restrictHCLM
  have hH_mem : MemLp (fun x ↦ restrictH (H₃ x)) 2 μ₃ :=
    (Lp.memLp H₃).mono
      (restrictH.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable H₃))
      (Filter.Eventually.of_forall fun x ↦
        (restrictH.le_opNorm (H₃ x)).trans
          (mul_le_of_le_one_left (norm_nonneg _) norm_restrictHCLM_le_one))
  obtain ⟨D₂, hD₂_ae, hD₂_norm⟩ := memLp_avgSin (Omega := Omega) hH_mem
  have hD₂ : TauCeti.HasWeakFDerivOn volume Omega
      (TauCeti.Wkp.iteratedGradient 0 (w₁ : TauCeti.Wkp volume Omega 2 1)) D₂ := by
    have hw_iter : TauCeti.Wkp.iteratedGradient 0 (w₁ : TauCeti.Wkp volume Omega 2 1) =
        TauCeti.W1p.gradient w₁ :=
      (TauCeti.Wkp.iteratedGradient_zero (w₁ : TauCeti.Wkp volume Omega 2 (0 + 1))).trans rfl
    have hV_iter : TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 Wtilde_raw) =
        TauCeti.W1p.gradient V :=
      (TauCeti.Wkp.iteratedGradient_zero (TauCeti.Wkp.lowerOrder 1 Wtilde_raw)).trans
        (congrArg TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder_one Wtilde_raw).symm)
    rw [hw_iter]
    have hweakV := TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 Wtilde_raw
    rw [hV_iter] at hweakV
    have hweak_proj : TauCeti.HasWeakFDerivOn volume (cylOpens Omega)
        (fun x ↦ cylProjCLM (TauCeti.W1p.gradient V x))
        (fun x ↦ cylProjCLM.comp (H₃ x)) := by
      rw [TauCeti.hasWeakFDerivOn_iff] at hweakV ⊢
      intro u
      specialize hweakV u
      rw [TauCeti.hasWeakLineDerivOn_iff_testFunction] at hweakV ⊢
      obtain ⟨_, h1, h2, h3⟩ := hweakV
      have hH₃u : MemLp (fun x ↦ H₃ x u) 2 μ₃ :=
        ((Lp.memLp H₃).norm.const_mul ‖u‖).mono'
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
            u).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable H₃))
          (Filter.Eventually.of_forall fun x ↦
            ((H₃ x).le_opNorm u).trans_eq (mul_comm _ _))
      refine ⟨inferInstance,
        MeasureTheory.IntegrableOn.locallyIntegrableOn
          ((memLp_proj_cylGrad (Lp.memLp (TauCeti.W1p.gradient V))).integrable (by norm_num)),
        MeasureTheory.IntegrableOn.locallyIntegrableOn
          ((memLp_proj_cylGrad hH₃u).integrable (by norm_num)),
        fun Φ ↦ ?_⟩
      · have hi1 : Integrable (fun x ↦ lineDeriv ℝ Φ x u • TauCeti.W1p.gradient V x) μ₃ := by
          obtain ⟨M_ld, hM_ld⟩ := Φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
            ((Φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
          refine ((Lp.memLp (TauCeti.W1p.gradient V)).integrable (by norm_num)).norm.const_mul
            (max M_ld 0) |>.mono' ?_ ?_
          · have hcd : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ lineDeriv ℝ Φ x u) := by
              have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ lineDeriv ℝ Φ x u) =
                  fun x ↦ fderiv ℝ Φ x u := funext fun x ↦
                ((Φ.contDiff.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt u).lineDeriv
              rw [heq]
              exact (Φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
            exact hcd.aestronglyMeasurable.smul
              (Lp.aestronglyMeasurable (TauCeti.W1p.gradient V))
          · filter_upwards with x
            rw [norm_smul, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            by_cases hx : x ∈ tsupport Φ
            · have hfd : HasLineDerivAt ℝ (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
                  (fderiv ℝ Φ x u) x u :=
                (Φ.contDiff.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt u
              rw [hfd.lineDeriv]
              exact le_trans (by simpa [Real.norm_eq_abs] using hM_ld x hx) (le_max_left _ _)
            · rw [TauCeti.lineDeriv_of_notMem_tsupport hx u, abs_zero]
              exact le_max_right _ _
        have hi2 : Integrable (fun x ↦ Φ x • H₃ x u) μ₃ := by
          obtain ⟨M_0, hM_0⟩ := Φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
            Φ.contDiff.continuous.continuousOn
          refine (hH₃u.integrable (by norm_num)).norm.const_mul
            (max M_0 0) |>.mono'
            (Φ.contDiff.continuous.aestronglyMeasurable.smul hH₃u.aestronglyMeasurable) ?_
          filter_upwards with x
          rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          by_cases hx : x ∈ tsupport Φ
          · exact le_trans (by simpa [Real.norm_eq_abs] using hM_0 x hx) (le_max_left _ _)
          · rw [image_eq_zero_of_notMem_tsupport hx]
            simp
        have hcommL : ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
            lineDeriv ℝ Φ x u • cylProjCLM (TauCeti.W1p.gradient V x) =
            cylProjCLM (∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
              lineDeriv ℝ Φ x u • TauCeti.W1p.gradient V x) := by
          rw [← ContinuousLinearMap.integral_comp_comm cylProjCLM hi1]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only; rw [map_smul]
        have hcommR : ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
            Φ x • (cylProjCLM.comp (H₃ x)) u =
            cylProjCLM (∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
              Φ x • H₃ x u) := by
          rw [← ContinuousLinearMap.integral_comp_comm cylProjCLM hi2]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          simp only [ContinuousLinearMap.comp_apply, map_smul]
        have hs1 : ∀ x ∉ (cylOpens Omega : Set _),
            lineDeriv ℝ Φ x u • cylProjCLM (TauCeti.W1p.gradient V x) = 0 := fun x hx ↦ by
          rw [TauCeti.lineDeriv_of_notMem_tsupport
            (fun hm ↦ hx (Φ.tsupport_subset hm)) u, zero_smul]
        have hs2 : ∀ x ∉ (cylOpens Omega : Set _),
            Φ x • (cylProjCLM.comp (H₃ x)) u = 0 := fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (Φ.tsupport_subset hm)), zero_smul]
        have hs3 : ∀ x ∉ (cylOpens Omega : Set _),
            lineDeriv ℝ Φ x u • TauCeti.W1p.gradient V x = 0 := fun x hx ↦ by
          rw [TauCeti.lineDeriv_of_notMem_tsupport
            (fun hm ↦ hx (Φ.tsupport_subset hm)) u, zero_smul]
        have hs4 : ∀ x ∉ (cylOpens Omega : Set _), Φ x • H₃ x u = 0 := fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (Φ.tsupport_subset hm)), zero_smul]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs1,
          ← setIntegral_eq_integral_of_forall_compl_eq_zero hs2,
          hcommL, hcommR,
          setIntegral_eq_integral_of_forall_compl_eq_zero hs3,
          setIntegral_eq_integral_of_forall_compl_eq_zero hs4,
          h3 Φ, map_neg]
    have hH_comp_mem : MemLp (fun x ↦ cylProjCLM.comp (H₃ x)) 2 μ₃ :=
      (Lp.memLp H₃).mono
        (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)))
          cylProjCLM).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable H₃))
        (Filter.Eventually.of_forall fun x ↦
          (cylProjCLM.opNorm_comp_le (H₃ x)).trans
            (mul_le_of_le_one_left (norm_nonneg _) norm_cylProjCLM_le_one))
    refine hasWeakFDerivOn_avgSin hbdd
      (memLp_proj_cylGrad (Lp.memLp (TauCeti.W1p.gradient V))) hH_comp_mem hweak_proj
      (Lp.memLp _) (Lp.memLp D₂) (avgSinW1pVal_gradient_ae hbdd V) ?_
    filter_upwards [hD₂_ae] with y hy
    rw [hy]
    rfl
  let W_raw : TauCeti.Wkp volume Omega 2 2 := TauCeti.Wkp.mk 0 w₁ D₂ hD₂
  have hW_mem : W_raw ∈ TauCeti.PDE.DirichletW2p.zeroTraceW2pSubmodule volume Omega 2 := by
    rw [TauCeti.PDE.DirichletW2p.mem_zeroTraceW2pSubmodule]
    have hfo : TauCeti.Wkp.firstOrder 1 W_raw = w₁ :=
      Subtype.ext (congrArg Subtype.val
        ((TauCeti.Wkp.firstOrder_one W_raw).trans (TauCeti.Wkp.lowerOrder_mk _ _ _ _)))
    rwa [hfo]
  have hD₂_le : ‖D₂‖ ≤ Real.sqrt (2 / Real.pi) * ‖H₃‖ := by
    have he1 : eLpNorm (fun x ↦ restrictH (H₃ x)) 2 μ₃ ≤ eLpNorm H₃ 2 μ₃ :=
      eLpNorm_mono_ae
        (restrictH.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable H₃))
        (Filter.Eventually.of_forall fun x ↦
          (restrictH.le_opNorm (H₃ x)).trans
            (mul_le_of_le_one_left (norm_nonneg _) norm_restrictHCLM_le_one))
    refine hD₂_norm.trans ((mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) he1) (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [Lp.norm_def]
  have hw₁_le : ‖w₁‖ ≤ Real.sqrt (2 / Real.pi) * ‖V‖ := by
    have h0v : TauCeti.W1p.value (0 : ↥(TauCeti.W1p volume (cylOpens Omega) 2)) = 0 := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]
    have h0g : TauCeti.W1p.gradient (0 : ↥(TauCeti.W1p volume (cylOpens Omega) 2)) = 0 := by
      rw [← TauCeti.W1p.gradientL_apply, map_zero]
    have h0v2 : TauCeti.W1p.value (0 : ↥(TauCeti.W1p volume Omega 2)) = 0 := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]
    have h0g2 : TauCeti.W1p.gradient (0 : ↥(TauCeti.W1p volume Omega 2)) = 0 := by
      rw [← TauCeti.W1p.gradientL_apply, map_zero]
    have havg0 : avgSinW1pVal hbdd 0 = 0 := by
      have h0v_ae : (TauCeti.W1p.value (0 : ↥(TauCeti.W1p volume (cylOpens Omega) 2)) :
          EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (cylOpens Omega : Set _)] 0 := by
        rw [h0v]; exact Lp.coeFn_zero _ _ _
      have h0g_ae : (TauCeti.W1p.gradient (0 : ↥(TauCeti.W1p volume (cylOpens Omega) 2)) :
          EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =ᵐ[
            volume.restrict (cylOpens Omega : Set _)] 0 := by
        rw [h0g]; exact Lp.coeFn_zero _ _ _
      apply TauCeti.W1p.ext
      · refine Lp.ext ?_
        have hp0 := MeasureTheory.Measure.ae_ae_of_ae_prod
          ((measurePreserving_cylOpens (Omega := Omega)).quasiMeasurePreserving.ae_eq_comp h0v_ae)
        filter_upwards [avgSinW1pVal_value_ae hbdd 0, hp0,
          Lp.coeFn_zero ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))] with
          y h1 hy h3
        rw [h1, h0v2, h3, Pi.zero_apply, integral_congr_ae (hy.mono fun t ht ↦ by
          dsimp only [Function.comp_apply] at ht; rw [ht, Pi.zero_apply, smul_zero]),
          integral_zero, smul_zero]
      · refine Lp.ext ?_
        have hp0 := MeasureTheory.Measure.ae_ae_of_ae_prod
          ((measurePreserving_cylOpens (Omega := Omega)).quasiMeasurePreserving.ae_eq_comp h0g_ae)
        filter_upwards [avgSinW1pVal_gradient_ae hbdd 0, hp0,
          Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
            (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))] with y h1 hy h3
        rw [h1, h0g2, h3, Pi.zero_apply, integral_congr_ae (hy.mono fun t ht ↦ by
          dsimp only [Function.comp_apply] at ht; rw [ht, Pi.zero_apply, map_zero, smul_zero]),
          integral_zero, smul_zero]
    have hsub := norm_avgSinW1pVal_sub_le hbdd V 0
    rwa [havg0, sub_zero, sub_zero] at hsub
  have hlo_W : TauCeti.Wkp.lowerOrder 1 W_raw = (w₁ : TauCeti.Wkp volume Omega 2 1) :=
    TauCeti.Wkp.lowerOrder_mk 0 (w₁ : TauCeti.Wkp volume Omega 2 1) D₂ hD₂
  have hig_W : TauCeti.Wkp.iteratedGradient 1 W_raw = D₂ :=
    TauCeti.Wkp.iteratedGradient_mk 0 (w₁ : TauCeti.Wkp volume Omega 2 1) D₂ hD₂
  have hW_norm : ‖W_raw‖ ≤ ‖Wtilde‖ := by
    have h2pi_le : (2 / Real.pi) ≤ 1 := (div_le_one Real.pi_pos).2 Real.two_le_pi
    have hsq : ‖W_raw‖ ^ 2 ≤ ‖Wtilde_raw‖ ^ 2 := by
      rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ,
        hlo_W, hig_W,
        TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ]
      have h1sq : ‖w₁‖ ^ 2 ≤ (Real.sqrt (2 / Real.pi) * ‖V‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity [Real.pi_pos])).2 hw₁_le
      have h2sq : ‖D₂‖ ^ 2 ≤ (Real.sqrt (2 / Real.pi) * ‖H₃‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity [Real.pi_pos])).2 hD₂_le
      rw [mul_pow, Real.sq_sqrt (by positivity [Real.pi_pos])] at h1sq h2sq
      have hV_id : ‖V‖ ^ 2 = ‖TauCeti.Wkp.lowerOrder 1 Wtilde_raw‖ ^ 2 :=
        congrArg (· ^ 2) (congrArg norm (TauCeti.Wkp.firstOrder_one Wtilde_raw))
      have h1le : ‖(w₁ : TauCeti.Wkp volume Omega 2 1)‖ ^ 2 ≤
          ‖TauCeti.Wkp.lowerOrder 1 Wtilde_raw‖ ^ 2 :=
        (h1sq.trans (mul_le_of_le_one_left (sq_nonneg _) h2pi_le)).trans_eq hV_id
      have h2le : ‖D₂‖ ^ 2 ≤ ‖TauCeti.Wkp.iteratedGradient 1 Wtilde_raw‖ ^ 2 :=
        h2sq.trans (mul_le_of_le_one_left (sq_nonneg _) h2pi_le)
      exact add_le_add h1le h2le
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  refine ⟨⟨W_raw, hW_mem⟩, ?_, hW_norm⟩
  exact Subtype.ext (congrArg Subtype.val ((TauCeti.Wkp.firstOrder_one W_raw).trans hlo_W))

private lemma avgSinW1pVal_weak_test_rhs
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (g : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (G : Lp ℝ 2 (volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    (hG_ae : (G : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3)))]
      fun x ↦ g (cylProj x) * Real.sin (x 2))
    (φ : 𝓓(Omega, ℝ)) :
    ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
      G x * (φ (cylProj x) * Real.sin (x 2)) =
    (Real.pi / 2) * ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      g y * TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) y := by
  let μ₁ := volume.restrict (Ioo (0 : ℝ) Real.pi)
  let μ₂ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  let μ₃ := volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3)))
  have hmp := measurePreserving_cylOpens (Omega := Omega)
  have : IsFiniteMeasure μ₂ := ⟨by simpa [μ₂] using hbdd.measure_lt_top⟩
  have : IsFiniteMeasure μ₃ := ⟨by simpa [μ₃] using (cylOpens_isBounded hne hbdd).measure_lt_top⟩
  have hemb := measurableEmbedding_cylPoint
  obtain ⟨M₀, hM₀⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.contDiff.continuous
  have hφ_bdd : ∀ y : EuclideanSpace ℝ (Fin 2), |φ y| ≤ max M₀ 0 := fun y ↦
    ((Real.norm_eq_abs (φ y)).symm.trans_le (hM₀ y)).trans (le_max_left _ _)
  have hGR_int : Integrable
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ G x * (φ (cylProj x) * Real.sin (x 2))) μ₃ := by
    have hGR_m : Integrable
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ (φ (cylProjCLM x) * Real.sin (x 2)) * G x) μ₃ :=
      ((Lp.memLp G).integrable (by norm_num)).bdd_mul
        ((φ.contDiff.continuous.comp cylProjCLM.continuous).mul
          (Real.continuous_sin.comp
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
              EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (hφ_bdd _) (Real.abs_sin_le_one _) (abs_nonneg _)
            (le_max_right _ _)).trans_eq (mul_one _))
    refine hGR_m.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [cylProjCLM_apply]; ring
  have hprod_eq :
      ∫ x : EuclideanSpace ℝ (Fin 3), G x * (φ (cylProj x) * Real.sin (x 2)) ∂μ₃ =
      ∫ y : EuclideanSpace ℝ (Fin 2),
        (∫ t : ℝ, G (cylPoint y t) *
          (φ (cylProj (cylPoint y t)) * Real.sin (cylPoint y t 2)) ∂μ₁) ∂μ₂ :=
    ((hmp.integral_comp hemb
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        G x * (φ (cylProj x) * Real.sin (x 2)))).symm).trans
      (MeasureTheory.integral_prod _ ((hmp.integrable_comp_emb hemb).2 hGR_int))
  have hG_prod : ∀ᵐ p : EuclideanSpace ℝ (Fin 2) × ℝ ∂(μ₂.prod μ₁),
      G (cylPoint p.1 p.2) = g p.1 * Real.sin p.2 := by
    refine (hmp.quasiMeasurePreserving.ae_eq_comp hG_ae).mono fun p hp ↦ ?_
    dsimp only [Function.comp_apply] at hp
    rw [hp, cylProj_cylPoint, cylPoint_two]
  have hcongr : ∫ y : EuclideanSpace ℝ (Fin 2),
      (∫ t : ℝ, G (cylPoint y t) *
        (φ (cylProj (cylPoint y t)) * Real.sin (cylPoint y t 2)) ∂μ₁) ∂μ₂ =
      ∫ y : EuclideanSpace ℝ (Fin 2),
        (Real.pi / 2) * (g y *
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) y) ∂μ₂ := by
    refine integral_congr_ae ?_
    filter_upwards [MeasureTheory.Measure.ae_ae_of_ae_prod hG_prod,
      TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Omega) (p := 2) φ] with
      y hyG hφ_y
    have hae_t : (fun t : ℝ ↦ G (cylPoint y t) *
        (φ (cylProj (cylPoint y t)) * Real.sin (cylPoint y t 2))) =ᵐ[μ₁]
        fun t : ℝ ↦ (g y * φ y) * (Real.sin t * Real.sin t) := by
      filter_upwards [hyG] with t ht
      rw [ht, cylProj_cylPoint, cylPoint_two]
      ring
    refine (integral_congr_ae hae_t).trans ?_
    rw [integral_const_mul]
    have hsin_μ₁ : ∫ t : ℝ, Real.sin t * Real.sin t ∂μ₁ = Real.pi / 2 := integral_sin_sq_Ioo
    exact (congrArg ((g y * φ y) * ·) hsin_μ₁).trans (by rw [hφ_y]; ring)
  exact hprod_eq.trans (hcongr.trans (integral_const_mul (μ := μ₂) (Real.pi / 2) _))

private lemma avgSinW1pVal_weak_test
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (g : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (G : Lp ℝ 2 (volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    (hG_ae : (G : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3)))]
      fun x ↦ g (cylProj x) * Real.sin (x 2))
    (Wtilde : TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume (cylOpens Omega) 2)
    (hWtilde_lap : -wkpLaplacian (Wtilde : TauCeti.Wkp volume (cylOpens Omega) 2 2) = G)
    (φ : 𝓓(Omega, ℝ)) :
    (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪TauCeti.W1p.gradient (avgSinW1pVal hbdd
          (TauCeti.Wkp.firstOrder 1 (Wtilde : TauCeti.Wkp volume (cylOpens Omega) 2 2))) y,
        TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) y⟫_ℝ) +
    (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.value (avgSinW1pVal hbdd
          (TauCeti.Wkp.firstOrder 1 (Wtilde : TauCeti.Wkp volume (cylOpens Omega) 2 2))) y *
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) y) =
    ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      g y * TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) y := by
  let μ₁ := volume.restrict (Ioo (0 : ℝ) Real.pi)
  let μ₂ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  let μ₃ := volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3)))
  have hmp := measurePreserving_cylOpens (Omega := Omega)
  have hcyl_bdd := cylOpens_isBounded hne hbdd
  have : IsFiniteMeasure μ₂ := ⟨by
    simp only [μ₂, Measure.restrict_apply_univ]
    exact hbdd.measure_lt_top⟩
  have : IsFiniteMeasure μ₃ := ⟨by
    simp only [μ₃, Measure.restrict_apply_univ]
    exact hcyl_bdd.measure_lt_top⟩
  have : SigmaFinite μ₁ := inferInstance
  have : SigmaFinite μ₂ := inferInstance
  have hemb := measurableEmbedding_cylPoint
  let Wtilde_raw : TauCeti.Wkp volume (cylOpens Omega) 2 2 := Wtilde
  let V : TauCeti.W1p volume (cylOpens Omega) 2 := TauCeti.Wkp.firstOrder 1 Wtilde_raw
  let w₁ : TauCeti.W1p volume Omega 2 := avgSinW1pVal hbdd V
  change (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪TauCeti.W1p.gradient w₁ y,
        TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) y⟫_ℝ) +
    (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.value w₁ y *
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) y) =
    ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      g y * TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) y
  obtain ⟨c, η, _hc0, hη_cd, hη_cs, hη_ts, hη_le1, hη_d, hη_lim, hη_dlim⟩ :=
    exists_smooth_sin_cutoff_seq
  · let ψ_k : ℕ → 𝓓(intervalPiOpens, ℝ) := fun k ↦
      ⟨η k, hη_cd k, hη_cs k, by simpa [coe_intervalPiOpens] using hη_ts k⟩
    have hstep : ∀ k : ℕ,
        ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
          ⟪TauCeti.W1p.gradient V x,
            gradient (cylTestFunction φ (ψ_k k) : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ =
        ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
          G x * (cylTestFunction φ (ψ_k k) x) := fun k ↦ by
      let Φw : TauCeti.W1p0 volume (cylOpens Omega) 2 :=
        ⟨TauCeti.W1p.ofTestFunctionₗ volume (cylOpens Omega) 2 (cylTestFunction φ (ψ_k k)),
          TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule _⟩
      have hibp := setIntegral_inner_gradient_wkp2_w1p0 Wtilde_raw Φw
      have hG_eq : -wkpLaplacian Wtilde_raw = G := hWtilde_lap
      have hR : - ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
          wkpLaplacian Wtilde_raw x *
            TauCeti.W1p.value (Φw : TauCeti.W1p volume (cylOpens Omega) 2) x =
          ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
            G x * (cylTestFunction φ (ψ_k k) x) := by
        rw [← integral_neg]
        refine integral_congr_ae ?_
        have hneg := Lp.coeFn_neg (wkpLaplacian Wtilde_raw)
        rw [hG_eq] at hneg
        filter_upwards [hneg, TauCeti.W1p.value_ofTestFunctionₗ_ae
          (mu := volume) (Omega := cylOpens Omega) (p := 2) (cylTestFunction φ (ψ_k k))] with
          x hx1 hx2
        dsimp only [Φw]
        rw [hx2, ← neg_mul, ← Pi.neg_apply, hx1]
      have hL : ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
          ⟪TauCeti.W1p.gradient V x,
            TauCeti.W1p.gradient (Φw : TauCeti.W1p volume (cylOpens Omega) 2) x⟫_ℝ =
          ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
            ⟪TauCeti.W1p.gradient V x,
              gradient (cylTestFunction φ (ψ_k k) : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ := by
        refine integral_congr_ae ?_
        dsimp only [Φw]
        rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
        filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae
          (mu := volume) (Omega := cylOpens Omega) 2 (cylTestFunction φ (ψ_k k))] with x hx
        rw [hx]
      rw [← hL, hibp, hR]
    have hdecomp : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin 3)),
        ⟪TauCeti.W1p.gradient V x,
          gradient (cylTestFunction φ (ψ_k k) : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ =
        ⟪cylProjCLM (TauCeti.W1p.gradient V x),
          gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (cylProj x)⟫_ℝ * η k (x 2) +
        ⟪TauCeti.W1p.gradient V x, cylThirdVec⟫_ℝ * (φ (cylProj x) * deriv (η k) (x 2)) := by
      intro k x
      have hgrad_sym : ⟪TauCeti.W1p.gradient V x,
          gradient (cylTestFunction φ (ψ_k k) : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ =
          fderiv ℝ (cylTestFunction φ (ψ_k k) : EuclideanSpace ℝ (Fin 3) → ℝ) x
            (TauCeti.W1p.gradient V x) := by
        change ⟪TauCeti.W1p.gradient V x,
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
            (fderiv ℝ (cylTestFunction φ (ψ_k k) : EuclideanSpace ℝ (Fin 3) → ℝ) x)⟫_ℝ = _
        rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
      rw [hgrad_sym]
      have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ φ (cylProj z))
          ((fderiv ℝ φ (cylProj x)).comp cylProjCLM) x := by
        simp_rw [← cylProjCLM_apply]
        exact (φ.contDiff.differentiable (by simp) (cylProjCLM x)).hasFDerivAt.comp x
          cylProjCLM.hasFDerivAt
      have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ η k (z 2))
          ((fderiv ℝ (η k) (x 2)).comp
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
              EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x :=
        ((hη_cd k).differentiable (by simp) (x 2)).hasFDerivAt.comp x
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
      have hm : HasFDerivAt (cylTestFunction φ (ψ_k k) : EuclideanSpace ℝ (Fin 3) → ℝ)
          (φ (cylProj x) • ((fderiv ℝ (η k) (x 2)).comp
              (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
                EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) +
            η k (x 2) • ((fderiv ℝ φ (cylProj x)).comp cylProjCLM)) x := by
        have hmul := h1.mul h2
        convert hmul using 1
        ext z
        simp only [cylTestFunction_apply, Pi.mul_apply, ψ_k, TestFunction.coe_mk]
      have hfd := hm.fderiv
      rw [hfd, add_apply, smul_apply,
        smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul, smul_eq_mul]
      have hthird_coord : ⟪TauCeti.W1p.gradient V x, cylThirdVec⟫_ℝ =
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (TauCeti.W1p.gradient V x) := by
        simp [PiLp.inner_apply, Fin.sum_univ_three]
      have hgrad_inner : fderiv ℝ φ (cylProj x) (cylProjCLM (TauCeti.W1p.gradient V x)) =
          ⟪cylProjCLM (TauCeti.W1p.gradient V x),
            gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (cylProj x)⟫_ℝ := by
        change fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (cylProj x)
          (cylProjCLM (TauCeti.W1p.gradient V x)) =
          ⟪cylProjCLM (TauCeti.W1p.gradient V x),
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
              (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (cylProj x))⟫_ℝ
        rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
      have hderiv_apply : fderiv ℝ (η k) (x 2)
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (TauCeti.W1p.gradient V x)) =
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (TauCeti.W1p.gradient V x)) * deriv (η k) (x 2) := by
        set r := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (TauCeti.W1p.gradient V x)
        calc fderiv ℝ (η k) (x 2) r = fderiv ℝ (η k) (x 2) (r • 1) := by rw [smul_eq_mul, mul_one]
          _ = r • fderiv ℝ (η k) (x 2) 1 := map_smul _ _ _
          _ = r * deriv (η k) (x 2) := rfl
      rw [hgrad_inner, hthird_coord, hderiv_apply]
      ring
    obtain ⟨M₁, hM₁⟩ := φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      (φ.contDiff.continuous_fderiv (by simp)).continuousOn
    obtain ⟨M₀, hM₀⟩ := φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      φ.contDiff.continuous.continuousOn
    have hgrad_bdd : ∀ y : EuclideanSpace ℝ (Fin 2),
        ‖gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ ≤ max M₁ 0 := fun y ↦ by
      by_cases hy : y ∈ tsupport φ
      · have hng : ‖gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ = ‖fderiv ℝ φ y‖ := by
          change ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm (fderiv ℝ φ y)‖ = _
          exact LinearIsometryEquiv.norm_map _ _
        rw [hng]
        exact le_trans (hM₁ y hy) (le_max_left _ _)
      · have h0 : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[𝓝 y] (0 : EuclideanSpace ℝ (Fin 2) → ℝ) :=
          notMem_tsupport_iff_eventuallyEq.1 hy
        have hgd : gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y = 0 := by
          have hfd0 : fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y = 0 :=
            h0.fderiv_eq.trans (by simp)
          change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
            (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y) = 0
          rw [hfd0, map_zero]
        rw [hgd, norm_zero]
        exact le_max_right _ _
    have hφ_bdd : ∀ y : EuclideanSpace ℝ (Fin 2), |φ y| ≤ max M₀ 0 := fun y ↦ by
      by_cases hy : y ∈ tsupport φ
      · exact le_trans (by simpa [Real.norm_eq_abs] using hM₀ y hy) (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero]
        exact le_max_right _ _
    have hVgrad_int : Integrable (TauCeti.W1p.gradient V) μ₃ :=
      (Lp.memLp (TauCeti.W1p.gradient V)).integrable (by norm_num)
    have hG_int : Integrable G μ₃ := (Lp.memLp G).integrable (by norm_num)
    have hlimL : Tendsto
        (fun k : ℕ ↦ ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
          ⟪TauCeti.W1p.gradient V x,
            gradient (cylTestFunction φ (ψ_k k) : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ)
        atTop
        (nhds (∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
          (⟪cylProjCLM (TauCeti.W1p.gradient V x),
            gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (cylProj x)⟫_ℝ * Real.sin (x 2) +
          ⟪TauCeti.W1p.gradient V x, cylThirdVec⟫_ℝ * (φ (cylProj x) * Real.cos (x 2))))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ (max M₁ 0 + max M₀ 0 * (2 * c + 1)) * ‖TauCeti.W1p.gradient V x‖)
        (fun k ↦ ?_) (hVgrad_int.norm.const_mul _) (fun k ↦ ?_) ?_
      · have hm_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
            ⟪TauCeti.W1p.gradient V x,
              gradient (cylTestFunction φ (ψ_k k) : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ) μ₃ := by
          have hcd_g := continuous_gradient_testFunction (cylTestFunction φ (ψ_k k))
          have hmem_g : MemLp
              (gradient (cylTestFunction φ (ψ_k k) : EuclideanSpace ℝ (Fin 3) → ℝ)) 2 μ₃ := by
            obtain ⟨Mg, hMg⟩ := hcyl_bdd.isCompact_closure.exists_bound_of_continuousOn
              hcd_g.continuousOn
            refine (memLp_const (max Mg 0)).mono' hcd_g.aestronglyMeasurable
              (Filter.Eventually.of_forall fun x ↦ ?_)
            by_cases hx : x ∈ tsupport (cylTestFunction φ (ψ_k k))
            · have hx' : x ∈ closure (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))) :=
                subset_closure ((cylTestFunction φ (ψ_k k)).tsupport_subset hx)
              exact (hMg x hx').trans (le_max_left _ _)
            · have hev : (cylTestFunction φ (ψ_k k) : EuclideanSpace ℝ (Fin 3) → ℝ) =ᶠ[𝓝 x]
                  (0 : EuclideanSpace ℝ (Fin 3) → ℝ) :=
                notMem_tsupport_iff_eventuallyEq.1 hx
              have hgd :
                  gradient (cylTestFunction φ (ψ_k k) : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 := by
                have hfd0 :
                    fderiv ℝ (cylTestFunction φ (ψ_k k) : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 :=
                  hev.fderiv_eq.trans (by simp)
                change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
                  (fderiv ℝ (cylTestFunction φ (ψ_k k) : EuclideanSpace ℝ (Fin 3) → ℝ) x) = 0
                rw [hfd0, map_zero]
              rw [hgd, norm_zero]
              exact le_max_right _ _
          exact (((Lp.memLp (TauCeti.W1p.gradient V)).norm.mul hmem_g.norm).integrable
            (by norm_num : (1 : ℝ≥0∞) ≤ 1)).mono'
            ((Lp.aestronglyMeasurable _).inner hmem_g.aestronglyMeasurable)
            (Filter.Eventually.of_forall fun x ↦ abs_real_inner_le_norm _ _)
        exact hm_int.aestronglyMeasurable
      · filter_upwards with x
        rw [hdecomp k x, Real.norm_eq_abs]
        have h1 : |⟪cylProjCLM (TauCeti.W1p.gradient V x),
            gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (cylProj x)⟫_ℝ * η k (x 2)| ≤
            max M₁ 0 * ‖TauCeti.W1p.gradient V x‖ := by
          rw [abs_mul]
          calc |⟪cylProjCLM (TauCeti.W1p.gradient V x),
                  gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (cylProj x)⟫_ℝ| * |η k (x 2)|
              ≤ (‖cylProjCLM (TauCeti.W1p.gradient V x)‖ *
                  ‖gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (cylProj x)‖) * 1 :=
                mul_le_mul (abs_real_inner_le_norm _ _) (hη_le1 k _)
                  (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ ≤ (1 * ‖TauCeti.W1p.gradient V x‖ * max M₁ 0) * 1 := by
                have hcp : ‖cylProjCLM (TauCeti.W1p.gradient V x)‖ ≤
                    1 * ‖TauCeti.W1p.gradient V x‖ :=
                  (cylProjCLM.le_opNorm _).trans
                    (mul_le_mul_of_nonneg_right norm_cylProjCLM_le_one (norm_nonneg _))
                have h1a : ‖cylProjCLM (TauCeti.W1p.gradient V x)‖ *
                    ‖gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (cylProj x)‖ ≤
                    1 * ‖TauCeti.W1p.gradient V x‖ * max M₁ 0 :=
                  mul_le_mul hcp (hgrad_bdd (cylProj x)) (norm_nonneg _)
                    (mul_nonneg zero_le_one (norm_nonneg _))
                exact mul_le_mul_of_nonneg_right h1a zero_le_one
            _ = max M₁ 0 * ‖TauCeti.W1p.gradient V x‖ := by ring
        have h2 : |⟪TauCeti.W1p.gradient V x, cylThirdVec⟫_ℝ *
            (φ (cylProj x) * deriv (η k) (x 2))| ≤
            (max M₀ 0 * (2 * c + 1)) * ‖TauCeti.W1p.gradient V x‖ := by
          rw [abs_mul, abs_mul]
          calc |⟪TauCeti.W1p.gradient V x, cylThirdVec⟫_ℝ| *
                (|φ (cylProj x)| * |deriv (η k) (x 2)|)
              ≤ (‖TauCeti.W1p.gradient V x‖ * ‖cylThirdVec‖) * (max M₀ 0 * (2 * c + 1)) :=
                mul_le_mul (abs_real_inner_le_norm _ _)
                  (mul_le_mul (hφ_bdd _) (hη_d k _) (abs_nonneg _) (le_max_right _ _))
                  (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ ≤ (‖TauCeti.W1p.gradient V x‖ * 1) * (max M₀ 0 * (2 * c + 1)) := by
                have ht3 : ‖cylThirdVec‖ ≤ 1 := by
                  have hsq : ‖cylThirdVec‖ ^ 2 ≤ 1 ^ 2 := by
                    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
                  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 hsq
                gcongr
            _ = (max M₀ 0 * (2 * c + 1)) * ‖TauCeti.W1p.gradient V x‖ := by ring
        calc |⟪cylProjCLM (TauCeti.W1p.gradient V x),
                gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (cylProj x)⟫_ℝ * η k (x 2) +
              ⟪TauCeti.W1p.gradient V x, cylThirdVec⟫_ℝ * (φ (cylProj x) * deriv (η k) (x 2))|
            ≤ |⟪cylProjCLM (TauCeti.W1p.gradient V x),
                gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (cylProj x)⟫_ℝ * η k (x 2)| +
              |⟪TauCeti.W1p.gradient V x, cylThirdVec⟫_ℝ * (φ (cylProj x) * deriv (η k) (x 2))| :=
              abs_add_le _ _
          _ ≤ max M₁ 0 * ‖TauCeti.W1p.gradient V x‖ +
              (max M₀ 0 * (2 * c + 1)) * ‖TauCeti.W1p.gradient V x‖ := add_le_add h1 h2
          _ = (max M₁ 0 + max M₀ 0 * (2 * c + 1)) * ‖TauCeti.W1p.gradient V x‖ := by ring
      · rw [ae_restrict_iff' (cylOpens Omega).isOpen.measurableSet]
        filter_upwards with x hx
        rw [mem_cylOpens_iff] at hx
        simp_rw [hdecomp _ x]
        exact (tendsto_const_nhds.mul (hη_lim (x 2) hx.2)).add
          (tendsto_const_nhds.mul (tendsto_const_nhds.mul (hη_dlim (x 2) hx.2)))
    have hlimR : Tendsto
        (fun k : ℕ ↦ ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
          G x * (cylTestFunction φ (ψ_k k) x))
        atTop
        (nhds (∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
          G x * (φ (cylProj x) * Real.sin (x 2)))) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ max M₀ 0 * ‖G x‖)
        (fun k ↦ ?_) (hG_int.norm.const_mul _) (fun k ↦ ?_) ?_
      · exact (Lp.aestronglyMeasurable G).mul
          ((cylTestFunction φ (ψ_k k)).contDiff.continuous.aestronglyMeasurable)
      · filter_upwards with x
        rw [Real.norm_eq_abs, cylTestFunction_apply, abs_mul, abs_mul]
        dsimp only [ψ_k]
        calc |G x| * (|φ (cylProj x)| * |η k (x 2)|)
            ≤ ‖G x‖ * (max M₀ 0 * 1) :=
              mul_le_mul (le_rfl)
                (mul_le_mul (hφ_bdd _) (hη_le1 k _) (abs_nonneg _) (le_max_right _ _))
                (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg _)
          _ = max M₀ 0 * ‖G x‖ := by ring
      · rw [ae_restrict_iff' (cylOpens Omega).isOpen.measurableSet]
        filter_upwards with x hx
        rw [mem_cylOpens_iff] at hx
        simp_rw [cylTestFunction_apply]
        dsimp only [ψ_k]
        exact tendsto_const_nhds.mul (tendsto_const_nhds.mul (hη_lim (x 2) hx.2))
    have hlim_eq :
        ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
          (⟪cylProjCLM (TauCeti.W1p.gradient V x),
            gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (cylProj x)⟫_ℝ * Real.sin (x 2) +
          ⟪TauCeti.W1p.gradient V x, cylThirdVec⟫_ℝ * (φ (cylProj x) * Real.cos (x 2))) =
        ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
          G x * (φ (cylProj x) * Real.sin (x 2)) :=
      tendsto_nhds_unique hlimL (by simpa only [hstep] using hlimR)
    have hF₁_int : Integrable
        (fun x : EuclideanSpace ℝ (Fin 3) ↦
          ⟪cylProjCLM (TauCeti.W1p.gradient V x),
            gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (cylProj x)⟫_ℝ * Real.sin (x 2)) μ₃ := by
      have hcd1' : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
          Real.sin (x 2) • gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (cylProjCLM x)) := by
        have hcd_g := continuous_gradient_testFunction φ
        exact (Real.continuous_sin.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous).smul
          (hcd_g.comp cylProjCLM.continuous)
      have hmem1 : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦
          Real.sin (x 2) • gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (cylProj x)) 2 μ₃ := by
        simp_rw [← cylProjCLM_apply]
        refine (memLp_const (max M₁ 0)).mono' hcd1'.aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs]
        calc |Real.sin (x 2)| * ‖gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (cylProjCLM x)‖
            ≤ 1 * max M₁ 0 :=
              mul_le_mul (Real.abs_sin_le_one _) (hgrad_bdd _) (norm_nonneg _) zero_le_one
          _ = max M₁ 0 := one_mul _
      have hvp := memLp_proj_cylGrad (Lp.memLp (TauCeti.W1p.gradient V))
      refine (((hvp.norm.mul hmem1.norm).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 1)).mono'
        ((hvp.aestronglyMeasurable).inner hmem1.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ abs_real_inner_le_norm _ _)).congr ?_
      filter_upwards with x
      rw [inner_smul_right, mul_comm]
    have hsplit :
        ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
          (⟪cylProjCLM (TauCeti.W1p.gradient V x),
            gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (cylProj x)⟫_ℝ * Real.sin (x 2) +
          ⟪TauCeti.W1p.gradient V x, cylThirdVec⟫_ℝ * (φ (cylProj x) * Real.cos (x 2))) =
        (∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
          ⟪cylProjCLM (TauCeti.W1p.gradient V x),
            gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (cylProj x)⟫_ℝ * Real.sin (x 2)) +
        (∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
          TauCeti.W1p.value V x * (φ (cylProj x) * Real.sin (x 2))) := by
      have hsec_int : Integrable
          (fun x : EuclideanSpace ℝ (Fin 3) ↦
            ⟪TauCeti.W1p.gradient V x, cylThirdVec⟫_ℝ * (φ (cylProj x) * Real.cos (x 2))) μ₃ := by
        simp_rw [← cylProjCLM_apply]
        have h3_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
            ⟪TauCeti.W1p.gradient V x, cylThirdVec⟫_ℝ) μ₃ :=
          (((Lp.memLp (TauCeti.W1p.gradient V)).norm.mul (r := 1)
            (memLp_const (p := 2) cylThirdVec).norm).integrable le_rfl).mono'
            ((Lp.aestronglyMeasurable _).inner aestronglyMeasurable_const)
            (Filter.Eventually.of_forall fun x ↦ abs_real_inner_le_norm _ _)
        refine (h3_int.bdd_mul
          ((φ.contDiff.continuous.comp cylProjCLM.continuous).mul
            (Real.continuous_cos.comp
              (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
                EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ by
            dsimp only [Pi.mul_apply, Function.comp_apply]
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul (hφ_bdd _) (Real.abs_cos_le_one _) (abs_nonneg _)
              (le_max_right _ _)).trans_eq (mul_one _))).congr
          (Filter.Eventually.of_forall fun x ↦ by
            dsimp only [Pi.mul_apply, Function.comp_apply]
            change φ (cylProjCLM x) * Real.cos (x.ofLp 2) *
              ⟪TauCeti.W1p.gradient V x, cylThirdVec⟫_ℝ =
              ⟪TauCeti.W1p.gradient V x, cylThirdVec⟫_ℝ * (φ (cylProjCLM x) * Real.cos (x.ofLp 2))
            ring)
      rw [integral_add hF₁_int hsec_int,
        integral_grad_third_cos_eq_value_sin hne hbdd
          (TauCeti.PDE.DirichletW2p.mem_zeroTraceW2pSubmodule.1 Wtilde.2) φ]
    have hfub1 :
        ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
          ⟪cylProjCLM (TauCeti.W1p.gradient V x),
            gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (cylProj x)⟫_ℝ * Real.sin (x 2) =
        (Real.pi / 2) * ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          ⟪TauCeti.W1p.gradient w₁ y,
            TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) y⟫_ℝ := by
      change ∫ x, _ ∂μ₃ = _
      rw [← hmp.integral_comp hemb _]
      dsimp only [Function.comp_apply]
      have hF₁_prod : Integrable
          (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
            ⟪cylProjCLM (TauCeti.W1p.gradient V (cylPoint p.1 p.2)),
              gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
                (cylProj (cylPoint p.1 p.2))⟫_ℝ * Real.sin (cylPoint p.1 p.2 2))
          (μ₂.prod μ₁) := (hmp.integrable_comp_emb hemb).2 hF₁_int
      rw [MeasureTheory.integral_prod _ hF₁_prod]
      dsimp only
      have hcongr : ∫ y : EuclideanSpace ℝ (Fin 2),
          (∫ t : ℝ, ⟪cylProjCLM (TauCeti.W1p.gradient V (cylPoint y t)),
            gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
              (cylProj (cylPoint y t))⟫_ℝ * Real.sin (cylPoint y t 2) ∂μ₁) ∂μ₂ =
          ∫ y : EuclideanSpace ℝ (Fin 2),
            (Real.pi / 2) * ⟪TauCeti.W1p.gradient w₁ y,
              TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) y⟫_ℝ ∂μ₂ := by
        refine integral_congr_ae ?_
        rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
        filter_upwards [avgSinW1pVal_gradient_ae hbdd V,
          TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 φ,
          integrable_sin_slice_ae hbdd (memLp_proj_cylGrad
            (Lp.memLp (TauCeti.W1p.gradient V)))] with y hgrad_y hφ_y hint_y
        have hsl : ∀ t : ℝ,
            ⟪cylProjCLM (TauCeti.W1p.gradient V (cylPoint y t)),
              gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
                (cylProj (cylPoint y t))⟫_ℝ * Real.sin (cylPoint y t 2) =
            ⟪gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y,
              Real.sin t • cylProjCLM (TauCeti.W1p.gradient V (cylPoint y t))⟫_ℝ := fun t ↦ by
          rw [cylProj_cylPoint, cylPoint_two, real_inner_comm, inner_smul_right, mul_comm]
        simp_rw [hsl]
        have hcomm : ⟪gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y,
            ∫ t, Real.sin t • cylProjCLM (TauCeti.W1p.gradient V (cylPoint y t)) ∂μ₁⟫_ℝ =
            ∫ t, ⟪gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y,
              Real.sin t • cylProjCLM (TauCeti.W1p.gradient V (cylPoint y t))⟫_ℝ ∂μ₁ :=
          (integral_inner hint_y (gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y)).symm
        rw [← hcomm]
        change ⟪_, ∫ t in Ioo 0 Real.pi,
            Real.sin t • cylProjCLM (TauCeti.W1p.gradient V (cylPoint y t))⟫_ℝ = _
        rw [hgrad_y, hφ_y, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hcancel : (Real.pi / 2) * (2 / Real.pi) = 1 := by
          rw [div_mul_div_comm, mul_comm Real.pi 2,
            div_self (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hpi)]
        rw [← mul_assoc, hcancel, one_mul]
      exact hcongr.trans (integral_const_mul (μ := μ₂) (Real.pi / 2) _)
    have hfub2 :
        ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
          TauCeti.W1p.value V x * (φ (cylProj x) * Real.sin (x 2)) =
        (Real.pi / 2) * ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          TauCeti.W1p.value w₁ y *
            TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) y := by
      have hF₂_int : Integrable
          (fun x : EuclideanSpace ℝ (Fin 3) ↦
            TauCeti.W1p.value V x * (φ (cylProj x) * Real.sin (x 2))) μ₃ := by
        have hF₂_m : Integrable
            (fun x : EuclideanSpace ℝ (Fin 3) ↦
              (φ (cylProjCLM x) * Real.sin (x 2)) * TauCeti.W1p.value V x) μ₃ :=
          ((Lp.memLp (TauCeti.W1p.value V)).integrable (by norm_num)).bdd_mul
            ((φ.contDiff.continuous.comp cylProjCLM.continuous).mul
              (Real.continuous_sin.comp
                (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
                  EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact (mul_le_mul (hφ_bdd _) (Real.abs_sin_le_one _) (abs_nonneg _)
                (le_max_right _ _)).trans_eq (mul_one _))
        refine hF₂_m.congr (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [cylProjCLM_apply]
        ring
      change ∫ x, _ ∂μ₃ = _
      rw [← hmp.integral_comp hemb _]
      dsimp only [Function.comp_apply]
      have hF₂_prod : Integrable
          (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
            TauCeti.W1p.value V (cylPoint p.1 p.2) *
              (φ (cylProj (cylPoint p.1 p.2)) * Real.sin (cylPoint p.1 p.2 2)))
          (μ₂.prod μ₁) := (hmp.integrable_comp_emb hemb).2 hF₂_int
      rw [MeasureTheory.integral_prod _ hF₂_prod]
      dsimp only
      have hcongr : ∫ y : EuclideanSpace ℝ (Fin 2),
          (∫ t : ℝ, TauCeti.W1p.value V (cylPoint y t) *
            (φ (cylProj (cylPoint y t)) * Real.sin (cylPoint y t 2)) ∂μ₁) ∂μ₂ =
          ∫ y : EuclideanSpace ℝ (Fin 2),
            (Real.pi / 2) * (TauCeti.W1p.value w₁ y *
              TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) y) ∂μ₂ := by
        refine integral_congr_ae ?_
        filter_upwards [avgSinW1pVal_value_ae hbdd V,
          TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Omega) (p := 2) φ] with
          y hval_y hφ_y
        have hsl : ∀ t : ℝ,
            TauCeti.W1p.value V (cylPoint y t) *
              (φ (cylProj (cylPoint y t)) * Real.sin (cylPoint y t 2)) =
            φ y * (Real.sin t • TauCeti.W1p.value V (cylPoint y t)) := fun t ↦ by
          rw [cylProj_cylPoint, cylPoint_two, smul_eq_mul]
          ring
        simp_rw [hsl]
        rw [integral_const_mul]
        have h1 : (Real.pi / 2) * (TauCeti.W1p.value w₁ y *
            TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) y) =
            (Real.pi / 2) * (((2 / Real.pi) • ∫ t in Ioo 0 Real.pi,
              Real.sin t • TauCeti.W1p.value V (cylPoint y t)) * φ y) := by
          dsimp only [w₁]
          rw [← hval_y, ← hφ_y]
        rw [h1, smul_eq_mul]
        change φ y * ∫ t in Ioo 0 Real.pi, Real.sin t • TauCeti.W1p.value V (cylPoint y t) = _
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hcancel_pi : (Real.pi / 2) * (2 / Real.pi) = 1 := by field_simp
        calc φ y * ∫ t in Ioo 0 Real.pi, Real.sin t • TauCeti.W1p.value V (cylPoint y t)
            = ((Real.pi / 2) * (2 / Real.pi)) * (φ y * ∫ t in Ioo 0 Real.pi,
                Real.sin t • TauCeti.W1p.value V (cylPoint y t)) := by rw [hcancel_pi, one_mul]
          _ = (Real.pi / 2) * (((2 / Real.pi) * ∫ t in Ioo 0 Real.pi,
                Real.sin t • TauCeti.W1p.value V (cylPoint y t)) * φ y) := by ring
      exact hcongr.trans (integral_const_mul (μ := μ₂) (Real.pi / 2) _)
    have hfubR := avgSinW1pVal_weak_test_rhs hne hbdd g G hG_ae φ
    have hsum : (Real.pi / 2) * ((∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪TauCeti.W1p.gradient w₁ y,
          TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) y⟫_ℝ) +
      (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        TauCeti.W1p.value w₁ y *
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) y)) =
      (Real.pi / 2) * ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        g y * TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) y := by
      calc (Real.pi / 2) * ((∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
              ⟪TauCeti.W1p.gradient w₁ y,
                TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) y⟫_ℝ) +
            (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
              TauCeti.W1p.value w₁ y *
                TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) y))
          = (Real.pi / 2) * (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
              ⟪TauCeti.W1p.gradient w₁ y,
                TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) y⟫_ℝ) +
            (Real.pi / 2) * (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
              TauCeti.W1p.value w₁ y *
                TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) y) := mul_add _ _ _
        _ = (∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
              ⟪cylProjCLM (TauCeti.W1p.gradient V x),
                gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (cylProj x)⟫_ℝ * Real.sin (x 2)) +
            (∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
              TauCeti.W1p.value V x * (φ (cylProj x) * Real.sin (x 2))) :=
            congrArg₂ (· + ·) hfub1.symm hfub2.symm
        _ = ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
              G x * (φ (cylProj x) * Real.sin (x 2)) := hsplit.symm.trans hlim_eq
        _ = (Real.pi / 2) * ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
              g y * TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) y := hfubR
    exact mul_left_cancel₀ (by positivity [Real.pi_pos]) hsum

private lemma w1p0_sub_gradient
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (a b : TauCeti.W1p0 volume Omega 2) :
    TauCeti.W1p.gradient ((a - b : TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2) =
      TauCeti.W1p.gradient (a : TauCeti.W1p volume Omega 2) -
        TauCeti.W1p.gradient (b : TauCeti.W1p volume Omega 2) :=
  ((TauCeti.W1p.gradientL_apply ((a - b : TauCeti.W1p0 volume Omega 2) :
      TauCeti.W1p volume Omega 2)).symm).trans
    ((map_sub (TauCeti.W1p.gradientL (mu := volume) (Omega := Omega) (p := 2))
        (a : TauCeti.W1p volume Omega 2) (b : TauCeti.W1p volume Omega 2)).trans
      (congrArg₂ (· - ·)
        (TauCeti.W1p.gradientL_apply (a : TauCeti.W1p volume Omega 2))
        (TauCeti.W1p.gradientL_apply (b : TauCeti.W1p volume Omega 2))))

private lemma w1p0_sub_value
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (a b : TauCeti.W1p0 volume Omega 2) :
    TauCeti.W1p.value ((a - b : TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2) =
      TauCeti.W1p.value (a : TauCeti.W1p volume Omega 2) -
        TauCeti.W1p.value (b : TauCeti.W1p volume Omega 2) :=
  ((TauCeti.W1p.valueL_apply ((a - b : TauCeti.W1p0 volume Omega 2) :
      TauCeti.W1p volume Omega 2)).symm).trans
    ((map_sub (TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2))
        (a : TauCeti.W1p volume Omega 2) (b : TauCeti.W1p volume Omega 2)).trans
      (congrArg₂ (· - ·)
        (TauCeti.W1p.valueL_apply (a : TauCeti.W1p volume Omega 2))
        (TauCeti.W1p.valueL_apply (b : TauCeti.W1p volume Omega 2))))

private lemma avgSinW1pVal_eq_weak_poisson
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (f g : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (u : TauCeti.W1p0 volume Omega 2)
    (hu_sol : ∀ v : TauCeti.W1p0 volume Omega 2,
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) x,
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        f x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x)
    (hg_eq : g = f + TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2))
    (G : Lp ℝ 2 (volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    (hG_ae : (G : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3)))]
      fun x ↦ g (cylProj x) * Real.sin (x 2))
    (Wtilde : TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume (cylOpens Omega) 2)
    (hWtilde_lap : -wkpLaplacian (Wtilde : TauCeti.Wkp volume (cylOpens Omega) 2 2) = G) :
    avgSinW1pVal hbdd
      (TauCeti.Wkp.firstOrder 1 (Wtilde : TauCeti.Wkp volume (cylOpens Omega) 2 2)) =
      (u : TauCeti.W1p volume Omega 2) := by
  let Wtilde_raw : TauCeti.Wkp volume (cylOpens Omega) 2 2 := Wtilde
  let V : TauCeti.W1p volume (cylOpens Omega) 2 := TauCeti.Wkp.firstOrder 1 Wtilde_raw
  have hV_mem : V ∈ TauCeti.w1p0Submodule volume (cylOpens Omega) 2 := by
    have hm := TauCeti.PDE.DirichletW2p.mem_zeroTraceW2pSubmodule.1 Wtilde.2
    simpa [V] using hm
  let w₁ : TauCeti.W1p volume Omega 2 := avgSinW1pVal hbdd V
  have hw₁_mem : w₁ ∈ TauCeti.w1p0Submodule volume Omega 2 :=
    mem_w1p0Submodule_avgSinVal hbdd hV_mem
  have hw₁_test : ∀ φ : 𝓓(Omega, ℝ),
      (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪TauCeti.W1p.gradient w₁ y,
          TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) y⟫_ℝ) +
      (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        TauCeti.W1p.value w₁ y *
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) y) =
      ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        g y * TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) y :=
    fun φ ↦ avgSinW1pVal_weak_test hne hbdd g G hG_ae Wtilde hWtilde_lap φ
  have hw₁_weak : ∀ v : TauCeti.W1p0 volume Omega 2,
      (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪TauCeti.W1p.gradient w₁ y,
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) y⟫_ℝ) +
      (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        TauCeti.W1p.value w₁ y * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) y) =
      ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        g y * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) y := by
    let L : TauCeti.W1p volume Omega 2 →L[ℝ] ℝ :=
      ((innerSL ℝ (TauCeti.W1p.gradient w₁)).comp
        (TauCeti.W1p.gradientL (mu := volume) (Omega := Omega) (p := 2))) +
      ((innerSL ℝ (TauCeti.W1p.value w₁)).comp
        (TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2)))
    let R : TauCeti.W1p volume Omega 2 →L[ℝ] ℝ :=
      (innerSL ℝ g).comp (TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2))
    have hL_eq : ∀ w : TauCeti.W1p volume Omega 2,
        L w = (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          ⟪TauCeti.W1p.gradient w₁ y, TauCeti.W1p.gradient w y⟫_ℝ) +
        (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          TauCeti.W1p.value w₁ y * TauCeti.W1p.value w y) := fun w ↦ by
      simp only [L, add_apply, ContinuousLinearMap.comp_apply,
        TauCeti.W1p.gradientL_apply, TauCeti.W1p.valueL_apply, innerSL_apply_apply,
        L2.inner_def, RCLike.inner_apply, conj_trivial]
      refine congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) rfl ?_
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦
        mul_comm (TauCeti.W1p.value w y) (TauCeti.W1p.value w₁ y))
    have hR_eq : ∀ w : TauCeti.W1p volume Omega 2,
        R w = ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          g y * TauCeti.W1p.value w y := fun w ↦ by
      simp only [R, ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply,
        innerSL_apply_apply, L2.inner_def, RCLike.inner_apply, conj_trivial]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    intro v
    rw [← hL_eq (v : TauCeti.W1p volume Omega 2), ← hR_eq (v : TauCeti.W1p volume Omega 2)]
    exact TauCeti.w1p0Submodule_subset_of_isClosed (isClosed_eq L.continuous R.continuous)
      (fun φ ↦ by
        change L (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) =
          R (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ)
        rw [hL_eq, hR_eq]
        exact hw₁_test φ) v.2
  let w₀ : TauCeti.W1p0 volume Omega 2 := ⟨w₁, hw₁_mem⟩
  obtain ⟨d, hd_def⟩ : ∃ d : TauCeti.W1p0 volume Omega 2, d = w₀ - u := ⟨w₀ - u, rfl⟩
  have hd_eq :
      (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪TauCeti.W1p.gradient w₁ y,
          TauCeti.W1p.gradient (d : TauCeti.W1p volume Omega 2) y⟫_ℝ) +
      (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        TauCeti.W1p.value w₁ y * TauCeti.W1p.value (d : TauCeti.W1p volume Omega 2) y) =
      ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        g y * TauCeti.W1p.value (d : TauCeti.W1p volume Omega 2) y := hw₁_weak d
  have hu_eq :
      ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) y,
          TauCeti.W1p.gradient (d : TauCeti.W1p volume Omega 2) y⟫_ℝ =
      ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        f y * TauCeti.W1p.value (d : TauCeti.W1p volume Omega 2) y := hu_sol d
  have hinner_real : ∀ a b : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))),
      ⟪a, b⟫_ℝ = ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))), a y * b y := fun a b ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp [RCLike.inner_apply, conj_trivial, mul_comm]
  have hinner_vec : ∀ a b : Lp (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))),
      ⟪a, b⟫_ℝ = ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ⟪a y, b y⟫_ℝ := fun a b ↦ by
    rw [L2.inner_def]
  have hg_int : ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      g y * TauCeti.W1p.value (d : TauCeti.W1p volume Omega 2) y =
      (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        f y * TauCeti.W1p.value (d : TauCeti.W1p volume Omega 2) y) +
      (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) y *
          TauCeti.W1p.value (d : TauCeti.W1p volume Omega 2) y) := by
    let vd := TauCeti.W1p.value (d : TauCeti.W1p volume Omega 2)
    let vu := TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2)
    calc ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
            g y * TauCeti.W1p.value (d : TauCeti.W1p volume Omega 2) y
        = ⟪g, vd⟫_ℝ := (hinner_real g vd).symm
      _ = ⟪f + vu, vd⟫_ℝ := by
            have h5 : innerSL ℝ vd g = innerSL ℝ vd (f + vu) := congrArg (innerSL ℝ vd) hg_eq
            simp only [innerSL_apply_apply] at h5
            exact (real_inner_comm g vd).symm.trans (h5.trans (real_inner_comm (f + vu) vd))
      _ = ⟪f, vd⟫_ℝ + ⟪vu, vd⟫_ℝ := inner_add_left f vu vd
      _ = (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
            f y * TauCeti.W1p.value (d : TauCeti.W1p volume Omega 2) y) +
          (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
            TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) y *
              TauCeti.W1p.value (d : TauCeti.W1p volume Omega 2) y) := by
          rw [hinner_real f vd, hinner_real vu vd]
  have hd_g : TauCeti.W1p.gradient (d : TauCeti.W1p volume Omega 2) =
      TauCeti.W1p.gradient w₁ - TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) := by
    rw [hd_def]
    exact w1p0_sub_gradient w₀ u
  have hd_v : TauCeti.W1p.value (d : TauCeti.W1p volume Omega 2) =
      TauCeti.W1p.value w₁ - TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) := by
    rw [hd_def]
    exact w1p0_sub_value w₀ u
  have hgrad_sub :
      ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪TauCeti.W1p.gradient (d : TauCeti.W1p volume Omega 2) y,
          TauCeti.W1p.gradient (d : TauCeti.W1p volume Omega 2) y⟫_ℝ =
      (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪TauCeti.W1p.gradient w₁ y,
          TauCeti.W1p.gradient (d : TauCeti.W1p volume Omega 2) y⟫_ℝ) -
      (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) y,
          TauCeti.W1p.gradient (d : TauCeti.W1p volume Omega 2) y⟫_ℝ) := by
    let gd := TauCeti.W1p.gradient (d : TauCeti.W1p volume Omega 2)
    let gw₁ := TauCeti.W1p.gradient w₁
    let gu := TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2)
    calc ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
            ⟪TauCeti.W1p.gradient (d : TauCeti.W1p volume Omega 2) y,
              TauCeti.W1p.gradient (d : TauCeti.W1p volume Omega 2) y⟫_ℝ
        = ⟪gd, gd⟫_ℝ := (hinner_vec gd gd).symm
      _ = ⟪gw₁ - gu, gd⟫_ℝ := by
            have h6 : innerSL ℝ gd gd = innerSL ℝ gd (gw₁ - gu) := congrArg (innerSL ℝ gd) hd_g
            simp only [innerSL_apply_apply] at h6
            exact (real_inner_comm gd gd).symm.trans (h6.trans (real_inner_comm (gw₁ - gu) gd))
      _ = ⟪gw₁, gd⟫_ℝ - ⟪gu, gd⟫_ℝ := inner_sub_left gw₁ gu gd
      _ = (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
            ⟪TauCeti.W1p.gradient w₁ y,
              TauCeti.W1p.gradient (d : TauCeti.W1p volume Omega 2) y⟫_ℝ) -
          (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
            ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) y,
              TauCeti.W1p.gradient (d : TauCeti.W1p volume Omega 2) y⟫_ℝ) :=
          congrArg₂ (· - ·) (hinner_vec gw₁ gd) (hinner_vec gu gd)
  have hval_sub :
      ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        TauCeti.W1p.value (d : TauCeti.W1p volume Omega 2) y *
          TauCeti.W1p.value (d : TauCeti.W1p volume Omega 2) y =
      (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        TauCeti.W1p.value w₁ y * TauCeti.W1p.value (d : TauCeti.W1p volume Omega 2) y) -
      (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) y *
          TauCeti.W1p.value (d : TauCeti.W1p volume Omega 2) y) := by
    let vd := TauCeti.W1p.value (d : TauCeti.W1p volume Omega 2)
    let vw₁ := TauCeti.W1p.value w₁
    let vu := TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2)
    calc ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
            TauCeti.W1p.value (d : TauCeti.W1p volume Omega 2) y *
              TauCeti.W1p.value (d : TauCeti.W1p volume Omega 2) y
        = ⟪vd, vd⟫_ℝ := (hinner_real vd vd).symm
      _ = ⟪vw₁ - vu, vd⟫_ℝ := by
            have h6 : innerSL ℝ vd vd = innerSL ℝ vd (vw₁ - vu) := congrArg (innerSL ℝ vd) hd_v
            simp only [innerSL_apply_apply] at h6
            exact (real_inner_comm vd vd).symm.trans (h6.trans (real_inner_comm (vw₁ - vu) vd))
      _ = ⟪vw₁, vd⟫_ℝ - ⟪vu, vd⟫_ℝ := inner_sub_left vw₁ vu vd
      _ = (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
            TauCeti.W1p.value w₁ y * TauCeti.W1p.value (d : TauCeti.W1p volume Omega 2) y) -
          (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
            TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) y *
              TauCeti.W1p.value (d : TauCeti.W1p volume Omega 2) y) :=
          congrArg₂ (· - ·) (hinner_real vw₁ vd) (hinner_real vu vd)
  have hsub_int :
      (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪TauCeti.W1p.gradient (d : TauCeti.W1p volume Omega 2) y,
          TauCeti.W1p.gradient (d : TauCeti.W1p volume Omega 2) y⟫_ℝ) +
      (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        TauCeti.W1p.value (d : TauCeti.W1p volume Omega 2) y *
          TauCeti.W1p.value (d : TauCeti.W1p volume Omega 2) y) = 0 := by
    refine (congrArg₂ (· + ·) hgrad_sub hval_sub).trans ?_
    linarith only [hd_eq, hg_int, hu_eq]
  have hnorm_d : ‖(d : TauCeti.W1p volume Omega 2)‖ ^ 2 = 0 := by
    let d1 : TauCeti.W1p volume Omega 2 := d
    have hsq1 : ‖TauCeti.W1p.value d1‖ ^ 2 =
        ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          TauCeti.W1p.value d1 y * TauCeti.W1p.value d1 y :=
      (TauCeti.W1p.integral_value_sq_eq_norm_value_sq d1).symm.trans
        (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ sq (TauCeti.W1p.value d1 y)))
    have hsq2 : ‖TauCeti.W1p.gradient d1‖ ^ 2 =
        ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          ⟪TauCeti.W1p.gradient d1 y, TauCeti.W1p.gradient d1 y⟫_ℝ :=
      (TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq d1).symm.trans
        (integral_congr_ae (Filter.Eventually.of_forall fun y ↦
          (real_inner_self_eq_norm_sq _).symm))
    exact ((TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq d1).trans
      (congrArg₂ (· + ·) hsq1 hsq2)).trans ((add_comm _ _).trans hsub_int)
  have hd0 : (d : TauCeti.W1p volume Omega 2) = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_d)
  have hd_val : (d : TauCeti.W1p volume Omega 2) =
      avgSinW1pVal hbdd
        (TauCeti.Wkp.firstOrder 1 (Wtilde : TauCeti.Wkp volume (cylOpens Omega) 2 2)) -
      (u : TauCeti.W1p volume Omega 2) := congrArg Subtype.val hd_def
  exact sub_eq_zero.1 (hd_val.symm.trans hd0)

/-- Global $W^{2,2} \cap H^1_0$ solvability and estimate for $-\Delta W = f$ in $N = 2$. -/
theorem exists_convex_dirichlet_poisson_h2_two
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ C_reg : ℝ, 0 < C_reg ∧
      ∀ f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))),
        ∃ W : TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2,
          -wkpLaplacian (W : TauCeti.Wkp volume Omega 2 2) = f ∧
          ‖W‖ ≤ C_reg * ‖f‖ := by
  let μ₂ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  let μ₃ := volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3)))
  have hcyl_bdd := cylOpens_isBounded hne hbdd
  obtain ⟨c₀, hc₀, hweak⟩ := exists_weak_dirichlet_poisson_two hne hbdd
  obtain ⟨C₃, hC₃, h3⟩ := exists_convex_dirichlet_poisson_h2_three
    (cylOpens_nonempty hne) hcyl_bdd (cylOpens_convex hconv)
  let C_reg : ℝ := max 1 (C₃ * Real.sqrt Real.pi * (1 + c₀⁻¹))
  refine ⟨C_reg, by positivity, fun f ↦ ?_⟩
  obtain ⟨u, hu_sol, hu_norm⟩ := hweak f
  let g : Lp ℝ 2 μ₂ := f + TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2)
  have hg_norm : ‖g‖ ≤ (1 + c₀⁻¹) * ‖f‖ := by
    calc ‖f + TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2)‖
        ≤ ‖f‖ + ‖TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2)‖ := norm_add_le _ _
      _ ≤ ‖f‖ + ‖(u : TauCeti.W1p volume Omega 2)‖ :=
          add_le_add_right (TauCeti.W1p.norm_value_le _) _
      _ ≤ ‖f‖ + c₀⁻¹ * ‖f‖ := add_le_add_right hu_norm _
      _ = (1 + c₀⁻¹) * ‖f‖ := by ring
  obtain ⟨G, hG_ae, hG_norm⟩ := exists_liftSinLp (Omega := Omega) g
  obtain ⟨Wtilde, hWtilde_lap, hWtilde_norm⟩ := h3 G
  obtain ⟨W, hW_first, hW_norm⟩ := exists_avgSin_zeroTraceW2p hbdd Wtilde
  have hw₁_eq_u := avgSinW1pVal_eq_weak_poisson hne hbdd f g u hu_sol rfl G hG_ae Wtilde hWtilde_lap
  let W_raw : TauCeti.Wkp volume Omega 2 2 := W
  have hlap_eq : -wkpLaplacian W_raw = f := by
    refine Lp.ext ?_
    have hiff := (TauCeti.Wkp.forall_integral_laplacian_smul_value_eq_iff (mu := volume)
      (Omega := Omega) (p := 2) W_raw (f := fun x ↦ -f x)
      ((MeasureTheory.Lp.locallyIntegrableOn f (by norm_num)).neg)).1
    have hae := hiff (fun φ ↦ by
      rw [TauCeti.Wkp.integral_laplacian_smul_value_eq]
      let φw : TauCeti.W1p0 volume Omega 2 :=
        ⟨TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ,
          TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
      have hibp := setIntegral_inner_gradient_wkp2_w1p0 W_raw φw
      rw [hW_first, hw₁_eq_u] at hibp
      have hweak_φ := hu_sol φw
      have hsupp1 : ∀ x ∉ (Omega : Set _),
          (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
            LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
              (TauCeti.Wkp.iteratedGradient 1 W_raw x) = 0 := fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (φ.tsupport_subset hm)), zero_smul]
      have hsupp2 : ∀ x ∉ (Omega : Set _),
          (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • (-f x) = 0 := fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (φ.tsupport_subset hm)), zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp1,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp2]
      have h1 : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
            LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
              (TauCeti.Wkp.iteratedGradient 1 W_raw x) =
          ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
            wkpLaplacian W_raw x * TauCeti.W1p.value (φw : TauCeti.W1p volume Omega 2) x := by
        refine integral_congr_ae ?_
        filter_upwards [wkpLaplacian_apply_ae W_raw,
          TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x hx1 hx2
        dsimp only [φw]
        rw [hx1, hx2, smul_eq_mul, mul_comm]
      have h2 : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • (-f x) =
          - ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
            f x * TauCeti.W1p.value (φw : TauCeti.W1p volume Omega 2) x := by
        rw [← integral_neg]
        refine integral_congr_ae ?_
        filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x hx
        dsimp only [φw]
        rw [hx, smul_eq_mul]
        ring
      rw [h1, h2]
      linarith)
    filter_upwards [Lp.coeFn_neg (wkpLaplacian W_raw), wkpLaplacian_apply_ae W_raw, hae] with
      x hneg hlap htr
    rw [hneg, Pi.neg_apply, hlap]
    linarith
  refine ⟨W, hlap_eq, hW_norm.trans (hWtilde_norm.trans ?_)⟩
  calc C₃ * ‖G‖ ≤ C₃ * (Real.sqrt Real.pi * ‖g‖) :=
        mul_le_mul_of_nonneg_left hG_norm hC₃.le
    _ ≤ C₃ * (Real.sqrt Real.pi * ((1 + c₀⁻¹) * ‖f‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hg_norm (Real.sqrt_nonneg _)) hC₃.le
    _ = C₃ * Real.sqrt Real.pi * (1 + c₀⁻¹) * ‖f‖ := by ring
    _ ≤ C_reg * ‖f‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end TwoDimensionalRegularity

end Papers.arxiv_2412_01918
