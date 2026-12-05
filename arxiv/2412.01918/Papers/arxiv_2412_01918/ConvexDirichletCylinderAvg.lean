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

public import Papers.arxiv_2412_01918.ConvexDirichletCylinder

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Fourier Sine Averaging and Zero-Trace Preservation on Cylindrical Domains

This module proves weak-derivative commutation and $H^1_0(\Omega)$ trace preservation for the
first Fourier sine mode $w(y) = \frac{2}{\pi} \int_0^\pi V(y, t) \sin t \, dt$ on
$\Omega \times (0, \pi) \subset \mathbb{R}^3$.

All declarations are proved unconditionally under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Real TopologicalSpace

namespace Papers.arxiv_2412_01918

section TwoDimensionalRegularity

/-- Weak derivative commutation for the first Fourier sine mode along a 3D cylinder. -/
lemma hasWeakFDerivOn_avgSin {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {h : EuclideanSpace ℝ (Fin 3) → F}
    {Dh : EuclideanSpace ℝ (Fin 3) → (EuclideanSpace ℝ (Fin 3) →L[ℝ] F)}
    (hh : MemLp h 2 (volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    (hDh : MemLp Dh 2 (volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    (hweak : TauCeti.HasWeakFDerivOn volume (cylOpens Omega) h Dh)
    {w : EuclideanSpace ℝ (Fin 2) → F}
    {Dw : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] F)}
    (hw_mem : MemLp w 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hDw_mem : MemLp Dw 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hw_ae : w =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))]
      fun y ↦ (2 / Real.pi) • ∫ t in Ioo (0 : ℝ) Real.pi, Real.sin t • h (cylPoint y t))
    (hDw_ae : Dw =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))]
      fun y ↦ (2 / Real.pi) • ∫ t in Ioo (0 : ℝ) Real.pi,
        Real.sin t • ((Dh (cylPoint y t)).comp cylEmbedCLM)) :
    TauCeti.HasWeakFDerivOn volume Omega w Dw := by
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro v
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  let μ₂ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  let μ₁ := volume.restrict (Ioo (0 : ℝ) Real.pi)
  let μ₃ := volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3)))
  have hmp : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ cylPoint p.1 p.2)
      (μ₂.prod μ₁) μ₃ := measurePreserving_cylOpens (Omega := Omega)
  have hDhv_mem : MemLp (fun x ↦ Dh x (cylEmbedCLM v)) 2 μ₃ :=
    (hDh.norm.const_mul ‖cylEmbedCLM v‖).mono'
      (((ContinuousLinearMap.apply ℝ F (cylEmbedCLM v)).continuous).comp_aestronglyMeasurable
        hDh.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦
        ((Dh x).le_opNorm (cylEmbedCLM v)).trans_eq (mul_comm _ _))
  have hDwv_mem : MemLp (fun y ↦ Dw y v) 2 μ₂ :=
    (hDw_mem.norm.const_mul ‖v‖).mono'
      (((ContinuousLinearMap.apply ℝ F v).continuous).comp_aestronglyMeasurable
        hDw_mem.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦
        ((Dw y).le_opNorm v).trans_eq (mul_comm _ _))
  refine ⟨inferInstance,
    MeasureTheory.locallyIntegrableOn_of_locallyIntegrable_restrict
      (hw_mem.locallyIntegrable (by norm_num)),
    MeasureTheory.locallyIntegrableOn_of_locallyIntegrable_restrict
      (hDwv_mem.locallyIntegrable (by norm_num)),
    fun φ ↦ ?_⟩
  by_cases hne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty
  swap
  · have hemp : (Omega : Set (EuclideanSpace ℝ (Fin 2))) = ∅ :=
      Set.not_nonempty_iff_eq_empty.1 hne
    have hsuppL : ∀ y : EuclideanSpace ℝ (Fin 2), lineDeriv ℝ φ y v • w y = 0 := fun y ↦ by
      have hnot : y ∉ tsupport φ := fun hm ↦ by
        have hy := φ.tsupport_subset hm
        rw [hemp] at hy
        exact hy
      rw [TauCeti.lineDeriv_of_notMem_tsupport hnot v, zero_smul]
    have hsuppR : ∀ y : EuclideanSpace ℝ (Fin 2), φ y • (Dw y v) = 0 := fun y ↦ by
      have hnot : y ∉ tsupport φ := fun hm ↦ by
        have hy := φ.tsupport_subset hm
        rw [hemp] at hy
        exact hy
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
    simp_rw [hsuppL, hsuppR, integral_zero, neg_zero]
  have hcyl_bdd : Bornology.IsBounded (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))) :=
    cylOpens_isBounded hne hbdd
  have : IsFiniteMeasure μ₃ := ⟨by
    simp only [μ₃, Measure.restrict_apply_univ]
    exact hcyl_bdd.measure_lt_top⟩
  have : IsFiniteMeasure μ₂ := ⟨by
    simp only [μ₂, Measure.restrict_apply_univ]
    exact hbdd.measure_lt_top⟩
  obtain ⟨c, η, _hc0, hη_cd, hη_cs, hη_ts, hη_le1, _hη_d, hη_lim, _⟩ :=
    exists_smooth_sin_cutoff_seq
  let ψ_k : ℕ → 𝓓(intervalPiOpens, ℝ) := fun k ↦
    ⟨η k, hη_cd k, hη_cs k, by simpa [coe_intervalPiOpens] using hη_ts k⟩
  have hstep : ∀ k : ℕ,
      ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
        (lineDeriv ℝ φ (cylProj x) v * η k (x 2)) • h x =
      - ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
        (φ (cylProj x) * η k (x 2)) • (Dh x (cylEmbedCLM v)) := fun k ↦ by
    have hweak_v := (TauCeti.hasWeakFDerivOn_iff.1 hweak) (cylEmbedCLM v)
    have hk := ((TauCeti.hasWeakLineDerivOn_iff_testFunction.1 hweak_v).2.2.2)
      (cylTestFunction φ (ψ_k k))
    have hsuppL : ∀ x ∉ (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
        lineDeriv ℝ (cylTestFunction φ (ψ_k k)) x (cylEmbedCLM v) • h x = 0 := fun x hx ↦ by
      have hnot : x ∉ tsupport (cylTestFunction φ (ψ_k k)) := fun hm ↦
        hx ((cylTestFunction φ (ψ_k k)).tsupport_subset hm)
      rw [TauCeti.lineDeriv_of_notMem_tsupport hnot (cylEmbedCLM v), zero_smul]
    have hsuppR : ∀ x ∉ (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
        (cylTestFunction φ (ψ_k k)) x • (Dh x (cylEmbedCLM v)) = 0 := fun x hx ↦ by
      have hnot : x ∉ tsupport (cylTestFunction φ (ψ_k k)) := fun hm ↦
        hx ((cylTestFunction φ (ψ_k k)).tsupport_subset hm)
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsuppL,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hsuppR] at hk
    simp_rw [lineDeriv_cylTestFunction_embed, cylTestFunction_apply] at hk
    exact hk
  obtain ⟨M₁, hM₁⟩ := φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  obtain ⟨M₀, hM₀⟩ := φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    φ.contDiff.continuous.continuousOn
  have hld_bdd : ∀ y : EuclideanSpace ℝ (Fin 2), |lineDeriv ℝ φ y v| ≤ max M₁ 0 := fun y ↦ by
    by_cases hy : y ∈ tsupport φ
    · have hfd : HasLineDerivAt ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
          (fderiv ℝ φ y v) y v :=
        (φ.contDiff.differentiable (by simp) y).hasFDerivAt.hasLineDerivAt v
      rw [hfd.lineDeriv]
      exact le_trans (by simpa [Real.norm_eq_abs] using hM₁ y hy) (le_max_left _ _)
    · rw [TauCeti.lineDeriv_of_notMem_tsupport hy v, abs_zero]
      exact le_max_right _ _
  have hφ_bdd : ∀ y : EuclideanSpace ℝ (Fin 2), |φ y| ≤ max M₀ 0 := fun y ↦ by
    by_cases hy : y ∈ tsupport φ
    · exact le_trans (by simpa [Real.norm_eq_abs] using hM₀ y hy) (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy]
      simp
  have hh_int : Integrable h μ₃ := hh.integrable (by norm_num)
  have hDhv_int : Integrable (fun x ↦ Dh x (cylEmbedCLM v)) μ₃ :=
    hDhv_mem.integrable (by norm_num)
  have hlimL : Tendsto
      (fun k : ℕ ↦ ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
        (lineDeriv ℝ φ (cylProj x) v * η k (x 2)) • h x)
      atTop
      (nhds (∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
        (lineDeriv ℝ φ (cylProj x) v * Real.sin (x 2)) • h x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ max M₁ 0 * ‖h x‖)
      (fun k ↦ ?_) (hh_int.norm.const_mul _) (fun k ↦ ?_) ?_
    · have hm1 : AEStronglyMeasurable
          (fun x : EuclideanSpace ℝ (Fin 3) ↦ lineDeriv ℝ φ (cylProj x) v * η k (x 2)) μ₃ := by
        have hcd : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ lineDeriv ℝ φ y v) := by
          have : (fun y : EuclideanSpace ℝ (Fin 2) ↦ lineDeriv ℝ φ y v) =
              fun y ↦ fderiv ℝ φ y v := funext fun y ↦
            ((φ.contDiff.differentiable (by simp) y).hasFDerivAt.hasLineDerivAt v).lineDeriv
          rw [this]
          exact (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
        simp_rw [← cylProjCLM_apply]
        exact ((hcd.comp cylProjCLM.continuous).mul
          ((hη_cd k).continuous.comp
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
              EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous)).aestronglyMeasurable
      exact hm1.smul hh.aestronglyMeasurable
    · filter_upwards with x
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      calc |lineDeriv ℝ φ (cylProj x) v| * |η k (x 2)| * ‖h x‖
          ≤ (max M₁ 0 * 1) * ‖h x‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hld_bdd _) (hη_le1 k _) (abs_nonneg _) (le_max_right _ _))
              (norm_nonneg _)
        _ = max M₁ 0 * ‖h x‖ := by ring
    · rw [ae_restrict_iff' (cylOpens Omega).isOpen.measurableSet]
      filter_upwards with x hx
      rw [mem_cylOpens_iff] at hx
      exact (tendsto_const_nhds.mul (hη_lim (x 2) hx.2)).smul tendsto_const_nhds
  have hlimR : Tendsto
      (fun k : ℕ ↦ - ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
        (φ (cylProj x) * η k (x 2)) • (Dh x (cylEmbedCLM v)))
      atTop
      (nhds (- ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
        (φ (cylProj x) * Real.sin (x 2)) • (Dh x (cylEmbedCLM v)))) := by
    refine Tendsto.neg (tendsto_integral_of_dominated_convergence
      (fun x ↦ max M₀ 0 * ‖Dh x (cylEmbedCLM v)‖)
      (fun k ↦ ?_) (hDhv_int.norm.const_mul _) (fun k ↦ ?_) ?_)
    · have hm2 : AEStronglyMeasurable
          (fun x : EuclideanSpace ℝ (Fin 3) ↦ φ (cylProj x) * η k (x 2)) μ₃ := by
        simp_rw [← cylProjCLM_apply]
        exact ((φ.contDiff.continuous.comp cylProjCLM.continuous).mul
          ((hη_cd k).continuous.comp
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
              EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous)).aestronglyMeasurable
      exact hm2.smul hDhv_mem.aestronglyMeasurable
    · filter_upwards with x
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      calc |φ (cylProj x)| * |η k (x 2)| * ‖Dh x (cylEmbedCLM v)‖
          ≤ (max M₀ 0 * 1) * ‖Dh x (cylEmbedCLM v)‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hφ_bdd _) (hη_le1 k _) (abs_nonneg _) (le_max_right _ _))
              (norm_nonneg _)
        _ = max M₀ 0 * ‖Dh x (cylEmbedCLM v)‖ := by ring
    · rw [ae_restrict_iff' (cylOpens Omega).isOpen.measurableSet]
      filter_upwards with x hx
      rw [mem_cylOpens_iff] at hx
      exact (tendsto_const_nhds.mul (hη_lim (x 2) hx.2)).smul tendsto_const_nhds
  have hlim_eq :
      ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
        (lineDeriv ℝ φ (cylProj x) v * Real.sin (x 2)) • h x =
      - ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
        (φ (cylProj x) * Real.sin (x 2)) • (Dh x (cylEmbedCLM v)) :=
    tendsto_nhds_unique hlimL (by simpa only [hstep] using hlimR)
  have hfubL :
      ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
        (lineDeriv ℝ φ (cylProj x) v * Real.sin (x 2)) • h x =
      (Real.pi / 2) • ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        lineDeriv ℝ φ y v • w y := by
    let G₁ : EuclideanSpace ℝ (Fin 3) → F :=
      fun x ↦ (lineDeriv ℝ φ (cylProj x) v * Real.sin (x 2)) • h x
    have hG₁_int : Integrable G₁ μ₃ := by
      refine Integrable.mono' (hh_int.norm.const_mul (max M₁ 0)) ?_ ?_
      · have hcd : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ lineDeriv ℝ φ y v) := by
          have : (fun y : EuclideanSpace ℝ (Fin 2) ↦ lineDeriv ℝ φ y v) =
              fun y ↦ fderiv ℝ φ y v := funext fun y ↦
            ((φ.contDiff.differentiable (by simp) y).hasFDerivAt.hasLineDerivAt v).lineDeriv
          rw [this]
          exact (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
        have hm1 : AEStronglyMeasurable
            (fun x : EuclideanSpace ℝ (Fin 3) ↦ lineDeriv ℝ φ (cylProjCLM x) v * Real.sin (x 2))
            μ₃ :=
          ((hcd.comp cylProjCLM.continuous).mul
            (Real.continuous_sin.comp
              (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
                EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous)).aestronglyMeasurable
        dsimp only [G₁]
        simp_rw [← cylProjCLM_apply]
        exact hm1.smul hh.aestronglyMeasurable
      · filter_upwards with x
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        calc |lineDeriv ℝ φ (cylProj x) v| * |Real.sin (x 2)| * ‖h x‖
            ≤ (max M₁ 0 * 1) * ‖h x‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (hld_bdd _) (Real.abs_sin_le_one _) (abs_nonneg _) (le_max_right _ _))
                (norm_nonneg _)
          _ = max M₁ 0 * ‖h x‖ := by ring
    have hG₁_prod : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G₁ (cylPoint p.1 p.2))
        (μ₂.prod μ₁) :=
      (hmp.integrable_comp_emb measurableEmbedding_cylPoint).2 hG₁_int
    change ∫ x, G₁ x ∂μ₃ = _
    rw [← hmp.integral_comp measurableEmbedding_cylPoint G₁,
      MeasureTheory.integral_prod _ hG₁_prod]
    have hcongr : ∫ y : EuclideanSpace ℝ (Fin 2),
        (∫ t : ℝ, G₁ (cylPoint y t) ∂μ₁) ∂μ₂ =
        ∫ y : EuclideanSpace ℝ (Fin 2),
          (Real.pi / 2) • (lineDeriv ℝ φ y v • w y) ∂μ₂ := by
      refine integral_congr_ae ?_
      filter_upwards [hw_ae] with y hy
      have hslice : ∀ t : ℝ, G₁ (cylPoint y t) =
          (lineDeriv ℝ φ y v) • (Real.sin t • h (cylPoint y t)) := fun t ↦ by
        dsimp only [G₁]
        rw [cylProj_cylPoint, cylPoint_two, mul_smul]
      simp_rw [hslice]
      rw [integral_smul, hy, smul_smul, smul_smul]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      congr 1
      field_simp
    rw [hcongr, integral_smul]
  have hfubR :
      ∫ x in (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))),
        (φ (cylProj x) * Real.sin (x 2)) • (Dh x (cylEmbedCLM v)) =
      (Real.pi / 2) • ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        φ y • (Dw y v) := by
    let G₂ : EuclideanSpace ℝ (Fin 3) → F :=
      fun x ↦ (φ (cylProj x) * Real.sin (x 2)) • (Dh x (cylEmbedCLM v))
    have hG₂_int : Integrable G₂ μ₃ := by
      refine Integrable.mono' (hDhv_int.norm.const_mul (max M₀ 0)) ?_ ?_
      · have hm2 : AEStronglyMeasurable
            (fun x : EuclideanSpace ℝ (Fin 3) ↦ φ (cylProjCLM x) * Real.sin (x 2)) μ₃ :=
          ((φ.contDiff.continuous.comp cylProjCLM.continuous).mul
            (Real.continuous_sin.comp
              (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
                EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous)).aestronglyMeasurable
        dsimp only [G₂]
        simp_rw [← cylProjCLM_apply]
        exact hm2.smul hDhv_mem.aestronglyMeasurable
      · filter_upwards with x
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        calc |φ (cylProj x)| * |Real.sin (x 2)| * ‖Dh x (cylEmbedCLM v)‖
            ≤ (max M₀ 0 * 1) * ‖Dh x (cylEmbedCLM v)‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (hφ_bdd _) (Real.abs_sin_le_one _) (abs_nonneg _) (le_max_right _ _))
                (norm_nonneg _)
          _ = max M₀ 0 * ‖Dh x (cylEmbedCLM v)‖ := by ring
    have hG₂_prod : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G₂ (cylPoint p.1 p.2))
        (μ₂.prod μ₁) :=
      (hmp.integrable_comp_emb measurableEmbedding_cylPoint).2 hG₂_int
    have hslice_int : ∀ᵐ y ∂μ₂,
        Integrable (fun t : ℝ ↦ Real.sin t • ((Dh (cylPoint y t)).comp cylEmbedCLM)) μ₁ := by
      have hDh_comp_mem : MemLp (fun x ↦ (Dh x).comp cylEmbedCLM) 2 μ₃ :=
        hDh.mono
          ((((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
            (EuclideanSpace ℝ (Fin 3)) F).flip cylEmbedCLM).continuous).comp_aestronglyMeasurable
            hDh.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x ↦
            ((Dh x).opNorm_comp_le cylEmbedCLM).trans
              (mul_le_of_le_one_right (norm_nonneg _) cylEmbedCLM_opNorm_le_one))
      have hp : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          Real.sin p.2 • ((Dh (cylPoint p.1 p.2)).comp cylEmbedCLM)) (μ₂.prod μ₁) := by
        have hDh_prod := (hmp.integrable_comp_emb measurableEmbedding_cylPoint).2
          (hDh_comp_mem.integrable (by norm_num))
        refine Integrable.mono' hDh_prod.norm
          ((Real.continuous_sin.aestronglyMeasurable.comp_quasiMeasurePreserving
            (QuasiMeasurePreserving.id (μ := μ₂.prod μ₁)).snd).smul
            hDh_prod.aestronglyMeasurable) ?_
        filter_upwards with p
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
      exact (MeasureTheory.integrable_prod_iff hp.aestronglyMeasurable |>.1 hp).1
    change ∫ x, G₂ x ∂μ₃ = _
    rw [← hmp.integral_comp measurableEmbedding_cylPoint G₂,
      MeasureTheory.integral_prod _ hG₂_prod]
    have hcongr : ∫ y : EuclideanSpace ℝ (Fin 2),
        (∫ t : ℝ, G₂ (cylPoint y t) ∂μ₁) ∂μ₂ =
        ∫ y : EuclideanSpace ℝ (Fin 2),
          (Real.pi / 2) • (φ y • (Dw y v)) ∂μ₂ := by
      refine integral_congr_ae ?_
      filter_upwards [hDw_ae, hslice_int] with y hy hint
      have hslice : ∀ t : ℝ, G₂ (cylPoint y t) =
          (φ y) • (Real.sin t • ((Dh (cylPoint y t)).comp cylEmbedCLM v)) := fun t ↦ by
        dsimp only [G₂]
        rw [cylProj_cylPoint, cylPoint_two, mul_smul]
        rfl
      simp_rw [hslice]
      rw [integral_smul, hy, smul_apply, ContinuousLinearMap.integral_apply hint v]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      rw [smul_smul, smul_smul]
      congr 1
      field_simp
    rw [hcongr, integral_smul]
  have hresL : ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))), lineDeriv ℝ φ y v • w y =
      ∫ y : EuclideanSpace ℝ (Fin 2), lineDeriv ℝ φ y v • w y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      have hnot : y ∉ tsupport φ := fun hm ↦ hy (φ.tsupport_subset hm)
      rw [TauCeti.lineDeriv_of_notMem_tsupport hnot v, zero_smul]
  have hresR : ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin 2))), φ y • (Dw y v) =
      ∫ y : EuclideanSpace ℝ (Fin 2), φ y • (Dw y v) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      have hnot : y ∉ tsupport φ := fun hm ↦ hy (φ.tsupport_subset hm)
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
  rw [hresL] at hfubL
  rw [hresR] at hfubR
  have hcancel :
      (Real.pi / 2) • ∫ y : EuclideanSpace ℝ (Fin 2), lineDeriv ℝ φ y v • w y =
      (Real.pi / 2) • (- ∫ y : EuclideanSpace ℝ (Fin 2), φ y • (Dw y v)) := by
    rw [← hfubL, smul_neg, ← hfubR, hlim_eq]
  have hpi2 : (Real.pi / 2 : ℝ) ≠ 0 := by positivity [Real.pi_pos]
  exact smul_right_injective F hpi2 hcancel

private lemma cylProjCLM_opNorm_le_one : ‖cylProjCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖cylProjCLM x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [cylProjCLM_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_three, cylProj_zero, cylProj_one]
    nlinarith [sq_nonneg (x 2)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- $L^2$ preservation of two-dimensional gradient projection on `cylOpens Omega`. -/
lemma memLp_proj_cylGrad {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hg : MemLp g 2 (volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))))) :
    MemLp (fun x ↦ cylProjCLM (g x)) 2
      (volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3)))) :=
  hg.mono (cylProjCLM.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦
      (cylProjCLM.le_opNorm (g x)).trans
        (mul_le_of_le_one_left (norm_nonneg _) cylProjCLM_opNorm_le_one))

/-- $L^2$ preservation under `innerSL ℝ` on `cylOpens Omega`. -/
lemma memLp_innerSL_cylGrad {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hg : MemLp g 2 (volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))))) :
    MemLp (fun x ↦ innerSL ℝ (g x)) 2
      (volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3)))) :=
  hg.mono
    ((innerSL ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
      hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by rw [innerSL_apply_norm])

/-- Almost-everywhere fiberwise integrability of `t ↦ sin t • g (cylPoint y t)`. -/
lemma integrable_sin_slice_ae {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin 3) → F}
    (hg : MemLp g 2 (volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))))) :
    ∀ᵐ y ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))),
      Integrable (fun t ↦ Real.sin t • g (cylPoint y t))
        (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
  let μ₁ := volume.restrict (Ioo (0 : ℝ) Real.pi)
  let μ₂ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  let μ₃ := volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3)))
  have hmp : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ cylPoint p.1 p.2)
      (μ₂.prod μ₁) μ₃ := measurePreserving_cylOpens (Omega := Omega)
  by_cases hne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty
  swap
  · have hemp : (Omega : Set (EuclideanSpace ℝ (Fin 2))) = ∅ :=
      Set.not_nonempty_iff_eq_empty.1 hne
    change ∀ᵐ y ∂μ₂, _
    have hμ0 : μ₂ = 0 := by simp [μ₂, hemp]
    rw [hμ0]
    simp
  have hcyl_bdd : Bornology.IsBounded (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))) :=
    cylOpens_isBounded hne hbdd
  have : IsFiniteMeasure μ₃ := ⟨by
    simp only [μ₃, Measure.restrict_apply_univ]
    exact hcyl_bdd.measure_lt_top⟩
  have hg_prod := (hmp.integrable_comp_emb measurableEmbedding_cylPoint).2
    (hg.integrable (by norm_num))
  have hp : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      Real.sin p.2 • g (cylPoint p.1 p.2)) (μ₂.prod μ₁) := by
    refine Integrable.mono' hg_prod.norm
      ((Real.continuous_sin.aestronglyMeasurable.comp_quasiMeasurePreserving
        (QuasiMeasurePreserving.id (μ := μ₂.prod μ₁)).snd).smul
        hg_prod.aestronglyMeasurable) ?_
    filter_upwards with p
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  exact (MeasureTheory.integrable_prod_iff hp.aestronglyMeasurable |>.1 hp).1

private lemma innerSL_cylProjCLM_eq_comp_embed (g : EuclideanSpace ℝ (Fin 3)) :
    innerSL ℝ (cylProjCLM g) = (innerSL ℝ g).comp cylEmbedCLM := by
  ext v
  simp [innerSL_apply_apply, ContinuousLinearMap.comp_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Fin.sum_univ_three]

private lemma hasWeakFDerivOn_avgSin_w1p {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (V : TauCeti.W1p volume (cylOpens Omega) 2)
    (w_val : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (w_grad : Lp (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hv_ae : (w_val : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))]
      fun y ↦ (2 / Real.pi) • ∫ t in Ioo (0 : ℝ) Real.pi,
        Real.sin t • TauCeti.W1p.value V (cylPoint y t))
    (hg_ae : (w_grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))]
      fun y ↦ (2 / Real.pi) • ∫ t in Ioo (0 : ℝ) Real.pi,
        Real.sin t • cylProjCLM (TauCeti.W1p.gradient V (cylPoint y t))) :
    TauCeti.HasWeakFDerivOn volume Omega w_val
      fun y ↦ innerSL ℝ (w_grad y) := by
  let Dw : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    fun y ↦ (2 / Real.pi) • ∫ t in Ioo (0 : ℝ) Real.pi,
      Real.sin t • ((innerSL ℝ (TauCeti.W1p.gradient V (cylPoint y t))).comp cylEmbedCLM)
  have hDw_mem : MemLp Dw 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have h1 : MemLp (fun y ↦ innerSL ℝ (w_grad y)) 2
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
      (Lp.memLp w_grad).mono
        ((innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ]
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable w_grad))
        (Filter.Eventually.of_forall fun y ↦ by rw [innerSL_apply_norm])
    refine MemLp.ae_eq ?_ h1
    filter_upwards [hg_ae,
      integrable_sin_slice_ae hbdd (memLp_proj_cylGrad (Lp.memLp (TauCeti.W1p.gradient V)))] with
      y hy hint
    rw [hy, map_smul, ← ContinuousLinearMap.integral_comp_comm
      (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) hint]
    dsimp only [Dw]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [map_smul, innerSL_cylProjCLM_eq_comp_embed]
  have hw := hasWeakFDerivOn_avgSin hbdd (Lp.memLp (TauCeti.W1p.value V))
    (memLp_innerSL_cylGrad (Lp.memLp (TauCeti.W1p.gradient V)))
    (TauCeti.W1p.hasWeakFDerivOn V) (Lp.memLp w_val) hDw_mem hv_ae Filter.EventuallyEq.rfl
  refine hw.congr_ae_deriv ?_
  filter_upwards [hg_ae,
    integrable_sin_slice_ae hbdd (memLp_proj_cylGrad (Lp.memLp (TauCeti.W1p.gradient V)))] with
    y hy hint
  rw [hy, map_smul, ← ContinuousLinearMap.integral_comp_comm
    (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) hint]
  dsimp only [Dw]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [map_smul, innerSL_cylProjCLM_eq_comp_embed]

/-- First Fourier sine average `(2/π) ∫_0^π V(y, t) sin t dt` in `H^1(Omega)`. -/
def avgSinW1pVal {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (V : TauCeti.W1p volume (cylOpens Omega) 2) : TauCeti.W1p volume Omega 2 :=
  let hv := memLp_avgSin (Omega := Omega) (Lp.memLp (TauCeti.W1p.value V))
  let hg := memLp_avgSin (Omega := Omega)
    (memLp_proj_cylGrad (Lp.memLp (TauCeti.W1p.gradient V)))
  TauCeti.W1p.mk (Classical.choose hv) (Classical.choose hg)
    (hasWeakFDerivOn_avgSin_w1p hbdd V (Classical.choose hv) (Classical.choose hg)
      (Classical.choose_spec hv).1 (Classical.choose_spec hg).1)

/-- Almost-everywhere value formula for `avgSinW1pVal`. -/
lemma avgSinW1pVal_value_ae {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (V : TauCeti.W1p volume (cylOpens Omega) 2) :
    (TauCeti.W1p.value (avgSinW1pVal hbdd V) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))]
      fun y ↦ (2 / Real.pi) • ∫ t in Ioo (0 : ℝ) Real.pi,
        Real.sin t • TauCeti.W1p.value V (cylPoint y t) := by
  dsimp only [avgSinW1pVal]
  rw [TauCeti.W1p.value_mk]
  exact (Classical.choose_spec (memLp_avgSin (Omega := Omega)
    (Lp.memLp (TauCeti.W1p.value V)))).1

/-- Almost-everywhere gradient formula for `avgSinW1pVal`. -/
lemma avgSinW1pVal_gradient_ae {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (V : TauCeti.W1p volume (cylOpens Omega) 2) :
    (TauCeti.W1p.gradient (avgSinW1pVal hbdd V) :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))]
      fun y ↦ (2 / Real.pi) • ∫ t in Ioo (0 : ℝ) Real.pi,
        Real.sin t • cylProjCLM (TauCeti.W1p.gradient V (cylPoint y t)) := by
  dsimp only [avgSinW1pVal]
  rw [TauCeti.W1p.gradient_mk]
  exact (Classical.choose_spec (memLp_avgSin (Omega := Omega)
    (memLp_proj_cylGrad (Lp.memLp (TauCeti.W1p.gradient V))))).1

private lemma norm_avgSinW1pVal_sub_value_le {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (V₁ V₂ : TauCeti.W1p volume (cylOpens Omega) 2) :
    ‖TauCeti.W1p.value (avgSinW1pVal hbdd V₁ - avgSinW1pVal hbdd V₂)‖ ≤
      Real.sqrt (2 / Real.pi) * ‖TauCeti.W1p.value (V₁ - V₂)‖ := by
  let μ₁ := volume.restrict (Ioo (0 : ℝ) Real.pi)
  let μ₂ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨w, hw, hwn⟩ := memLp_avgSin (Omega := Omega)
    (Lp.memLp (TauCeti.W1p.value (V₁ - V₂)))
  have hval_sub_ae : (TauCeti.W1p.value (V₁ - V₂) : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
      volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3)))]
      fun x ↦ TauCeti.W1p.value V₁ x - TauCeti.W1p.value V₂ x := by
    filter_upwards [TauCeti.W1p.value_sub_ae V₁ V₂,
      Lp.coeFn_sub (TauCeti.W1p.value V₁) (TauCeti.W1p.value V₂)] with x hx _
    exact hx
  have hsub3 : ∀ᵐ p : EuclideanSpace ℝ (Fin 2) × ℝ ∂(μ₂.prod μ₁),
      TauCeti.W1p.value (V₁ - V₂) (cylPoint p.1 p.2) =
      TauCeti.W1p.value V₁ (cylPoint p.1 p.2) -
        TauCeti.W1p.value V₂ (cylPoint p.1 p.2) :=
    (measurePreserving_cylOpens (Omega := Omega)).quasiMeasurePreserving.ae_eq_comp hval_sub_ae
  have heq : TauCeti.W1p.value (avgSinW1pVal hbdd V₁ - avgSinW1pVal hbdd V₂) = w := by
    refine Lp.ext ?_
    filter_upwards [TauCeti.W1p.value_sub_ae (avgSinW1pVal hbdd V₁) (avgSinW1pVal hbdd V₂),
      avgSinW1pVal_value_ae hbdd V₁, avgSinW1pVal_value_ae hbdd V₂, hw,
      MeasureTheory.Measure.ae_ae_of_ae_prod hsub3,
      integrable_sin_slice_ae hbdd (Lp.memLp (TauCeti.W1p.value V₁)),
      integrable_sin_slice_ae hbdd (Lp.memLp (TauCeti.W1p.value V₂))] with
      y hsub ha1 ha2 haw hy_sub hi1 hi2
    rw [hsub, Pi.sub_apply, ha1, ha2, haw, ← smul_sub]
    congr 1
    have hcongr : ∫ t : ℝ, Real.sin t • TauCeti.W1p.value (V₁ - V₂) (cylPoint y t) ∂μ₁ =
        ∫ t : ℝ, (Real.sin t • TauCeti.W1p.value V₁ (cylPoint y t) -
          Real.sin t • TauCeti.W1p.value V₂ (cylPoint y t)) ∂μ₁ :=
      integral_congr_ae (hy_sub.mono fun t ht ↦ by dsimp only; rw [ht, smul_sub])
    change _ = ∫ t : ℝ, Real.sin t • TauCeti.W1p.value (V₁ - V₂) (cylPoint y t) ∂μ₁
    rw [hcongr, integral_sub hi1 hi2]
  rw [heq]
  exact hwn.trans_eq (by rw [Lp.norm_def])

private lemma norm_avgSinW1pVal_sub_grad_le {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (V₁ V₂ : TauCeti.W1p volume (cylOpens Omega) 2) :
    ‖TauCeti.W1p.gradient (avgSinW1pVal hbdd V₁ - avgSinW1pVal hbdd V₂)‖ ≤
      Real.sqrt (2 / Real.pi) * ‖TauCeti.W1p.gradient (V₁ - V₂)‖ := by
  let μ₁ := volume.restrict (Ioo (0 : ℝ) Real.pi)
  let μ₂ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  let μ₃ := volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3)))
  obtain ⟨w, hw, hwn⟩ := memLp_avgSin (Omega := Omega)
    (memLp_proj_cylGrad (Lp.memLp (TauCeti.W1p.gradient (V₁ - V₂))))
  have hgrad_sub_ae :
      (TauCeti.W1p.gradient (V₁ - V₂) :
        EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =ᵐ[μ₃]
      fun x ↦ TauCeti.W1p.gradient V₁ x - TauCeti.W1p.gradient V₂ x := by
    rw [TauCeti.W1p.gradient_sub]
    exact Lp.coeFn_sub (TauCeti.W1p.gradient V₁) (TauCeti.W1p.gradient V₂)
  have hsub3 : ∀ᵐ p : EuclideanSpace ℝ (Fin 2) × ℝ ∂(μ₂.prod μ₁),
      cylProjCLM (TauCeti.W1p.gradient (V₁ - V₂) (cylPoint p.1 p.2)) =
      cylProjCLM (TauCeti.W1p.gradient V₁ (cylPoint p.1 p.2)) -
        cylProjCLM (TauCeti.W1p.gradient V₂ (cylPoint p.1 p.2)) :=
    ((measurePreserving_cylOpens (Omega := Omega)).quasiMeasurePreserving.ae_eq_comp
      hgrad_sub_ae).mono fun p hp ↦ by
      dsimp only [Function.comp_apply] at hp
      rw [hp, map_sub]
  have heq : TauCeti.W1p.gradient (avgSinW1pVal hbdd V₁ - avgSinW1pVal hbdd V₂) = w := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (avgSinW1pVal hbdd V₁))
      (TauCeti.W1p.gradient (avgSinW1pVal hbdd V₂)),
      avgSinW1pVal_gradient_ae hbdd V₁, avgSinW1pVal_gradient_ae hbdd V₂, hw,
      MeasureTheory.Measure.ae_ae_of_ae_prod hsub3,
      integrable_sin_slice_ae hbdd (memLp_proj_cylGrad (Lp.memLp (TauCeti.W1p.gradient V₁))),
      integrable_sin_slice_ae hbdd (memLp_proj_cylGrad (Lp.memLp (TauCeti.W1p.gradient V₂)))] with
      y hsub ha1 ha2 haw hy_sub hi1 hi2
    rw [TauCeti.W1p.gradient_sub, hsub, Pi.sub_apply, ha1, ha2, haw, ← smul_sub]
    congr 1
    have hcongr : ∫ t : ℝ, Real.sin t • cylProjCLM
          (TauCeti.W1p.gradient (V₁ - V₂) (cylPoint y t)) ∂μ₁ =
        ∫ t : ℝ, (Real.sin t • cylProjCLM (TauCeti.W1p.gradient V₁ (cylPoint y t)) -
          Real.sin t • cylProjCLM (TauCeti.W1p.gradient V₂ (cylPoint y t))) ∂μ₁ :=
      integral_congr_ae (hy_sub.mono fun t ht ↦ by dsimp only; rw [ht, smul_sub])
    change _ = ∫ t : ℝ, Real.sin t • cylProjCLM
      (TauCeti.W1p.gradient (V₁ - V₂) (cylPoint y t)) ∂μ₁
    rw [hcongr, integral_sub hi1 hi2]
  rw [heq]
  have hle_e : eLpNorm (fun x ↦ cylProjCLM (TauCeti.W1p.gradient (V₁ - V₂) x)) 2 μ₃ ≤
      eLpNorm (TauCeti.W1p.gradient (V₁ - V₂)) 2 μ₃ :=
    eLpNorm_mono_ae
      (cylProjCLM.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (Filter.Eventually.of_forall fun x ↦
        (cylProjCLM.le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) cylProjCLM_opNorm_le_one))
  refine hwn.trans ?_
  rw [Lp.norm_def]
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) hle_e) (Real.sqrt_nonneg _)

/-- Contractive $H^1$ difference bound for `avgSinW1pVal`. -/
lemma norm_avgSinW1pVal_sub_le {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (V₁ V₂ : TauCeti.W1p volume (cylOpens Omega) 2) :
    ‖avgSinW1pVal hbdd V₁ - avgSinW1pVal hbdd V₂‖ ≤
      Real.sqrt (2 / Real.pi) * ‖V₁ - V₂‖ := by
  have h1 := norm_avgSinW1pVal_sub_value_le hbdd V₁ V₂
  have h2 := norm_avgSinW1pVal_sub_grad_le hbdd V₁ V₂
  have hsq : ‖avgSinW1pVal hbdd V₁ - avgSinW1pVal hbdd V₂‖ ^ 2 ≤
      (Real.sqrt (2 / Real.pi) * ‖V₁ - V₂‖) ^ 2 := by
    have hV : ‖V₁ - V₂‖ ^ 2 = ‖TauCeti.W1p.value (V₁ - V₂)‖ ^ 2 +
        ‖TauCeti.W1p.gradient (V₁ - V₂)‖ ^ 2 :=
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (V₁ - V₂)
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
        (avgSinW1pVal hbdd V₁ - avgSinW1pVal hbdd V₂),
      mul_pow, Real.sq_sqrt (by positivity [Real.pi_pos])]
    have h1sq : ‖TauCeti.W1p.value (avgSinW1pVal hbdd V₁ - avgSinW1pVal hbdd V₂)‖ ^ 2 ≤
        (2 / Real.pi) * ‖TauCeti.W1p.value (V₁ - V₂)‖ ^ 2 := by
      have hh := (sq_le_sq₀ (norm_nonneg _) (by positivity [Real.pi_pos])).2 h1
      rwa [mul_pow, Real.sq_sqrt (by positivity [Real.pi_pos])] at hh
    have h2sq : ‖TauCeti.W1p.gradient (avgSinW1pVal hbdd V₁ - avgSinW1pVal hbdd V₂)‖ ^ 2 ≤
        (2 / Real.pi) * ‖TauCeti.W1p.gradient (V₁ - V₂)‖ ^ 2 := by
      have hh := (sq_le_sq₀ (norm_nonneg _) (by positivity [Real.pi_pos])).2 h2
      rwa [mul_pow, Real.sq_sqrt (by positivity [Real.pi_pos])] at hh
    rw [hV, mul_add]
    exact add_le_add h1sq h2sq
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity [Real.pi_pos])).1 hsq

/-- Continuity of `avgSinW1pVal` from $H^1(\Omega \times (0, \pi))$ to $H^1(\Omega)$. -/
lemma continuous_avgSinW1pVal {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :
    Continuous (avgSinW1pVal hbdd) := by
  rw [Metric.continuous_iff]
  intro V₀ ε hε
  let C : ℝ := Real.sqrt (2 / Real.pi) + 1
  have hC : 0 < C := by positivity [Real.pi_pos]
  refine ⟨ε / C, div_pos hε hC, fun V hV ↦ ?_⟩
  rw [dist_eq_norm] at hV ⊢
  calc ‖avgSinW1pVal hbdd V - avgSinW1pVal hbdd V₀‖
      ≤ Real.sqrt (2 / Real.pi) * ‖V - V₀‖ := norm_avgSinW1pVal_sub_le hbdd V V₀
    _ ≤ C * ‖V - V₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hV hC
    _ = ε := mul_div_cancel₀ _ hC.ne'

/-- Preservation of zero Dirichlet trace under Fourier sine averaging. -/
lemma mem_w1p0Submodule_avgSinVal {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {V : TauCeti.W1p volume (cylOpens Omega) 2}
    (hV : V ∈ TauCeti.w1p0Submodule volume (cylOpens Omega) 2) :
    avgSinW1pVal hbdd V ∈ TauCeti.w1p0Submodule volume Omega 2 := by
  refine TauCeti.w1p0Submodule_subset_of_isClosed
    ((TauCeti.w1p0Submodule volume Omega 2).isClosed.preimage (continuous_avgSinW1pVal hbdd))
    (fun Φ ↦ ?_) hV
  let α := Set.Icc (0 : ℝ) Real.pi
  have : CompactSpace α := isCompact_iff_compactSpace.1 isCompact_Icc
  let μα : Measure α := Measure.comap Subtype.val volume
  have : IsFiniteMeasure μα := ⟨by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ measurableSet_Icc.subtype_image hs) _ MeasurableSet.univ]
    have him : Subtype.val '' (univ : Set α) = Set.Icc (0 : ℝ) Real.pi := by
      ext x
      simp [α]
    rw [him, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  let ψFn : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ (2 / Real.pi) • ∫ t in Ioo (0 : ℝ) Real.pi, Real.sin t • Φ (cylPoint y t)
  have hψ_eq_icc : ∀ y : EuclideanSpace ℝ (Fin 2),
      ψFn y = (2 / Real.pi) • ∫ p : α, Real.sin (p : ℝ) • Φ (cylPoint y (p : ℝ)) ∂μα := fun y ↦ by
    dsimp only [ψFn]
    congr 1
    rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
      ← MeasureTheory.integral_subtype_comap measurableSet_Icc
        (fun t : ℝ ↦ Real.sin t • Φ (cylPoint y t))]
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψFn := by
    have hpt_cd : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ cylPoint p.1 p.2) := by
      have heq : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ cylPoint p.1 p.2) =
          fun p ↦ cylEmbedCLM p.1 + p.2 • cylThirdVec :=
        funext fun p ↦ cylPoint_eq_embed_add_third p.1 p.2
      rw [heq]
      exact (cylEmbedCLM.contDiff.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)
    have hcd := TauCeti.contDiffOn_integral_smul_of_contDiffOn
      (E := EuclideanSpace ℝ (Fin 2)) (P := ℝ) (g := fun p : α ↦ Real.sin (p : ℝ))
      (ι := Subtype.val) (W := univ) (U := univ)
      (Integrable.mono' (integrable_const (μ := μα) (1 : ℝ))
        (Real.continuous_sin.comp continuous_subtype_val).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ by
          simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (p : ℝ)))
      continuous_subtype_val isOpen_univ
      ((Φ.contDiff.comp hpt_cd).contDiffOn) (fun _ _ _ ↦ mem_univ _)
    exact contDiffOn_univ.1 ((hcd.const_smul (2 / Real.pi)).congr fun y _ ↦ hψ_eq_icc y)
  have hK_comp : IsCompact (cylProjCLM '' tsupport Φ) :=
    Φ.hasCompactSupport.isCompact.image cylProjCLM.continuous
  have hsupp_K : Function.support ψFn ⊆ cylProjCLM '' tsupport Φ := by
    intro y hy
    by_contra hyK
    have h0 : ψFn y = 0 := by
      dsimp only [ψFn]
      have hAe : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)),
          Real.sin t • Φ (cylPoint y t) = 0 := by
        rw [ae_restrict_iff' measurableSet_Ioo]
        filter_upwards with t _
        have hnot : cylPoint y t ∉ tsupport Φ := fun hm ↦
          hyK ⟨cylPoint y t, hm, by rw [cylProjCLM_apply, cylProj_cylPoint]⟩
        rw [image_eq_zero_of_notMem_tsupport hnot, smul_zero]
      rw [integral_congr_ae hAe, integral_zero, smul_zero]
    exact hy h0
  let ψ : 𝓓(Omega, ℝ) :=
    ⟨ψFn, hψ_cd, HasCompactSupport.of_support_subset_isCompact hK_comp hsupp_K,
      (closure_minimal hsupp_K hK_comp.isClosed).trans (by
        rintro _ ⟨x, hx, rfl⟩
        rw [cylProjCLM_apply]
        exact (mem_cylOpens_iff.1 (Φ.tsupport_subset hx)).1)⟩
  have hval_eq : TauCeti.W1p.value
      (avgSinW1pVal hbdd (TauCeti.W1p.ofTestFunctionₗ volume (cylOpens Omega) 2 Φ)) =
      TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 ψ) := by
    refine Lp.ext ?_
    have hae3 : ∀ᵐ p : EuclideanSpace ℝ (Fin 2) × ℝ ∂(
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))).prod
          (volume.restrict (Ioo (0 : ℝ) Real.pi))),
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume (cylOpens Omega) 2 Φ)
          (cylPoint p.1 p.2) = Φ (cylPoint p.1 p.2) :=
      (measurePreserving_cylOpens (Omega := Omega)).quasiMeasurePreserving.ae_eq_comp
        (TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := cylOpens Omega) (p := 2) Φ)
    filter_upwards [avgSinW1pVal_value_ae hbdd _,
      TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Omega) (p := 2) ψ,
      MeasureTheory.Measure.ae_ae_of_ae_prod hae3] with y h1 h2 hy3
    rw [h1, h2]
    dsimp only [ψ, ψFn]
    congr 1
    exact integral_congr_ae (hy3.mono fun t ht ↦ by dsimp only; rw [ht])
  have heq_w1p : avgSinW1pVal hbdd (TauCeti.W1p.ofTestFunctionₗ volume (cylOpens Omega) 2 Φ) =
      TauCeti.W1p.ofTestFunctionₗ volume Omega 2 ψ := by
    apply TauCeti.W1p.ext hval_eq
    refine Lp.ext ?_
    have hw1 := (TauCeti.W1p.hasWeakFDerivOn
      (avgSinW1pVal hbdd (TauCeti.W1p.ofTestFunctionₗ volume (cylOpens Omega) 2 Φ))).congr_ae
      (by filter_upwards [Lp.ext_iff.1 hval_eq] with y hy using hy)
    have hgrad_ae := hw1.ae_eq (TauCeti.W1p.hasWeakFDerivOn _)
    filter_upwards [hgrad_ae] with y hy
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective hy
  change avgSinW1pVal hbdd _ ∈ TauCeti.w1p0Submodule volume Omega 2
  rw [heq_w1p]
  exact TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ

end TwoDimensionalRegularity

end Papers.arxiv_2412_01918
