module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zea, Marco Laudato, Joakim Andén, "A
   boostlet transform for wave-based acoustic signal processing in space-time", arXiv:2403.11362
   (v2), https://arxiv.org/abs/2403.11362, DOI: https://doi.org/10.1016/j.sigpro.2026.110528.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2403_11362.AdmissibilityDef

import TauCeti.Analysis.Fourier.LpSpace

/-!
# Radiation Cone Frequency Integrals and Spatial Plancherel Identity

This module formalizes the radiation-cone frequency reduction and fixed-scale spatial Plancherel
identity of Appendix D (`arXiv:2403.11362v2`, Eqs. 71–78):

* Directional scale-boost integral $\Delta_\psi(\xi)$ (`coneFreqIntegralFn`, `coneFreqIntegral`,
  `coneFreqIntegralLp`) and its evaluation on $\mathcal{C}^{\mathrm{far}}$
  (`coneFreqIntegral_eq_zero_of_farFieldCone`), $\mathcal{C}_+^{\mathrm{near}}$
  (`coneFreqIntegral_eq_of_posNearFieldCone`), $\mathcal{C}_-^{\mathrm{near}}$
  (`coneFreqIntegral_eq_of_negNearFieldCone`), and their sum $\Delta_\psi(\xi) +
  \Delta_{\psi^*}(\xi) = \Delta(\psi)$ off the null radiation cone
  (`coneFreqIntegral_add_farFieldFlip_eq`, `ae_mem_nearFieldCone_union_farFieldCone`).
* Spatial Plancherel identity at fixed $(a, \theta)$ (Eq. 71) on general $L^2(\mathbb{R}^2)$
  signals (`integrable_and_integral_norm_sq_inner_boostletAtom_tau_lp_of_lt_top`,
  `integrable_and_integral_norm_sq_inner_farFieldBoostletAtom_tau_lp_of_lt_top`).
-/

public section

open MeasureTheory Set Filter
open scoped ComplexConjugate ENNReal FourierTransform Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2403_11362

/-! ### Cone Frequency Integral $\Delta_\psi(\xi)$ (Appendix D, Eqs. 72–78) -/

/-- Directional scale-boost integral of an arbitrary frequency-domain function
$\varphi : \mathbb{R}^2 \to \mathbb{C}$,
$\int_{(0,\infty)\times\mathbb{R}} |\varphi(M_{a,\theta}^\top \xi)|^2 a^{-1}\,\mathrm{d}(a,\theta)$
from Appendix D (Eq. 72). -/
noncomputable def coneFreqIntegralFn (φ : SpaceTime → ℂ) (ξ : SpaceTime) : ℝ :=
  ∫ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
    ‖φ (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1

/-- Directional scale-boost integral $\Delta_\psi(\xi) =
\int_{(0,\infty)\times\mathbb{R}} |\hat{\psi}(M_{a,\theta}^\top \xi)|^2 a^{-1}\,
\mathrm{d}(a,\theta)$ from Appendix D (Eq. 72). -/
noncomputable def coneFreqIntegral (ψ : SpaceTime → ℂ) (ξ : SpaceTime) : ℝ :=
  coneFreqIntegralFn (𝓕 ψ) ξ

/-- $L^2(\mathbb{R}^2)$ directional scale-boost integral $\Delta_\psi(\xi)$ using the
canonical $L^2$ Fourier transform $\mathcal{F}_{L^2}\psi$. -/
noncomputable def coneFreqIntegralLp (ψ : Lp ℂ 2 (volume : Measure SpaceTime))
    (ξ : SpaceTime) : ℝ :=
  coneFreqIntegralFn ⇑(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) ξ

theorem coneFreqIntegralFn_def (φ : SpaceTime → ℂ) (ξ : SpaceTime) :
    coneFreqIntegralFn φ ξ =
      ∫ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        ‖φ (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1 := by
  unfold coneFreqIntegralFn
  rfl

theorem coneFreqIntegral_def (ψ : SpaceTime → ℂ) (ξ : SpaceTime) :
    coneFreqIntegral ψ ξ =
      ∫ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        ‖𝓕 ψ (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1 := by
  unfold coneFreqIntegral coneFreqIntegralFn
  rfl

theorem coneFreqIntegralLp_def (ψ : Lp ℂ 2 (volume : Measure SpaceTime)) (ξ : SpaceTime) :
    coneFreqIntegralLp ψ ξ =
      ∫ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))
          (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1 := by
  unfold coneFreqIntegralLp coneFreqIntegralFn
  rfl

private lemma posNearFieldCone_subset_nearFieldCone {ξ : SpaceTime}
    (hξ : ξ ∈ posNearFieldCone) : ξ ∈ nearFieldCone := by
  change |ξ 1| < |ξ 0|
  rw [abs_of_pos hξ.1]
  exact hξ.2

private lemma coneScale_pos_of_nearFieldCone' {ξ : SpaceTime}
    (hξ : ξ ∈ nearFieldCone) : 0 < coneScale ξ := by
  change |ξ 1| < |ξ 0| at hξ
  rw [← sq_lt_sq] at hξ
  exact Real.sqrt_pos.mpr (by linarith)

private lemma nearFieldCone_cases {ξ : SpaceTime} (hξ : ξ ∈ nearFieldCone) :
    ξ ∈ posNearFieldCone ∨ ξ ∈ negNearFieldCone := by
  have hne : ξ 0 ≠ 0 := by
    intro h0
    have hlt : |ξ 1| < |ξ 0| := hξ
    rw [h0, abs_zero] at hlt
    linarith [abs_nonneg (ξ 1)]
  rcases lt_trichotomy (ξ 0) 0 with hlt | heq | hgt
  · right
    refine ⟨hlt, ?_⟩
    have h1 : |ξ 1| < |ξ 0| := hξ
    rwa [abs_of_neg hlt] at h1
  · exact absurd heq hne
  · left
    refine ⟨hgt, ?_⟩
    have h1 : |ξ 1| < |ξ 0| := hξ
    rwa [abs_of_pos hgt] at h1

private noncomputable def scaleBoostLinCLE (a₀ : ℝ) (ha₀ : 0 < a₀) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  { toFun := fun q ↦ (a₀ * q.1, -q.2)
    invFun := fun r ↦ (a₀⁻¹ * r.1, -r.2)
    left_inv := fun q ↦ by ext <;> dsimp <;> simp [ha₀.ne']
    right_inv := fun r ↦ by ext <;> dsimp <;> simp [ha₀.ne']
    map_add' := fun u v ↦ by ext <;> dsimp <;> ring
    map_smul' := fun c u ↦ by ext <;> dsimp <;> ring
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

private lemma image_scaleBoostShift (a₀ θ₀ : ℝ) (ha₀ : 0 < a₀) :
    (fun q : ℝ × ℝ ↦ (0, θ₀) + scaleBoostLinCLE a₀ ha₀ q) '' (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) =
      Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
  ext r
  simp only [mem_image, mem_prod, mem_Ioi, mem_univ, and_true, scaleBoostLinCLE,
    ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.mk_add_mk, zero_add]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact mul_pos ha₀ hq
  · intro hr
    refine ⟨(a₀⁻¹ * r.1, θ₀ - r.2), mul_pos (inv_pos.mpr ha₀) hr, ?_⟩
    ext <;> dsimp <;> simp [ha₀.ne']

private lemma det_scaleBoostLinCLE (a₀ : ℝ) (ha₀ : 0 < a₀) :
    |LinearMap.det ((scaleBoostLinCLE a₀ ha₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
      (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| = a₀ := by
  let b := Module.Basis.finTwoProd ℝ
  rw [← LinearMap.det_toMatrix b]
  have h00 : LinearMap.toMatrix b b
      ((scaleBoostLinCLE a₀ ha₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
        (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) 0 0 = a₀ := by
    simp [b, LinearMap.toMatrix_apply, scaleBoostLinCLE]
  have h01 : LinearMap.toMatrix b b
      ((scaleBoostLinCLE a₀ ha₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
        (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) 0 1 = 0 := by
    simp [b, LinearMap.toMatrix_apply, scaleBoostLinCLE]
  have h10 : LinearMap.toMatrix b b
      ((scaleBoostLinCLE a₀ ha₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
        (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) 1 0 = 0 := by
    simp [b, LinearMap.toMatrix_apply, scaleBoostLinCLE]
  have h11 : LinearMap.toMatrix b b
      ((scaleBoostLinCLE a₀ ha₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
        (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) 1 1 = -1 := by
    simp [b, LinearMap.toMatrix_apply, scaleBoostLinCLE]
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  simp [abs_of_pos ha₀]

lemma ae_comp_coneInverse {P : SpaceTime → Prop} (hP : ∀ᵐ η : SpaceTime ∂volume, P η) :
    ∀ᵐ q : ℝ × ℝ ∂((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
      P (coneInverse q) := by
  obtain ⟨s, hs_sub, hs_meas, hs_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  let H : Set SpaceTime := {η : SpaceTime | 0 < η 0}
  have hH_meas : MeasurableSet H := measurableSet_lt measurable_const
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have hlint0 : (∫⁻ η : SpaceTime in H,
      ENNReal.ofReal |(coneInverseSTFDeriv η).det| * s.indicator (1 : SpaceTime → ℝ≥0∞)
        (coneInverseST η)) = 0 := by
    rw [← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hH_meas
      (fun η _ ↦ (hasFDerivAt_coneInverseST η).hasFDerivWithinAt) injOn_coneInverseST_posHalf,
      image_coneInverseST_posHalf]
    refine le_antisymm ?_ zero_le
    calc ∫⁻ ζ in posNearFieldCone, s.indicator (1 : SpaceTime → ℝ≥0∞) ζ
        ≤ ∫⁻ ζ : SpaceTime, s.indicator (1 : SpaceTime → ℝ≥0∞) ζ :=
          setLIntegral_le_lintegral _ _
      _ = volume s := lintegral_indicator_one hs_meas
      _ = 0 := hs_zero
  have hae_H : ∀ᵐ η : SpaceTime ∂(volume.restrict H),
      ENNReal.ofReal |(coneInverseSTFDeriv η).det| *
        s.indicator (1 : SpaceTime → ℝ≥0∞) (coneInverseST η) = 0 := by
    refine (lintegral_eq_zero_iff' ?_).mp hlint0
    have hdet_m :
        Measurable (fun η : SpaceTime ↦ ENNReal.ofReal |(coneInverseSTFDeriv η).det|) := by
      simp_rw [det_coneInverseSTFDeriv]
      exact ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable)
    have hinv_m : Measurable coneInverseST :=
      (continuous_iff_continuousAt.mpr fun x ↦
        (hasFDerivAt_coneInverseST x).continuousAt).measurable
    exact (hdet_m.mul ((measurable_one.indicator hs_meas).comp hinv_m)).aemeasurable
  have hae_H' : ∀ᵐ η : SpaceTime ∂(volume.restrict H), coneInverseST η ∉ s := by
    filter_upwards [ae_restrict_mem hH_meas, hae_H] with η hη h0
    rw [det_coneInverseSTFDeriv, abs_of_pos hη] at h0
    rcases mul_eq_zero.mp h0 with hpos | hind
    · exact absurd hpos (ENNReal.ofReal_pos.mpr hη).ne'
    · intro hmem
      simp [hmem] at hind
  have hpre : prodMeasEquivSpaceTime ⁻¹' H = Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
    ext q
    simp [H, prodMeasEquivSpaceTime_apply]
  have hmap_H : Measure.map prodMeasEquivSpaceTime
      ((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) =
      (volume : Measure SpaceTime).restrict H := by
    rw [← hpre, ← prodMeasEquivSpaceTime.measurableEmbedding.restrict_map,
      measurePreserving_prodMeasEquivSpaceTime.map_eq]
  have hqmp : QuasiMeasurePreserving prodMeasEquivSpaceTime
      ((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)))
      ((volume : Measure SpaceTime).restrict H) :=
    ⟨prodMeasEquivSpaceTime.measurable.aemeasurable, by rw [hmap_H]⟩
  filter_upwards [hqmp.tendsto_ae.eventually hae_H'] with q hnotin
  have heq : coneInverseST (prodMeasEquivSpaceTime q) = coneInverse q := by
    rw [coneInverseST_def, prodMeasEquivSpaceTime_apply, mkST_zero, mkST_one]
  rw [heq] at hnotin
  by_contra hnotP
  exact hnotin (hs_sub hnotP)

lemma ae_comp_dilationBoost_of_cone {P : SpaceTime → Prop}
    (hP : ∀ᵐ η : SpaceTime ∂volume, P η)
    {ξ : SpaceTime} (hξ : ξ ∈ nearFieldCone ∪ farFieldCone) :
    ∀ᵐ q : ℝ × ℝ ∂((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
      P (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ) := by
  have hpos_case : ∀ (Q : SpaceTime → Prop), (∀ᵐ η : SpaceTime ∂volume, Q η) →
      ∀ η ∈ posNearFieldCone,
        ∀ᵐ q : ℝ × ℝ ∂((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
          Q (matAction (dilationBoostMatrix q.1 q.2)ᵀ η) := by
    intro Q hQ η hη
    let a₀ := coneScale η
    let θ₀ := coneBoost η
    have ha₀ : 0 < a₀ := coneScale_pos_of_nearFieldCone' (posNearFieldCone_subset_nearFieldCone hη)
    let L : (ℝ × ℝ) → (ℝ × ℝ) := fun q ↦ (0, θ₀) + scaleBoostLinCLE a₀ ha₀ q
    have hL_fderiv : ∀ q : ℝ × ℝ,
        HasFDerivAt L (scaleBoostLinCLE a₀ ha₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q :=
      fun q ↦ (scaleBoostLinCLE a₀ ha₀).hasFDerivAt.const_add (0, θ₀)
    have hL_inj : Function.Injective L :=
      (add_right_injective (0, θ₀)).comp (scaleBoostLinCLE a₀ ha₀).injective
    have hL_meas : Measurable L :=
      ((scaleBoostLinCLE a₀ ha₀).continuous.measurable).const_add (0, θ₀)
    have hqmp_L : QuasiMeasurePreserving L
        ((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)))
        ((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) := by
      refine ⟨hL_meas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
      rw [Measure.map_apply hL_meas hs, ← lintegral_indicator_one (hL_meas hs)]
      have h0 : ∫⁻ q in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
          ENNReal.ofReal a₀ * ((Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ∩ s).indicator (1 : ℝ × ℝ → ℝ≥0∞)
            (L q) = 0 := by
        have hstep : (∫⁻ q in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
            ENNReal.ofReal |(LinearMap.det ((scaleBoostLinCLE a₀ ha₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
              (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)))| *
              ((Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ∩ s).indicator (1 : ℝ × ℝ → ℝ≥0∞) (L q)) =
            ∫⁻ r in L '' (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)),
              ((Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ∩ s).indicator (1 : ℝ × ℝ → ℝ≥0∞) r := by
          have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume.prod volume)
            (s := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))
            (measurableSet_Ioi.prod MeasurableSet.univ)
            (fun q _ ↦ (hL_fderiv q).hasFDerivWithinAt) hL_inj.injOn
            (((Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ∩ s).indicator (1 : ℝ × ℝ → ℝ≥0∞))
          exact (setLIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ)
            fun q _ ↦ rfl).trans h.symm
        rw [det_scaleBoostLinCLE a₀ ha₀] at hstep
        rw [hstep, image_scaleBoostShift a₀ θ₀ ha₀]
        calc ∫⁻ r in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
              ((Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ∩ s).indicator (1 : ℝ × ℝ → ℝ≥0∞) r
            = ((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) s := by
                rw [← lintegral_indicator_one hs]
                refine setLIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ)
                  fun r hr ↦ ?_
                by_cases hrs : r ∈ s
                · simp [hr, hrs]
                · simp [hrs]
          _ = 0 := hs0
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h0
      have ha₀_ne : ENNReal.ofReal a₀ ≠ 0 := (ENNReal.ofReal_pos.mpr ha₀).ne'
      rcases mul_eq_zero.mp h0 with hbad | hzero
      · exact absurd hbad ha₀_ne
      · calc (∫⁻ a in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
              (L ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) a ∂volume.prod volume)
            = ∫⁻ q in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
                ((Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ∩ s).indicator (1 : ℝ × ℝ → ℝ≥0∞) (L q) := by
                refine setLIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ)
                  fun q hq ↦ ?_
                have hmem : L q ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
                  rw [← image_scaleBoostShift a₀ θ₀ ha₀]
                  exact mem_image_of_mem L hq
                by_cases hLs : L q ∈ s
                · simp [hmem, hLs]
                · simp [hLs]
          _ = 0 := hzero
    have hae_sub := hqmp_L.tendsto_ae.eventually (ae_comp_coneInverse hQ)
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ), hae_sub]
      with q hq hQq
    have hLq : L q = (a₀ * q.1, θ₀ - q.2) := by
      ext <;> simp [L, scaleBoostLinCLE, sub_eq_add_neg]
    have hact : matAction (dilationBoostMatrix q.1 q.2)ᵀ η =
        coneInverse (L q) := by
      rw [hLq, dilationBoostMatrix_transpose]
      have hmem : matAction (dilationBoostMatrix q.1 q.2) η ∈ posNearFieldCone :=
        dilationBoost_mem_posNearFieldCone (θ := q.2) hq.1 hη
      rw [← coneInverse_coneScale_coneBoost hmem, coneScale_dilationBoost (θ' := q.2) hq.1 η,
        coneBoost_dilationBoost (θ' := q.2) hq.1 hη]
      dsimp only [a₀, θ₀]
      ring_nf
    simpa only [hact] using hQq
  rcases hξ with hnear | hfar
  · rcases nearFieldCone_cases hnear with hpos | hneg
    · exact hpos_case P hP ξ hpos
    · have hneg' : -ξ ∈ posNearFieldCone :=
        ⟨by simp only [PiLp.neg_apply, neg_pos]; exact hneg.1,
         by simp only [PiLp.neg_apply, abs_neg]; exact hneg.2⟩
      have hPneg : ∀ᵐ η : SpaceTime ∂volume, P (-η) :=
        (Measure.measurePreserving_neg
          (volume : Measure SpaceTime)).quasiMeasurePreserving.tendsto_ae.eventually hP
      filter_upwards [hpos_case (fun η ↦ P (-η)) hPneg (-ξ) hneg'] with q hq
      have hlin : matAction (dilationBoostMatrix q.1 q.2)ᵀ (-ξ) =
          -(matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ) := by
        apply spaceTime_ext <;> simp [matAction_def] <;> ring
      rw [hlin, neg_neg] at hq
      exact hq
  · have hswap_near : swapST ξ ∈ nearFieldCone := swapST_mem_nearFieldCone_iff.mpr hfar
    have hPswap : ∀ᵐ η : SpaceTime ∂volume, P (swapST η) := by
      have hqmp : QuasiMeasurePreserving swapST (volume : Measure SpaceTime) volume :=
        ⟨swapST.continuous.measurable.aemeasurable, by rw [map_swapST_volume]⟩
      exact hqmp.tendsto_ae.eventually hP
    have hnear_swap : ∀ᵐ q : ℝ × ℝ
        ∂((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
        P (swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ (swapST ξ))) := by
      rcases nearFieldCone_cases hswap_near with hpos | hneg
      · exact hpos_case (fun η ↦ P (swapST η)) hPswap (swapST ξ) hpos
      · have hneg' : -(swapST ξ) ∈ posNearFieldCone :=
          ⟨by simp only [PiLp.neg_apply, neg_pos]; exact hneg.1,
           by simp only [PiLp.neg_apply, abs_neg]; exact hneg.2⟩
        have hPswapneg : ∀ᵐ η : SpaceTime ∂volume, P (swapST (-η)) :=
          (Measure.measurePreserving_neg
            (volume : Measure SpaceTime)).quasiMeasurePreserving.tendsto_ae.eventually hPswap
        filter_upwards [hpos_case (fun η ↦ P (swapST (-η))) hPswapneg (-(swapST ξ)) hneg']
          with q hq
        have hlin : matAction (dilationBoostMatrix q.1 q.2)ᵀ (-(swapST ξ)) =
            -(matAction (dilationBoostMatrix q.1 q.2)ᵀ (swapST ξ)) := by
          apply spaceTime_ext <;> simp [matAction_def] <;> ring
        rw [hlin, neg_neg] at hq
        exact hq
    filter_upwards [hnear_swap] with q hq
    have hcomm : swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ (swapST ξ)) =
        matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ := by
      apply spaceTime_ext <;>
        simp [matAction_def, dilationBoostMatrix_def, swapST_apply_zero, swapST_apply_one] <;> ring
    rwa [hcomm] at hq

/-- Appendix D (Eq. 74): if $\varphi$ vanishes a.e. on $\mathcal{C}^{\mathrm{far}}$, then
`coneFreqIntegralFn φ ξ = 0` for every $\xi \in \mathcal{C}^{\mathrm{far}}$. -/
theorem coneFreqIntegralFn_eq_zero_of_farFieldCone {φ : SpaceTime → ℂ}
    (hφ : ∀ᵐ η : SpaceTime ∂volume, η ∈ farFieldCone → φ η = 0)
    {ξ : SpaceTime} (hξ : ξ ∈ farFieldCone) :
    coneFreqIntegralFn φ ξ = 0 := by
  unfold coneFreqIntegralFn
  rw [Measure.volume_eq_prod]
  have hae := ae_comp_dilationBoost_of_cone hφ (Or.inr hξ)
  have hzero : (fun q : ℝ × ℝ ↦ ‖φ (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1) =ᵐ[
      (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))] 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ), hae]
      with q hq hφq
    have hmem : matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ ∈ farFieldCone := by
      rw [dilationBoostMatrix_transpose]
      exact dilationBoost_mem_farFieldCone hq.1.ne' q.2 hξ
    rw [Pi.zero_apply, hφq hmem, norm_zero, sq, zero_mul, zero_div]
  rw [integral_congr_ae hzero]
  simp

/-- Appendix D (Eq. 74): if $\hat{\psi}$ vanishes on $\mathcal{C}^{\mathrm{far}}$, then
$\Delta_\psi(\xi) = 0$ for every $\xi \in \mathcal{C}^{\mathrm{far}}$. -/
theorem coneFreqIntegral_eq_zero_of_farFieldCone {ψ : SpaceTime → ℂ}
    (hψ : ∀ η ∈ farFieldCone, 𝓕 ψ η = 0) {ξ : SpaceTime} (hξ : ξ ∈ farFieldCone) :
    coneFreqIntegral ψ ξ = 0 :=
  coneFreqIntegralFn_eq_zero_of_farFieldCone (Eventually.of_forall hψ) hξ

/-- Appendix D (Eq. 74): for $\xi \in \mathcal{C}_+^{\mathrm{near}}$,
`coneFreqIntegralFn φ ξ = coneAdmissibilityConst φ`. -/
theorem coneFreqIntegralFn_eq_of_posNearFieldCone (φ : SpaceTime → ℂ)
    {ξ : SpaceTime} (hξ : ξ ∈ posNearFieldCone) :
    coneFreqIntegralFn φ ξ = coneAdmissibilityConst φ := by
  rw [coneAdmissibilityConst_eq_scaleBoost]
  unfold coneFreqIntegralFn
  let a₀ := coneScale ξ
  let θ₀ := coneBoost ξ
  have ha₀ : 0 < a₀ := coneScale_pos_of_nearFieldCone' (posNearFieldCone_subset_nearFieldCone hξ)
  let L : (ℝ × ℝ) → (ℝ × ℝ) := fun q ↦ (0, θ₀) + scaleBoostLinCLE a₀⁻¹ (inv_pos.mpr ha₀) q
  have hL_fderiv : ∀ q : ℝ × ℝ,
      HasFDerivAt L (scaleBoostLinCLE a₀⁻¹ (inv_pos.mpr ha₀) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q :=
    fun q ↦ (scaleBoostLinCLE a₀⁻¹ (inv_pos.mpr ha₀)).hasFDerivAt.const_add (0, θ₀)
  have hL_inj : Function.Injective L :=
    (add_right_injective (0, θ₀)).comp (scaleBoostLinCLE a₀⁻¹ (inv_pos.mpr ha₀)).injective
  have hset : Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) = L '' (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    (image_scaleBoostShift a₀⁻¹ θ₀ (inv_pos.mpr ha₀)).symm
  conv_lhs => rw [hset, Measure.volume_eq_prod]
  rw [integral_image_eq_integral_abs_det_fderiv_smul (volume.prod volume)
      (f := L) (s := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))
      (measurableSet_Ioi.prod MeasurableSet.univ)
      (fun q _ ↦ (hL_fderiv q).hasFDerivWithinAt)
      hL_inj.injOn]
  refine setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun q hq ↦ ?_
  simp only [mem_prod, mem_Ioi, mem_univ, and_true] at hq
  change |LinearMap.det ((scaleBoostLinCLE a₀⁻¹ (inv_pos.mpr ha₀) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
      (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| • _ = _
  rw [det_scaleBoostLinCLE a₀⁻¹ (inv_pos.mpr ha₀), smul_eq_mul]
  have hLq : L q = (a₀⁻¹ * q.1, θ₀ - q.2) := by
    ext <;> simp [L, scaleBoostLinCLE, sub_eq_add_neg]
  rw [hLq]
  have hact : matAction (dilationBoostMatrix (a₀⁻¹ * q.1) (θ₀ - q.2))ᵀ ξ = coneInverse q := by
    rw [dilationBoostMatrix_transpose]
    have haq : 0 < a₀⁻¹ * q.1 := mul_pos (inv_pos.mpr ha₀) hq
    have hmem : matAction (dilationBoostMatrix (a₀⁻¹ * q.1) (θ₀ - q.2)) ξ ∈ posNearFieldCone :=
      dilationBoost_mem_posNearFieldCone (θ := θ₀ - q.2) haq hξ
    rw [← coneInverse_coneScale_coneBoost hmem, coneScale_dilationBoost (θ' := θ₀ - q.2) haq ξ,
      coneBoost_dilationBoost (θ' := θ₀ - q.2) haq hξ]
    dsimp only [a₀, θ₀]
    have hq1 : a₀⁻¹ * q.1 * a₀ = q.1 := by
      rw [mul_right_comm, inv_mul_cancel₀ ha₀.ne', one_mul]
    have hq2 : coneBoost ξ - (coneBoost ξ - q.2) = q.2 := by ring
    rw [hq1, hq2]
  rw [hact]
  dsimp only
  field_simp [ha₀.ne', hq.ne']

/-- Appendix D (Eq. 74): for $\xi \in \mathcal{C}_+^{\mathrm{near}}$,
$\Delta_\psi(\xi) = \Delta(\psi)$. -/
theorem coneFreqIntegral_eq_of_posNearFieldCone (ψ : SpaceTime → ℂ)
    {ξ : SpaceTime} (hξ : ξ ∈ posNearFieldCone) :
    coneFreqIntegral ψ ξ = boostletAdmissibilityConst ψ := by
  unfold coneFreqIntegral
  rw [boostletAdmissibilityConst_eq_cone]
  exact coneFreqIntegralFn_eq_of_posNearFieldCone (𝓕 ψ) hξ

/-- Appendix D (Eq. 74): for $\xi \in \mathcal{C}_-^{\mathrm{near}}$, using reflection symmetry
$\|\varphi(-\eta)\| = \|\varphi(\eta)\|$ a.e., we have
`coneFreqIntegralFn φ ξ = coneAdmissibilityConst φ`. -/
theorem coneFreqIntegralFn_eq_of_negNearFieldCone {φ : SpaceTime → ℂ}
    (hsym : ∀ᵐ η : SpaceTime ∂volume, ‖φ (-η)‖ = ‖φ η‖)
    {ξ : SpaceTime} (hξ : ξ ∈ negNearFieldCone) :
    coneFreqIntegralFn φ ξ = coneAdmissibilityConst φ := by
  have hneg : -ξ ∈ posNearFieldCone :=
    ⟨by simp only [PiLp.neg_apply, neg_pos]; exact hξ.1,
     by simp only [PiLp.neg_apply, abs_neg]; exact hξ.2⟩
  rw [← coneFreqIntegralFn_eq_of_posNearFieldCone φ hneg]
  unfold coneFreqIntegralFn
  rw [Measure.volume_eq_prod]
  have hae := ae_comp_dilationBoost_of_cone hsym (Or.inl (nearFieldCone_cases_neg hξ))
  refine integral_congr_ae ?_
  filter_upwards [hae] with q hq
  have hlin : matAction (dilationBoostMatrix q.1 q.2)ᵀ (-ξ) =
      -(matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ) := by
    apply spaceTime_ext <;> simp [matAction_def] <;> ring
  rw [hlin, hq]
where
  nearFieldCone_cases_neg {ξ : SpaceTime} (h : ξ ∈ negNearFieldCone) : ξ ∈ nearFieldCone := by
    change |ξ 1| < |ξ 0|
    rw [abs_of_neg h.1]
    exact h.2

/-- Appendix D (Eq. 74): for $\xi \in \mathcal{C}_-^{\mathrm{near}}$, using reflection symmetry
$|\hat{\psi}(-\eta)|^2 = |\hat{\psi}(\eta)|^2$, we also have $\Delta_\psi(\xi) = \Delta(\psi)$. -/
theorem coneFreqIntegral_eq_of_negNearFieldCone {ψ : SpaceTime → ℂ}
    (hsym : ∀ η : SpaceTime, ‖𝓕 ψ (-η)‖ = ‖𝓕 ψ η‖)
    {ξ : SpaceTime} (hξ : ξ ∈ negNearFieldCone) :
    coneFreqIntegral ψ ξ = boostletAdmissibilityConst ψ := by
  unfold coneFreqIntegral
  rw [boostletAdmissibilityConst_eq_cone]
  exact coneFreqIntegralFn_eq_of_negNearFieldCone (Eventually.of_forall hsym) hξ

/-- Commutation of `swapST` with $M_{a,\theta}^\top$:
$M_{a,\theta}^\top(\mathrm{swapST}(\xi)) = \mathrm{swapST}(M_{a,\theta}^\top \xi)$. -/
theorem matAction_dilationBoostTranspose_swapST (a θ : ℝ) (ξ : SpaceTime) :
    matAction (dilationBoostMatrix a θ)ᵀ (swapST ξ) =
      swapST (matAction (dilationBoostMatrix a θ)ᵀ ξ) := by
  apply spaceTime_ext <;>
    simp [matAction_def, dilationBoostMatrix_def, swapST_apply_zero, swapST_apply_one] <;> ring

/-- Appendix D (Eq. 76):
`coneFreqIntegralFn (fun η ↦ φ (swapST η)) ξ = coneFreqIntegralFn φ (swapST ξ)`. -/
theorem coneFreqIntegralFn_swapST (φ : SpaceTime → ℂ) (ξ : SpaceTime) :
    coneFreqIntegralFn (fun η : SpaceTime ↦ φ (swapST η)) ξ =
      coneFreqIntegralFn φ (swapST ξ) := by
  unfold coneFreqIntegralFn
  refine setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun q _ ↦ ?_
  rw [matAction_dilationBoostTranspose_swapST]

/-- Appendix D (Eq. 76): for the far-field boostlet $\psi^*$,
$\Delta_{\psi^*}(\xi) = \Delta_\psi(\mathrm{swapST}(\xi))$. -/
theorem coneFreqIntegral_farFieldFlip (ψ : SpaceTime → ℂ) (ξ : SpaceTime) :
    coneFreqIntegral (farFieldFlip ψ) ξ = coneFreqIntegral ψ (swapST ξ) := by
  unfold coneFreqIntegral coneFreqIntegralFn
  refine setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun q _ ↦ ?_
  rw [fourier_farFieldFlip, matAction_dilationBoostTranspose_swapST]

/-- Integrability of the directional scale-boost integrand for any
$\xi \in \mathcal{C}^{\mathrm{near}} \cup \mathcal{C}^{\mathrm{far}}$ under a.e. cone and
symmetry assumptions. -/
theorem integrableOn_coneFreqIntegralFn {φ : SpaceTime → ℂ}
    (hcone : ∀ᵐ η : SpaceTime ∂volume, η ∈ farFieldCone → φ η = 0)
    (hsym : ∀ᵐ η : SpaceTime ∂volume, ‖φ (-η)‖ = ‖φ η‖)
    (hΔ : IntegrableOn (fun η : SpaceTime ↦ ‖φ η‖ ^ 2 / ((η 0) ^ 2 - (η 1) ^ 2))
      posNearFieldCone volume)
    {ξ : SpaceTime} (hξ : ξ ∈ nearFieldCone ∪ farFieldCone) :
    IntegrableOn
      (fun q : ℝ × ℝ ↦ ‖φ (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
  have hpos_case : ∀ η ∈ posNearFieldCone,
      IntegrableOn
        (fun q : ℝ × ℝ ↦ ‖φ (matAction (dilationBoostMatrix q.1 q.2)ᵀ η)‖ ^ 2 / q.1)
        (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
    intro η hη
    let a₀ := coneScale η
    let θ₀ := coneBoost η
    have ha₀ : 0 < a₀ := coneScale_pos_of_nearFieldCone' (posNearFieldCone_subset_nearFieldCone hη)
    let L : (ℝ × ℝ) → (ℝ × ℝ) := fun q ↦ (0, θ₀) + scaleBoostLinCLE a₀ ha₀ q
    have hL_fderiv : ∀ q : ℝ × ℝ,
        HasFDerivAt L (scaleBoostLinCLE a₀ ha₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q :=
      fun q ↦ (scaleBoostLinCLE a₀ ha₀).hasFDerivAt.const_add (0, θ₀)
    have hL_inj : Function.Injective L :=
      (add_right_injective (0, θ₀)).comp (scaleBoostLinCLE a₀ ha₀).injective
    have hint0 := integrableOn_scaleBoost_of_cone_fn hΔ
    rw [← image_scaleBoostShift a₀ θ₀ ha₀,
      integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (volume.prod volume)
        (measurableSet_Ioi.prod MeasurableSet.univ)
        (fun q _ ↦ (hL_fderiv q).hasFDerivWithinAt)
        hL_inj.injOn] at hint0
    have hint1 : IntegrableOn
        (fun q : ℝ × ℝ ↦
          |LinearMap.det ((scaleBoostLinCLE a₀ ha₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
            (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| * (‖φ (coneInverse (L q))‖ ^ 2 / (L q).1))
        (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
      refine hint0.congr_fun (fun q _ ↦ ?_) (measurableSet_Ioi.prod MeasurableSet.univ)
      dsimp only
      rw [smul_eq_mul]
    refine hint1.congr_fun (fun q hq ↦ ?_) (measurableSet_Ioi.prod MeasurableSet.univ)
    dsimp only
    simp only [mem_prod, mem_Ioi, mem_univ, and_true] at hq
    rw [det_scaleBoostLinCLE a₀ ha₀]
    have hLq : L q = (a₀ * q.1, θ₀ - q.2) := by
      ext <;> simp [L, scaleBoostLinCLE, sub_eq_add_neg]
    rw [hLq]
    have hact : matAction (dilationBoostMatrix q.1 q.2)ᵀ η =
        coneInverse (a₀ * q.1, θ₀ - q.2) := by
      rw [dilationBoostMatrix_transpose]
      have hmem : matAction (dilationBoostMatrix q.1 q.2) η ∈ posNearFieldCone :=
        dilationBoost_mem_posNearFieldCone (θ := q.2) hq hη
      rw [← coneInverse_coneScale_coneBoost hmem, coneScale_dilationBoost (θ' := q.2) hq η,
        coneBoost_dilationBoost (θ' := q.2) hq hη]
      dsimp only [a₀, θ₀]
      ring_nf
    rw [hact]
    dsimp only
    field_simp [ha₀.ne', hq.ne']
  rcases hξ with hnear | hfar
  · rcases nearFieldCone_cases hnear with hpos | hneg
    · exact hpos_case ξ hpos
    · have hneg' : -ξ ∈ posNearFieldCone :=
        ⟨by simp only [PiLp.neg_apply, neg_pos]; exact hneg.1,
         by simp only [PiLp.neg_apply, abs_neg]; exact hneg.2⟩
      have hae := ae_comp_dilationBoost_of_cone hsym (Or.inl hnear)
      refine (hpos_case (-ξ) hneg').congr_fun_ae ?_
      filter_upwards [hae] with q hq
      have hlin : matAction (dilationBoostMatrix q.1 q.2)ᵀ (-ξ) =
          -(matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ) := by
        apply spaceTime_ext <;> simp [matAction_def] <;> ring
      rw [hlin, hq]
  · have hae := ae_comp_dilationBoost_of_cone hcone (Or.inr hfar)
    refine (integrableOn_zero (μ := volume.prod volume)
        (s := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))).congr_fun_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ), hae]
      with q hq hφq
    rw [dilationBoostMatrix_transpose]
    have hmem : matAction (dilationBoostMatrix q.1 q.2) ξ ∈ farFieldCone :=
      dilationBoost_mem_farFieldCone hq.1.ne' q.2 hfar
    rw [← dilationBoostMatrix_transpose, hφq (by rwa [dilationBoostMatrix_transpose]),
      norm_zero, sq, zero_mul, zero_div]

theorem integrableOn_coneFreqIntegral {ψ : SpaceTime → ℂ}
    (hcone : ∀ η ∈ farFieldCone, 𝓕 ψ η = 0)
    (hsym : ∀ η : SpaceTime, ‖𝓕 ψ (-η)‖ = ‖𝓕 ψ η‖)
    (hΔ : IntegrableOn (fun η : SpaceTime ↦ ‖𝓕 ψ η‖ ^ 2 / ((η 0) ^ 2 - (η 1) ^ 2))
      posNearFieldCone volume)
    {ξ : SpaceTime} (hξ : ξ ∈ nearFieldCone ∪ farFieldCone) :
    IntegrableOn
      (fun q : ℝ × ℝ ↦ ‖𝓕 ψ (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) (volume.prod volume) :=
  integrableOn_coneFreqIntegralFn (Eventually.of_forall hcone) (Eventually.of_forall hsym) hΔ hξ

/-- Appendix D (Eq. 78): for every $\xi$ off the null radiation cone boundary $|k| = |\omega|$,
`coneFreqIntegralFn φ ξ + coneFreqIntegralFn (fun η ↦ φ (swapST η)) ξ` equals
`coneAdmissibilityConst φ`. -/
theorem coneFreqIntegralFn_add_swapST_eq {φ : SpaceTime → ℂ}
    (hcone : ∀ᵐ η : SpaceTime ∂volume, η ∈ farFieldCone → φ η = 0)
    (hsym : ∀ᵐ η : SpaceTime ∂volume, ‖φ (-η)‖ = ‖φ η‖)
    {ξ : SpaceTime} (hξ : ξ ∈ nearFieldCone ∪ farFieldCone) :
    coneFreqIntegralFn φ ξ + coneFreqIntegralFn (fun η : SpaceTime ↦ φ (swapST η)) ξ =
      coneAdmissibilityConst φ := by
  rcases hξ with hnear | hfar
  · rw [coneFreqIntegralFn_swapST,
      coneFreqIntegralFn_eq_zero_of_farFieldCone hcone (swapST_mem_farFieldCone_iff.mpr hnear),
      add_zero]
    rcases nearFieldCone_cases hnear with hpos | hneg
    · exact coneFreqIntegralFn_eq_of_posNearFieldCone φ hpos
    · exact coneFreqIntegralFn_eq_of_negNearFieldCone hsym hneg
  · rw [coneFreqIntegralFn_eq_zero_of_farFieldCone hcone hfar, zero_add,
      coneFreqIntegralFn_swapST]
    have hnear' : swapST ξ ∈ nearFieldCone := swapST_mem_nearFieldCone_iff.mpr hfar
    rcases nearFieldCone_cases hnear' with hpos | hneg
    · exact coneFreqIntegralFn_eq_of_posNearFieldCone φ hpos
    · exact coneFreqIntegralFn_eq_of_negNearFieldCone hsym hneg

/-- Appendix D (Eq. 78): for every $\xi$ off the null radiation cone boundary $|k| = |\omega|$,
$\Delta_\psi(\xi) + \Delta_{\psi^*}(\xi) = \Delta(\psi)$. -/
theorem coneFreqIntegral_add_farFieldFlip_eq {ψ : SpaceTime → ℂ}
    (hcone : ∀ η ∈ farFieldCone, 𝓕 ψ η = 0)
    (hsym : ∀ η : SpaceTime, ‖𝓕 ψ (-η)‖ = ‖𝓕 ψ η‖)
    {ξ : SpaceTime} (hξ : ξ ∈ nearFieldCone ∪ farFieldCone) :
    coneFreqIntegral ψ ξ + coneFreqIntegral (farFieldFlip ψ) ξ =
      boostletAdmissibilityConst ψ := by
  have h1 : coneFreqIntegral (farFieldFlip ψ) ξ =
      coneFreqIntegralFn (fun η ↦ 𝓕 ψ (swapST η)) ξ := by
    unfold coneFreqIntegral coneFreqIntegralFn
    refine setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun q _ ↦ ?_
    rw [fourier_farFieldFlip]
  unfold coneFreqIntegral
  rw [show coneFreqIntegralFn (𝓕 (farFieldFlip ψ)) ξ =
      coneFreqIntegralFn (fun η ↦ 𝓕 ψ (swapST η)) ξ from h1,
    boostletAdmissibilityConst_eq_cone]
  exact coneFreqIntegralFn_add_swapST_eq (Eventually.of_forall hcone)
    (Eventually.of_forall hsym) hξ

/-- The radiation cone boundary $\{|k| = |\omega|\}$ has Lebesgue measure zero in $\mathbb{R}^2$. -/
theorem ae_mem_nearFieldCone_union_farFieldCone :
    ∀ᵐ ξ : SpaceTime ∂(volume : Measure SpaceTime), ξ ∈ nearFieldCone ∪ farFieldCone := by
  let e := prodMeasEquivSpaceTime
  have hemp := measurePreserving_prodMeasEquivSpaceTime
  have hsub : {ξ : SpaceTime | ξ ∉ nearFieldCone ∪ farFieldCone} ⊆
      e '' ({p : ℝ × ℝ | p.2 = p.1} ∪ {p : ℝ × ℝ | p.2 = -p.1}) := by
    intro ξ hξ
    refine ⟨(ξ 0, ξ 1), ?_, ?_⟩
    · simp only [mem_ofPred_eq, mem_union, nearFieldCone_def, farFieldCone_def] at hξ ⊢
      push Not at hξ
      rcases abs_eq_abs.mp (le_antisymm hξ.1 hξ.2) with h1 | h1
      · left; exact h1.symm
      · right; linarith
    · rw [prodMeasEquivSpaceTime_apply]
      apply spaceTime_ext <;> simp
  have hnull1 : (volume.prod volume) {p : ℝ × ℝ | p.2 = p.1} = 0 := by
    rw [Measure.measure_prod_null (measurableSet_eq_fun measurable_snd measurable_fst)]
    refine Eventually.of_forall fun k ↦ ?_
    change volume {ω : ℝ | ω = k} = 0
    simp
  have hnull2 : (volume.prod volume) {p : ℝ × ℝ | p.2 = -p.1} = 0 := by
    rw [Measure.measure_prod_null (s := {p : ℝ × ℝ | p.2 = -p.1})
      (measurableSet_eq_fun measurable_snd measurable_fst.neg)]
    refine Eventually.of_forall fun k ↦ ?_
    change volume {ω : ℝ | ω = -k} = 0
    simp
  rw [ae_iff]
  refine measure_mono_null hsub ?_
  have hmap_eq : volume (e '' ({p : ℝ × ℝ | p.2 = p.1} ∪ {p : ℝ × ℝ | p.2 = -p.1})) =
      (volume.prod volume) ({p : ℝ × ℝ | p.2 = p.1} ∪ {p : ℝ × ℝ | p.2 = -p.1}) := by
    rw [← hemp.map_eq, e.measurableEmbedding.map_apply,
      Set.preimage_image_eq _ e.injective]
  rw [hmap_eq]
  exact measure_union_null hnull1 hnull2

/-! ### Spatial Plancherel Identity at Fixed $(a, \theta)$ (Appendix D, Eq. 71) -/

theorem integral_norm_sq_coeFn_lp (v : Lp ℂ 2 (volume : Measure SpaceTime)) :
    ∫ x : SpaceTime, ‖(v : SpaceTime → ℂ) x‖ ^ 2 = ‖v‖ ^ 2 := by
  have hint : Integrable (fun x : SpaceTime ↦ ‖(v : SpaceTime → ℂ) x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v)
  have h1 : ((∫ x : SpaceTime, ‖(v : SpaceTime → ℂ) x‖ ^ 2 : ℝ) : ℂ) =
      ∫ x : SpaceTime, ((‖(v : SpaceTime → ℂ) x‖ ^ 2 : ℝ) : ℂ) :=
    (Complex.ofRealCLM.integral_comp_comm hint).symm
  have h2 : (fun x : SpaceTime ↦ ((‖(v : SpaceTime → ℂ) x‖ ^ 2 : ℝ) : ℂ)) =
      fun x : SpaceTime ↦ inner ℂ (v x) (v x) := by
    ext x
    rw [RCLike.inner_apply (𝕜 := ℂ), RCLike.mul_conj]
    push_cast
    rfl
  rw [h2, ← MeasureTheory.L2.inner_def, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v, sq,
    ← map_mul (algebraMap ℝ ℂ), ← sq] at h1
  exact Complex.ofReal_inj.mp h1

/-- Spatial Plancherel identity and $L^2(\mathbb{R}^2_\tau)$-integrability for the boostlet
coefficient of an arbitrary $L^2(\mathbb{R}^2)$ mother boostlet at fixed $(a, \theta)$
whenever the frequency-domain $L^2$ product has finite integral (Appendix D, Eq. 71). -/
theorem integrable_and_integral_norm_sq_inner_boostletAtom_tau_lp_of_lt_top
    (ψ f : Lp ℂ 2 (volume : Measure SpaceTime)) {a : ℝ} (ha : 0 < a) (θ : ℝ)
    (hfin : (∫⁻ ξ : SpaceTime,
      ENNReal.ofReal (‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 *
        ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))
          (matAction (dilationBoostMatrix a θ)ᵀ ξ)‖ ^ 2)) < ⊤) :
    Integrable (fun τ : SpaceTime ↦ ‖inner ℂ (boostletAtomLp ψ ha θ τ) f‖ ^ 2) volume ∧
      ∫ τ : SpaceTime, ‖inner ℂ (boostletAtomLp ψ ha θ τ) f‖ ^ 2 =
        a ^ 2 * ∫ ξ : SpaceTime,
          ‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 *
            ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))
              (matAction (dilationBoostMatrix a θ)ᵀ ξ)‖ ^ 2 := by
  let fhat : SpaceTime → ℂ := ⇑(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime))
  let ψhat : SpaceTime → ℂ := ⇑(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))
  let A := dilationBoostCLE a ha.ne' θ
  let B_neg : SpaceTime ≃ₜ SpaceTime :=
    (Homeomorph.neg SpaceTime).trans A.toHomeomorph
  have hB_apply : ∀ ξ : SpaceTime, B_neg ξ = matAction (dilationBoostMatrix a θ)ᵀ (-ξ) := by
    intro ξ
    rw [dilationBoostMatrix_transpose]
    rfl
  have hB_map : Measure.map B_neg (volume : Measure SpaceTime) =
      ENNReal.ofReal ((a⁻¹) ^ 2) • (volume : Measure SpaceTime) := by
    have hcomp : (⇑B_neg : SpaceTime → SpaceTime) = (⇑A) ∘ (fun ξ : SpaceTime ↦ -ξ) := rfl
    have hdet : LinearMap.det (A : SpaceTime →ₗ[ℝ] SpaceTime) ≠ 0 :=
      (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
    have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure SpaceTime) hdet
    simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] at hmap
    rw [hcomp, ← Measure.map_map A.continuous.measurable measurable_neg,
      (Measure.measurePreserving_neg (volume : Measure SpaceTime)).map_eq, hmap]
    congr 2
    change |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| = (a⁻¹) ^ 2
    rw [det_dilationBoostCLE, abs_of_pos (inv_pos.mpr (sq_pos_of_pos ha)), inv_pow]
  let g_factor : SpaceTime → ℂ :=
    fun ξ ↦ starRingEnd ℂ (ψhat (matAction (dilationBoostMatrix a θ)ᵀ (-ξ)))
  have hg_memLp : MemLp g_factor 2 volume := by
    have hψhat_lp : MemLp ψhat 2 volume := Lp.memLp _
    have hcomp_memLp : MemLp (fun ξ : SpaceTime ↦ ψhat (B_neg ξ)) 2 volume := by
      change eLpNorm (fun ξ : SpaceTime ↦ ψhat (B_neg ξ)) 2 volume < ⊤
      have hcomp_eq : (fun ξ : SpaceTime ↦ ψhat (B_neg ξ)) = ψhat ∘ B_neg := rfl
      have hpos : ENNReal.ofReal ((a⁻¹) ^ 2) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (inv_pos.mpr ha))).ne'
      rw [hcomp_eq, ← B_neg.measurableEmbedding.eLpNorm_map_measure, hB_map,
        eLpNorm_smul_measure_of_ne_zero hpos]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
        hψhat_lp.eLpNorm_lt_top
    have hstar : g_factor = fun ξ : SpaceTime ↦ starRingEnd ℂ (ψhat (B_neg ξ)) := by
      ext ξ
      simp [g_factor, hB_apply]
    rw [hstar]
    exact hcomp_memLp.star
  have hfneg_memLp : MemLp (fun ξ : SpaceTime ↦ fhat (-ξ)) 2 volume := by
    have hfhat_lp : MemLp fhat 2 volume := Lp.memLp _
    change eLpNorm (fun ξ : SpaceTime ↦ fhat (-ξ)) 2 volume < ⊤
    have hcomp : (fun ξ : SpaceTime ↦ fhat (-ξ)) = fhat ∘ (Homeomorph.neg SpaceTime) := rfl
    rw [hcomp, ← (Homeomorph.neg SpaceTime).measurableEmbedding.eLpNorm_map_measure]
    change eLpNorm fhat 2 (Measure.map Neg.neg volume) < ⊤
    rw [(Measure.measurePreserving_neg (volume : Measure SpaceTime)).map_eq]
    exact hfhat_lp.eLpNorm_lt_top
  let h : SpaceTime → ℂ := fun ξ ↦ fhat (-ξ) * g_factor ξ
  have h_integrable : Integrable h volume := hfneg_memLp.integrable_mul hg_memLp
  have h_sq_int : Integrable (fun ξ : SpaceTime ↦ ‖h ξ‖ ^ 2) volume := by
    refine ⟨(h_integrable.aestronglyMeasurable.norm.pow 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    have hneg_eq : (∫⁻ ξ : SpaceTime, ENNReal.ofReal (‖h (-(-ξ))‖ ^ 2)) =
        ∫⁻ ξ : SpaceTime, ENNReal.ofReal (‖h (-ξ)‖ ^ 2) :=
      (Measure.measurePreserving_neg (volume : Measure SpaceTime)).lintegral_comp_emb
        (Homeomorph.neg SpaceTime).measurableEmbedding
        (fun ξ : SpaceTime ↦ ENNReal.ofReal (‖h (-ξ)‖ ^ 2))
    have hdbl : (∫⁻ ξ : SpaceTime, ENNReal.ofReal (‖h ξ‖ ^ 2)) =
        ∫⁻ ξ : SpaceTime, ENNReal.ofReal (‖h (-(-ξ))‖ ^ 2) := by
      simp only [neg_neg]
    rw [hdbl, hneg_eq]
    have hrew : (fun ξ : SpaceTime ↦ ENNReal.ofReal (‖h (-ξ)‖ ^ 2)) =
        fun ξ : SpaceTime ↦
          ENNReal.ofReal (‖fhat ξ‖ ^ 2 * ‖ψhat (matAction (dilationBoostMatrix a θ)ᵀ ξ)‖ ^ 2) := by
      ext ξ
      dsimp only [h, g_factor]
      simp only [neg_neg, norm_mul, starRingEnd_apply, norm_star, mul_pow]
    rwa [hrew]
  have h_memLp : MemLp h 2 volume :=
    (memLp_two_iff_integrable_sq_norm h_integrable.aestronglyMeasurable).mpr h_sq_int
  have hinner_eq : ∀ τ : SpaceTime,
      inner ℂ (boostletAtomLp ψ ha θ τ) f = (a : ℂ) * 𝓕 h τ := by
    intro τ
    rw [← Lp.inner_fourier_eq, MeasureTheory.L2.inner_def]
    have hint_eq : (∫ ξ : SpaceTime,
        inner ℂ ((𝓕 (boostletAtomLp ψ ha θ τ) : Lp ℂ 2 (volume : Measure SpaceTime)) ξ)
          ((𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ)) =
        ∫ ξ : SpaceTime,
          (a : ℂ) * ((𝐞 (-⟪-ξ, τ⟫) : ℂ) * (fhat (-(-ξ)) * g_factor (-ξ))) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_fourier_boostletAtomLp ψ ha θ τ] with ξ hξ
      rw [hξ, RCLike.inner_apply (𝕜 := ℂ)]
      simp only [map_mul, Complex.conj_ofReal, neg_neg, g_factor, fhat, ψhat]
      have hchar : starRingEnd ℂ (𝐞 (-⟪τ, ξ⟫) : ℂ) = (𝐞 (-⟪-ξ, τ⟫) : ℂ) := by
        rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg, inner_neg_left,
          neg_neg, real_inner_comm]
      rw [hchar]
      ring
    have hneg_eq : ∫ ξ : SpaceTime,
        (a : ℂ) * ((𝐞 (-⟪-ξ, τ⟫) : ℂ) * (fhat (-(-ξ)) * g_factor (-ξ))) =
        ∫ ξ : SpaceTime, (a : ℂ) * ((𝐞 (-⟪ξ, τ⟫) : ℂ) * h ξ) := by
      have hsub : (fun ξ : SpaceTime ↦
          (a : ℂ) * ((𝐞 (-⟪-ξ, τ⟫) : ℂ) * (fhat (-(-ξ)) * g_factor (-ξ)))) =
          (fun ξ : SpaceTime ↦ (a : ℂ) * ((𝐞 (-⟪ξ, τ⟫) : ℂ) * h ξ)) ∘
            (Homeomorph.neg SpaceTime) := by
        ext ξ
        dsimp only [h]
        simp only [Homeomorph.coe_neg, Function.comp_apply]
      rw [hsub]
      exact (Measure.measurePreserving_neg (volume : Measure SpaceTime)).integral_comp
        (Homeomorph.neg SpaceTime).measurableEmbedding
        (fun ξ : SpaceTime ↦ (a : ℂ) * ((𝐞 (-⟪ξ, τ⟫) : ℂ) * h ξ))
    have hpull : (a : ℂ) * ∫ ξ : SpaceTime, (𝐞 (-⟪ξ, τ⟫) : ℂ) * h ξ =
        ∫ ξ : SpaceTime, (a : ℂ) * ((𝐞 (-⟪ξ, τ⟫) : ℂ) * h ξ) :=
      (integral_const_mul _ _).symm
    rw [hint_eq, hneg_eq, ← hpull, Real.fourier_eq]
    congr 1
  have hnorm_sq : (fun τ : SpaceTime ↦ ‖inner ℂ (boostletAtomLp ψ ha θ τ) f‖ ^ 2) =
      fun τ : SpaceTime ↦ a ^ 2 * ‖𝓕 h τ‖ ^ 2 := by
    ext τ
    rw [hinner_eq τ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, mul_pow]
  have hfhat_int : Integrable (fun τ : SpaceTime ↦ ‖𝓕 h τ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm
        (h_integrable.memLp_fourier_two h_memLp).aestronglyMeasurable).mp
      (h_integrable.memLp_fourier_two h_memLp)
  refine ⟨?_, ?_⟩
  · rw [hnorm_sq]
    exact hfhat_int.const_mul (a ^ 2)
  · rw [hnorm_sq, integral_const_mul]
    congr 1
    have hplanch : ∫ τ : SpaceTime, ‖𝓕 h τ‖ ^ 2 = ∫ ξ : SpaceTime, ‖h ξ‖ ^ 2 := by
      let v₁ : Lp ℂ 2 (volume : Measure SpaceTime) := h_memLp.toLp h
      let v₂ : Lp ℂ 2 (volume : Measure SpaceTime) :=
        (h_integrable.memLp_fourier_two h_memLp).toLp (𝓕 h)
      have hv₂ : v₂ = 𝓕 v₁ := by
        refine Lp.ext ?_
        exact (h_integrable.memLp_fourier_two h_memLp).coeFn_toLp.trans
          (h_integrable.coeFn_fourier_toLp h_memLp).symm
      have h1 : ∫ τ : SpaceTime, ‖𝓕 h τ‖ ^ 2 = ∫ τ : SpaceTime, ‖(v₂ : SpaceTime → ℂ) τ‖ ^ 2 :=
        integral_congr_ae ((h_integrable.memLp_fourier_two h_memLp).coeFn_toLp.mono fun _ hτ ↦ by
          dsimp only; rw [hτ])
      have h2 : ∫ ξ : SpaceTime, ‖h ξ‖ ^ 2 = ∫ ξ : SpaceTime, ‖(v₁ : SpaceTime → ℂ) ξ‖ ^ 2 :=
        integral_congr_ae (h_memLp.coeFn_toLp.mono fun _ hξ ↦ by dsimp only; rw [hξ])
      rw [h1, h2, integral_norm_sq_coeFn_lp v₂, integral_norm_sq_coeFn_lp v₁, hv₂,
        Lp.norm_fourier_eq]
    have hneg_int : (∫ ξ : SpaceTime, ‖h (-(-ξ))‖ ^ 2) = ∫ ξ : SpaceTime, ‖h (-ξ)‖ ^ 2 :=
      (Measure.measurePreserving_neg (volume : Measure SpaceTime)).integral_comp
        (Homeomorph.neg SpaceTime).measurableEmbedding
        (fun ξ : SpaceTime ↦ ‖h (-ξ)‖ ^ 2)
    have hdbl : (∫ ξ : SpaceTime, ‖h ξ‖ ^ 2) = ∫ ξ : SpaceTime, ‖h (-(-ξ))‖ ^ 2 := by
      simp only [neg_neg]
    rw [hplanch, hdbl, hneg_int]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [h, g_factor, fhat, ψhat]
    simp only [neg_neg, norm_mul, starRingEnd_apply, norm_star, mul_pow]

/-- Spatial Plancherel identity and $L^2(\mathbb{R}^2_\tau)$-integrability for the far-field
boostlet coefficient of an arbitrary $L^2(\mathbb{R}^2)$ mother boostlet at fixed $(a, \theta)$. -/
theorem integrable_and_integral_norm_sq_inner_farFieldBoostletAtom_tau_lp_of_lt_top
    (ψ f : Lp ℂ 2 (volume : Measure SpaceTime)) {a : ℝ} (ha : 0 < a) (θ : ℝ)
    (hfin : (∫⁻ ξ : SpaceTime,
      ENNReal.ofReal (‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 *
        ‖(𝓕 (farFieldFlipLp ψ) : Lp ℂ 2 (volume : Measure SpaceTime))
          (matAction (dilationBoostMatrix a θ)ᵀ ξ)‖ ^ 2)) < ⊤) :
    Integrable (fun τ : SpaceTime ↦ ‖inner ℂ (farFieldBoostletAtomLp ψ ha θ τ) f‖ ^ 2) volume ∧
      ∫ τ : SpaceTime, ‖inner ℂ (farFieldBoostletAtomLp ψ ha θ τ) f‖ ^ 2 =
        a ^ 2 * ∫ ξ : SpaceTime,
          ‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 *
            ‖(𝓕 (farFieldFlipLp ψ) : Lp ℂ 2 (volume : Measure SpaceTime))
              (matAction (dilationBoostMatrix a θ)ᵀ ξ)‖ ^ 2 := by
  have hatom : ∀ τ : SpaceTime,
      farFieldBoostletAtomLp ψ ha θ τ = boostletAtomLp (farFieldFlipLp ψ) ha θ τ :=
    fun τ ↦ by rw [farFieldBoostletAtomLp_def, boostletAtomLp_def]
  simp_rw [hatom]
  exact integrable_and_integral_norm_sq_inner_boostletAtom_tau_lp_of_lt_top
    (farFieldFlipLp ψ) f ha θ hfin


end Papers.arxiv_2403_11362
