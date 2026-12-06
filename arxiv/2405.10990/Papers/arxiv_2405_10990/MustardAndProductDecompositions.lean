module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Qiao Xu, Bing-Zhao Li, "Linear canonical
   space-time transform and convolution theorems", arXiv:2405.10990 (v1),
   https://arxiv.org/abs/2405.10990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10990.ConvolutionTheorems
public import Papers.arxiv_2405_10990.LCSTProperties
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Mustard Convolution and Modified Spectral-Product Decompositions

This module formalizes the eight-term Mustard convolution decomposition and the repaired
modified spectral-product theorem from Section 4 of `arXiv:2405.10990v1`:

* Theorem `\ref{thm4.1}` (`mustardConv_eq_eight_stConv`, `mustardConv_third_term`): decomposition
  of the Mustard convolution $(a \star_M b)(\boldsymbol{x})$ into eight $\pm$-projected and
  reflected standard space-time convolutions (eqs. `\ref{eq4.3}`–`\ref{eq4.4}`).
* Theorem `\ref{thm4.3}` (`lcstProdConv_lcst_sft`, `lcst_mul_spatial_scale`): repaired spatial
  scaling and noncommutative product theorem for the modified LCST spectral convolution
  $(F \otimes_A G)$ (eqs. `\ref{eq4.13}`–`\ref{eq4.15}`).

## Source correspondence

* Section 4: Theorem `\ref{thm4.1}` (eqs. `\ref{eq4.3}`–`\ref{eq4.4}`) and
  Theorem `\ref{thm4.3}` (eqs. `\ref{eq4.13}`–`\ref{eq4.15}`).
-/

public section

namespace Papers.arxiv_2405_10990

open MeasureTheory Complex
open scoped RealInnerProductSpace FourierTransform ENNReal MatrixGroups

/-! ### Private Algebraic, Continuity, and Integral Helpers -/

private theorem exists_sta_mul_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : STA, ‖x * y‖ ≤ C * ‖x‖ * ‖y‖ := by
  let _ : NormedSpace ℝ STA := instInnerProductSpaceSTA.toNormedSpace
  have _ : FiniteDimensional ℝ STA := Module.finite_of_finrank_pos (by simp [finrank_sta])
  let m : STA →L[ℝ] STA →L[ℝ] STA := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (LinearMap.mul ℝ STA x).toContinuousLinearMap
      map_add' := fun x y ↦ by ext z; simp
      map_smul' := fun r x ↦ by ext z; simp }
  exact ⟨‖m‖, norm_nonneg m, fun x y ↦ m.le_opNorm₂ x y⟩

private noncomputable def staMulBound : ℝ := exists_sta_mul_bound.choose
private theorem staMulBound_nonneg : 0 ≤ staMulBound := exists_sta_mul_bound.choose_spec.1
private theorem sta_norm_mul_le (x y : STA) : ‖x * y‖ ≤ staMulBound * ‖x‖ * ‖y‖ :=
  exists_sta_mul_bound.choose_spec.2 x y

private noncomputable instance instContinuousMulSTA : ContinuousMul STA := by
  let _ : NormedSpace ℝ STA := instInnerProductSpaceSTA.toNormedSpace
  have _ : FiniteDimensional ℝ STA := Module.finite_of_finrank_pos (by simp [finrank_sta])
  let m : STA →L[ℝ] STA →L[ℝ] STA := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (LinearMap.mul ℝ STA x).toContinuousLinearMap
      map_add' := fun x y ↦ by ext z; simp
      map_smul' := fun r x ↦ by ext z; simp }
  exact ⟨m.continuous₂⟩

private noncomputable def mulLeftSTACLM (c : STA) : STA →L[ℝ] STA :=
  (LinearMap.mulLeft ℝ c).toContinuousLinearMap

private theorem mulLeftSTACLM_apply (c x : STA) : mulLeftSTACLM c x = c * x := by
  simp [mulLeftSTACLM]

private noncomputable def mulRightSTACLM (c : STA) : STA →L[ℝ] STA :=
  (LinearMap.mulRight ℝ c).toContinuousLinearMap

private theorem mulRightSTACLM_apply (c x : STA) : mulRightSTACLM c x = x * c := by
  simp [mulRightSTACLM]

private theorem continuous_expEt : Continuous expEt := by
  have h : expEt = fun α : ℝ ↦ Real.cos α • (1 : STA) + Real.sin α • eₜ := funext expEt_def
  rw [h]
  exact (Real.continuous_cos.smul (continuous_const : Continuous fun _ : ℝ ↦ (1 : STA))).add
    (Real.continuous_sin.smul (continuous_const : Continuous fun _ : ℝ ↦ eₜ))

private theorem continuous_expI3 : Continuous expI3 := by
  have h : expI3 = fun α : ℝ ↦ Real.cos α • (1 : STA) + Real.sin α • i₃ := funext expI3_def
  rw [h]
  exact (Real.continuous_cos.smul (continuous_const : Continuous fun _ : ℝ ↦ (1 : STA))).add
    (Real.continuous_sin.smul (continuous_const : Continuous fun _ : ℝ ↦ i₃))

private theorem norm_expEt_mul_mul_expI3 (α α' : ℝ) (h : STA) :
    ‖expEt α * h * expI3 α'‖ = ‖h‖ := by simp [norm_eq_staNorm, staNorm_expEt_mul_mul_expI3]

private theorem norm_expEt_mul (α : ℝ) (h : STA) : ‖expEt α * h‖ = ‖h‖ := by
  simpa using norm_expEt_mul_mul_expI3 α 0 h

private theorem norm_mul_expI3 (α' : ℝ) (h : STA) : ‖h * expI3 α'‖ = ‖h‖ := by
  simpa using norm_expEt_mul_mul_expI3 0 α' h

private theorem norm_splitPlus_le (h : STA) : ‖splitPlus h‖ ≤ ‖h‖ := by
  have hsq : ‖splitPlus h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    rw [norm_eq_staNorm, norm_eq_staNorm, staNorm_sq, staNorm_sq,
      staNormSq_eq_splitPlus_add_splitMinus h]
    linarith [staNormSq_nonneg (splitMinus h)]
  nlinarith [norm_nonneg (splitPlus h), norm_nonneg h]

private theorem norm_splitMinus_le (h : STA) : ‖splitMinus h‖ ≤ ‖h‖ := by
  have hsq : ‖splitMinus h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    rw [norm_eq_staNorm, norm_eq_staNorm, staNorm_sq, staNorm_sq,
      staNormSq_eq_splitPlus_add_splitMinus h]
    linarith [staNormSq_nonneg (splitPlus h)]
  nlinarith [norm_nonneg (splitMinus h), norm_nonneg h]

private theorem integral_expEt_mul (α : ℝ) {β : Type*} [MeasurableSpace β] (μ : Measure β)
    (f : β → STA) : (∫ x, expEt α * f x ∂μ) = expEt α * ∫ x, f x ∂μ := by
  by_cases hf : Integrable f μ
  · exact (mulLeftSTACLM (expEt α)).integral_comp_comm hf
  · have hcf : ¬ Integrable (fun x ↦ expEt α * f x) μ := fun h ↦ hf (by
      simpa [mulLeftSTACLM_apply, ← mul_assoc, expEt_neg_mul] using
        (mulLeftSTACLM (expEt (-α))).integrable_comp h)
    rw [integral_undef hf, integral_undef hcf, mul_zero]

private theorem integral_mul_expI3 (θ : ℝ) {β : Type*} [MeasurableSpace β] (μ : Measure β)
    (f : β → STA) : (∫ x, f x * expI3 θ ∂μ) = (∫ x, f x ∂μ) * expI3 θ := by
  by_cases hf : Integrable f μ
  · exact (mulRightSTACLM (expI3 θ)).integral_comp_comm hf
  · have hfc : ¬ Integrable (fun x ↦ f x * expI3 θ) μ := fun h ↦ hf (by
      simpa [mulRightSTACLM_apply, mul_assoc, expI3_mul_neg] using
        (mulRightSTACLM (expI3 (-θ))).integrable_comp h)
    rw [integral_undef hf, integral_undef hfc, zero_mul]

private theorem splitPlus_integral_comm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (φ : α → STA) (hφ : Integrable φ μ) :
    splitPlus (∫ v, φ v ∂μ) = ∫ v, splitPlus (φ v) ∂μ := by
  have hc := splitPlus.toContinuousLinearMap.integral_comp_comm hφ
  simp only [LinearMap.coe_toContinuousLinearMap'] at hc
  exact hc.symm

private theorem splitMinus_integral_comm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (φ : α → STA) (hφ : Integrable φ μ) :
    splitMinus (∫ v, φ v ∂μ) = ∫ v, splitMinus (φ v) ∂μ := by
  have hc := splitMinus.toContinuousLinearMap.integral_comp_comm hφ
  simp only [LinearMap.coe_toContinuousLinearMap'] at hc
  exact hc.symm

private noncomputable def spaceTimeSignHomeo {s₁ s₂ : ℝ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) :
    SpaceTime ≃ₜ SpaceTime :=
  Homeomorph.prodCongr
    (Homeomorph.mulLeft₀ s₁ (fun h ↦ by simp [h] at hs₁))
    (Homeomorph.smulOfNeZero s₂ (fun h ↦ by simp [h] at hs₂))

private theorem spaceTimeSignHomeo_apply {s₁ s₂ : ℝ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1)
    (x : SpaceTime) :
    spaceTimeSignHomeo hs₁ hs₂ x = (s₁ • x.1, s₂ • x.2) := by
  ext <;> simp [spaceTimeSignHomeo]

private theorem measurePreserving_spaceTime_sign {s₁ s₂ : ℝ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) :
    MeasurePreserving (spaceTimeSignHomeo hs₁ hs₂) := by
  have hs₁_ne : s₁ ≠ 0 := fun h ↦ by simp [h] at hs₁
  have hs₂_ne : s₂ ≠ 0 := fun h ↦ by simp [h] at hs₂
  have hs₁_abs : |s₁| = 1 := by
    have : |s₁| ^ 2 = 1 := by rw [sq_abs]; exact hs₁
    nlinarith [abs_nonneg s₁]
  have hs₂_abs : |s₂| = 1 := by
    have : |s₂| ^ 2 = 1 := by rw [sq_abs]; exact hs₂
    nlinarith [abs_nonneg s₂]
  have h1 : MeasurePreserving (Homeomorph.mulLeft₀ s₁ hs₁_ne) := by
    refine ⟨(Homeomorph.mulLeft₀ s₁ hs₁_ne).measurable, ?_⟩
    have hm := Measure.map_addHaar_smul (μ := (volume : Measure ℝ)) hs₁_ne
    have hfn : (⇑(Homeomorph.mulLeft₀ s₁ hs₁_ne) : ℝ → ℝ) = fun x ↦ s₁ * x := rfl
    rw [hfn]
    simpa [smul_eq_mul, Module.finrank_self, pow_one, abs_inv, hs₁_abs] using hm
  have h2 : MeasurePreserving
      (Homeomorph.smulOfNeZero (α := EuclideanSpace ℝ (Fin 3)) s₂ hs₂_ne) := by
    refine ⟨(Homeomorph.smulOfNeZero (α := EuclideanSpace ℝ (Fin 3)) s₂ hs₂_ne).measurable, ?_⟩
    have hm := Measure.map_addHaar_smul
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) hs₂_ne
    have hfn :
        (⇑(Homeomorph.smulOfNeZero (α := EuclideanSpace ℝ (Fin 3)) s₂ hs₂_ne) :
          EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = fun x ↦ s₂ • x := rfl
    rw [hfn]
    simpa [finrank_euclideanSpace_fin, abs_inv, abs_pow, hs₂_abs] using hm
  rw [Measure.volume_eq_prod]
  exact h1.prod h2

private theorem measurePreserving_sub_left_spaceTime (w : SpaceTime) :
    MeasurePreserving (fun u : SpaceTime ↦ w - u) := by
  have h1 : MeasurePreserving (fun t : ℝ ↦ w.1 - t) := by
    have heq : (fun t : ℝ ↦ w.1 - t) = (fun t : ℝ ↦ w.1 + t) ∘ Neg.neg := by
      funext t; simp [sub_eq_add_neg]
    rw [heq]
    exact (measurePreserving_add_left volume w.1).comp
      ⟨measurable_neg, Measure.IsNegInvariant.neg_eq_self⟩
  have h2 : MeasurePreserving
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ w.2 - x) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ w.2 - x) =
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ w.2 + x) ∘ Neg.neg := by
      funext x; simp [sub_eq_add_neg]
    rw [heq]
    exact (measurePreserving_add_left volume w.2).comp
      ⟨measurable_neg, Measure.IsNegInvariant.neg_eq_self⟩
  rw [Measure.volume_eq_prod]
  exact h1.prod h2

private def convShearHomeo : SpaceTime × SpaceTime ≃ₜ SpaceTime × SpaceTime where
  toFun p := (p.2, p.1 - p.2)
  invFun q := (q.1 + q.2, q.1)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  continuous_toFun := continuous_snd.prodMk (continuous_fst.sub continuous_snd)
  continuous_invFun := (continuous_fst.add continuous_snd).prodMk continuous_fst

private theorem measurePreserving_convShearHomeo :
    MeasurePreserving convShearHomeo (volume.prod volume) (volume.prod volume) := by
  classical
  refine ⟨convShearHomeo.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply convShearHomeo.measurable hs,
    ← lintegral_indicator_one (convShearHomeo.measurable hs),
    lintegral_prod_symm _ (measurable_one.indicator (convShearHomeo.measurable hs)).aemeasurable]
  have hinner : ∀ y : SpaceTime,
      (∫⁻ x : SpaceTime,
        (convShearHomeo ⁻¹' s).indicator (1 : SpaceTime × SpaceTime → ℝ≥0∞) (x, y)) =
        ∫⁻ z : SpaceTime, s.indicator (1 : SpaceTime × SpaceTime → ℝ≥0∞) (y, z) := by
    intro y
    have hfun : (fun x : SpaceTime ↦
        (convShearHomeo ⁻¹' s).indicator (1 : SpaceTime × SpaceTime → ℝ≥0∞) (x, y)) =
        fun x : SpaceTime ↦
          (fun z : SpaceTime ↦ s.indicator (1 : SpaceTime × SpaceTime → ℝ≥0∞) (y, z)) (x - y) := by
      funext x; simp [Set.indicator_apply, convShearHomeo]
    rw [hfun]
    let g : SpaceTime → ℝ≥0∞ :=
      fun z : SpaceTime ↦ s.indicator (1 : SpaceTime × SpaceTime → ℝ≥0∞) (y, z)
    have hg_meas : Measurable g :=
      measurable_one.indicator (hs.preimage (measurable_const.prodMk measurable_id))
    change (∫⁻ x : SpaceTime, g (x - y)) = ∫⁻ z : SpaceTime, g z
    rw [Measure.volume_eq_prod,
      lintegral_prod (fun x : ℝ × EuclideanSpace ℝ (Fin 3) ↦ g (x - y))
        (hg_meas.comp (measurable_id.sub measurable_const)).aemeasurable,
      lintegral_prod g hg_meas.aemeasurable]
    have hinner2 : ∀ t : ℝ,
        (∫⁻ u : EuclideanSpace ℝ (Fin 3), g ((t, u) - y)) =
          ∫⁻ u : EuclideanSpace ℝ (Fin 3), g (t - y.1, u) := fun t ↦
      lintegral_sub_right_eq_self (fun u ↦ g (t - y.1, u)) y.2
    simp_rw [hinner2]
    exact lintegral_sub_right_eq_self (fun t ↦ ∫⁻ u : EuclideanSpace ℝ (Fin 3), g (t, u)) y.1
  simp_rw [hinner]
  rw [← lintegral_prod _ (measurable_one.indicator hs).aemeasurable, lintegral_indicator_one hs]

private theorem integrable_prod_sta_mul {u v : SpaceTime → STA}
    (hu : Integrable u) (hv : Integrable v) :
    Integrable (fun q : SpaceTime × SpaceTime ↦ u q.1 * v q.2) (volume.prod volume) := by
  refine ((hu.norm.mul_prod hv.norm).const_mul staMulBound).mono' ?_
    (Filter.Eventually.of_forall fun q ↦ ?_)
  · exact (hu.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
      (hv.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  · simpa [mul_assoc] using sta_norm_mul_le (u q.1) (v q.2)

private theorem integrable_stConv {u v : SpaceTime → STA} (hu : Integrable u) (hv : Integrable v) :
    Integrable (stConv u v) := by
  have hint_prod : Integrable (fun p : SpaceTime × SpaceTime ↦ u p.2 * v (p.1 - p.2))
      (volume.prod volume) :=
    measurePreserving_convShearHomeo.integrable_comp_of_integrable (integrable_prod_sta_mul hu hv)
  have h_eq : stConv u v = fun x : SpaceTime ↦ ∫ y : SpaceTime, u y * v (x - y) :=
    funext (stConv_apply u v)
  rw [h_eq]
  exact hint_prod.integral_prod_left

private theorem integrable_reflectST (φ₁ φ₂ : Fin 2) {h : SpaceTime → STA} (hh : Integrable h) :
    Integrable (reflectST φ₁ φ₂ h) := by
  have hs₁ : (if φ₁ = 0 then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
  have hs₂ : (if φ₂ = 0 then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
  have h_eq : reflectST φ₁ φ₂ h = fun x : SpaceTime ↦ h (spaceTimeSignHomeo hs₁ hs₂ x) := by
    funext x; rw [reflectST_apply]; congr 1
    ext <;> simp [spaceTimeSignHomeo]
  rw [h_eq]
  exact (measurePreserving_spaceTime_sign hs₁ hs₂).integrable_comp_of_integrable hh

private theorem integrable_eightTermSplitConv {a b : SpaceTime → STA}
    (ha : Integrable a) (hb : Integrable b) :
    Integrable (eightTermSplitConv a b) := by
  have haP := splitPlus.toContinuousLinearMap.integrable_comp ha
  have haM := splitMinus.toContinuousLinearMap.integrable_comp ha
  have hbP := splitPlus.toContinuousLinearMap.integrable_comp hb
  have hbM := splitMinus.toContinuousLinearMap.integrable_comp hb
  have hrefl : ∀ g : SpaceTime → STA, Integrable g →
      Integrable (fun x : SpaceTime ↦ g (x.1, -x.2)) := by
    intro g hg
    have heq : (fun x : SpaceTime ↦ g (x.1, -x.2)) =
        fun x : SpaceTime ↦ g (spaceTimeSignHomeo (s₁ := 1) (s₂ := -1)
          (by norm_num) (by norm_num) x) := by
      funext x; rw [spaceTimeSignHomeo_apply]; simp
    rw [heq]
    exact (measurePreserving_spaceTime_sign (by norm_num)
      (by norm_num)).integrable_comp_of_integrable hg
  have h1 := splitPlus.toContinuousLinearMap.integrable_comp (integrable_stConv haP hbP)
  have h2 := splitMinus.toContinuousLinearMap.integrable_comp
    (hrefl _ (integrable_stConv haP (integrable_reflectST 1 1 hbP)))
  have h3 := splitPlus.toContinuousLinearMap.integrable_comp
    (integrable_stConv haP (integrable_reflectST 1 0 hbM))
  have h4 := splitMinus.toContinuousLinearMap.integrable_comp
    (hrefl _ (integrable_stConv haP (integrable_reflectST 0 1 hbM)))
  have h5 := splitPlus.toContinuousLinearMap.integrable_comp
    (hrefl _ (integrable_stConv haM (integrable_reflectST 0 1 hbP)))
  have h6 := splitMinus.toContinuousLinearMap.integrable_comp
    (integrable_stConv haM (integrable_reflectST 1 0 hbP))
  have h7 := splitPlus.toContinuousLinearMap.integrable_comp
    (hrefl _ (integrable_stConv haM (integrable_reflectST 1 1 hbM)))
  have h8 := splitMinus.toContinuousLinearMap.integrable_comp (integrable_stConv haM hbM)
  have heq : eightTermSplitConv a b = fun x : SpaceTime ↦
      splitPlus (stConv (fun y ↦ splitPlus (a y)) (fun z ↦ splitPlus (b z)) x) +
        splitMinus (stConv (fun y ↦ splitPlus (a y))
          (reflectST 1 1 (fun z ↦ splitPlus (b z))) (x.1, -x.2)) +
        splitPlus (stConv (fun y ↦ splitPlus (a y))
          (reflectST 1 0 (fun z ↦ splitMinus (b z))) x) +
        splitMinus (stConv (fun y ↦ splitPlus (a y))
          (reflectST 0 1 (fun z ↦ splitMinus (b z))) (x.1, -x.2)) +
        splitPlus (stConv (fun y ↦ splitMinus (a y))
          (reflectST 0 1 (fun z ↦ splitPlus (b z))) (x.1, -x.2)) +
        splitMinus (stConv (fun y ↦ splitMinus (a y))
          (reflectST 1 0 (fun z ↦ splitPlus (b z))) x) +
        splitPlus (stConv (fun y ↦ splitMinus (a y))
          (reflectST 1 1 (fun z ↦ splitMinus (b z))) (x.1, -x.2)) +
        splitMinus (stConv (fun y ↦ splitMinus (a y)) (fun z ↦ splitMinus (b z)) x) :=
    funext (eightTermSplitConv_apply a b)
  rw [heq]
  exact ((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8

/-! ### Section 1: Theorem `\ref{thm4.1}` (Mustard Convolution 8-Term Decomposition) -/

private theorem sft_splitPlus_stConv_refl {u v : SpaceTime → STA}
    (hu : Integrable u) (hv : Integrable v) {s : ℝ} (hs : s ^ 2 = 1) (w : SpaceTime) :
    sft (fun x ↦ splitPlus (stConv u v (x.1, s • x.2))) w =
      ∫ y : SpaceTime, ∫ z : SpaceTime,
        expEt (-w.1 * (y.1 + z.1) + s * ⟪y.2 + z.2, w.2⟫) * splitPlus (u y * v z) := by
  have hmp_s := measurePreserving_spaceTime_sign (s₁ := 1) (s₂ := s) (by norm_num) hs
  have hsc : (fun x : SpaceTime ↦ expEt (-w.1 * x.1) *
      splitPlus (stConv u v (x.1, s • x.2)) * expI3 (-⟪x.2, w.2⟫)) =
      fun x : SpaceTime ↦
        (fun x' : SpaceTime ↦ expEt (-w.1 * x'.1) *
          splitPlus (stConv u v x') * expI3 (-⟪s • x'.2, w.2⟫))
          (spaceTimeSignHomeo (s₁ := 1) (s₂ := s) (by norm_num) hs x) := by
    funext x; rw [spaceTimeSignHomeo_apply]; dsimp only
    rw [one_smul, smul_smul, ← sq, hs, one_smul]
  rw [sft_apply, hsc,
    hmp_s.integral_comp
      (g := fun x' : SpaceTime ↦
        expEt (-w.1 * x'.1) * splitPlus (stConv u v x') * expI3 (-⟪s • x'.2, w.2⟫))
      (spaceTimeSignHomeo (s₁ := 1) (s₂ := s) (by norm_num) hs).measurableEmbedding]
  have hshear : Integrable (fun p : SpaceTime × SpaceTime ↦ u p.2 * v (p.1 - p.2))
      (volume.prod volume) :=
    measurePreserving_convShearHomeo.integrable_comp_of_integrable (integrable_prod_sta_mul hu hv)
  have hinner_ae : ∀ᵐ x : SpaceTime ∂volume,
      expEt (-w.1 * x.1) * splitPlus (stConv u v x) * expI3 (-⟪s • x.2, w.2⟫) =
        ∫ y : SpaceTime,
          expEt (-w.1 * x.1 + s * ⟪x.2, w.2⟫) * splitPlus (u y * v (x - y)) := by
    filter_upwards [hshear.prod_right_ae] with x hint_y
    rw [stConv_apply, splitPlus_integral_comm volume _ hint_y, mul_assoc,
      ← integral_mul_expI3 (-⟪s • x.2, w.2⟫) volume,
      ← integral_expEt_mul (-w.1 * x.1) volume]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hshift := expEt_mul_splitPlus_mul_expI3 (-w.1 * x.1) (-⟪s • x.2, w.2⟫)
      (u y * v (x - y))
    rw [← mul_assoc, hshift.1.trans hshift.2, real_inner_smul_left]; congr 2; ring
  rw [integral_congr_ae hinner_ae]
  let Ψ : SpaceTime × SpaceTime → STA := fun q ↦
    expEt (-w.1 * (q.1.1 + q.2.1) + s * ⟪q.1.2 + q.2.2, w.2⟫) * splitPlus (u q.1 * v q.2)
  have hΨ_int : Integrable Ψ (volume.prod volume) := by
    refine ((integrable_prod_sta_mul hu hv).norm).mono' ?_
      (Filter.Eventually.of_forall fun q ↦ ?_)
    · exact (continuous_expEt.comp (by fun_prop)).aestronglyMeasurable.mul
        ((LinearMap.toContinuousLinearMap splitPlus).continuous.comp_aestronglyMeasurable
          (integrable_prod_sta_mul hu hv).aestronglyMeasurable)
    · rw [norm_expEt_mul]; exact norm_splitPlus_le _
  have hΨ_shear : Integrable (fun p : SpaceTime × SpaceTime ↦ Ψ (convShearHomeo p))
      (volume.prod volume) :=
    measurePreserving_convShearHomeo.integrable_comp_of_integrable hΨ_int
  have hrew : (fun p : SpaceTime × SpaceTime ↦ Ψ (convShearHomeo p)) =
      fun p : SpaceTime × SpaceTime ↦
        expEt (-w.1 * p.1.1 + s * ⟪p.1.2, w.2⟫) * splitPlus (u p.2 * v (p.1 - p.2)) := by
    funext p; simp [Ψ, convShearHomeo, add_sub_cancel]
  have hrew_curried :
      (fun x : SpaceTime ↦ ∫ y : SpaceTime,
        expEt (-w.1 * x.1 + s * ⟪x.2, w.2⟫) * splitPlus (u y * v (x - y))) =
      fun x : SpaceTime ↦ ∫ y : SpaceTime, Ψ (convShearHomeo (x, y)) := by
    funext x; congr 1; funext y; exact (congr_fun hrew (x, y)).symm
  rw [hrew_curried,
    ← integral_prod (fun p : SpaceTime × SpaceTime ↦ Ψ (convShearHomeo p)) hΨ_shear,
    measurePreserving_convShearHomeo.integral_comp (g := Ψ) convShearHomeo.measurableEmbedding,
    integral_prod _ hΨ_int]

private theorem sft_splitMinus_stConv_refl {u v : SpaceTime → STA}
    (hu : Integrable u) (hv : Integrable v) {s : ℝ} (hs : s ^ 2 = 1) (w : SpaceTime) :
    sft (fun x ↦ splitMinus (stConv u v (x.1, s • x.2))) w =
      ∫ y : SpaceTime, ∫ z : SpaceTime,
        expEt (-w.1 * (y.1 + z.1) - s * ⟪y.2 + z.2, w.2⟫) * splitMinus (u y * v z) := by
  have hmp_s := measurePreserving_spaceTime_sign (s₁ := 1) (s₂ := s) (by norm_num) hs
  have hsc : (fun x : SpaceTime ↦ expEt (-w.1 * x.1) *
      splitMinus (stConv u v (x.1, s • x.2)) * expI3 (-⟪x.2, w.2⟫)) =
      fun x : SpaceTime ↦
        (fun x' : SpaceTime ↦ expEt (-w.1 * x'.1) *
          splitMinus (stConv u v x') * expI3 (-⟪s • x'.2, w.2⟫))
          (spaceTimeSignHomeo (s₁ := 1) (s₂ := s) (by norm_num) hs x) := by
    funext x; rw [spaceTimeSignHomeo_apply]; dsimp only
    rw [one_smul, smul_smul, ← sq, hs, one_smul]
  rw [sft_apply, hsc,
    hmp_s.integral_comp
      (g := fun x' : SpaceTime ↦
        expEt (-w.1 * x'.1) * splitMinus (stConv u v x') * expI3 (-⟪s • x'.2, w.2⟫))
      (spaceTimeSignHomeo (s₁ := 1) (s₂ := s) (by norm_num) hs).measurableEmbedding]
  have hshear : Integrable (fun p : SpaceTime × SpaceTime ↦ u p.2 * v (p.1 - p.2))
      (volume.prod volume) :=
    measurePreserving_convShearHomeo.integrable_comp_of_integrable (integrable_prod_sta_mul hu hv)
  have hinner_ae : ∀ᵐ x : SpaceTime ∂volume,
      expEt (-w.1 * x.1) * splitMinus (stConv u v x) * expI3 (-⟪s • x.2, w.2⟫) =
        ∫ y : SpaceTime,
          expEt (-w.1 * x.1 - s * ⟪x.2, w.2⟫) * splitMinus (u y * v (x - y)) := by
    filter_upwards [hshear.prod_right_ae] with x hint_y
    rw [stConv_apply, splitMinus_integral_comm volume _ hint_y, mul_assoc,
      ← integral_mul_expI3 (-⟪s • x.2, w.2⟫) volume,
      ← integral_expEt_mul (-w.1 * x.1) volume]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hshift := expEt_mul_splitMinus_mul_expI3 (-w.1 * x.1) (-⟪s • x.2, w.2⟫)
      (u y * v (x - y))
    rw [← mul_assoc, hshift.1.trans hshift.2, real_inner_smul_left]; congr 2
  rw [integral_congr_ae hinner_ae]
  let Ψ : SpaceTime × SpaceTime → STA := fun q ↦
    expEt (-w.1 * (q.1.1 + q.2.1) - s * ⟪q.1.2 + q.2.2, w.2⟫) * splitMinus (u q.1 * v q.2)
  have hΨ_int : Integrable Ψ (volume.prod volume) := by
    refine ((integrable_prod_sta_mul hu hv).norm).mono' ?_
      (Filter.Eventually.of_forall fun q ↦ ?_)
    · exact (continuous_expEt.comp (by fun_prop)).aestronglyMeasurable.mul
        ((LinearMap.toContinuousLinearMap splitMinus).continuous.comp_aestronglyMeasurable
          (integrable_prod_sta_mul hu hv).aestronglyMeasurable)
    · rw [norm_expEt_mul]; exact norm_splitMinus_le _
  have hΨ_shear : Integrable (fun p : SpaceTime × SpaceTime ↦ Ψ (convShearHomeo p))
      (volume.prod volume) :=
    measurePreserving_convShearHomeo.integrable_comp_of_integrable hΨ_int
  have hrew : (fun p : SpaceTime × SpaceTime ↦ Ψ (convShearHomeo p)) =
      fun p : SpaceTime × SpaceTime ↦
        expEt (-w.1 * p.1.1 - s * ⟪p.1.2, w.2⟫) * splitMinus (u p.2 * v (p.1 - p.2)) := by
    funext p; simp [Ψ, convShearHomeo, add_sub_cancel]
  have hrew_curried :
      (fun x : SpaceTime ↦ ∫ y : SpaceTime,
        expEt (-w.1 * x.1 - s * ⟪x.2, w.2⟫) * splitMinus (u y * v (x - y))) =
      fun x : SpaceTime ↦ ∫ y : SpaceTime, Ψ (convShearHomeo (x, y)) := by
    funext x; congr 1; funext y; exact (congr_fun hrew (x, y)).symm
  rw [hrew_curried,
    ← integral_prod (fun p : SpaceTime × SpaceTime ↦ Ψ (convShearHomeo p)) hΨ_shear,
    measurePreserving_convShearHomeo.integral_comp (g := Ψ) convShearHomeo.measurableEmbedding,
    integral_prod _ hΨ_int]

private theorem integral_prod_factor_sta {F G : SpaceTime → STA}
    (hF : Integrable F) (hG : Integrable G) :
    (∫ y : SpaceTime, ∫ z : SpaceTime, F y * G z) =
      (∫ y : SpaceTime, F y) * (∫ z : SpaceTime, G z) := by
  have hinner : ∀ y : SpaceTime, (∫ z : SpaceTime, F y * G z) = F y * ∫ z : SpaceTime, G z :=
    fun y ↦ (mulLeftSTACLM (F y)).integral_comp_comm hG
  simp_rw [hinner]
  exact (mulRightSTACLM (∫ z : SpaceTime, G z)).integral_comp_comm hF

private theorem sft_signed_conv_pair {u v : SpaceTime → STA}
    (hu : Integrable u) (hv : Integrable v) {s₁ s₂ : ℝ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1)
    (w : SpaceTime) :
    sft (fun x ↦ splitPlus (stConv u (fun z ↦ v (s₂ • z.1, s₁ • z.2))
        (x.1, s₁ • x.2))) w +
      sft (fun x ↦ splitMinus (stConv u (fun z ↦ v ((-s₂) • z.1, (-s₁) • z.2))
        (x.1, (-s₁) • x.2))) w =
      (∫ y : SpaceTime, expEt (-w.1 * y.1 + s₁ * ⟪y.2, w.2⟫) * u y) *
        (∫ z : SpaceTime, v z * expI3 (s₂ * w.1 * z.1 - ⟪z.2, w.2⟫)) := by
  have hns1 : (-s₁) ^ 2 = 1 := by
    calc (-s₁) ^ 2 = s₁ ^ 2 := by ring
      _ = 1 := hs₁
  have hns2 : (-s₂) ^ 2 = 1 := by
    calc (-s₂) ^ 2 = s₂ ^ 2 := by ring
      _ = 1 := hs₂
  have hv₁ : Integrable (fun z : SpaceTime ↦ v (s₂ • z.1, s₁ • z.2)) := by
    have heq : (fun z : SpaceTime ↦ v (s₂ • z.1, s₁ • z.2)) =
        fun z : SpaceTime ↦ v (spaceTimeSignHomeo hs₂ hs₁ z) := by
      funext z; rw [spaceTimeSignHomeo_apply]
    rw [heq]
    exact (measurePreserving_spaceTime_sign hs₂ hs₁).integrable_comp_of_integrable hv
  have hv₂ : Integrable (fun z : SpaceTime ↦ v ((-s₂) • z.1, (-s₁) • z.2)) := by
    have heq : (fun z : SpaceTime ↦ v ((-s₂) • z.1, (-s₁) • z.2)) =
        fun z : SpaceTime ↦ v (spaceTimeSignHomeo hns2 hns1 z) := by
      funext z; rw [spaceTimeSignHomeo_apply]
    rw [heq]
    exact (measurePreserving_spaceTime_sign hns2 hns1).integrable_comp_of_integrable hv
  rw [sft_splitPlus_stConv_refl hu hv₁ hs₁ w, sft_splitMinus_stConv_refl hu hv₂ hns1 w]
  have hmp₁ := measurePreserving_spaceTime_sign (s₁ := s₂) (s₂ := s₁) hs₂ hs₁
  have hmp₂ := measurePreserving_spaceTime_sign (s₁ := -s₂) (s₂ := -s₁) hns2 hns1
  have hrew₁ : ∀ y : SpaceTime,
      (∫ z : SpaceTime,
        expEt (-w.1 * (y.1 + z.1) + s₁ * ⟪y.2 + z.2, w.2⟫) *
          splitPlus (u y * v (s₂ • z.1, s₁ • z.2))) =
      ∫ z : SpaceTime,
        expEt (-w.1 * (y.1 + s₂ * z.1) + s₁ * ⟪y.2, w.2⟫ + ⟪z.2, w.2⟫) *
          splitPlus (u y * v z) := by
    intro y
    have hsub : (fun z : SpaceTime ↦
        expEt (-w.1 * (y.1 + z.1) + s₁ * ⟪y.2 + z.2, w.2⟫) *
          splitPlus (u y * v (s₂ • z.1, s₁ • z.2))) =
        fun z : SpaceTime ↦
          (fun z' : SpaceTime ↦
            expEt (-w.1 * (y.1 + s₂ * z'.1) + s₁ * ⟪y.2, w.2⟫ + ⟪z'.2, w.2⟫) *
              splitPlus (u y * v z'))
            (spaceTimeSignHomeo hs₂ hs₁ z) := by
      funext z; rw [spaceTimeSignHomeo_apply]; dsimp only
      rw [smul_eq_mul, inner_add_left, real_inner_smul_left]; congr 2
      calc -w.1 * (y.1 + z.1) + s₁ * (⟪y.2, w.2⟫ + ⟪z.2, w.2⟫)
          = -w.1 * (y.1 + s₂ ^ 2 * z.1) + s₁ * ⟪y.2, w.2⟫ + s₁ * ⟪z.2, w.2⟫ := by
              rw [hs₂]; ring
        _ = -w.1 * (y.1 + s₂ * (s₂ * z.1)) + s₁ * ⟪y.2, w.2⟫ + s₁ * ⟪z.2, w.2⟫ := by
              ring
    rw [hsub]
    exact hmp₁.integral_comp
      (g := fun z' : SpaceTime ↦
        expEt (-w.1 * (y.1 + s₂ * z'.1) + s₁ * ⟪y.2, w.2⟫ + ⟪z'.2, w.2⟫) * splitPlus (u y * v z'))
      (spaceTimeSignHomeo hs₂ hs₁).measurableEmbedding
  have hrew₂ : ∀ y : SpaceTime,
      (∫ z : SpaceTime,
        expEt (-w.1 * (y.1 + z.1) - (-s₁) * ⟪y.2 + z.2, w.2⟫) *
          splitMinus (u y * v ((-s₂) • z.1, (-s₁) • z.2))) =
      ∫ z : SpaceTime,
        expEt (-w.1 * (y.1 - s₂ * z.1) + s₁ * ⟪y.2, w.2⟫ - ⟪z.2, w.2⟫) *
          splitMinus (u y * v z) := by
    intro y
    have hsub : (fun z : SpaceTime ↦
        expEt (-w.1 * (y.1 + z.1) - (-s₁) * ⟪y.2 + z.2, w.2⟫) *
          splitMinus (u y * v ((-s₂) • z.1, (-s₁) • z.2))) =
        fun z : SpaceTime ↦
          (fun z' : SpaceTime ↦
            expEt (-w.1 * (y.1 - s₂ * z'.1) + s₁ * ⟪y.2, w.2⟫ - ⟪z'.2, w.2⟫) *
              splitMinus (u y * v z'))
            (spaceTimeSignHomeo hns2 hns1 z) := by
      funext z; rw [spaceTimeSignHomeo_apply]; dsimp only
      rw [smul_eq_mul, inner_add_left, real_inner_smul_left]; congr 2
      calc -w.1 * (y.1 + z.1) - -s₁ * (⟪y.2, w.2⟫ + ⟪z.2, w.2⟫)
          = -w.1 * (y.1 + s₂ ^ 2 * z.1) + s₁ * ⟪y.2, w.2⟫ + s₁ * ⟪z.2, w.2⟫ := by
              rw [hs₂]; ring
        _ = -w.1 * (y.1 - s₂ * (-s₂ * z.1)) + s₁ * ⟪y.2, w.2⟫ - (-s₁ * ⟪z.2, w.2⟫) := by
              ring
    rw [hsub]
    exact hmp₂.integral_comp
      (g := fun z' : SpaceTime ↦
        expEt (-w.1 * (y.1 - s₂ * z'.1) + s₁ * ⟪y.2, w.2⟫ - ⟪z'.2, w.2⟫) * splitMinus (u y * v z'))
      (spaceTimeSignHomeo hns2 hns1).measurableEmbedding
  simp_rw [hrew₁, hrew₂]
  let Ψ₁ : SpaceTime × SpaceTime → STA := fun q ↦
    expEt (-w.1 * (q.1.1 + s₂ * q.2.1) + s₁ * ⟪q.1.2, w.2⟫ + ⟪q.2.2, w.2⟫) *
      splitPlus (u q.1 * v q.2)
  let Ψ₂ : SpaceTime × SpaceTime → STA := fun q ↦
    expEt (-w.1 * (q.1.1 - s₂ * q.2.1) + s₁ * ⟪q.1.2, w.2⟫ - ⟪q.2.2, w.2⟫) *
      splitMinus (u q.1 * v q.2)
  have hΨ₁ : Integrable Ψ₁ (volume.prod volume) := by
    refine ((integrable_prod_sta_mul hu hv).norm).mono' ?_
      (Filter.Eventually.of_forall fun q ↦ ?_)
    · exact (continuous_expEt.comp (by fun_prop)).aestronglyMeasurable.mul
        ((LinearMap.toContinuousLinearMap splitPlus).continuous.comp_aestronglyMeasurable
          (integrable_prod_sta_mul hu hv).aestronglyMeasurable)
    · rw [norm_expEt_mul]; exact norm_splitPlus_le _
  have hΨ₂ : Integrable Ψ₂ (volume.prod volume) := by
    refine ((integrable_prod_sta_mul hu hv).norm).mono' ?_
      (Filter.Eventually.of_forall fun q ↦ ?_)
    · exact (continuous_expEt.comp (by fun_prop)).aestronglyMeasurable.mul
        ((LinearMap.toContinuousLinearMap splitMinus).continuous.comp_aestronglyMeasurable
          (integrable_prod_sta_mul hu hv).aestronglyMeasurable)
    · rw [norm_expEt_mul]; exact norm_splitMinus_le _
  rw [← integral_add hΨ₁.integral_prod_left hΨ₂.integral_prod_left]
  have hsum : ∀ y : SpaceTime,
      (∫ z : SpaceTime, Ψ₁ (y, z)) + (∫ z : SpaceTime, Ψ₂ (y, z)) =
        ∫ z : SpaceTime,
          (expEt (-w.1 * y.1 + s₁ * ⟪y.2, w.2⟫) * u y) *
            (v z * expI3 (s₂ * w.1 * z.1 - ⟪z.2, w.2⟫)) := by
    intro y
    have hy1 : Integrable (fun z : SpaceTime ↦ Ψ₁ (y, z)) := by
      refine (hv.norm.const_mul (staMulBound * ‖u y‖)).mono' ?_
        (Filter.Eventually.of_forall fun z ↦ ?_)
      · exact (continuous_expEt.comp (by fun_prop)).aestronglyMeasurable.mul
          ((LinearMap.toContinuousLinearMap splitPlus).continuous.comp_aestronglyMeasurable
            ((mulLeftSTACLM (u y)).integrable_comp hv).aestronglyMeasurable)
      · dsimp only [Ψ₁]; rw [norm_expEt_mul]
        exact (norm_splitPlus_le _).trans (sta_norm_mul_le _ _)
    have hy2 : Integrable (fun z : SpaceTime ↦ Ψ₂ (y, z)) := by
      refine (hv.norm.const_mul (staMulBound * ‖u y‖)).mono' ?_
        (Filter.Eventually.of_forall fun z ↦ ?_)
      · exact (continuous_expEt.comp (by fun_prop)).aestronglyMeasurable.mul
          ((LinearMap.toContinuousLinearMap splitMinus).continuous.comp_aestronglyMeasurable
            ((mulLeftSTACLM (u y)).integrable_comp hv).aestronglyMeasurable)
      · dsimp only [Ψ₂]; rw [norm_expEt_mul]
        exact (norm_splitMinus_le _).trans (sta_norm_mul_le _ _)
    rw [← integral_add hy1 hy2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Ψ₁, Ψ₂]
    have hp := expEt_mul_splitPlus_mul_expI3 (-w.1 * y.1 + s₁ * ⟪y.2, w.2⟫)
      (s₂ * w.1 * z.1 - ⟪z.2, w.2⟫) (u y * v z)
    have hm := expEt_mul_splitMinus_mul_expI3 (-w.1 * y.1 + s₁ * ⟪y.2, w.2⟫)
      (s₂ * w.1 * z.1 - ⟪z.2, w.2⟫) (u y * v z)
    have hp' : expEt (-w.1 * (y.1 + s₂ * z.1) + s₁ * ⟪y.2, w.2⟫ + ⟪z.2, w.2⟫) *
        splitPlus (u y * v z) =
        expEt (-w.1 * y.1 + s₁ * ⟪y.2, w.2⟫) * splitPlus (u y * v z) *
          expI3 (s₂ * w.1 * z.1 - ⟪z.2, w.2⟫) := by rw [hp.1.trans hp.2]; congr 2; ring
    have hm' : expEt (-w.1 * (y.1 - s₂ * z.1) + s₁ * ⟪y.2, w.2⟫ - ⟪z.2, w.2⟫) *
        splitMinus (u y * v z) =
        expEt (-w.1 * y.1 + s₁ * ⟪y.2, w.2⟫) * splitMinus (u y * v z) *
          expI3 (s₂ * w.1 * z.1 - ⟪z.2, w.2⟫) := by rw [hm.1.trans hm.2]; congr 2; ring
    rw [hp', hm', ← add_mul, ← mul_add, splitPlus_add_splitMinus]
    simp only [mul_assoc]
  simp_rw [hsum]
  have hF_int : Integrable (fun y : SpaceTime ↦ expEt (-w.1 * y.1 + s₁ * ⟪y.2, w.2⟫) * u y) := by
    refine hu.norm.mono' ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
    · exact ((continuous_expEt.comp (by fun_prop)).aestronglyMeasurable).mul hu.aestronglyMeasurable
    · exact le_of_eq (norm_expEt_mul _ _)
  have hG_int : Integrable (fun z : SpaceTime ↦ v z * expI3 (s₂ * w.1 * z.1 - ⟪z.2, w.2⟫)) := by
    refine hv.norm.mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
    · exact hv.aestronglyMeasurable.mul ((continuous_expI3.comp (by fun_prop)).aestronglyMeasurable)
    · exact le_of_eq (norm_mul_expI3 _ _)
  exact integral_prod_factor_sta hF_int hG_int

private theorem sft_eightTermSplitConv {a b : SpaceTime → STA}
    (ha : Integrable a) (hb : Integrable b) (w : SpaceTime) :
    sft (eightTermSplitConv a b) w = sft a w * sft b w := by
  let aP : SpaceTime → STA := fun y ↦ splitPlus (a y)
  let aM : SpaceTime → STA := fun y ↦ splitMinus (a y)
  let bP : SpaceTime → STA := fun z ↦ splitPlus (b z)
  let bM : SpaceTime → STA := fun z ↦ splitMinus (b z)
  have haP : Integrable aP := by
    simpa only [aP, LinearMap.coe_toContinuousLinearMap'] using
      splitPlus.toContinuousLinearMap.integrable_comp ha
  have haM : Integrable aM := by
    simpa only [aM, LinearMap.coe_toContinuousLinearMap'] using
      splitMinus.toContinuousLinearMap.integrable_comp ha
  have hbP : Integrable bP := by
    simpa only [bP, LinearMap.coe_toContinuousLinearMap'] using
      splitPlus.toContinuousLinearMap.integrable_comp hb
  have hbM : Integrable bM := by
    simpa only [bM, LinearMap.coe_toContinuousLinearMap'] using
      splitMinus.toContinuousLinearMap.integrable_comp hb
  have hrefl : ∀ g : SpaceTime → STA, Integrable g →
      Integrable (fun x : SpaceTime ↦ g (x.1, -x.2)) := by
    intro g hg
    have heq : (fun x : SpaceTime ↦ g (x.1, -x.2)) =
        fun x : SpaceTime ↦ g (spaceTimeSignHomeo (s₁ := 1) (s₂ := -1)
          (by norm_num) (by norm_num) x) := by
      funext x; rw [spaceTimeSignHomeo_apply]; simp
    rw [heq]
    exact (measurePreserving_spaceTime_sign (by norm_num)
      (by norm_num)).integrable_comp_of_integrable hg
  have h1 : Integrable (fun x : SpaceTime ↦ splitPlus (stConv aP bP x)) := by
    simpa only [LinearMap.coe_toContinuousLinearMap'] using
      splitPlus.toContinuousLinearMap.integrable_comp (integrable_stConv haP hbP)
  have h2 : Integrable (fun x : SpaceTime ↦
      splitMinus (stConv aP (reflectST 1 1 bP) (x.1, -x.2))) := by
    simpa only [LinearMap.coe_toContinuousLinearMap'] using
      splitMinus.toContinuousLinearMap.integrable_comp
        (hrefl _ (integrable_stConv haP (integrable_reflectST 1 1 hbP)))
  have h3 : Integrable (fun x : SpaceTime ↦ splitPlus (stConv aP (reflectST 1 0 bM) x)) := by
    simpa only [LinearMap.coe_toContinuousLinearMap'] using
      splitPlus.toContinuousLinearMap.integrable_comp
        (integrable_stConv haP (integrable_reflectST 1 0 hbM))
  have h4 : Integrable (fun x : SpaceTime ↦
      splitMinus (stConv aP (reflectST 0 1 bM) (x.1, -x.2))) := by
    simpa only [LinearMap.coe_toContinuousLinearMap'] using
      splitMinus.toContinuousLinearMap.integrable_comp
        (hrefl _ (integrable_stConv haP (integrable_reflectST 0 1 hbM)))
  have h5 : Integrable (fun x : SpaceTime ↦
      splitPlus (stConv aM (reflectST 0 1 bP) (x.1, -x.2))) := by
    simpa only [LinearMap.coe_toContinuousLinearMap'] using
      splitPlus.toContinuousLinearMap.integrable_comp
        (hrefl _ (integrable_stConv haM (integrable_reflectST 0 1 hbP)))
  have h6 : Integrable (fun x : SpaceTime ↦ splitMinus (stConv aM (reflectST 1 0 bP) x)) := by
    simpa only [LinearMap.coe_toContinuousLinearMap'] using
      splitMinus.toContinuousLinearMap.integrable_comp
        (integrable_stConv haM (integrable_reflectST 1 0 hbP))
  have h7 : Integrable (fun x : SpaceTime ↦
      splitPlus (stConv aM (reflectST 1 1 bM) (x.1, -x.2))) := by
    simpa only [LinearMap.coe_toContinuousLinearMap'] using
      splitPlus.toContinuousLinearMap.integrable_comp
        (hrefl _ (integrable_stConv haM (integrable_reflectST 1 1 hbM)))
  have h8 : Integrable (fun x : SpaceTime ↦ splitMinus (stConv aM bM x)) := by
    simpa only [LinearMap.coe_toContinuousLinearMap'] using
      splitMinus.toContinuousLinearMap.integrable_comp (integrable_stConv haM hbM)
  have hsft_add : ∀ f₁ f₂ : SpaceTime → STA, Integrable f₁ → Integrable f₂ →
      sft (fun x ↦ f₁ x + f₂ x) w = sft f₁ w + sft f₂ w := by
    intro f₁ f₂ hf₁ hf₂
    have hi₁ :
        Integrable (fun x : SpaceTime ↦ expEt (-w.1 * x.1) * f₁ x * expI3 (-⟪x.2, w.2⟫)) := by
      refine hf₁.norm.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
      · exact (((continuous_expEt.comp (by fun_prop)).aestronglyMeasurable).mul
          hf₁.aestronglyMeasurable).mul ((continuous_expI3.comp (by fun_prop)).aestronglyMeasurable)
      · exact le_of_eq (norm_expEt_mul_mul_expI3 _ _ _)
    have hi₂ :
        Integrable (fun x : SpaceTime ↦ expEt (-w.1 * x.1) * f₂ x * expI3 (-⟪x.2, w.2⟫)) := by
      refine hf₂.norm.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
      · exact (((continuous_expEt.comp (by fun_prop)).aestronglyMeasurable).mul
          hf₂.aestronglyMeasurable).mul ((continuous_expI3.comp (by fun_prop)).aestronglyMeasurable)
      · exact le_of_eq (norm_expEt_mul_mul_expI3 _ _ _)
    rw [sft_apply, sft_apply, sft_apply, ← integral_add hi₁ hi₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    noncomm_ring
  have h8_eq : eightTermSplitConv a b = fun x : SpaceTime ↦
      splitPlus (stConv aP bP x) +
        splitMinus (stConv aP (reflectST 1 1 bP) (x.1, -x.2)) +
        splitPlus (stConv aP (reflectST 1 0 bM) x) +
        splitMinus (stConv aP (reflectST 0 1 bM) (x.1, -x.2)) +
        splitPlus (stConv aM (reflectST 0 1 bP) (x.1, -x.2)) +
        splitMinus (stConv aM (reflectST 1 0 bP) x) +
        splitPlus (stConv aM (reflectST 1 1 bM) (x.1, -x.2)) +
        splitMinus (stConv aM bM x) := funext (eightTermSplitConv_apply a b)
  have h12 : Integrable (fun x : SpaceTime ↦
      splitPlus (stConv aP bP x) + splitMinus (stConv aP (reflectST 1 1 bP) (x.1, -x.2))) :=
    h1.add h2
  have h123 : Integrable (fun x : SpaceTime ↦
      splitPlus (stConv aP bP x) + splitMinus (stConv aP (reflectST 1 1 bP) (x.1, -x.2)) +
        splitPlus (stConv aP (reflectST 1 0 bM) x)) := h12.add h3
  have h1234 : Integrable (fun x : SpaceTime ↦
      splitPlus (stConv aP bP x) + splitMinus (stConv aP (reflectST 1 1 bP) (x.1, -x.2)) +
        splitPlus (stConv aP (reflectST 1 0 bM) x) +
        splitMinus (stConv aP (reflectST 0 1 bM) (x.1, -x.2))) := h123.add h4
  have h12345 : Integrable (fun x : SpaceTime ↦
      splitPlus (stConv aP bP x) + splitMinus (stConv aP (reflectST 1 1 bP) (x.1, -x.2)) +
        splitPlus (stConv aP (reflectST 1 0 bM) x) +
        splitMinus (stConv aP (reflectST 0 1 bM) (x.1, -x.2)) +
        splitPlus (stConv aM (reflectST 0 1 bP) (x.1, -x.2))) := h1234.add h5
  have h123456 : Integrable (fun x : SpaceTime ↦
      splitPlus (stConv aP bP x) + splitMinus (stConv aP (reflectST 1 1 bP) (x.1, -x.2)) +
        splitPlus (stConv aP (reflectST 1 0 bM) x) +
        splitMinus (stConv aP (reflectST 0 1 bM) (x.1, -x.2)) +
        splitPlus (stConv aM (reflectST 0 1 bP) (x.1, -x.2)) +
        splitMinus (stConv aM (reflectST 1 0 bP) x)) := h12345.add h6
  have h1234567 : Integrable (fun x : SpaceTime ↦
      splitPlus (stConv aP bP x) + splitMinus (stConv aP (reflectST 1 1 bP) (x.1, -x.2)) +
        splitPlus (stConv aP (reflectST 1 0 bM) x) +
        splitMinus (stConv aP (reflectST 0 1 bM) (x.1, -x.2)) +
        splitPlus (stConv aM (reflectST 0 1 bP) (x.1, -x.2)) +
        splitMinus (stConv aM (reflectST 1 0 bP) x) +
        splitPlus (stConv aM (reflectST 1 1 bM) (x.1, -x.2))) := h123456.add h7
  rw [h8_eq, hsft_add _ _ h1234567 h8, hsft_add _ _ h123456 h7, hsft_add _ _ h12345 h6,
    hsft_add _ _ h1234 h5, hsft_add _ _ h123 h4, hsft_add _ _ h12 h3, hsft_add _ _ h1 h2]
  have hp1 := sft_signed_conv_pair haP hbP (s₁ := 1) (s₂ := 1) (by norm_num) (by norm_num) w
  have hp2 := sft_signed_conv_pair haP hbM (s₁ := 1) (s₂ := -1) (by norm_num) (by norm_num) w
  have hp3 := sft_signed_conv_pair haM hbP (s₁ := -1) (s₂ := 1) (by norm_num) (by norm_num) w
  have hp4 := sft_signed_conv_pair haM hbM (s₁ := -1) (s₂ := -1) (by norm_num) (by norm_num) w
  have hnorm_refl :
      (fun x : SpaceTime ↦ splitPlus (stConv aP (fun z ↦ bP ((1 : ℝ) • z.1, (1 : ℝ) • z.2))
        (x.1, (1 : ℝ) • x.2))) = (fun x ↦ splitPlus (stConv aP bP x)) ∧
      (fun x : SpaceTime ↦ splitMinus (stConv aP (fun z ↦ bP ((-(1 : ℝ)) • z.1,
        (-(1 : ℝ)) • z.2)) (x.1, (-(1 : ℝ)) • x.2))) =
        (fun x ↦ splitMinus (stConv aP (reflectST 1 1 bP) (x.1, -x.2))) ∧
      (fun x : SpaceTime ↦ splitPlus (stConv aP (fun z ↦ bM ((-1 : ℝ) • z.1, (1 : ℝ) • z.2))
        (x.1, (1 : ℝ) • x.2))) = (fun x ↦ splitPlus (stConv aP (reflectST 1 0 bM) x)) ∧
      (fun x : SpaceTime ↦ splitMinus (stConv aP (fun z ↦ bM ((-(-1 : ℝ)) • z.1,
        (-(1 : ℝ)) • z.2)) (x.1, (-(1 : ℝ)) • x.2))) =
        (fun x ↦ splitMinus (stConv aP (reflectST 0 1 bM) (x.1, -x.2))) ∧
      (fun x : SpaceTime ↦ splitPlus (stConv aM (fun z ↦ bP ((1 : ℝ) • z.1, (-1 : ℝ) • z.2))
        (x.1, (-1 : ℝ) • x.2))) =
        (fun x ↦ splitPlus (stConv aM (reflectST 0 1 bP) (x.1, -x.2))) ∧
      (fun x : SpaceTime ↦ splitMinus (stConv aM (fun z ↦ bP ((-(1 : ℝ)) • z.1,
        (-(-1 : ℝ)) • z.2)) (x.1, (-(-1 : ℝ)) • x.2))) =
        (fun x ↦ splitMinus (stConv aM (reflectST 1 0 bP) x)) ∧
      (fun x : SpaceTime ↦ splitPlus (stConv aM (fun z ↦ bM ((-1 : ℝ) • z.1, (-1 : ℝ) • z.2))
        (x.1, (-1 : ℝ) • x.2))) =
        (fun x ↦ splitPlus (stConv aM (reflectST 1 1 bM) (x.1, -x.2))) ∧
      (fun x : SpaceTime ↦ splitMinus (stConv aM (fun z ↦ bM ((-(-1 : ℝ)) • z.1,
        (-(-1 : ℝ)) • z.2)) (x.1, (-(-1 : ℝ)) • x.2))) =
        (fun x ↦ splitMinus (stConv aM bM x)) := by
    refine ⟨funext fun x ↦ by simp,
      funext fun x ↦ by rw [stConv_apply, stConv_apply]; simp [reflectST_apply],
      funext fun x ↦ by rw [stConv_apply, stConv_apply]; simp [reflectST_apply],
      funext fun x ↦ by rw [stConv_apply, stConv_apply]; simp [reflectST_apply],
      funext fun x ↦ by rw [stConv_apply, stConv_apply]; simp [reflectST_apply],
      funext fun x ↦ by rw [stConv_apply, stConv_apply]; simp [reflectST_apply],
      funext fun x ↦ by rw [stConv_apply, stConv_apply]; simp [reflectST_apply],
      funext fun x ↦ by simp⟩
  rcases hnorm_refl with ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩
  rw [r1, r2] at hp1; rw [r3, r4] at hp2; rw [r5, r6] at hp3; rw [r7, r8] at hp4
  have h_reassoc :
      sft (fun x ↦ splitPlus (stConv aP bP x)) w +
        sft (fun x ↦ splitMinus (stConv aP (reflectST 1 1 bP) (x.1, -x.2))) w +
        sft (fun x ↦ splitPlus (stConv aP (reflectST 1 0 bM) x)) w +
        sft (fun x ↦ splitMinus (stConv aP (reflectST 0 1 bM) (x.1, -x.2))) w +
        sft (fun x ↦ splitPlus (stConv aM (reflectST 0 1 bP) (x.1, -x.2))) w +
        sft (fun x ↦ splitMinus (stConv aM (reflectST 1 0 bP) x)) w +
        sft (fun x ↦ splitPlus (stConv aM (reflectST 1 1 bM) (x.1, -x.2))) w +
        sft (fun x ↦ splitMinus (stConv aM bM x)) w =
      (sft (fun x ↦ splitPlus (stConv aP bP x)) w +
        sft (fun x ↦ splitMinus (stConv aP (reflectST 1 1 bP) (x.1, -x.2))) w) +
      (sft (fun x ↦ splitPlus (stConv aP (reflectST 1 0 bM) x)) w +
        sft (fun x ↦ splitMinus (stConv aP (reflectST 0 1 bM) (x.1, -x.2))) w) +
      (sft (fun x ↦ splitPlus (stConv aM (reflectST 0 1 bP) (x.1, -x.2))) w +
        sft (fun x ↦ splitMinus (stConv aM (reflectST 1 0 bP) x)) w) +
      (sft (fun x ↦ splitPlus (stConv aM (reflectST 1 1 bM) (x.1, -x.2))) w +
        sft (fun x ↦ splitMinus (stConv aM bM x)) w) := by abel
  rw [h_reassoc, hp1, hp2, hp3, hp4]
  have haP_sft :
      (∫ y : SpaceTime, expEt (-w.1 * y.1 + (1 : ℝ) * ⟪y.2, w.2⟫) * aP y) = sft aP w := by
    rw [sft_apply]; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [aP]
    have h := expEt_mul_splitPlus_mul_expI3 (-w.1 * y.1) (-⟪y.2, w.2⟫) (a y)
    rw [h.1.trans h.2]; congr 2; ring
  have haM_sft :
      (∫ y : SpaceTime, expEt (-w.1 * y.1 + (-1 : ℝ) * ⟪y.2, w.2⟫) * aM y) = sft aM w := by
    rw [sft_apply]; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [aM]
    have h := expEt_mul_splitMinus_mul_expI3 (-w.1 * y.1) (-⟪y.2, w.2⟫) (a y)
    rw [h.1.trans h.2]; congr 2; ring
  have hbP_sft :
      (∫ z : SpaceTime, bP z * expI3 ((1 : ℝ) * w.1 * z.1 - ⟪z.2, w.2⟫)) = sft bP w := by
    rw [sft_apply]; refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [bP]
    rw [(expEt_mul_splitPlus_mul_expI3 (-w.1 * z.1) (-⟪z.2, w.2⟫) (b z)).1]; congr 2; ring
  have hbM_sft :
      (∫ z : SpaceTime, bM z * expI3 ((-1 : ℝ) * w.1 * z.1 - ⟪z.2, w.2⟫)) = sft bM w := by
    rw [sft_apply]; refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [bM]
    rw [(expEt_mul_splitMinus_mul_expI3 (-w.1 * z.1) (-⟪z.2, w.2⟫) (b z)).1]; congr 2; ring
  rw [haP_sft, haM_sft, hbP_sft, hbM_sft]
  have ha_split : sft a w = sft aP w + sft aM w := by
    conv_lhs =>
      rw [show a = fun y ↦ aP y + aM y from funext fun y ↦ (splitPlus_add_splitMinus (a y)).symm]
    exact hsft_add aP aM haP haM
  have hb_split : sft b w = sft bP w + sft bM w := by
    conv_lhs =>
      rw [show b = fun z ↦ bP z + bM z from funext fun z ↦ (splitPlus_add_splitMinus (b z)).symm]
    exact hsft_add bP bM hbP hbM
  rw [ha_split, hb_split]; noncomm_ring

/-- Theorem `\ref{thm4.1}` (eq. `\ref{eq4.3}`): the Mustard convolution
$(a \star_M b)(\boldsymbol{x})$ decomposes into the eight $\pm$-projected and reflected standard
space-time convolutions `eightTermSplitConv a b x`. -/
theorem mustardConv_eq_eight_stConv {a b : SpaceTime → STA}
    (ha : Integrable a) (hb : Integrable b)
    (h8_cont : Continuous (eightTermSplitConv a b))
    (hsft8 : Integrable (sft (eightTermSplitConv a b)))
    (x : SpaceTime) :
    mustardConv a b x = eightTermSplitConv a b x := by
  have hsft_eq : (fun w ↦ sft a w * sft b w) = sft (eightTermSplitConv a b) :=
    funext fun w ↦ (sft_eightTermSplitConv ha hb w).symm
  rw [mustardConv_apply, hsft_eq]
  exact sft_inversion h8_cont (integrable_eightTermSplitConv ha hb) hsft8 x

/-- Explicit expansion of the third term $[a_+ \star b_-^{(1,0)}(\boldsymbol{x})]_+$ in
Theorem `\ref{thm4.1}` (eq. `\ref{eq4.4}`). -/
theorem mustardConv_third_term (a b : SpaceTime → STA) (x : SpaceTime) :
    splitPlus (stConv (fun y ↦ splitPlus (a y))
      (reflectST 1 0 (fun z ↦ splitMinus (b z))) x) =
      (1 / 2 : ℝ) •
        ((∫ y : SpaceTime,
            ((1 / 2 : ℝ) • (a y + eₜ * a y * i₃)) *
              ((1 / 2 : ℝ) • (b (-(x.1 - y.1), x.2 - y.2) -
                eₜ * b (-(x.1 - y.1), x.2 - y.2) * i₃))) +
          eₜ * (∫ y : SpaceTime,
            ((1 / 2 : ℝ) • (a y + eₜ * a y * i₃)) *
              ((1 / 2 : ℝ) • (b (-(x.1 - y.1), x.2 - y.2) -
                eₜ * b (-(x.1 - y.1), x.2 - y.2) * i₃))) * i₃) := by
  rw [splitPlus_apply, stConv_apply]
  simp only [splitPlus_apply, reflectST_apply, splitMinus_apply, Prod.fst_sub, Prod.snd_sub,
    one_ne_zero, ↓reduceIte]

/-! ### Section 2: Theorem `\ref{thm4.3}` (Modified LCST Product Theorem, Erratum 5 Repair) -/

/-- Theorem `\ref{thm4.3}` (spectral convolution form, eqs. `\ref{eq4.13}`–`\ref{eq4.15}`):
for $b \neq 0$, when $f(\boldsymbol{x}) e^{i_3 \frac{a}{2b}\underline{x}^2}$ commutes with $e_t$
and $\mathcal{F}_{\mathrm{SFT}}[g]$ commutes with $i_3$, the modified LCST spectral convolution
$(\mathcal{L}_A[f] \otimes_A \mathcal{F}_{\mathrm{SFT}}[g])(\boldsymbol{w})$ equals
$(2\pi)^4 \mathcal{L}_A[f(\boldsymbol{x}) e^{i_3 \frac{a}{2b}\underline{x}^2}
g(x_t, \underline{x}/b) e^{-i_3 \frac{a}{2b}\underline{x}^2}](\boldsymbol{w})$. -/
theorem lcstProdConv_lcst_sft {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {f g : SpaceTime → STA}
    (hg_cont : Continuous g) (hf : Integrable f) (hg : Integrable g)
    (hsg : Integrable (sft g))
    (hf_comm : ∀ x : SpaceTime, Commute (f x * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) eₜ)
    (hsg_comm : ∀ v : SpaceTime, Commute (sft g v) i₃)
    (w : SpaceTime) :
    lcstProdConv A (lcst A f) (sft g) w =
      ((2 * Real.pi) ^ (4 : ℕ)) •
        lcst A (fun x ↦ f x * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2) *
          g (x.1, (1 / A 0 1) • x.2) * expI3 (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2))) w := by
  let fChirp : SpaceTime → STA := fun x ↦ f x * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)
  have hfChirp_int : Integrable fChirp := by
    refine hf.norm.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · exact hf.aestronglyMeasurable.mul
        ((continuous_expI3.comp (by fun_prop)).aestronglyMeasurable)
    · exact le_of_eq (norm_mul_expI3 _ _)
  have hcancel_left : ∀ u : SpaceTime,
      lcst A f u * expI3 (-(A 1 1 / (2 * A 0 1) * ‖u.2‖ ^ 2)) =
        lcstScale (A 0 1) • sft fChirp (u.1, (1 / A 0 1) • u.2) := by
    intro u
    rw [lcst_eq_sft_chirp hb, smul_mul_assoc, mul_assoc, expI3_mul_neg, mul_one]
  rw [lcstProdConv_apply, stConv_apply]
  simp_rw [hcancel_left, smul_mul_assoc]
  rw [integral_smul, smul_mul_assoc]
  let Φ : SpaceTime × SpaceTime → STA := fun p ↦
    (expEt (-p.1.1 * p.2.1) * fChirp p.2 * expI3 (-⟪p.2.2, (1 / A 0 1) • p.1.2⟫)) *
      sft g (w - p.1)
  have hΦ_int : Integrable Φ (volume.prod volume) := by
    have hsg_sub : Integrable (fun u : SpaceTime ↦ sft g (w - u)) :=
      (measurePreserving_sub_left_spaceTime w).integrable_comp_of_integrable hsg
    refine ((hsg_sub.norm.mul_prod hfChirp_int.norm).const_mul staMulBound).mono' ?_
      (Filter.Eventually.of_forall fun p ↦ ?_)
    · have hexp1 : Continuous (fun p : SpaceTime × SpaceTime ↦ expEt (-p.1.1 * p.2.1)) :=
        continuous_expEt.comp (by fun_prop)
      have hexp2 : Continuous (fun p : SpaceTime × SpaceTime ↦
          expI3 (-⟪p.2.2, (1 / A 0 1) • p.1.2⟫)) :=
        continuous_expI3.comp (by fun_prop)
      exact ((hexp1.aestronglyMeasurable.mul
        (hfChirp_int.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)).mul hexp2.aestronglyMeasurable).mul
        (hsg_sub.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst)
    · dsimp only [Φ]
      calc ‖(expEt (-p.1.1 * p.2.1) * fChirp p.2 * expI3 (-⟪p.2.2, (1 / A 0 1) • p.1.2⟫)) *
              sft g (w - p.1)‖
          ≤ staMulBound *
              ‖expEt (-p.1.1 * p.2.1) * fChirp p.2 * expI3 (-⟪p.2.2, (1 / A 0 1) • p.1.2⟫)‖ *
              ‖sft g (w - p.1)‖ := sta_norm_mul_le _ _
        _ ≤ staMulBound * (‖sft g (w - p.1)‖ * ‖fChirp p.2‖) :=
              le_of_eq (by rw [norm_expEt_mul_mul_expI3]; ring)
  have hinner_u : ∀ u : SpaceTime,
      sft fChirp (u.1, (1 / A 0 1) • u.2) * sft g (w - u) = ∫ x : SpaceTime, Φ (u, x) := by
    intro u
    rw [sft_apply]
    have hCLM := (mulRightSTACLM (sft g (w - u))).integral_comp_comm
      (show Integrable (fun x : SpaceTime ↦
        expEt (-u.1 * x.1) * fChirp x * expI3 (-⟪x.2, (1 / A 0 1) • u.2⟫)) by
        refine hfChirp_int.norm.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
        · exact (((continuous_expEt.comp (by fun_prop)).aestronglyMeasurable).mul
            hfChirp_int.aestronglyMeasurable).mul
            ((continuous_expI3.comp (by fun_prop)).aestronglyMeasurable)
        · exact le_of_eq (norm_expEt_mul_mul_expI3 _ _ _))
    simpa only [mulRightSTACLM_apply] using hCLM.symm
  simp_rw [hinner_u]
  rw [integral_integral_swap hΦ_int]
  have hinner_x : ∀ x : SpaceTime,
      (∫ u : SpaceTime, Φ (u, x)) =
        expEt (-w.1 * x.1) * (fChirp x * (((2 * Real.pi) ^ (4 : ℕ)) • g (x.1, (1 / A 0 1) • x.2))) *
          expI3 (-⟪x.2, (1 / A 0 1) • w.2⟫) := by
    intro x
    rw [← (measurePreserving_sub_left_spaceTime w).integral_comp
      (Homeomorph.subLeft w).measurableEmbedding (fun u : SpaceTime ↦ Φ (u, x))]
    have hrew_v : (fun v : SpaceTime ↦ Φ (w - v, x)) =
        fun v : SpaceTime ↦
          (expEt (-w.1 * x.1) * fChirp x) *
            (expEt (v.1 * x.1) * sft g v * expI3 (⟪(1 / A 0 1) • x.2, v.2⟫)) *
            expI3 (-⟪x.2, (1 / A 0 1) • w.2⟫) := by
      funext v
      dsimp only [Φ]
      have hcomm1 : expEt (v.1 * x.1) * fChirp x = fChirp x * expEt (v.1 * x.1) :=
        (commute_expEt_of_commute_eₜ (hf_comm x) (v.1 * x.1)).symm.eq
      have hcomm2 : (expI3 (⟪(1 / A 0 1) • x.2, v.2⟫) * expI3 (-⟪x.2, (1 / A 0 1) • w.2⟫)) *
          sft g v =
          sft g v * (expI3 (⟪(1 / A 0 1) • x.2, v.2⟫) * expI3 (-⟪x.2, (1 / A 0 1) • w.2⟫)) := by
        rw [← expI3_add]
        exact (commute_expI3_of_commute_i₃ (hsg_comm v) _).symm.eq
      have he1 : expEt (-(w - v).1 * x.1) = expEt (-w.1 * x.1) * expEt (v.1 * x.1) := by
        rw [← expEt_add]
        congr 1
        simp only [Prod.fst_sub]
        ring
      have he2 : expI3 (-⟪x.2, (1 / A 0 1) • (w - v).2⟫) =
          expI3 (⟪(1 / A 0 1) • x.2, v.2⟫) * expI3 (-⟪x.2, (1 / A 0 1) • w.2⟫) := by
        rw [← expI3_add]
        congr 1
        simp only [Prod.snd_sub, smul_sub, inner_sub_right, real_inner_smul_left,
          real_inner_smul_right]
        ring
      rw [he1, he2, sub_sub_cancel]
      calc (expEt (-w.1 * x.1) * expEt (v.1 * x.1) * fChirp x *
              (expI3 (⟪(1 / A 0 1) • x.2, v.2⟫) * expI3 (-⟪x.2, (1 / A 0 1) • w.2⟫))) * sft g v
        = expEt (-w.1 * x.1) * (expEt (v.1 * x.1) * fChirp x) *
            ((expI3 (⟪(1 / A 0 1) • x.2, v.2⟫) * expI3 (-⟪x.2, (1 / A 0 1) • w.2⟫)) *
              sft g v) := by
            noncomm_ring
      _ = expEt (-w.1 * x.1) * (fChirp x * expEt (v.1 * x.1)) *
            (sft g v *
              (expI3 (⟪(1 / A 0 1) • x.2, v.2⟫) * expI3 (-⟪x.2, (1 / A 0 1) • w.2⟫))) := by
              rw [hcomm1, hcomm2]
        _ = (expEt (-w.1 * x.1) * fChirp x) *
              (expEt (v.1 * x.1) * sft g v * expI3 (⟪(1 / A 0 1) • x.2, v.2⟫)) *
              expI3 (-⟪x.2, (1 / A 0 1) • w.2⟫) := by noncomm_ring
    rw [hrew_v]
    have hv_int : Integrable (fun v : SpaceTime ↦
        expEt (v.1 * x.1) * sft g v * expI3 (⟪(1 / A 0 1) • x.2, v.2⟫)) := by
      refine hsg.norm.mono' ?_ (Filter.Eventually.of_forall fun v ↦ ?_)
      · exact (((continuous_expEt.comp (by fun_prop)).aestronglyMeasurable).mul
          hsg.aestronglyMeasurable).mul ((continuous_expI3.comp (by fun_prop)).aestronglyMeasurable)
      · exact le_of_eq (norm_expEt_mul_mul_expI3 _ _ _)
    have hR := (mulRightSTACLM (expI3 (-⟪x.2, (1 / A 0 1) • w.2⟫))).integral_comp_comm
      ((mulLeftSTACLM (expEt (-w.1 * x.1) * fChirp x)).integrable_comp hv_int)
    have hL := (mulLeftSTACLM (expEt (-w.1 * x.1) * fChirp x)).integral_comp_comm hv_int
    simp only [mulLeftSTACLM_apply, mulRightSTACLM_apply] at hL hR
    rw [hR, hL]
    have hinv : (∫ v : SpaceTime,
        expEt (v.1 * x.1) * sft g v * expI3 (⟪(1 / A 0 1) • x.2, v.2⟫)) =
        ((2 * Real.pi) ^ (4 : ℕ)) • g (x.1, (1 / A 0 1) • x.2) := by
      have hs := sft_inversion hg_cont hg hsg (x.1, (1 / A 0 1) • x.2)
      rw [invSft_apply] at hs
      have h2pi : (2 * Real.pi) ^ (4 : ℕ) ≠ 0 := pow_ne_zero 4 (by positivity)
      have h1 : ((2 * Real.pi) ^ (4 : ℕ)) * ((1 / (2 * Real.pi)) ^ (4 : ℕ)) = 1 := by
        field_simp [h2pi]
      calc (∫ v : SpaceTime,
              expEt (v.1 * x.1) * sft g v * expI3 (⟪(1 / A 0 1) • x.2, v.2⟫))
          = (((2 * Real.pi) ^ (4 : ℕ)) * ((1 / (2 * Real.pi)) ^ (4 : ℕ))) •
              (∫ v : SpaceTime,
                expEt (v.1 * x.1) * sft g v * expI3 (⟪(1 / A 0 1) • x.2, v.2⟫)) := by
              rw [h1, one_smul]
        _ = ((2 * Real.pi) ^ (4 : ℕ)) •
              (((1 / (2 * Real.pi)) ^ (4 : ℕ)) •
                ∫ v : SpaceTime,
                  expEt (v.1 * x.1) * sft g v * expI3 (⟪(1 / A 0 1) • x.2, v.2⟫)) := by
              rw [smul_smul]
        _ = ((2 * Real.pi) ^ (4 : ℕ)) • g (x.1, (1 / A 0 1) • x.2) := by
              rw [hs]
    rw [hinv]; noncomm_ring
  simp_rw [hinner_x, mul_smul_comm, smul_mul_assoc]
  rw [integral_smul, smul_mul_assoc, smul_smul, mul_comm (lcstScale (A 0 1)), ← smul_smul]
  congr 1
  rw [lcst_eq_sft_chirp hb, sft_apply]
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [fChirp]
  congr 2
  calc f x * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2) * g (x.1, (1 / A 0 1) • x.2)
      = (f x * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2) * g (x.1, (1 / A 0 1) • x.2)) *
          (expI3 (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) *
            expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) := by
          rw [expI3_neg_mul, mul_one]
    _ = f x * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2) * g (x.1, (1 / A 0 1) • x.2) *
          expI3 (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2) := by
          noncomm_ring

/-- Theorem `\ref{thm4.3}` (repaired eq. `\ref{eq4.13}`): when $g(\boldsymbol{x})$ additionally
commutes with $i_3$, the quadratic spatial chirps cancel and
$\mathcal{L}_A[f(x_t, \underline{x}) g(x_t, \underline{x}/b)](\boldsymbol{w}) =
\frac{1}{(2\pi)^4} (\mathcal{L}_A[f] \otimes_A \mathcal{F}_{\mathrm{SFT}}[g])(\boldsymbol{w})$. -/
theorem lcst_mul_spatial_scale {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {f g : SpaceTime → STA}
    (hg_cont : Continuous g) (hf : Integrable f) (hg : Integrable g)
    (hsg : Integrable (sft g))
    (hf_comm : ∀ x : SpaceTime, Commute (f x * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) eₜ)
    (hsg_comm : ∀ v : SpaceTime, Commute (sft g v) i₃)
    (hg_comm : ∀ x : SpaceTime, Commute (g x) i₃)
    (w : SpaceTime) :
    lcst A (fun x ↦ f x * g (x.1, (1 / A 0 1) • x.2)) w =
      ((1 / (2 * Real.pi)) ^ (4 : ℕ)) • lcstProdConv A (lcst A f) (sft g) w := by
  have hsimp : (fun x : SpaceTime ↦ f x * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2) *
      g (x.1, (1 / A 0 1) • x.2) * expI3 (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2))) =
      fun x : SpaceTime ↦ f x * g (x.1, (1 / A 0 1) • x.2) := by
    funext x
    have hc : g (x.1, (1 / A 0 1) • x.2) * expI3 (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) =
        expI3 (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) * g (x.1, (1 / A 0 1) • x.2) :=
      (commute_expI3_of_commute_i₃ (hg_comm (x.1, (1 / A 0 1) • x.2)) _).eq
    calc f x * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2) * g (x.1, (1 / A 0 1) • x.2) *
          expI3 (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2))
        = f x * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2) *
            (g (x.1, (1 / A 0 1) • x.2) * expI3 (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2))) := by
            noncomm_ring
      _ = f x * (expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2) *
            expI3 (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2))) * g (x.1, (1 / A 0 1) • x.2) := by
            rw [hc]; noncomm_ring
      _ = f x * g (x.1, (1 / A 0 1) • x.2) := by rw [expI3_mul_neg, mul_one]
  rw [lcstProdConv_lcst_sft hb hg_cont hf hg hsg hf_comm hsg_comm w, hsimp, smul_smul]
  have h2pi : (2 * Real.pi) ^ (4 : ℕ) ≠ 0 := pow_ne_zero 4 (by positivity)
  have h1 : ((1 / (2 * Real.pi)) ^ (4 : ℕ)) * ((2 * Real.pi) ^ (4 : ℕ)) = 1 := by
    field_simp [h2pi]
  rw [h1, one_smul]

end Papers.arxiv_2405_10990
