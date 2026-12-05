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

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2405_10990.TransformDefs
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Papers.arxiv_2405_10990.LCSTProperties
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Convolution Theorems for the One-Sided and Two-Sided LCST

This module formalizes Section 4 and Section 5 of `arXiv:2405.10990v1`:
chirp-rescaled SFT factorization of the LCST (Lemma `\ref{lem4.1}`), the one-sided LCST
convolution theorem (Theorem `\ref{thm4.2}`), two-sided LCST inversion (Theorem `\ref{thm5.1}`),
kernel-shifting identities across $\pm$-splitting (eq. `\ref{eq5.6}`), and the two-sided LCST
spectral-product convolution theorem (Theorem `\ref{thm5.3}`).

## Main results

* `Papers.arxiv_2405_10990.lcst_eq_sft_chirp`, `lcst_norm_rescaled_eq_sft_norm`,
  `inv_lcstScale_mul_lcst_norm_rescaled`: Lemma `\ref{lem4.1}` (eqs. `\ref{eq4.5}`–`\ref{eq4.6}`).
* `Papers.arxiv_2405_10990.lcst_lcstConv_chirped`, `lcst_lcstConv`: Theorem `\ref{thm4.2}`
  (eqs. `\ref{eq4.8}`–`\ref{eq4.10}`).
* `Papers.arxiv_2405_10990.twoSidedLcst_eq_sft_chirp`, `twoSidedLcst_inversion`,
  `twoSidedLcst_invTwoSidedLcst`: Theorem `\ref{thm5.1}` (eq. `\ref{eq5.3}`).
* `Papers.arxiv_2405_10990.leftKernel_mul_splitPlus`, `leftKernel_mul_splitMinus`,
  `splitPlus_mul_rightKernel`, `splitMinus_mul_rightKernel`, `kernel_shift_split_plus`,
  `kernel_shift_split_minus`: kernel-shifting rules across $\pm$-projections (eq. `\ref{eq5.6}`).
* `Papers.arxiv_2405_10990.twoSidedLcst_twoSidedLcstConv`: Theorem `\ref{thm5.3}`
  (eq. `\ref{eq5.11}`).

## Source correspondence

* Section 4: Lemma `\ref{lem4.1}`, Theorem `\ref{thm4.2}`, and equations
  (`\ref{eq4.5}`)–(`\ref{eq4.11}`).
* Section 5: Theorems `\ref{thm5.1}`, `\ref{thm5.3}`, and equations
  (`\ref{eq5.3}`), (`\ref{eq5.6}`), (`\ref{eq5.11}`).
-/

public section

namespace Papers.arxiv_2405_10990

open MeasureTheory Complex
open scoped RealInnerProductSpace FourierTransform ENNReal MatrixGroups

/-! ### Continuity of multiplication on `STA`, exponential rules, and scaling helpers -/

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

private theorem integral_mul_left_sta (c : STA) {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → STA)
    (hiff : Integrable (fun x ↦ c * f x) μ ↔ Integrable f μ) :
    (∫ x, c * f x ∂μ) = c * ∫ x, f x ∂μ := by
  by_cases hf : Integrable f μ
  · exact (mulLeftSTACLM c).integral_comp_comm hf
  · have hcf : ¬ Integrable (fun x ↦ c * f x) μ := fun h ↦ hf (hiff.mp h)
    rw [integral_undef hf, integral_undef hcf, mul_zero]

private theorem integral_mul_right_sta (c : STA) {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → STA)
    (hiff : Integrable (fun x ↦ f x * c) μ ↔ Integrable f μ) :
    (∫ x, f x * c ∂μ) = (∫ x, f x ∂μ) * c := by
  by_cases hf : Integrable f μ
  · exact (mulRightSTACLM c).integral_comp_comm hf
  · have hfc : ¬ Integrable (fun x ↦ f x * c) μ := fun h ↦ hf (hiff.mp h)
    rw [integral_undef hf, integral_undef hfc, zero_mul]

private theorem integral_expEt_mul (α : ℝ) {β : Type*} [MeasurableSpace β] (μ : Measure β)
    (f : β → STA) :
    (∫ x, expEt α * f x ∂μ) = expEt α * ∫ x, f x ∂μ :=
  integral_mul_left_sta (expEt α) μ f
    ⟨fun h ↦ by simpa [mulLeftSTACLM_apply, ← mul_assoc, expEt_neg_mul] using
        (mulLeftSTACLM (expEt (-α))).integrable_comp h,
     fun h ↦ (mulLeftSTACLM (expEt α)).integrable_comp h⟩

private theorem integral_mul_expI3 (θ : ℝ) {β : Type*} [MeasurableSpace β] (μ : Measure β)
    (f : β → STA) :
    (∫ x, f x * expI3 θ ∂μ) = (∫ x, f x ∂μ) * expI3 θ :=
  integral_mul_right_sta (expI3 θ) μ f
    ⟨fun h ↦ by simpa [mulRightSTACLM_apply, mul_assoc, expI3_mul_neg] using
        (mulRightSTACLM (expI3 (-θ))).integrable_comp h,
     fun h ↦ (mulRightSTACLM (expI3 θ)).integrable_comp h⟩

private theorem two_pi_ne_zero' : 2 * Real.pi ≠ 0 :=
  mul_ne_zero two_ne_zero Real.pi_ne_zero

private theorem i₃_mul_expEt (α : ℝ) : i₃ * expEt α = expEt (-α) * i₃ := by
  simp only [expEt_def, Real.cos_neg, Real.sin_neg, mul_add, add_mul, mul_smul_comm,
    smul_mul_assoc, mul_one, one_mul, i₃_mul_eₜ]
  module

private theorem expEt_mul_i₃ (α : ℝ) : expEt α * i₃ = i₃ * expEt (-α) := by
  simpa using (i₃_mul_expEt (-α)).symm

private theorem commute_expEt_left (α β : ℝ) : expEt α * expEt β = expEt β * expEt α := by
  rw [← expEt_add, add_comm, expEt_add]

private theorem commute_expI3_left (α β : ℝ) : expI3 α * expI3 β = expI3 β * expI3 α := by
  rw [← expI3_add, add_comm, expI3_add]

private theorem splitPlus_idemp (h : STA) : splitPlus (splitPlus h) = splitPlus h := by
  conv_lhs => rw [splitPlus_apply]
  rw [eₜ_mul_splitPlus_mul_i₃, ← two_smul ℝ, smul_smul]
  norm_num

private theorem splitMinus_idemp (h : STA) : splitMinus (splitMinus h) = splitMinus h := by
  conv_lhs => rw [splitMinus_apply]
  rw [eₜ_mul_splitMinus_mul_i₃, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

private theorem splitPlus_splitMinus (h : STA) : splitPlus (splitMinus h) = 0 := by
  rw [splitPlus_apply, eₜ_mul_splitMinus_mul_i₃, add_neg_cancel, smul_zero]

private theorem splitMinus_splitPlus (h : STA) : splitMinus (splitPlus h) = 0 := by
  rw [splitMinus_apply, eₜ_mul_splitPlus_mul_i₃, sub_self, smul_zero]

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

private theorem norm_expEt_mul_mul_expI3 (α α' : ℝ) (h : STA) :
    ‖expEt α * h * expI3 α'‖ = ‖h‖ := by
  simp [norm_eq_staNorm, staNorm_expEt_mul_mul_expI3]

private theorem norm_expEt_mul (α : ℝ) (h : STA) : ‖expEt α * h‖ = ‖h‖ := by
  simpa using norm_expEt_mul_mul_expI3 α 0 h

private theorem norm_mul_expI3 (α' : ℝ) (h : STA) : ‖h * expI3 α'‖ = ‖h‖ := by
  simpa using norm_expEt_mul_mul_expI3 0 α' h

private noncomputable def spaceTimeScaleHomeo {b₁ b₂ : ℝ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    SpaceTime ≃ₜ SpaceTime :=
  Homeomorph.prodCongr
    (Homeomorph.mulLeft₀ b₁⁻¹ (inv_ne_zero hb₁))
    (Homeomorph.smulOfNeZero b₂⁻¹ (inv_ne_zero hb₂))

private theorem spaceTimeScaleHomeo_apply {b₁ b₂ : ℝ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (w : SpaceTime) :
    spaceTimeScaleHomeo hb₁ hb₂ w = (w.1 / b₁, (1 / b₂) • w.2) := by
  ext <;> simp [spaceTimeScaleHomeo, div_eq_inv_mul]

private theorem map_volume_spaceTimeScale {b₁ b₂ : ℝ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    Measure.map (spaceTimeScaleHomeo hb₁ hb₂) volume =
      ENNReal.ofReal (|b₁| * |b₂| ^ (3 : ℕ)) • volume := by
  have h1 : Measure.map (Homeomorph.mulLeft₀ b₁⁻¹ (inv_ne_zero hb₁)) (volume : Measure ℝ) =
      ENNReal.ofReal |b₁| • volume := by
    simpa [inv_inv] using Real.map_volume_mul_left (inv_ne_zero hb₁)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have h2 : Measure.map
      (Homeomorph.smulOfNeZero (α := EuclideanSpace ℝ (Fin 3)) b₂⁻¹ (inv_ne_zero hb₂))
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) =
      ENNReal.ofReal (|b₂| ^ (3 : ℕ)) • volume := by
    have hsm := Measure.map_addHaar_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
      (inv_ne_zero hb₂)
    simpa [hfin, inv_pow, inv_inv, abs_pow] using hsm
  have hprod : (volume : Measure SpaceTime) =
      (volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    Measure.volume_eq_prod _ _
  have hmap := Measure.map_prod_map (volume : Measure ℝ)
    (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    (Homeomorph.measurable (Homeomorph.mulLeft₀ b₁⁻¹ (inv_ne_zero hb₁)))
    (Homeomorph.measurable
      (Homeomorph.smulOfNeZero (α := EuclideanSpace ℝ (Fin 3)) b₂⁻¹ (inv_ne_zero hb₂)))
  rw [hprod, spaceTimeScaleHomeo, Homeomorph.coe_prodCongr, ← hmap,
    h1, h2, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (abs_nonneg b₁)]

private theorem integrable_spaceTime_scale_iff {b₁ b₂ : ℝ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (F : SpaceTime → STA) :
    Integrable (fun w : SpaceTime ↦ F (w.1 / b₁, (1 / b₂) • w.2)) ↔ Integrable F := by
  have hfn : (fun w : SpaceTime ↦ F (w.1 / b₁, (1 / b₂) • w.2)) =
      F ∘ spaceTimeScaleHomeo hb₁ hb₂ := by
    funext w; simp [spaceTimeScaleHomeo_apply]
  have hc : 0 < |b₁| * |b₂| ^ (3 : ℕ) :=
    mul_pos (abs_pos.mpr hb₁) (pow_pos (abs_pos.mpr hb₂) 3)
  have hne : ENNReal.ofReal (|b₁| * |b₂| ^ (3 : ℕ)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  rw [hfn, ← (spaceTimeScaleHomeo hb₁ hb₂).measurableEmbedding.integrable_map_iff,
    map_volume_spaceTimeScale, integrable_smul_measure hne ENNReal.ofReal_ne_top]

private theorem integral_spaceTime_scale {b₁ b₂ : ℝ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (F : SpaceTime → STA) :
    (∫ w : SpaceTime, F (w.1 / b₁, (1 / b₂) • w.2)) =
      (|b₁| * |b₂| ^ (3 : ℕ)) • ∫ u : SpaceTime, F u := by
  have hfn : (fun w : SpaceTime ↦ F (w.1 / b₁, (1 / b₂) • w.2)) =
      fun w ↦ F (spaceTimeScaleHomeo hb₁ hb₂ w) := by
    funext w; simp [spaceTimeScaleHomeo_apply]
  rw [hfn, ← (spaceTimeScaleHomeo hb₁ hb₂).measurableEmbedding.integral_map,
    map_volume_spaceTimeScale, integral_smul_measure,
    ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))]

/-! ### Integrability, continuity, and 4D SFT inversion -/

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
  refine ⟨convShearHomeo.measurable, ?_⟩
  refine Measure.ext fun s hs ↦ ?_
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
      funext x
      simp [Set.indicator_apply, convShearHomeo]
    rw [hfun]
    let g : SpaceTime → ℝ≥0∞ :=
      fun z : SpaceTime ↦ s.indicator (1 : SpaceTime × SpaceTime → ℝ≥0∞) (y, z)
    have hg_meas : Measurable g :=
      measurable_one.indicator (hs.preimage (measurable_const.prodMk measurable_id))
    change (∫⁻ x : SpaceTime, g (x - y)) = ∫⁻ z : SpaceTime, g z
    have hprod : (volume : Measure SpaceTime) =
        (volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
      Measure.volume_eq_prod _ _
    rw [hprod,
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

private theorem integrable_stConv {a b : SpaceTime → STA} (ha : Integrable a) (hb : Integrable b) :
    Integrable (stConv a b) := by
  have hprod : Integrable (fun q : SpaceTime × SpaceTime ↦ a q.1 * b q.2)
      (volume.prod volume) := by
    refine ((ha.norm.mul_prod hb.norm).const_mul staMulBound).mono' ?_
      (Filter.Eventually.of_forall fun q ↦ ?_)
    · exact (ha.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
        (hb.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)
    · simpa [mul_assoc] using sta_norm_mul_le (a q.1) (b q.2)
  have hint_prod : Integrable (fun p : SpaceTime × SpaceTime ↦ a p.2 * b (p.1 - p.2))
      (volume.prod volume) :=
    measurePreserving_convShearHomeo.integrable_comp_of_integrable hprod
  have h_eq : stConv a b = fun x : SpaceTime ↦ ∫ y : SpaceTime, a y * b (x - y) :=
    funext (stConv_apply a b)
  rw [h_eq]
  exact hint_prod.integral_prod_left

private theorem continuous_stConv_of_bounded {a b : SpaceTime → STA} (ha : Integrable a)
    (hb_cont : Continuous b) {C : ℝ} (hb_bdd : ∀ x, ‖b x‖ ≤ C) :
    Continuous (stConv a b) := by
  have h_eq : stConv a b = fun x : SpaceTime ↦ ∫ y : SpaceTime, a y * b (x - y) :=
    funext (stConv_apply a b)
  rw [h_eq]
  refine continuous_of_dominated
    (bound := fun y ↦ staMulBound * ‖a y‖ * max C 0) ?_ ?_ ?_ ?_
  · intro x
    exact ha.aestronglyMeasurable.mul
      ((hb_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  · intro x
    refine Filter.Eventually.of_forall fun y ↦ ?_
    calc ‖a y * b (x - y)‖ ≤ staMulBound * ‖a y‖ * ‖b (x - y)‖ := sta_norm_mul_le _ _
      _ ≤ staMulBound * ‖a y‖ * max C 0 :=
          mul_le_mul_of_nonneg_left ((hb_bdd _).trans (le_max_left _ _))
            (mul_nonneg staMulBound_nonneg (norm_nonneg _))
  · exact (ha.norm.const_mul _).mul_const _
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    exact (((continuous_const : Continuous fun _ : SpaceTime ↦ a y)).mul
      (hb_cont.comp (continuous_id.sub continuous_const)))

private theorem continuous_sft {f : SpaceTime → STA} (hf : Integrable f) :
    Continuous (sft f) := by
  have h_eq : sft f = fun w : SpaceTime ↦
      ∫ x : SpaceTime, expEt (-w.1 * x.1) * f x * expI3 (-⟪x.2, w.2⟫) :=
    funext (sft_apply f)
  rw [h_eq]
  refine continuous_of_dominated (bound := fun x ↦ ‖f x‖) ?_ ?_ hf.norm ?_
  · intro w
    exact (((continuous_expEt).comp (continuous_const.mul continuous_fst)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable).mul
      (((continuous_expI3).comp (continuous_snd.inner continuous_const).neg).aestronglyMeasurable)
  · intro w
    refine Filter.Eventually.of_forall fun x ↦ ?_
    exact le_of_eq (norm_expEt_mul_mul_expI3 (-w.1 * x.1) (-⟪x.2, w.2⟫) (f x))
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    exact (((continuous_expEt).comp (continuous_fst.neg.mul continuous_const)).mul
      (continuous_const : Continuous fun _ : SpaceTime ↦ f x)).mul
      ((continuous_expI3).comp (continuous_const.inner continuous_snd).neg)

private noncomputable def freqPlus (w : SpaceTime) : SpaceTimeL2 :=
  WithLp.toLp 2 (w.1 / (2 * Real.pi), -(1 / (2 * Real.pi)) • w.2)

private noncomputable def freqMinus (w : SpaceTime) : SpaceTimeL2 :=
  WithLp.toLp 2 (w.1 / (2 * Real.pi), (1 / (2 * Real.pi)) • w.2)

private noncomputable def unfreqPlus (ξ : SpaceTimeL2) : SpaceTime :=
  ((2 * Real.pi) * (WithLp.ofLp ξ).1, (-(2 * Real.pi)) • (WithLp.ofLp ξ).2)

private noncomputable def unfreqMinus (ξ : SpaceTimeL2) : SpaceTime :=
  ((2 * Real.pi) * (WithLp.ofLp ξ).1, (2 * Real.pi) • (WithLp.ofLp ξ).2)

private theorem freqPlus_unfreqPlus (ξ : SpaceTimeL2) : freqPlus (unfreqPlus ξ) = ξ := by
  apply WithLp.ofLp_injective
  ext
  · simp [freqPlus, unfreqPlus, mul_div_cancel_left₀ _ two_pi_ne_zero']
  · simp only [freqPlus, unfreqPlus, WithLp.ofLp_toLp, smul_smul]
    have h1 : -(1 / (2 * Real.pi)) * -(2 * Real.pi) = 1 := by field_simp [two_pi_ne_zero']
    rw [h1, one_smul]

private theorem freqMinus_unfreqMinus (ξ : SpaceTimeL2) : freqMinus (unfreqMinus ξ) = ξ := by
  apply WithLp.ofLp_injective
  ext
  · simp [freqMinus, unfreqMinus, mul_div_cancel_left₀ _ two_pi_ne_zero']
  · simp only [freqMinus, unfreqMinus, WithLp.ofLp_toLp, smul_smul]
    have h1 : (1 / (2 * Real.pi)) * (2 * Real.pi) = 1 := by field_simp [two_pi_ne_zero']
    rw [h1, one_smul]

private theorem unfreqPlus_freqPlus (w : SpaceTime) : unfreqPlus (freqPlus w) = w := by
  ext
  · simp only [freqPlus, unfreqPlus, WithLp.ofLp_toLp]
    exact mul_div_cancel₀ w.1 two_pi_ne_zero'
  · simp only [freqPlus, unfreqPlus, WithLp.ofLp_toLp, smul_smul]
    have h1 : -(2 * Real.pi) * -(1 / (2 * Real.pi)) = 1 := by field_simp [two_pi_ne_zero']
    rw [h1, one_smul]

private theorem unfreqMinus_freqMinus (w : SpaceTime) : unfreqMinus (freqMinus w) = w := by
  ext
  · simp only [freqMinus, unfreqMinus, WithLp.ofLp_toLp]
    exact mul_div_cancel₀ w.1 two_pi_ne_zero'
  · simp only [freqMinus, unfreqMinus, WithLp.ofLp_toLp, smul_smul]
    have h1 : (2 * Real.pi) * (1 / (2 * Real.pi)) = 1 := by field_simp [two_pi_ne_zero']
    rw [h1, one_smul]

private theorem integral_complexToReal_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g : α → STA) :
    @integral α STA _ NormedSpace.complexToReal _ μ g =
      @integral α STA _ instInnerProductSpaceSTA.toNormedSpace _ μ g := by
  congr 1
  ext r x
  exact IsScalarTower.algebraMap_smul ℂ r x

private theorem invSft_integrand_splitPlus (Φ : SpaceTime → STA) (x w : SpaceTime) :
    expEt (w.1 * x.1) * splitPlus (Φ w) * expI3 (⟪x.2, w.2⟫) =
      𝐞 (⟪WithLp.toLp 2 x, freqPlus w⟫) • splitPlus (Φ w) := by
  have h1 := expEt_mul_splitPlus_mul_expI3 (w.1 * x.1) (⟪x.2, w.2⟫) (Φ w)
  rw [h1.1.trans h1.2, expEt_mul_eq_cexp_smul, Circle.smul_def, Real.fourierChar_apply]
  congr 2
  rw [WithLp.prod_inner_apply]
  simp only [freqPlus, WithLp.ofLp_toLp, real_inner_smul_right, RCLike.inner_apply, conj_trivial]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  ring

private theorem invSft_integrand_splitMinus (Φ : SpaceTime → STA) (x w : SpaceTime) :
    expEt (w.1 * x.1) * splitMinus (Φ w) * expI3 (⟪x.2, w.2⟫) =
      𝐞 (⟪WithLp.toLp 2 x, freqMinus w⟫) • splitMinus (Φ w) := by
  have h1 := expEt_mul_splitMinus_mul_expI3 (w.1 * x.1) (⟪x.2, w.2⟫) (Φ w)
  rw [h1.1.trans h1.2, expEt_mul_eq_cexp_smul, Circle.smul_def, Real.fourierChar_apply]
  congr 2
  rw [WithLp.prod_inner_apply]
  simp only [freqMinus, WithLp.ofLp_toLp, real_inner_smul_right, RCLike.inner_apply, conj_trivial]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

private theorem invSft_eq_fourierInv_split {Φ : SpaceTime → STA} (hΦ : Integrable Φ)
    (x : SpaceTime) :
    invSft Φ x =
      (𝓕⁻ (fun ξ : SpaceTimeL2 ↦ splitPlus (Φ (unfreqPlus ξ))) (WithLp.toLp 2 x)) +
      (𝓕⁻ (fun ξ : SpaceTimeL2 ↦ splitMinus (Φ (unfreqMinus ξ))) (WithLp.toLp 2 x)) := by
  have hmp_to : MeasurePreserving (@WithLp.toLp 2 SpaceTime) := WithLp.volume_preserving_toLp _ _
  have hme_to : MeasurableEmbedding (@WithLp.toLp 2 SpaceTime) :=
    (MeasurableEquiv.toLp 2 SpaceTime).measurableEmbedding
  have h2pi_ne : 2 * Real.pi ≠ 0 := two_pi_ne_zero'
  have hneg2pi_ne : -(2 * Real.pi) ≠ 0 := neg_ne_zero.mpr h2pi_ne
  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  have hplus_int_st : Integrable (fun w : SpaceTime ↦ splitPlus (Φ w)) :=
    splitPlus.toContinuousLinearMap.integrable_comp hΦ
  have hminus_int_st : Integrable (fun w : SpaceTime ↦ splitMinus (Φ w)) :=
    splitMinus.toContinuousLinearMap.integrable_comp hΦ
  have h1 : Integrable (fun w : SpaceTime ↦
      expEt (w.1 * x.1) * splitPlus (Φ w) * expI3 (⟪x.2, w.2⟫)) := by
    refine hplus_int_st.norm.mono' ?_ (Filter.Eventually.of_forall fun w ↦ ?_)
    · exact (((continuous_expEt).comp
        (continuous_fst.mul continuous_const)).aestronglyMeasurable.mul
        hplus_int_st.aestronglyMeasurable).mul
        (((continuous_expI3).comp (continuous_const.inner continuous_snd)).aestronglyMeasurable)
    · exact le_of_eq (norm_expEt_mul_mul_expI3 (w.1 * x.1) (⟪x.2, w.2⟫) (splitPlus (Φ w)))
  have h2 : Integrable (fun w : SpaceTime ↦
      expEt (w.1 * x.1) * splitMinus (Φ w) * expI3 (⟪x.2, w.2⟫)) := by
    refine hminus_int_st.norm.mono' ?_ (Filter.Eventually.of_forall fun w ↦ ?_)
    · exact (((continuous_expEt).comp
        (continuous_fst.mul continuous_const)).aestronglyMeasurable.mul
        hminus_int_st.aestronglyMeasurable).mul
        (((continuous_expI3).comp (continuous_const.inner continuous_snd)).aestronglyMeasurable)
    · exact le_of_eq (norm_expEt_mul_mul_expI3 (w.1 * x.1) (⟪x.2, w.2⟫) (splitMinus (Φ w)))
  have hsplit : (fun w : SpaceTime ↦ expEt (w.1 * x.1) * Φ w * expI3 (⟪x.2, w.2⟫)) =
      (fun w : SpaceTime ↦ expEt (w.1 * x.1) * splitPlus (Φ w) * expI3 (⟪x.2, w.2⟫) +
        expEt (w.1 * x.1) * splitMinus (Φ w) * expI3 (⟪x.2, w.2⟫)) := by
    funext w
    conv_lhs => rw [← splitPlus_add_splitMinus (Φ w)]
    noncomm_ring
  have hscale_plus : ((1 / (2 * Real.pi)) ^ (4 : ℕ)) •
      ∫ w : SpaceTime, 𝐞 (⟪WithLp.toLp 2 x, freqPlus w⟫) • splitPlus (Φ w) =
      𝓕⁻ (fun ξ : SpaceTimeL2 ↦ splitPlus (Φ (unfreqPlus ξ))) (WithLp.toLp 2 x) := by
    have hs := integral_spaceTime_scale h2pi_ne hneg2pi_ne
      (fun u : SpaceTime ↦ 𝐞 (⟪WithLp.toLp 2 x, WithLp.toLp 2 u⟫) •
        splitPlus (Φ (unfreqPlus (WithLp.toLp 2 u))))
    have hrew : (fun w : SpaceTime ↦ 𝐞 (⟪WithLp.toLp 2 x, freqPlus w⟫) • splitPlus (Φ w)) =
        (fun w : SpaceTime ↦ (fun u : SpaceTime ↦ 𝐞 (⟪WithLp.toLp 2 x, WithLp.toLp 2 u⟫) •
          splitPlus (Φ (unfreqPlus (WithLp.toLp 2 u))))
            (w.1 / (2 * Real.pi), (1 / (-(2 * Real.pi))) • w.2)) := by
      funext w; dsimp only
      have hu : WithLp.toLp 2 (w.1 / (2 * Real.pi), (1 / (-(2 * Real.pi))) • w.2) =
          freqPlus w := by
        apply WithLp.ofLp_injective; ext <;> simp [freqPlus, div_eq_inv_mul]
      rw [hu, unfreqPlus_freqPlus]
    rw [hrew, hs, abs_neg, abs_of_pos h2pi_pos, smul_smul]
    have hcoeff : ((1 / (2 * Real.pi)) ^ (4 : ℕ)) * ((2 * Real.pi) * (2 * Real.pi) ^ (3 : ℕ)) =
        1 := by
      field_simp [h2pi_ne]
    rw [hcoeff, one_smul, Real.fourierInv_eq, integral_complexToReal_eq,
      ← hmp_to.integral_comp hme_to]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
    congr 2
    rw [real_inner_comm]
    ring
  have hscale_minus : ((1 / (2 * Real.pi)) ^ (4 : ℕ)) •
      ∫ w : SpaceTime, 𝐞 (⟪WithLp.toLp 2 x, freqMinus w⟫) • splitMinus (Φ w) =
      𝓕⁻ (fun ξ : SpaceTimeL2 ↦ splitMinus (Φ (unfreqMinus ξ))) (WithLp.toLp 2 x) := by
    have hs := integral_spaceTime_scale h2pi_ne h2pi_ne
      (fun u : SpaceTime ↦ 𝐞 (⟪WithLp.toLp 2 x, WithLp.toLp 2 u⟫) •
        splitMinus (Φ (unfreqMinus (WithLp.toLp 2 u))))
    have hrew : (fun w : SpaceTime ↦ 𝐞 (⟪WithLp.toLp 2 x, freqMinus w⟫) • splitMinus (Φ w)) =
        (fun w : SpaceTime ↦ (fun u : SpaceTime ↦ 𝐞 (⟪WithLp.toLp 2 x, WithLp.toLp 2 u⟫) •
          splitMinus (Φ (unfreqMinus (WithLp.toLp 2 u))))
            (w.1 / (2 * Real.pi), (1 / (2 * Real.pi)) • w.2)) := by
      funext w; dsimp only
      have hu : WithLp.toLp 2 (w.1 / (2 * Real.pi), (1 / (2 * Real.pi)) • w.2) =
          freqMinus w := by
        apply WithLp.ofLp_injective; ext <;> simp [freqMinus, div_eq_inv_mul]
      rw [hu, unfreqMinus_freqMinus]
    rw [hrew, hs, abs_of_pos h2pi_pos, smul_smul]
    have hcoeff : ((1 / (2 * Real.pi)) ^ (4 : ℕ)) * ((2 * Real.pi) * (2 * Real.pi) ^ (3 : ℕ)) =
        1 := by
      field_simp [h2pi_ne]
    rw [hcoeff, one_smul, Real.fourierInv_eq, integral_complexToReal_eq,
      ← hmp_to.integral_comp hme_to]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
    congr 2
    rw [real_inner_comm]
    ring
  rw [invSft_apply, hsplit, integral_add h1 h2, smul_add]
  simp_rw [invSft_integrand_splitPlus, invSft_integrand_splitMinus]
  rw [hscale_plus, hscale_minus]

private theorem splitPlus_eₜ_mul_splitPlus (h : STA) :
    splitPlus (eₜ * splitPlus h) = eₜ * splitPlus h := by
  rw [splitPlus_apply]
  have h1 : eₜ * (eₜ * splitPlus h) * i₃ = eₜ * splitPlus h := by
    calc eₜ * (eₜ * splitPlus h) * i₃ = (eₜ * eₜ) * splitPlus h * i₃ := by noncomm_ring
      _ = -(splitPlus h * i₃) := by rw [eₜ_mul_eₜ]; noncomm_ring
      _ = eₜ * splitPlus h := by rw [splitPlus_mul_i₃, neg_neg]
  rw [h1, ← two_smul ℝ, smul_smul]
  norm_num

private theorem splitPlus_eₜ_mul_splitMinus (h : STA) :
    splitPlus (eₜ * splitMinus h) = 0 := by
  rw [splitPlus_apply, smul_eq_zero]
  right
  calc eₜ * splitMinus h + eₜ * (eₜ * splitMinus h) * i₃
      = eₜ * splitMinus h + (eₜ * eₜ) * splitMinus h * i₃ := by noncomm_ring
    _ = eₜ * splitMinus h - splitMinus h * i₃ := by rw [eₜ_mul_eₜ]; noncomm_ring
    _ = 0 := by rw [splitMinus_mul_i₃, sub_self]

private theorem splitMinus_eₜ_mul_splitPlus (h : STA) :
    splitMinus (eₜ * splitPlus h) = 0 := by
  rw [splitMinus_apply, smul_eq_zero]
  right
  calc eₜ * splitPlus h - eₜ * (eₜ * splitPlus h) * i₃
      = eₜ * splitPlus h - (eₜ * eₜ) * splitPlus h * i₃ := by noncomm_ring
    _ = eₜ * splitPlus h + splitPlus h * i₃ := by rw [eₜ_mul_eₜ]; noncomm_ring
    _ = 0 := by rw [splitPlus_mul_i₃, add_neg_cancel]

private theorem splitMinus_eₜ_mul_splitMinus (h : STA) :
    splitMinus (eₜ * splitMinus h) = eₜ * splitMinus h := by
  rw [splitMinus_apply]
  have h1 : eₜ * (eₜ * splitMinus h) * i₃ = -(eₜ * splitMinus h) := by
    calc eₜ * (eₜ * splitMinus h) * i₃ = (eₜ * eₜ) * splitMinus h * i₃ := by noncomm_ring
      _ = -(splitMinus h * i₃) := by rw [eₜ_mul_eₜ]; noncomm_ring
      _ = -(eₜ * splitMinus h) := by rw [splitMinus_mul_i₃]
  rw [h1, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

private theorem splitPlus_complexSMul_splitPlus (z : ℂ) (h : STA) :
    splitPlus (z • splitPlus h) = z • splitPlus h := by
  rw [complexSMul_apply, map_add, map_smul, map_smul, splitPlus_idemp,
    splitPlus_eₜ_mul_splitPlus]

private theorem splitPlus_complexSMul_splitMinus (z : ℂ) (h : STA) :
    splitPlus (z • splitMinus h) = 0 := by
  rw [complexSMul_apply, map_add, map_smul, map_smul, splitPlus_splitMinus,
    splitPlus_eₜ_mul_splitMinus]
  simp

private theorem splitMinus_complexSMul_splitPlus (z : ℂ) (h : STA) :
    splitMinus (z • splitPlus h) = 0 := by
  rw [complexSMul_apply, map_add, map_smul, map_smul, splitMinus_splitPlus,
    splitMinus_eₜ_mul_splitPlus]
  simp

private theorem splitMinus_complexSMul_splitMinus (z : ℂ) (h : STA) :
    splitMinus (z • splitMinus h) = z • splitMinus h := by
  rw [complexSMul_apply, map_add, map_smul, map_smul, splitMinus_idemp,
    splitMinus_eₜ_mul_splitMinus]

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

private theorem sft_invSft {Φ : SpaceTime → STA} (hΦ_cont : Continuous Φ) (hΦ_int : Integrable Φ)
    (hinv_int : Integrable (invSft Φ)) (w : SpaceTime) :
    sft (invSft Φ) w = Φ w := by
  have hmp_of : MeasurePreserving (@WithLp.ofLp 2 SpaceTime) := WithLp.volume_preserving_ofLp _ _
  have h2pi_ne : 2 * Real.pi ≠ 0 := two_pi_ne_zero'
  have hneg2pi_ne : -(2 * Real.pi) ≠ 0 := neg_ne_zero.mpr h2pi_ne
  let ΦPlus : SpaceTimeL2 → STA := fun ξ ↦ splitPlus (Φ (unfreqPlus ξ))
  let ΦMinus : SpaceTimeL2 → STA := fun ξ ↦ splitMinus (Φ (unfreqMinus ξ))
  have hunfPlus_cont : Continuous unfreqPlus :=
    (continuous_const.mul (WithLp.continuous_fst 2 ℝ (EuclideanSpace ℝ (Fin 3)))).prodMk
      ((WithLp.continuous_snd 2 ℝ (EuclideanSpace ℝ (Fin 3))).const_smul (-(2 * Real.pi)))
  have hunfMinus_cont : Continuous unfreqMinus :=
    (continuous_const.mul (WithLp.continuous_fst 2 ℝ (EuclideanSpace ℝ (Fin 3)))).prodMk
      ((WithLp.continuous_snd 2 ℝ (EuclideanSpace ℝ (Fin 3))).const_smul (2 * Real.pi))
  have hΦPlus_cont : Continuous ΦPlus :=
    splitPlus.toContinuousLinearMap.continuous.comp (hΦ_cont.comp hunfPlus_cont)
  have hΦMinus_cont : Continuous ΦMinus :=
    splitMinus.toContinuousLinearMap.continuous.comp (hΦ_cont.comp hunfMinus_cont)
  have hΦPlus_int : Integrable ΦPlus := by
    have hcomp : Integrable (fun u : SpaceTime ↦ splitPlus (Φ u)) :=
      splitPlus.toContinuousLinearMap.integrable_comp hΦ_int
    have hsc := (integrable_spaceTime_scale_iff h2pi_ne hneg2pi_ne
      (fun u : SpaceTime ↦ ΦPlus (WithLp.toLp 2 u))).mp ?_
    · exact hmp_of.integrable_comp_of_integrable hsc
    · have heq : (fun v : SpaceTime ↦ ΦPlus (WithLp.toLp 2
          (v.1 / (2 * Real.pi), (1 / (-(2 * Real.pi))) • v.2))) =
          (fun v : SpaceTime ↦ splitPlus (Φ v)) := by
        funext v
        have hu : WithLp.toLp 2 (v.1 / (2 * Real.pi), (1 / (-(2 * Real.pi))) • v.2) =
            freqPlus v := by
          apply WithLp.ofLp_injective; ext <;> simp [freqPlus, div_eq_inv_mul]
        simp only [ΦPlus, hu, unfreqPlus_freqPlus]
      rw [heq]; exact hcomp
  have hΦMinus_int : Integrable ΦMinus := by
    have hcomp : Integrable (fun u : SpaceTime ↦ splitMinus (Φ u)) :=
      splitMinus.toContinuousLinearMap.integrable_comp hΦ_int
    have hsc := (integrable_spaceTime_scale_iff h2pi_ne h2pi_ne
      (fun u : SpaceTime ↦ ΦMinus (WithLp.toLp 2 u))).mp ?_
    · exact hmp_of.integrable_comp_of_integrable hsc
    · have heq : (fun v : SpaceTime ↦ ΦMinus (WithLp.toLp 2
          (v.1 / (2 * Real.pi), (1 / (2 * Real.pi)) • v.2))) =
          (fun v : SpaceTime ↦ splitMinus (Φ v)) := by
        funext v
        have hu : WithLp.toLp 2 (v.1 / (2 * Real.pi), (1 / (2 * Real.pi)) • v.2) =
            freqMinus v := by
          apply WithLp.ofLp_injective; ext <;> simp [freqMinus, div_eq_inv_mul]
        simp only [ΦMinus, hu, unfreqMinus_freqMinus]
      rw [heq]; exact hcomp
  have hsplit_plus : (fun p : SpaceTimeL2 ↦ splitPlus (invSft Φ (WithLp.ofLp p))) =
      𝓕⁻ ΦPlus := by
    funext p
    rw [invSft_eq_fourierInv_split hΦ_int]
    change splitPlus (𝓕⁻ ΦPlus p + 𝓕⁻ ΦMinus p) = 𝓕⁻ ΦPlus p
    rw [map_add]
    have h1 : splitPlus (𝓕⁻ ΦPlus p) = 𝓕⁻ ΦPlus p := by
      rw [Real.fourierInv_eq, integral_complexToReal_eq]
      have hconv_int : Integrable (fun v : SpaceTimeL2 ↦ 𝐞 ⟪v, p⟫ • ΦPlus v) := by
        have hconv := (Real.fourierIntegral_convergent_iff (-p)).mpr hΦPlus_int
        have hfeq : (fun v : SpaceTimeL2 ↦ 𝐞 (-⟪v, -p⟫) • ΦPlus v) =
            (fun v : SpaceTimeL2 ↦ 𝐞 ⟪v, p⟫ • ΦPlus v) := by
          funext v; simp [inner_neg_right]
        rwa [hfeq] at hconv
      rw [splitPlus_integral_comm volume _ hconv_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      simp only [ΦPlus, Circle.smul_def]
      exact splitPlus_complexSMul_splitPlus _ _
    have h2 : splitPlus (𝓕⁻ ΦMinus p) = 0 := by
      rw [Real.fourierInv_eq, integral_complexToReal_eq]
      have hconv_int : Integrable (fun v : SpaceTimeL2 ↦ 𝐞 ⟪v, p⟫ • ΦMinus v) := by
        have hconv := (Real.fourierIntegral_convergent_iff (-p)).mpr hΦMinus_int
        have hfeq : (fun v : SpaceTimeL2 ↦ 𝐞 (-⟪v, -p⟫) • ΦMinus v) =
            (fun v : SpaceTimeL2 ↦ 𝐞 ⟪v, p⟫ • ΦMinus v) := by
          funext v; simp [inner_neg_right]
        rwa [hfeq] at hconv
      rw [splitPlus_integral_comm volume _ hconv_int]
      trans (∫ _ : SpaceTimeL2, (0 : STA))
      · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        simp only [ΦMinus, Circle.smul_def]
        exact splitPlus_complexSMul_splitMinus _ _
      · simp
    rw [h1, h2, add_zero]
  have hsplit_minus : (fun p : SpaceTimeL2 ↦ splitMinus (invSft Φ (WithLp.ofLp p))) =
      𝓕⁻ ΦMinus := by
    funext p
    rw [invSft_eq_fourierInv_split hΦ_int]
    change splitMinus (𝓕⁻ ΦPlus p + 𝓕⁻ ΦMinus p) = 𝓕⁻ ΦMinus p
    rw [map_add]
    have h1 : splitMinus (𝓕⁻ ΦPlus p) = 0 := by
      rw [Real.fourierInv_eq, integral_complexToReal_eq]
      have hconv_int : Integrable (fun v : SpaceTimeL2 ↦ 𝐞 ⟪v, p⟫ • ΦPlus v) := by
        have hconv := (Real.fourierIntegral_convergent_iff (-p)).mpr hΦPlus_int
        have hfeq : (fun v : SpaceTimeL2 ↦ 𝐞 (-⟪v, -p⟫) • ΦPlus v) =
            (fun v : SpaceTimeL2 ↦ 𝐞 ⟪v, p⟫ • ΦPlus v) := by
          funext v; simp [inner_neg_right]
        rwa [hfeq] at hconv
      rw [splitMinus_integral_comm volume _ hconv_int]
      trans (∫ _ : SpaceTimeL2, (0 : STA))
      · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        simp only [ΦPlus, Circle.smul_def]
        exact splitMinus_complexSMul_splitPlus _ _
      · simp
    have h2 : splitMinus (𝓕⁻ ΦMinus p) = 𝓕⁻ ΦMinus p := by
      rw [Real.fourierInv_eq, integral_complexToReal_eq]
      have hconv_int : Integrable (fun v : SpaceTimeL2 ↦ 𝐞 ⟪v, p⟫ • ΦMinus v) := by
        have hconv := (Real.fourierIntegral_convergent_iff (-p)).mpr hΦMinus_int
        have hfeq : (fun v : SpaceTimeL2 ↦ 𝐞 (-⟪v, -p⟫) • ΦMinus v) =
            (fun v : SpaceTimeL2 ↦ 𝐞 ⟪v, p⟫ • ΦMinus v) := by
          funext v; simp [inner_neg_right]
        rwa [hfeq] at hconv
      rw [splitMinus_integral_comm volume _ hconv_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      simp only [ΦMinus, Circle.smul_def]
      exact splitMinus_complexSMul_splitMinus _ _
    rw [h1, h2, zero_add]
  have hFInvPlus_int : Integrable (𝓕⁻ ΦPlus) := by
    rw [← hsplit_plus]
    exact hmp_of.integrable_comp_of_integrable
      (splitPlus.toContinuousLinearMap.integrable_comp hinv_int)
  have hFInvMinus_int : Integrable (𝓕⁻ ΦMinus) := by
    rw [← hsplit_minus]
    exact hmp_of.integrable_comp_of_integrable
      (splitMinus.toContinuousLinearMap.integrable_comp hinv_int)
  have hFPlus_int : Integrable (𝓕 ΦPlus) := by
    have hneg : 𝓕 ΦPlus = fun p : SpaceTimeL2 ↦ 𝓕⁻ ΦPlus (-p) := by
      funext p
      rw [Real.fourier_eq, Real.fourierInv_eq]
      congr 1; funext v; simp [inner_neg_right]
    rw [hneg]
    exact (Measure.measurePreserving_neg
      (volume : Measure SpaceTimeL2)).integrable_comp_of_integrable hFInvPlus_int
  have hFMinus_int : Integrable (𝓕 ΦMinus) := by
    have hneg : 𝓕 ΦMinus = fun p : SpaceTimeL2 ↦ 𝓕⁻ ΦMinus (-p) := by
      funext p
      rw [Real.fourier_eq, Real.fourierInv_eq]
      congr 1; funext v; simp [inner_neg_right]
    rw [hneg]
    exact (Measure.measurePreserving_neg
      (volume : Measure SpaceTimeL2)).integrable_comp_of_integrable hFInvMinus_int
  rw [sft_eq_fourier_split hinv_int]
  change 𝓕 (fun p : SpaceTimeL2 ↦ splitPlus (invSft Φ (WithLp.ofLp p))) (freqPlus w) +
    𝓕 (fun p : SpaceTimeL2 ↦ splitMinus (invSft Φ (WithLp.ofLp p))) (freqMinus w) = Φ w
  rw [hsplit_plus, hsplit_minus,
    hΦPlus_int.fourier_fourierInv_eq hFPlus_int hΦPlus_cont.continuousAt,
    hΦMinus_int.fourier_fourierInv_eq hFMinus_int hΦMinus_cont.continuousAt]
  simp only [ΦPlus, ΦMinus, unfreqPlus_freqPlus, unfreqMinus_freqMinus]
  exact splitPlus_add_splitMinus (Φ w)

private theorem sft_mustardConv {a b : SpaceTime → STA} (ha : Integrable a) (hb : Integrable b)
    (hab : Integrable (fun w ↦ sft a w * sft b w)) (hm : Integrable (mustardConv a b))
    (w : SpaceTime) :
    sft (mustardConv a b) w = sft a w * sft b w := by
  have hm_eq : mustardConv a b = fun x : SpaceTime ↦ invSft (fun u ↦ sft a u * sft b u) x :=
    funext (mustardConv_apply a b)
  rw [hm_eq] at hm ⊢
  exact sft_invSft ((continuous_sft ha).mul (continuous_sft hb)) hab hm w

/-! ### Lemma 4.1: Chirp-Rescaled SFT Factorization of the LCST -/

/-- Lemma `\ref{lem4.1}`(1) (eq. `\ref{eq4.5}`): for $b \neq 0$, the one-sided LCST factors as
$\mathcal{L}_A[f](\boldsymbol{w}) = B\,\mathcal{F}_{\mathrm{SFT}}[f(\boldsymbol{x})
e^{i_3 \frac{a}{2b}\underline{x}^2}](w_t, \underline{w}/b)\,e^{i_3 \frac{d}{2b}\underline{w}^2}$. -/
theorem lcst_eq_sft_chirp {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (f : SpaceTime → STA)
    (w : SpaceTime) :
    lcst A f w = lcstScale (A 0 1) •
      (sft (fun x ↦ f x * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) (w.1, (1 / A 0 1) • w.2) *
        expI3 (A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2)) := by
  rw [lcst_apply_of_b_ne_zero hb, sft_apply,
    ← integral_mul_expI3 (A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2) (volume : Measure SpaceTime),
    ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [lcstKernel_apply, mul_smul_comm]
  congr 1
  have hinner : -⟪x.2, (1 / A 0 1) • w.2⟫ = -(⟪x.2, w.2⟫ / A 0 1) := by
    rw [real_inner_smul_right, one_div, inv_mul_eq_div]
  have hexp_eq :
      A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2 + A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2 - ⟪x.2, w.2⟫ / A 0 1 =
        A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2 +
          (-(⟪x.2, w.2⟫ / A 0 1) + A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2) := by ring
  rw [hinner, hexp_eq, expI3_add, expI3_add]
  noncomm_ring

/-- Lemma `\ref{lem4.1}`(2) (eq. `\ref{eq4.6}` with exact normalization `lcstScale (A 0 1)`):
rescaling the spatial frequency by $b$ relates the multivector norms of the LCST and chirped SFT. -/
theorem lcst_norm_rescaled_eq_sft_norm {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (f : SpaceTime → STA)
    (w : SpaceTime) :
    staNorm (lcst A f (w.1, A 0 1 • w.2)) =
      lcstScale (A 0 1) *
        staNorm (sft (fun x ↦ f x * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) w) := by
  rw [lcst_eq_sft_chirp hb]
  have hsc : ((1 / A 0 1) • (A 0 1 • w.2)) = w.2 := by
    rw [smul_smul, one_div_mul_cancel hb, one_smul]
  rw [hsc, ← norm_eq_staNorm, norm_smul, Real.norm_of_nonneg (le_of_lt (lcstScale_pos hb)),
    norm_eq_staNorm]
  congr 1
  simpa using staNorm_expEt_mul_mul_expI3 0 (A 1 1 / (2 * A 0 1) * ‖A 0 1 • w.2‖ ^ 2)
    (sft (fun x ↦ f x * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) w)

/-- Equivalent divided form of Lemma `\ref{lem4.1}`(2) (eq. `\ref{eq4.6}`):
$(2\pi |b|)^{3/2} |\mathcal{L}_A[f](w_t, b\underline{w})| =
|\mathcal{F}_{\mathrm{SFT}}[f(\boldsymbol{x})
e^{i_3 \frac{a}{2b}\underline{x}^2}](\boldsymbol{w})|$. -/
theorem inv_lcstScale_mul_lcst_norm_rescaled {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    (f : SpaceTime → STA) (w : SpaceTime) :
    (lcstScale (A 0 1))⁻¹ * staNorm (lcst A f (w.1, A 0 1 • w.2)) =
      staNorm (sft (fun x ↦ f x * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) w) := by
  rw [lcst_norm_rescaled_eq_sft_norm hb, inv_mul_cancel_left₀ (ne_of_gt (lcstScale_pos hb))]

/-! ### Theorem 4.2: LCST Convolution Theorem -/

/-- General noncommutative spectral factorization for the modified LCST convolution
$(f \odot_A g)$ (Theorem `\ref{thm4.2}`, eqs. `\ref{eq4.8}`–`\ref{eq4.10}`). -/
theorem lcst_lcstConv_chirped {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {f g : SpaceTime → STA}
    (hf : Integrable f) (hg : Integrable g)
    (hfg : Integrable (fun w ↦
      sft (fun y ↦ f y * expI3 (A 0 0 / (2 * A 0 1) * ‖y.2‖ ^ 2)) w * sft g w))
    (hconv : Integrable (mustardConv
      (fun y ↦ f y * expI3 (A 0 0 / (2 * A 0 1) * ‖y.2‖ ^ 2)) g))
    (w : SpaceTime) :
    lcst A (lcstConv A f g) w = lcstScale (A 0 1) •
      ((sft (fun y ↦ f y * expI3 (A 0 0 / (2 * A 0 1) * ‖y.2‖ ^ 2)) (w.1, (1 / A 0 1) • w.2) *
        sft g (w.1, (1 / A 0 1) • w.2)) * expI3 (A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2)) := by
  let fChirp : SpaceTime → STA := fun y ↦ f y * expI3 (A 0 0 / (2 * A 0 1) * ‖y.2‖ ^ 2)
  have hfChirp : Integrable fChirp := by
    refine hf.norm.mono' ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
    · exact hf.aestronglyMeasurable.mul
        (((continuous_expI3).comp
          (continuous_const.mul (continuous_snd.norm.pow 2))).aestronglyMeasurable)
    · exact le_of_eq (norm_mul_expI3 _ _)
  have hcancel :
      (fun x : SpaceTime ↦ lcstConv A f g x * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) =
      mustardConv fChirp g := by
    funext x
    rw [lcstConv_apply, mul_assoc, expI3_neg_mul, mul_one]
  rw [lcst_eq_sft_chirp hb, hcancel, sft_mustardConv hfChirp hg hfg hconv]

/-- Theorem `\ref{thm4.2}` (eq. `\ref{eq4.8}`): when
$\mathcal{F}_{\mathrm{SFT}}[g](w_t, \underline{w}/b)$ commutes with $i_3$,
$\mathcal{L}_A[f \odot_A g](\boldsymbol{w}) =
\mathcal{L}_A[f](\boldsymbol{w})\,\mathcal{F}_{\mathrm{SFT}}[g](w_t, \underline{w}/b)$. -/
theorem lcst_lcstConv {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {f g : SpaceTime → STA}
    (hf : Integrable f) (hg : Integrable g)
    (hfg : Integrable (fun w ↦
      sft (fun y ↦ f y * expI3 (A 0 0 / (2 * A 0 1) * ‖y.2‖ ^ 2)) w * sft g w))
    (hconv : Integrable (mustardConv
      (fun y ↦ f y * expI3 (A 0 0 / (2 * A 0 1) * ‖y.2‖ ^ 2)) g))
    (w : SpaceTime) (hg_comm : Commute (sft g (w.1, (1 / A 0 1) • w.2)) i₃) :
    lcst A (lcstConv A f g) w = lcst A f w * sft g (w.1, (1 / A 0 1) • w.2) := by
  rw [lcst_lcstConv_chirped hb hf hg hfg hconv w, lcst_eq_sft_chirp hb f w, smul_mul_assoc]
  congr 1
  have hcomm : sft g (w.1, (1 / A 0 1) • w.2) * expI3 (A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2) =
      expI3 (A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2) * sft g (w.1, (1 / A 0 1) • w.2) :=
    (commute_expI3_of_commute_i₃ hg_comm (A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2)).eq
  rw [mul_assoc, hcomm, ← mul_assoc]

/-! ### Theorem 5.1 & Eq. `\ref{eq5.6}`: Two-Sided LCST Inversion and Kernel Shifting -/

/-- Chirp-rescaled SFT representation of the two-sided LCST (Definition `\ref{df5.1}`). -/
theorem twoSidedLcst_eq_sft_chirp {M₁ M₂ : SL(2, ℝ)} (hb₁ : M₁ 0 1 ≠ 0) (_hb₂ : M₂ 0 1 ≠ 0)
    (h : SpaceTime → STA) (w : SpaceTime) :
    twoSidedLcst M₁ M₂ h w =
      ((1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) * lcstScale (M₂ 0 1)) •
        (expEt (M₁ 1 1 * w.1 ^ 2 / (2 * M₁ 0 1)) *
          sft (fun x ↦ expEt (M₁ 0 0 * x.1 ^ 2 / (2 * M₁ 0 1)) * h x *
            expI3 (M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2)) (w.1 / M₁ 0 1, (1 / M₂ 0 1) • w.2) *
          expI3 (M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2)) := by
  rw [twoSidedLcst_apply, sft_apply,
    ← integral_expEt_mul (M₁ 1 1 * w.1 ^ 2 / (2 * M₁ 0 1)) (volume : Measure SpaceTime),
    ← integral_mul_expI3 (M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2) (volume : Measure SpaceTime),
    ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [leftKernel_apply, rightKernel_apply, lcstKernel_apply, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul]
  congr 1
  have h1 : expEt ((M₁ 0 0 * x.1 ^ 2 + M₁ 1 1 * w.1 ^ 2 - 2 * x.1 * w.1) / (2 * M₁ 0 1)) =
      expEt (M₁ 1 1 * w.1 ^ 2 / (2 * M₁ 0 1)) *
        (expEt (-(w.1 / M₁ 0 1 * x.1)) * expEt (M₁ 0 0 * x.1 ^ 2 / (2 * M₁ 0 1))) := by
    rw [← expEt_add, ← expEt_add]
    congr 1
    field_simp [hb₁]
    ring
  have h2 : expI3 (M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2 + M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2 -
      ⟪x.2, w.2⟫ / M₂ 0 1) =
      (expI3 (M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2) * expI3 (-⟪x.2, (1 / M₂ 0 1) • w.2⟫)) *
        expI3 (M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2) := by
    rw [← expI3_add, ← expI3_add, real_inner_smul_right, one_div, inv_mul_eq_div]
    congr 1
    ring
  rw [h1, h2]
  noncomm_ring

/-- Theorem `\ref{thm5.1}` (eq. `\ref{eq5.3}`): inversion formula for the two-sided LCST
$h(\boldsymbol{x}) = \int_{\mathbb{R}^{3,1}} \mathcal{K}_{-e_t}^{M_1}(w_t, t)\,
\mathcal{L}_{M_1, M_2}[h](\boldsymbol{w})\,\mathcal{K}_{-i_3}^{M_2}(\underline{x}, \underline{w})\,
d^4\boldsymbol{w}$. -/
theorem twoSidedLcst_inversion {M₁ M₂ : SL(2, ℝ)} (hb₁ : M₁ 0 1 ≠ 0) (hb₂ : M₂ 0 1 ≠ 0)
    {h : SpaceTime → STA} (hh_cont : Continuous h) (hh_int : Integrable h)
    (hL_int : Integrable (twoSidedLcst M₁ M₂ h)) (x : SpaceTime) :
    invTwoSidedLcst M₁ M₂ (twoSidedLcst M₁ M₂ h) x = h x := by
  let hChirp : SpaceTime → STA := fun y ↦
    expEt (M₁ 0 0 * y.1 ^ 2 / (2 * M₁ 0 1)) * h y * expI3 (M₂ 0 0 / (2 * M₂ 0 1) * ‖y.2‖ ^ 2)
  have hhChirp_cont : Continuous hChirp :=
    (((continuous_expEt).comp
      ((continuous_const.mul (continuous_fst.pow 2)).div_const _)).mul hh_cont).mul
      ((continuous_expI3).comp (continuous_const.mul (continuous_snd.norm.pow 2)))
  have hhChirp_int : Integrable hChirp := by
    refine hh_int.norm.mono' ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
    · exact hhChirp_cont.aestronglyMeasurable
    · exact le_of_eq (norm_expEt_mul_mul_expI3 _ _ _)
  have hsft_int : Integrable (sft hChirp) := by
    rw [← integrable_spaceTime_scale_iff hb₁ hb₂]
    let cInv : ℝ := ((1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) * lcstScale (M₂ 0 1))⁻¹
    have hsc_eq : (fun w : SpaceTime ↦ sft hChirp (w.1 / M₁ 0 1, (1 / M₂ 0 1) • w.2)) =
        fun w : SpaceTime ↦ cInv •
          (expEt (-(M₁ 1 1 * w.1 ^ 2 / (2 * M₁ 0 1))) * twoSidedLcst M₁ M₂ h w *
            expI3 (-(M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2))) := by
      funext w
      rw [twoSidedLcst_eq_sft_chirp hb₁ hb₂ h w, mul_smul_comm, smul_mul_assoc, smul_smul]
      have hpos1 : 0 < Real.sqrt (2 * Real.pi * |M₁ 0 1|) :=
        Real.sqrt_pos.mpr (mul_pos Real.two_pi_pos (abs_pos.mpr hb₁))
      have hne : (1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) * lcstScale (M₂ 0 1) ≠ 0 :=
        mul_ne_zero (one_div_ne_zero (ne_of_gt hpos1)) (ne_of_gt (lcstScale_pos hb₂))
      have hcInv : cInv * ((1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) * lcstScale (M₂ 0 1)) = 1 :=
        inv_mul_cancel₀ hne
      rw [hcInv, one_smul]
      symm
      calc expEt (-(M₁ 1 1 * w.1 ^ 2 / (2 * M₁ 0 1))) *
            (expEt (M₁ 1 1 * w.1 ^ 2 / (2 * M₁ 0 1)) *
              sft hChirp (w.1 / M₁ 0 1, (1 / M₂ 0 1) • w.2) *
              expI3 (M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2)) *
            expI3 (-(M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2))
          = (expEt (-(M₁ 1 1 * w.1 ^ 2 / (2 * M₁ 0 1))) *
                expEt (M₁ 1 1 * w.1 ^ 2 / (2 * M₁ 0 1))) *
              sft hChirp (w.1 / M₁ 0 1, (1 / M₂ 0 1) • w.2) *
              (expI3 (M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2) *
                expI3 (-(M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2))) := by noncomm_ring
        _ = sft hChirp (w.1 / M₁ 0 1, (1 / M₂ 0 1) • w.2) := by
            rw [expEt_neg_mul, expI3_mul_neg]; noncomm_ring
    rw [hsc_eq]
    refine (hL_int.norm.const_mul |cInv|).mono' ?_ (Filter.Eventually.of_forall fun w ↦ ?_)
    · exact ((((continuous_expEt).comp
        ((continuous_const.mul (continuous_fst.pow 2)).div_const _).neg).aestronglyMeasurable.mul
        hL_int.aestronglyMeasurable).mul
        (((continuous_expI3).comp
          (continuous_const.mul (continuous_snd.norm.pow 2)).neg).aestronglyMeasurable)).const_smul
        cInv
    · rw [norm_smul, Real.norm_eq_abs, norm_expEt_mul_mul_expI3]
  rw [invTwoSidedLcst_apply]
  have hrew : (fun w : SpaceTime ↦ leftKernelNeg M₁ w.1 x.1 * twoSidedLcst M₁ M₂ h w *
      rightKernelNeg M₂ x.2 w.2) =
      fun w : SpaceTime ↦
        ((1 / (2 * Real.pi * |M₁ 0 1|)) * (lcstScale (M₂ 0 1)) ^ (2 : ℕ)) •
          (expEt (-(M₁ 0 0 * x.1 ^ 2 / (2 * M₁ 0 1))) *
            (expEt ((w.1 / M₁ 0 1) * x.1) * sft hChirp (w.1 / M₁ 0 1, (1 / M₂ 0 1) • w.2) *
              expI3 (⟪x.2, (1 / M₂ 0 1) • w.2⟫)) *
            expI3 (-(M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2))) := by
    funext w
    rw [leftKernelNeg_apply, rightKernelNeg_apply, lcstKernelNeg_apply,
      twoSidedLcst_eq_sft_chirp hb₁ hb₂ h w]
    have hsq1 : (1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) *
        (1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) = 1 / (2 * Real.pi * |M₁ 0 1|) := by
      rw [one_div_mul_one_div, ← sq, Real.sq_sqrt
        (mul_nonneg (le_of_lt Real.two_pi_pos) (abs_nonneg _))]
    have hL1 : expEt (-((M₁ 0 0 * x.1 ^ 2 + M₁ 1 1 * w.1 ^ 2 - 2 * x.1 * w.1) / (2 * M₁ 0 1))) *
        expEt (M₁ 1 1 * w.1 ^ 2 / (2 * M₁ 0 1)) =
        expEt (-(M₁ 0 0 * x.1 ^ 2 / (2 * M₁ 0 1))) * expEt ((w.1 / M₁ 0 1) * x.1) := by
      rw [← expEt_add, ← expEt_add]
      congr 1
      field_simp [hb₁]
      ring
    have hR1 : expI3 (M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2) *
        expI3 (-(M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2 + M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2 -
          ⟪x.2, w.2⟫ / M₂ 0 1)) =
        expI3 (⟪x.2, (1 / M₂ 0 1) • w.2⟫) * expI3 (-(M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2)) := by
      rw [← expI3_add, ← expI3_add, real_inner_smul_right, one_div, inv_mul_eq_div]
      congr 1
      ring
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    · calc lcstScale (M₂ 0 1) * ((1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|) * lcstScale (M₂ 0 1)) *
              (1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)))
          = ((1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) * (1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|))) *
              (lcstScale (M₂ 0 1) ^ (2 : ℕ)) := by ring
        _ = (1 / (2 * Real.pi * |M₁ 0 1|)) * (lcstScale (M₂ 0 1) ^ (2 : ℕ)) := by rw [hsq1]
    · calc expEt (-((M₁ 0 0 * x.1 ^ 2 + M₁ 1 1 * w.1 ^ 2 - 2 * x.1 * w.1) / (2 * M₁ 0 1))) *
            (expEt (M₁ 1 1 * w.1 ^ 2 / (2 * M₁ 0 1)) *
              sft hChirp (w.1 / M₁ 0 1, (1 / M₂ 0 1) • w.2) *
              expI3 (M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2)) *
            expI3 (-(M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2 + M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2 -
              ⟪x.2, w.2⟫ / M₂ 0 1))
          = (expEt (-((M₁ 0 0 * x.1 ^ 2 + M₁ 1 1 * w.1 ^ 2 - 2 * x.1 * w.1) / (2 * M₁ 0 1))) *
              expEt (M₁ 1 1 * w.1 ^ 2 / (2 * M₁ 0 1))) *
              sft hChirp (w.1 / M₁ 0 1, (1 / M₂ 0 1) • w.2) *
              (expI3 (M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2) *
                expI3 (-(M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2 + M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2 -
                  ⟪x.2, w.2⟫ / M₂ 0 1))) := by noncomm_ring
        _ = (expEt (-(M₁ 0 0 * x.1 ^ 2 / (2 * M₁ 0 1))) * expEt ((w.1 / M₁ 0 1) * x.1)) *
              sft hChirp (w.1 / M₁ 0 1, (1 / M₂ 0 1) • w.2) *
              (expI3 (⟪x.2, (1 / M₂ 0 1) • w.2⟫) *
                expI3 (-(M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2))) := by
            rw [hL1, hR1]
        _ = expEt (-(M₁ 0 0 * x.1 ^ 2 / (2 * M₁ 0 1))) *
              (expEt ((w.1 / M₁ 0 1) * x.1) * sft hChirp (w.1 / M₁ 0 1, (1 / M₂ 0 1) • w.2) *
                expI3 (⟪x.2, (1 / M₂ 0 1) • w.2⟫)) *
              expI3 (-(M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2)) := by noncomm_ring
  rw [hrew, integral_smul,
    integral_mul_expI3 (-(M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2)) (β := SpaceTime)
      (volume : Measure SpaceTime)
      (fun a : SpaceTime ↦ expEt (-(M₁ 0 0 * x.1 ^ 2 / (2 * M₁ 0 1))) *
        (expEt (a.1 / M₁ 0 1 * x.1) * sft hChirp (a.1 / M₁ 0 1, (1 / M₂ 0 1) • a.2) *
          expI3 ⟪x.2, (1 / M₂ 0 1) • a.2⟫)),
    integral_expEt_mul (-(M₁ 0 0 * x.1 ^ 2 / (2 * M₁ 0 1))) (β := SpaceTime)
      (volume : Measure SpaceTime)
      (fun a : SpaceTime ↦ expEt (a.1 / M₁ 0 1 * x.1) *
        sft hChirp (a.1 / M₁ 0 1, (1 / M₂ 0 1) • a.2) * expI3 ⟪x.2, (1 / M₂ 0 1) • a.2⟫)]
  have hsc := integral_spaceTime_scale hb₁ hb₂
    (fun u : SpaceTime ↦ expEt (u.1 * x.1) * sft hChirp u * expI3 (⟪x.2, u.2⟫))
  rw [hsc, mul_smul_comm, smul_mul_assoc, smul_smul]
  have hlcst_sq : (lcstScale (M₂ 0 1)) ^ (2 : ℕ) * |M₂ 0 1| ^ (3 : ℕ) =
      (1 / (2 * Real.pi)) ^ (3 : ℕ) := by
    rw [lcstScale_def]
    have hpos : 0 < 2 * Real.pi * |M₂ 0 1| := mul_pos Real.two_pi_pos (abs_pos.mpr hb₂)
    have hrpow : ((2 * Real.pi * |M₂ 0 1|) ^ (-(3 / 2 : ℝ))) ^ (2 : ℕ) =
        (2 * Real.pi * |M₂ 0 1|) ^ (-(3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hpos)]
      norm_num
    have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [hrpow, Real.rpow_neg (le_of_lt hpos), h3, Real.rpow_natCast, mul_pow, mul_inv,
      inv_mul_cancel_right₀ (pow_ne_zero 3 (abs_ne_zero.mpr hb₂)), one_div, inv_pow]
  have htot : ((1 / (2 * Real.pi * |M₁ 0 1|)) * (lcstScale (M₂ 0 1)) ^ (2 : ℕ)) *
      (|M₁ 0 1| * |M₂ 0 1| ^ (3 : ℕ)) = (1 / (2 * Real.pi)) ^ (4 : ℕ) := by
    calc ((1 / (2 * Real.pi * |M₁ 0 1|)) * (lcstScale (M₂ 0 1)) ^ (2 : ℕ)) *
          (|M₁ 0 1| * |M₂ 0 1| ^ (3 : ℕ))
        = ((1 / (2 * Real.pi * |M₁ 0 1|)) * |M₁ 0 1|) *
            ((lcstScale (M₂ 0 1)) ^ (2 : ℕ) * |M₂ 0 1| ^ (3 : ℕ)) := by ring
      _ = (1 / (2 * Real.pi)) * (1 / (2 * Real.pi)) ^ (3 : ℕ) := by
          rw [hlcst_sq]; field_simp [abs_ne_zero.mpr hb₁]
      _ = (1 / (2 * Real.pi)) ^ (4 : ℕ) := by ring
  rw [htot, ← smul_mul_assoc, ← mul_smul_comm, ← invSft_apply,
    sft_inversion hhChirp_cont hhChirp_int hsft_int x]
  dsimp only [hChirp]
  calc expEt (-(M₁ 0 0 * x.1 ^ 2 / (2 * M₁ 0 1))) *
        (expEt (M₁ 0 0 * x.1 ^ 2 / (2 * M₁ 0 1)) * h x *
          expI3 (M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2)) *
        expI3 (-(M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2))
      = (expEt (-(M₁ 0 0 * x.1 ^ 2 / (2 * M₁ 0 1))) *
            expEt (M₁ 0 0 * x.1 ^ 2 / (2 * M₁ 0 1))) * h x *
          (expI3 (M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2) *
            expI3 (-(M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2))) := by noncomm_ring
    _ = h x := by rw [expEt_neg_mul, expI3_mul_neg]; noncomm_ring

/-- Right-inversion of the two-sided LCST
(`twoSidedLcst M₁ M₂ (invTwoSidedLcst M₁ M₂ H) w = H w`). -/
theorem twoSidedLcst_invTwoSidedLcst {M₁ M₂ : SL(2, ℝ)} (hb₁ : M₁ 0 1 ≠ 0) (hb₂ : M₂ 0 1 ≠ 0)
    {H : SpaceTime → STA} (hH_cont : Continuous H) (hH_int : Integrable H)
    (hinv_int : Integrable (invTwoSidedLcst M₁ M₂ H)) (w : SpaceTime) :
    twoSidedLcst M₁ M₂ (invTwoSidedLcst M₁ M₂ H) w = H w := by
  have hb₁' : (M₁⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by
    rw [Matrix.SpecialLinearGroup.inv_apply_zero_one]
    exact neg_ne_zero.mpr hb₁
  have hb₂' : (M₂⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by
    rw [Matrix.SpecialLinearGroup.inv_apply_zero_one]
    exact neg_ne_zero.mpr hb₂
  have hleft_eq : ∀ wₜ t : ℝ, leftKernelNeg M₁ wₜ t = leftKernel M₁⁻¹ t wₜ := by
    intro wₜ t
    rw [leftKernelNeg_apply, leftKernel_apply]
    simp only [Matrix.SpecialLinearGroup.inv_apply_zero_zero,
      Matrix.SpecialLinearGroup.inv_apply_zero_one,
      Matrix.SpecialLinearGroup.inv_apply_one_one, abs_neg]
    congr 2
    field_simp [hb₁]
    ring
  have hright_eq :
      ∀ y u : EuclideanSpace ℝ (Fin 3), rightKernelNeg M₂ y u = rightKernel M₂⁻¹ u y := by
    intro y u
    rw [rightKernelNeg_apply, lcstKernelNeg_apply, rightKernel_apply, lcstKernel_apply]
    simp only [Matrix.SpecialLinearGroup.inv_apply_zero_zero,
      Matrix.SpecialLinearGroup.inv_apply_zero_one,
      Matrix.SpecialLinearGroup.inv_apply_one_one, lcstScale_def, abs_neg]
    congr 2
    rw [real_inner_comm]
    field_simp [hb₂]
    ring
  have hinv_eq : invTwoSidedLcst M₁ M₂ H = twoSidedLcst M₁⁻¹ M₂⁻¹ H := by
    funext x
    rw [invTwoSidedLcst_apply, twoSidedLcst_apply]
    simp_rw [hleft_eq, hright_eq]
  have hinv_eq2 : ∀ u : SpaceTime,
      twoSidedLcst M₁ M₂ (twoSidedLcst M₁⁻¹ M₂⁻¹ H) u =
        invTwoSidedLcst M₁⁻¹ M₂⁻¹ (twoSidedLcst M₁⁻¹ M₂⁻¹ H) u := by
    intro u
    rw [twoSidedLcst_apply, invTwoSidedLcst_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hL : leftKernel M₁ u.1 y.1 = leftKernelNeg M₁⁻¹ y.1 u.1 := by
      rw [leftKernel_apply, leftKernelNeg_apply]
      simp only [Matrix.SpecialLinearGroup.inv_apply_zero_zero,
        Matrix.SpecialLinearGroup.inv_apply_zero_one,
        Matrix.SpecialLinearGroup.inv_apply_one_one, abs_neg]
      congr 2
      field_simp [hb₁]
      ring
    have hR : rightKernel M₂ y.2 u.2 = rightKernelNeg M₂⁻¹ u.2 y.2 := by
      rw [rightKernel_apply, lcstKernel_apply, rightKernelNeg_apply, lcstKernelNeg_apply]
      simp only [Matrix.SpecialLinearGroup.inv_apply_zero_zero,
        Matrix.SpecialLinearGroup.inv_apply_zero_one,
        Matrix.SpecialLinearGroup.inv_apply_one_one, lcstScale_def, abs_neg]
      congr 2
      rw [real_inner_comm]
      field_simp [hb₂]
      ring
    rw [hL, hR]
  rw [hinv_eq] at hinv_int ⊢
  rw [hinv_eq2, twoSidedLcst_inversion hb₁' hb₂' hH_cont hH_int hinv_int w]

/-- Left temporal kernel shifting across $h_+$ (eq. `\ref{eq5.6}`). -/
theorem leftKernel_mul_splitPlus (M₁ : SL(2, ℝ)) (wₜ t : ℝ) (h : STA) :
    leftKernel M₁ wₜ t * splitPlus h =
      splitPlus h * ((1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) •
        expI3 (-((M₁ 0 0 * t ^ 2 + M₁ 1 1 * wₜ ^ 2 - 2 * t * wₜ) / (2 * M₁ 0 1)))) := by
  rw [leftKernel_apply, smul_mul_assoc, mul_smul_comm, expEt_mul_splitPlus]

/-- Left temporal kernel shifting across $h_-$ (eq. `\ref{eq5.6}`). -/
theorem leftKernel_mul_splitMinus (M₁ : SL(2, ℝ)) (wₜ t : ℝ) (h : STA) :
    leftKernel M₁ wₜ t * splitMinus h =
      splitMinus h * ((1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) •
        expI3 ((M₁ 0 0 * t ^ 2 + M₁ 1 1 * wₜ ^ 2 - 2 * t * wₜ) / (2 * M₁ 0 1))) := by
  rw [leftKernel_apply, smul_mul_assoc, mul_smul_comm, expEt_mul_splitMinus]

/-- Right spatial kernel shifting across $h_+$ (eq. `\ref{eq5.6}`). -/
theorem splitPlus_mul_rightKernel (M₂ : SL(2, ℝ)) (x w : EuclideanSpace ℝ (Fin 3)) (h : STA) :
    splitPlus h * rightKernel M₂ x w =
      (lcstScale (M₂ 0 1) •
        expEt (-(M₂ 0 0 / (2 * M₂ 0 1) * ‖x‖ ^ 2 + M₂ 1 1 / (2 * M₂ 0 1) * ‖w‖ ^ 2 -
          ⟪x, w⟫ / M₂ 0 1))) * splitPlus h := by
  rw [rightKernel_apply, lcstKernel_apply, mul_smul_comm, smul_mul_assoc, splitPlus_mul_expI3]

/-- Right spatial kernel shifting across $h_-$ (eq. `\ref{eq5.6}`). -/
theorem splitMinus_mul_rightKernel (M₂ : SL(2, ℝ)) (x w : EuclideanSpace ℝ (Fin 3))
    (h : STA) :
    splitMinus h * rightKernel M₂ x w =
      (lcstScale (M₂ 0 1) •
        expEt (M₂ 0 0 / (2 * M₂ 0 1) * ‖x‖ ^ 2 + M₂ 1 1 / (2 * M₂ 0 1) * ‖w‖ ^ 2 -
          ⟪x, w⟫ / M₂ 0 1)) * splitMinus h := by
  rw [rightKernel_apply, lcstKernel_apply, mul_smul_comm, smul_mul_assoc, splitMinus_mul_expI3]

/-- Combined two-sided kernel shifting across $h_+$ (eq. `\ref{eq5.6}`). -/
theorem kernel_shift_split_plus (M₁ M₂ : SL(2, ℝ)) (wₜ t : ℝ)
    (x w : EuclideanSpace ℝ (Fin 3)) (h : STA) :
    leftKernel M₁ wₜ t * splitPlus h * rightKernel M₂ x w =
      ((1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) * lcstScale (M₂ 0 1)) •
        (expEt ((M₁ 0 0 * t ^ 2 + M₁ 1 1 * wₜ ^ 2 - 2 * t * wₜ) / (2 * M₁ 0 1) -
          (M₂ 0 0 / (2 * M₂ 0 1) * ‖x‖ ^ 2 + M₂ 1 1 / (2 * M₂ 0 1) * ‖w‖ ^ 2 - ⟪x, w⟫ / M₂ 0 1)) *
          splitPlus h) := by
  rw [mul_assoc, splitPlus_mul_rightKernel, leftKernel_apply, smul_mul_assoc, ← mul_assoc,
    mul_smul_comm, smul_mul_assoc, smul_smul, ← expEt_add, ← sub_eq_add_neg]

/-- Combined two-sided kernel shifting across $h_-$ (eq. `\ref{eq5.6}`). -/
theorem kernel_shift_split_minus (M₁ M₂ : SL(2, ℝ)) (wₜ t : ℝ)
    (x w : EuclideanSpace ℝ (Fin 3)) (h : STA) :
    leftKernel M₁ wₜ t * splitMinus h * rightKernel M₂ x w =
      ((1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) * lcstScale (M₂ 0 1)) •
        (expEt ((M₁ 0 0 * t ^ 2 + M₁ 1 1 * wₜ ^ 2 - 2 * t * wₜ) / (2 * M₁ 0 1) +
          (M₂ 0 0 / (2 * M₂ 0 1) * ‖x‖ ^ 2 + M₂ 1 1 / (2 * M₂ 0 1) * ‖w‖ ^ 2 - ⟪x, w⟫ / M₂ 0 1)) *
          splitMinus h) := by
  rw [mul_assoc, splitMinus_mul_rightKernel, leftKernel_apply, smul_mul_assoc, ← mul_assoc,
    mul_smul_comm, smul_mul_assoc, smul_smul, ← expEt_add]

/-! ### Theorem 5.3: Two-Sided LCST Convolution Theorem -/

/-- Theorem `\ref{thm5.3}` (eq. `\ref{eq5.11}`): the two-sided LCST maps the convolution
$(f \star_N g)$ to the pointwise product
$\lambda_{e_t}(\boldsymbol{w})\,\mathcal{L}_{M_1, M_2}[f](\boldsymbol{w})\,
\mathcal{L}_{M_1, M_2}[g](\boldsymbol{w})$. -/
theorem twoSidedLcst_twoSidedLcstConv {M₁ M₂ : SL(2, ℝ)} (hb₁ : M₁ 0 1 ≠ 0) (hb₂ : M₂ 0 1 ≠ 0)
    {f g : SpaceTime → STA} (hf : Integrable f) (hg : Integrable g)
    (hfg : Integrable (fun w ↦
      lambdaEt M₁ M₂ w * twoSidedLcst M₁ M₂ f w * twoSidedLcst M₁ M₂ g w))
    (hconv : Integrable (twoSidedLcstConv M₁ M₂ f g)) (w : SpaceTime) :
    twoSidedLcst M₁ M₂ (twoSidedLcstConv M₁ M₂ f g) w =
      lambdaEt M₁ M₂ w * twoSidedLcst M₁ M₂ f w * twoSidedLcst M₁ M₂ g w := by
  have hcont_two : ∀ u : SpaceTime → STA, Integrable u → Continuous (twoSidedLcst M₁ M₂ u) := by
    intro u hu
    have h_eq : twoSidedLcst M₁ M₂ u = fun w' : SpaceTime ↦
        ((1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) * lcstScale (M₂ 0 1)) •
          (expEt (M₁ 1 1 * w'.1 ^ 2 / (2 * M₁ 0 1)) *
            sft (fun x ↦ expEt (M₁ 0 0 * x.1 ^ 2 / (2 * M₁ 0 1)) * u x *
              expI3 (M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2)) (w'.1 / M₁ 0 1, (1 / M₂ 0 1) • w'.2) *
            expI3 (M₂ 1 1 / (2 * M₂ 0 1) * ‖w'.2‖ ^ 2)) :=
      funext (twoSidedLcst_eq_sft_chirp hb₁ hb₂ u)
    rw [h_eq]
    have hu_chirp : Integrable (fun x : SpaceTime ↦
        expEt (M₁ 0 0 * x.1 ^ 2 / (2 * M₁ 0 1)) * u x *
          expI3 (M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2)) := by
      refine hu.norm.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
      · exact ((((continuous_expEt).comp
          ((continuous_const.mul (continuous_fst.pow 2)).div_const _)).aestronglyMeasurable.mul
          hu.aestronglyMeasurable).mul
          (((continuous_expI3).comp
            (continuous_const.mul (continuous_snd.norm.pow 2))).aestronglyMeasurable))
      · exact le_of_eq (norm_expEt_mul_mul_expI3 _ _ _)
    refine Continuous.const_smul
      (c := (1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) * lcstScale (M₂ 0 1)) ?_
    have h1c : Continuous (fun w' : SpaceTime ↦ expEt (M₁ 1 1 * w'.1 ^ 2 / (2 * M₁ 0 1))) :=
      continuous_expEt.comp
        (((continuous_const : Continuous fun _ : SpaceTime ↦ M₁ 1 1).mul
          ((continuous_fst : Continuous fun w' : SpaceTime ↦ w'.1).pow 2)).div_const (2 * M₁ 0 1))
    have h2c : Continuous (fun w' : SpaceTime ↦
        sft (fun x ↦ expEt (M₁ 0 0 * x.1 ^ 2 / (2 * M₁ 0 1)) * u x *
          expI3 (M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2)) (w'.1 / M₁ 0 1, (1 / M₂ 0 1) • w'.2)) :=
      (continuous_sft hu_chirp).comp
        (((continuous_fst : Continuous fun w' : SpaceTime ↦ w'.1).div_const (M₁ 0 1)).prodMk
          ((continuous_const : Continuous fun _ : SpaceTime ↦ (1 / M₂ 0 1 : ℝ)).smul
            (continuous_snd : Continuous fun w' : SpaceTime ↦ w'.2)))
    have h3c : Continuous (fun w' : SpaceTime ↦ expI3 (M₂ 1 1 / (2 * M₂ 0 1) * ‖w'.2‖ ^ 2)) :=
      continuous_expI3.comp (by fun_prop)
    exact (h1c.mul h2c).mul h3c
  have hcont_H : Continuous (fun w' ↦
      lambdaEt M₁ M₂ w' * twoSidedLcst M₁ M₂ f w' * twoSidedLcst M₁ M₂ g w') := by
    have hcont_lam : Continuous (lambdaEt M₁ M₂) := by
      have hlam_eq : lambdaEt M₁ M₂ = fun w' : SpaceTime ↦
          ((2 * Real.pi) ^ (2 : ℕ) * Real.sqrt |M₁ 0 1| * |M₂ 0 1| ^ (7 / 2 : ℝ)) •
            expEt (M₁ 1 1 * w'.1 ^ 2 / (2 * M₁ 0 1) + M₂ 1 1 * ‖w'.2‖ ^ 2 / (2 * M₂ 0 1)) :=
        funext (lambdaEt_apply M₁ M₂)
      rw [hlam_eq]
      refine Continuous.const_smul
        (c := (2 * Real.pi) ^ (2 : ℕ) * Real.sqrt |M₁ 0 1| * |M₂ 0 1| ^ (7 / 2 : ℝ)) ?_
      exact continuous_expEt.comp (by fun_prop)
    exact (hcont_lam.mul (hcont_two f hf)).mul (hcont_two g hg)
  have hbridge : twoSidedLcstConv M₁ M₂ f g =
      invTwoSidedLcst M₁ M₂ (fun w' ↦
        lambdaEt M₁ M₂ w' * twoSidedLcst M₁ M₂ f w' * twoSidedLcst M₁ M₂ g w') := by
    funext x
    rw [twoSidedLcstConv_apply, invTwoSidedLcst_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w' ↦ ?_)
    have hcomm_left : lambdaEt M₁ M₂ w' * leftKernelNeg M₁ w'.1 x.1 =
        leftKernelNeg M₁ w'.1 x.1 * lambdaEt M₁ M₂ w' := by
      rw [lambdaEt_apply, leftKernelNeg_apply, smul_mul_assoc, mul_smul_comm,
        smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm, ← smul_smul, commute_expEt_left]
    have hker_int : ∀ u : SpaceTime → STA, Integrable u →
        Integrable
          (fun v : SpaceTime ↦ leftKernel M₁ w'.1 v.1 * u v * rightKernel M₂ v.2 w'.2) := by
      intro u hu
      refine (hu.norm.const_mul
        ((1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) * lcstScale (M₂ 0 1))).mono' ?_
        (Filter.Eventually.of_forall fun v ↦ ?_)
      · have hk1 : Continuous (fun v : SpaceTime ↦ leftKernel M₁ w'.1 v.1) := by
          have hk1_eq : (fun v : SpaceTime ↦ leftKernel M₁ w'.1 v.1) =
              fun v : SpaceTime ↦ (1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) •
                expEt ((M₁ 0 0 * v.1 ^ 2 + M₁ 1 1 * w'.1 ^ 2 - 2 * v.1 * w'.1) / (2 * M₁ 0 1)) :=
            funext fun v ↦ leftKernel_apply M₁ w'.1 v.1
          rw [hk1_eq]
          refine Continuous.const_smul
            (c := 1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) ?_
          exact continuous_expEt.comp (by fun_prop)
        have hk2 : Continuous (fun v : SpaceTime ↦ rightKernel M₂ v.2 w'.2) := by
          have hk2_eq : (fun v : SpaceTime ↦ rightKernel M₂ v.2 w'.2) =
              fun v : SpaceTime ↦ lcstScale (M₂ 0 1) •
                expI3 (M₂ 0 0 / (2 * M₂ 0 1) * ‖v.2‖ ^ 2 + M₂ 1 1 / (2 * M₂ 0 1) * ‖w'.2‖ ^ 2 -
                  ⟪v.2, w'.2⟫ / M₂ 0 1) :=
            funext fun v ↦ by rw [rightKernel_apply, lcstKernel_apply]
          rw [hk2_eq]
          refine Continuous.const_smul (c := lcstScale (M₂ 0 1)) ?_
          exact continuous_expI3.comp (by fun_prop)
        exact (hk1.aestronglyMeasurable.mul hu.aestronglyMeasurable).mul hk2.aestronglyMeasurable
      · rw [leftKernel_apply, rightKernel_apply, lcstKernel_apply, smul_mul_assoc, smul_mul_assoc,
          mul_smul_comm, smul_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg (by positivity)
            (le_of_lt (lcstScale_pos hb₂))), norm_expEt_mul_mul_expI3]
    have h1 : (fun y : SpaceTime ↦ ∫ z : SpaceTime,
        lambdaEt M₁ M₂ w' * leftKernelNeg M₁ w'.1 x.1 * leftKernel M₁ w'.1 y.1 * f y *
          rightKernel M₂ y.2 w'.2 * leftKernel M₁ w'.1 z.1 * g z * rightKernel M₂ z.2 w'.2 *
          rightKernelNeg M₂ x.2 w'.2) =
        fun y : SpaceTime ↦
          ((leftKernelNeg M₁ w'.1 x.1 * lambdaEt M₁ M₂ w') *
            (leftKernel M₁ w'.1 y.1 * f y * rightKernel M₂ y.2 w'.2)) *
            twoSidedLcst M₁ M₂ g w' * rightKernelNeg M₂ x.2 w'.2 := by
      funext y
      have hL := (mulLeftSTACLM ((leftKernelNeg M₁ w'.1 x.1 * lambdaEt M₁ M₂ w') *
        (leftKernel M₁ w'.1 y.1 * f y * rightKernel M₂ y.2 w'.2))).integral_comp_comm
        (hker_int g hg)
      have hR := (mulRightSTACLM (rightKernelNeg M₂ x.2 w'.2)).integral_comp_comm
        ((mulLeftSTACLM ((leftKernelNeg M₁ w'.1 x.1 * lambdaEt M₁ M₂ w') *
          (leftKernel M₁ w'.1 y.1 * f y * rightKernel M₂ y.2 w'.2))).integrable_comp
          (hker_int g hg))
      simp only [mulLeftSTACLM_apply, mulRightSTACLM_apply] at hL hR
      have hrew_z : (fun z : SpaceTime ↦
          lambdaEt M₁ M₂ w' * leftKernelNeg M₁ w'.1 x.1 * leftKernel M₁ w'.1 y.1 * f y *
            rightKernel M₂ y.2 w'.2 * leftKernel M₁ w'.1 z.1 * g z * rightKernel M₂ z.2 w'.2 *
            rightKernelNeg M₂ x.2 w'.2) =
          fun z : SpaceTime ↦
            ((leftKernelNeg M₁ w'.1 x.1 * lambdaEt M₁ M₂ w') *
              (leftKernel M₁ w'.1 y.1 * f y * rightKernel M₂ y.2 w'.2)) *
              (leftKernel M₁ w'.1 z.1 * g z * rightKernel M₂ z.2 w'.2) *
              rightKernelNeg M₂ x.2 w'.2 := by
        funext z
        calc lambdaEt M₁ M₂ w' * leftKernelNeg M₁ w'.1 x.1 * leftKernel M₁ w'.1 y.1 * f y *
              rightKernel M₂ y.2 w'.2 * leftKernel M₁ w'.1 z.1 * g z * rightKernel M₂ z.2 w'.2 *
              rightKernelNeg M₂ x.2 w'.2
            = ((lambdaEt M₁ M₂ w' * leftKernelNeg M₁ w'.1 x.1) *
                (leftKernel M₁ w'.1 y.1 * f y * rightKernel M₂ y.2 w'.2)) *
                (leftKernel M₁ w'.1 z.1 * g z * rightKernel M₂ z.2 w'.2) *
                rightKernelNeg M₂ x.2 w'.2 := by noncomm_ring
          _ = ((leftKernelNeg M₁ w'.1 x.1 * lambdaEt M₁ M₂ w') *
                (leftKernel M₁ w'.1 y.1 * f y * rightKernel M₂ y.2 w'.2)) *
                (leftKernel M₁ w'.1 z.1 * g z * rightKernel M₂ z.2 w'.2) *
                rightKernelNeg M₂ x.2 w'.2 := by rw [hcomm_left]
      rw [hrew_z, hR, hL, twoSidedLcst_apply]
    simp_rw [h1]
    have hL2 := (mulLeftSTACLM
      (leftKernelNeg M₁ w'.1 x.1 * lambdaEt M₁ M₂ w')).integral_comp_comm (hker_int f hf)
    have hR2 := (mulRightSTACLM (twoSidedLcst M₁ M₂ g w')).integral_comp_comm
      ((mulLeftSTACLM
        (leftKernelNeg M₁ w'.1 x.1 * lambdaEt M₁ M₂ w')).integrable_comp (hker_int f hf))
    have hR3 := (mulRightSTACLM (rightKernelNeg M₂ x.2 w'.2)).integral_comp_comm
      ((mulRightSTACLM (twoSidedLcst M₁ M₂ g w')).integrable_comp
        ((mulLeftSTACLM
          (leftKernelNeg M₁ w'.1 x.1 * lambdaEt M₁ M₂ w')).integrable_comp (hker_int f hf)))
    simp only [mulLeftSTACLM_apply, mulRightSTACLM_apply] at hL2 hR2 hR3
    rw [hR3, hR2, hL2]
    simp only [twoSidedLcst_apply, ← mul_assoc]
  rw [hbridge] at hconv ⊢
  exact twoSidedLcst_invTwoSidedLcst hb₁ hb₂ hcont_H hfg hconv w

end Papers.arxiv_2405_10990
