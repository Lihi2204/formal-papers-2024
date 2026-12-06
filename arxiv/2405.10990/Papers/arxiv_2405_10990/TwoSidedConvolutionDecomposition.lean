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
# Two-Sided LCST Convolution Decomposition

This module formalizes Theorem `\ref{thm5.2}` (Section 5 of `arXiv:2405.10990v1`), establishing
the repaired eight-term decomposition of the two-sided LCST convolution
$(f \star_N g)(\boldsymbol{x})$ with residual quadratic chirp factors
(`twoSidedLcstConv_eq_eight_chirped_stConv`) and its specialization to the zero-diagonal case
$A_1 = D_1 = A_2 = D_2 = 0$ (`twoSidedLcstConv_eq_eight_stConv_of_zero_diag`).

## Main results

* `Papers.arxiv_2405_10990.twoSidedLcstConv_eq_eight_chirped_stConv`: general eight-term
  decomposition for $B_1, B_2 \neq 0$ and $D_1 = D_2 = 0$ with residual quadratic phase factors
  (Erratum 6 repair, eqs. `\ref{eq5.8}`–`\ref{eq5.10}`).
* `Papers.arxiv_2405_10990.twoSidedLcstConv_eq_eight_stConv_of_zero_diag`: zero-diagonal
  specialization $(f \star_N g)(\boldsymbol{x}) = |B_2|^2 (f \star_M g)(\boldsymbol{x})$ when
  $A_1 = D_1 = A_2 = D_2 = 0$ (eq. `\ref{eq5.8}`).

## Source correspondence

* Section 5: Theorem `\ref{thm5.2}` and equations (`\ref{eq5.8}`)–(`\ref{eq5.10}`).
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

private theorem splitPlus_idemp (h : STA) : splitPlus (splitPlus h) = splitPlus h := by
  conv_lhs => rw [splitPlus_apply]
  rw [eₜ_mul_splitPlus_mul_i₃, ← two_smul ℝ, smul_smul]
  norm_num

private theorem splitMinus_idemp (h : STA) : splitMinus (splitMinus h) = splitMinus h := by
  conv_lhs => rw [splitMinus_apply]
  rw [eₜ_mul_splitMinus_mul_i₃, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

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

private noncomputable def spaceTimeSignHomeo {s₁ s₂ : ℝ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) :
    SpaceTime ≃ₜ SpaceTime :=
  Homeomorph.prodCongr
    (Homeomorph.mulLeft₀ s₁ (fun h ↦ by simp [h] at hs₁))
    (Homeomorph.smulOfNeZero s₂ (fun h ↦ by simp [h] at hs₂))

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
    change Measure.map (fun x : ℝ ↦ s₁ * x) volume = volume
    have hm := Measure.map_addHaar_smul (μ := (volume : Measure ℝ)) hs₁_ne
    simpa [smul_eq_mul, Module.finrank_self, pow_one, abs_inv, hs₁_abs] using hm
  have h2 : MeasurePreserving
      (Homeomorph.smulOfNeZero (α := EuclideanSpace ℝ (Fin 3)) s₂ hs₂_ne) := by
    refine ⟨(Homeomorph.smulOfNeZero (α := EuclideanSpace ℝ (Fin 3)) s₂ hs₂_ne).measurable, ?_⟩
    change Measure.map (fun x : EuclideanSpace ℝ (Fin 3) ↦ s₂ • x) volume = volume
    have hm := Measure.map_addHaar_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) hs₂_ne
    simpa [finrank_euclideanSpace_fin, abs_inv, abs_pow, hs₂_abs] using hm
  rw [Measure.volume_eq_prod]
  exact h1.prod h2

private def spaceTimeAddRightHomeo (c : SpaceTime) : SpaceTime ≃ₜ SpaceTime :=
  Homeomorph.addRight c

private theorem measurePreserving_spaceTime_add_right (c : SpaceTime) :
    MeasurePreserving (spaceTimeAddRightHomeo c) := by
  rw [Measure.volume_eq_prod]
  exact (measurePreserving_add_right (volume : Measure ℝ) c.1).prod
    (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin 3))) c.2)

private theorem integral_sum8 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : α → STA)
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ)
    (h₅ : Integrable f₅ μ) (h₆ : Integrable f₆ μ) (h₇ : Integrable f₇ μ) (h₈ : Integrable f₈ μ) :
    (∫ x, f₁ x + f₂ x + f₃ x + f₄ x + f₅ x + f₆ x + f₇ x + f₈ x ∂μ) =
      (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) + (∫ x, f₃ x ∂μ) + (∫ x, f₄ x ∂μ) +
        (∫ x, f₅ x ∂μ) + (∫ x, f₆ x ∂μ) + (∫ x, f₇ x ∂μ) + (∫ x, f₈ x ∂μ) := by
  have i12 : (∫ x, f₁ x + f₂ x ∂μ) = (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) := integral_add h₁ h₂
  have i123 : (∫ x, f₁ x + f₂ x + f₃ x ∂μ) = (∫ x, f₁ x + f₂ x ∂μ) + (∫ x, f₃ x ∂μ) :=
    integral_add (h₁.add h₂) h₃
  have i1234 : (∫ x, f₁ x + f₂ x + f₃ x + f₄ x ∂μ) =
      (∫ x, f₁ x + f₂ x + f₃ x ∂μ) + (∫ x, f₄ x ∂μ) :=
    integral_add ((h₁.add h₂).add h₃) h₄
  have i12345 : (∫ x, f₁ x + f₂ x + f₃ x + f₄ x + f₅ x ∂μ) =
      (∫ x, f₁ x + f₂ x + f₃ x + f₄ x ∂μ) + (∫ x, f₅ x ∂μ) :=
    integral_add (((h₁.add h₂).add h₃).add h₄) h₅
  have i123456 : (∫ x, f₁ x + f₂ x + f₃ x + f₄ x + f₅ x + f₆ x ∂μ) =
      (∫ x, f₁ x + f₂ x + f₃ x + f₄ x + f₅ x ∂μ) + (∫ x, f₆ x ∂μ) :=
    integral_add ((((h₁.add h₂).add h₃).add h₄).add h₅) h₆
  have i1234567 : (∫ x, f₁ x + f₂ x + f₃ x + f₄ x + f₅ x + f₆ x + f₇ x ∂μ) =
      (∫ x, f₁ x + f₂ x + f₃ x + f₄ x + f₅ x + f₆ x ∂μ) + (∫ x, f₇ x ∂μ) :=
    integral_add (((((h₁.add h₂).add h₃).add h₄).add h₅).add h₆) h₇
  have i12345678 : (∫ x, f₁ x + f₂ x + f₃ x + f₄ x + f₅ x + f₆ x + f₇ x + f₈ x ∂μ) =
      (∫ x, f₁ x + f₂ x + f₃ x + f₄ x + f₅ x + f₆ x + f₇ x ∂μ) + (∫ x, f₈ x ∂μ) :=
    integral_add ((((((h₁.add h₂).add h₃).add h₄).add h₅).add h₆).add h₇) h₈
  rw [i12345678, i1234567, i123456, i12345, i1234, i123, i12]

/-! ### Theorem `\ref{thm5.2}` (Two-Sided LCST Convolution Decomposition, Erratum 6) -/

private noncomputable def signedSplit (s : Bool) : STA →ₗ[ℝ] STA :=
  if s then splitPlus else splitMinus

private def signVal (s : Bool) : ℝ :=
  if s then 1 else -1

private theorem signVal_sq (s : Bool) : signVal s ^ 2 = 1 := by
  cases s <;> simp [signVal]

private theorem signedSplit_true_add_false (h : STA) :
    signedSplit true h + signedSplit false h = h := by
  simp [signedSplit, splitPlus_add_splitMinus]

private theorem expEt_mul_signedSplit_mul_expI3 (s : Bool) (α α' : ℝ) (h : STA) :
    expEt α * signedSplit s h * expI3 α' =
      expEt (α - signVal s * α') * signedSplit s h := by
  cases s
  · simp only [signedSplit, Bool.false_eq_true, ite_false, signVal, neg_one_mul, sub_neg_eq_add]
    have hm := expEt_mul_splitMinus_mul_expI3 α α' h
    exact hm.1.trans hm.2
  · simp only [signedSplit, ite_true, signVal, one_mul]
    have hp := expEt_mul_splitPlus_mul_expI3 α α' h
    exact hp.1.trans hp.2

private theorem signedSplit_mul_expI3 (s : Bool) (α' : ℝ) (h : STA) :
    signedSplit s h * expI3 α' = expEt (-(signVal s * α')) * signedSplit s h := by
  have h1 := expEt_mul_signedSplit_mul_expI3 s 0 α' h
  simpa using h1

private theorem expEt_mul_signedSplit (s : Bool) (α : ℝ) (h : STA) :
    expEt α * signedSplit s h = signedSplit s h * expI3 (-(signVal s * α)) := by
  cases s
  · simp [signedSplit, signVal, expEt_mul_splitMinus]
  · simp [signedSplit, signVal, expEt_mul_splitPlus]

private theorem signedSplit_expEt_mul (s : Bool) (α : ℝ) (h : STA) :
    signedSplit s (expEt α * h) = expEt α * signedSplit s h := by
  cases s
  · simp only [signedSplit, Bool.false_eq_true, ite_false, splitMinus_apply, expEt_def,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_sub, smul_sub, mul_assoc]
  · simp only [signedSplit, ite_true, splitPlus_apply, expEt_def,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc]

private theorem signedSplit_mul_expI3_inside (s : Bool) (α' : ℝ) (h : STA) :
    signedSplit s (h * expI3 α') = expEt (-(signVal s * α')) * signedSplit s h := by
  have hcomm : signedSplit s (h * expI3 α') = signedSplit s h * expI3 α' := by
    cases s
    · simp only [signedSplit, Bool.false_eq_true, ite_false, splitMinus_apply, expI3_def,
        add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, sub_mul,
        smul_sub, mul_assoc, i₃_mul_i₃]
      module
    · simp only [signedSplit, ite_true, splitPlus_apply, expI3_def,
        add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, mul_assoc, i₃_mul_i₃]
      module
  rw [hcomm, signedSplit_mul_expI3]

private theorem signedSplit_integrable_comp {s : Bool} {u : SpaceTime → STA}
    (hu : Integrable u) :
    Integrable (fun x ↦ signedSplit s (u x)) := by
  cases s
  · exact splitMinus.toContinuousLinearMap.integrable_comp hu
  · exact splitPlus.toContinuousLinearMap.integrable_comp hu

private theorem signedSplit_continuous {s : Bool} : Continuous (signedSplit s) := by
  cases s
  · exact splitMinus.toContinuousLinearMap.continuous
  · exact splitPlus.toContinuousLinearMap.continuous

private theorem norm_signedSplit_le (s : Bool) (h : STA) : ‖signedSplit s h‖ ≤ ‖h‖ := by
  cases s
  · exact norm_splitMinus_le h
  · exact norm_splitPlus_le h

private theorem twoSidedLcstConv_kernel_shift_identity (M₁ M₂ : SL(2, ℝ))
    (hb₁ : M₁ 0 1 ≠ 0) (hb₂ : M₂ 0 1 ≠ 0) (hd₁ : M₁ 1 1 = 0) (hd₂ : M₂ 1 1 = 0)
    (s₁ s₂ s₃ : Bool) (f g : SpaceTime → STA) (x w y z : SpaceTime) :
    signedSplit s₃ (lambdaEt M₁ M₂ w * leftKernelNeg M₁ w.1 x.1 *
      leftKernel M₁ w.1 y.1 * signedSplit s₁ (f y) * rightKernel M₂ y.2 w.2 *
      leftKernel M₁ w.1 z.1 * signedSplit s₂ (g z) * rightKernel M₂ z.2 w.2 *
      rightKernelNeg M₂ x.2 w.2) =
      ((1 / (2 * Real.pi)) ^ (4 : ℕ) * (1 / |M₁ 0 1|) * (1 / |M₂ 0 1|)) •
        (expEt (w.1 / M₁ 0 1 * (x.1 - y.1 - signVal s₂ * signVal s₃ * z.1) +
          ⟪signVal s₁ • y.2 + signVal s₃ • z.2 - signVal s₃ • x.2, (1 / M₂ 0 1) • w.2⟫) *
          (expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 + signVal s₂ * signVal s₃ * z.1 ^ 2) +
            M₂ 0 0 / (2 * M₂ 0 1) * (signVal s₃ * ‖x.2‖ ^ 2 - signVal s₁ * ‖y.2‖ ^ 2 -
              signVal s₃ * ‖z.2‖ ^ 2)) *
            signedSplit s₃ (signedSplit s₁ (f y) * signedSplit s₂ (g z)))) := by
  let Φ₁ : ℝ → ℝ → ℝ := fun wₜ t ↦ (M₁ 0 0 * t ^ 2 + M₁ 1 1 * wₜ ^ 2 - 2 * t * wₜ) / (2 * M₁ 0 1)
  let Φ₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ := fun uₛ wₛ ↦
    M₂ 0 0 / (2 * M₂ 0 1) * ‖uₛ‖ ^ 2 + M₂ 1 1 / (2 * M₂ 0 1) * ‖wₛ‖ ^ 2 - ⟪uₛ, wₛ⟫ / M₂ 0 1
  let c₁ : ℝ := 1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)
  let c₂ : ℝ := lcstScale (M₂ 0 1)
  have hhy : signedSplit s₁ (f y) * (c₂ • expI3 (Φ₂ y.2 w.2)) =
      c₂ • (expEt (-(signVal s₁ * Φ₂ y.2 w.2)) * signedSplit s₁ (f y)) := by
    rw [mul_smul_comm, signedSplit_mul_expI3]
  have hhz : (c₁ • expEt (Φ₁ w.1 z.1)) * signedSplit s₂ (g z) =
      c₁ • (signedSplit s₂ (g z) * expI3 (-(signVal s₂ * Φ₁ w.1 z.1))) := by
    rw [smul_mul_assoc, expEt_mul_signedSplit]
  have hprod_inner :
      lambdaEt M₁ M₂ w * leftKernelNeg M₁ w.1 x.1 *
        leftKernel M₁ w.1 y.1 * signedSplit s₁ (f y) * rightKernel M₂ y.2 w.2 *
        leftKernel M₁ w.1 z.1 * signedSplit s₂ (g z) * rightKernel M₂ z.2 w.2 *
        rightKernelNeg M₂ x.2 w.2 =
      (((2 * Real.pi) ^ (2 : ℕ) * Real.sqrt |M₁ 0 1| * |M₂ 0 1| ^ (7 / 2 : ℝ)) *
          c₁ ^ (3 : ℕ) * c₂ ^ (3 : ℕ)) •
        (expEt (M₁ 1 1 * w.1 ^ 2 / (2 * M₁ 0 1) + M₂ 1 1 * ‖w.2‖ ^ 2 / (2 * M₂ 0 1) -
            Φ₁ w.1 x.1 + Φ₁ w.1 y.1 - signVal s₁ * Φ₂ y.2 w.2) *
          (signedSplit s₁ (f y) * signedSplit s₂ (g z)) *
          expI3 (-(signVal s₂ * Φ₁ w.1 z.1) + Φ₂ z.2 w.2 - Φ₂ x.2 w.2)) := by
    simp only [lambdaEt_apply, leftKernelNeg_apply, leftKernel_apply, rightKernel_apply,
      lcstKernel_apply, rightKernelNeg_apply, lcstKernelNeg_apply]
    change ((2 * Real.pi) ^ (2 : ℕ) * Real.sqrt |M₁ 0 1| * |M₂ 0 1| ^ (7 / 2 : ℝ)) •
        expEt (M₁ 1 1 * w.1 ^ 2 / (2 * M₁ 0 1) + M₂ 1 1 * ‖w.2‖ ^ 2 / (2 * M₂ 0 1)) *
        (c₁ • expEt (-Φ₁ w.1 x.1)) * (c₁ • expEt (Φ₁ w.1 y.1)) *
        signedSplit s₁ (f y) * (c₂ • expI3 (Φ₂ y.2 w.2)) *
        (c₁ • expEt (Φ₁ w.1 z.1)) * signedSplit s₂ (g z) *
        (c₂ • expI3 (Φ₂ z.2 w.2)) * (c₂ • expI3 (-Φ₂ x.2 w.2)) = _
    calc _ = (((2 * Real.pi) ^ (2 : ℕ) * Real.sqrt |M₁ 0 1| * |M₂ 0 1| ^ (7 / 2 : ℝ)) * c₁ * c₁) •
            ((expEt (M₁ 1 1 * w.1 ^ 2 / (2 * M₁ 0 1) + M₂ 1 1 * ‖w.2‖ ^ 2 / (2 * M₂ 0 1)) *
                expEt (-Φ₁ w.1 x.1) * expEt (Φ₁ w.1 y.1)) *
              (signedSplit s₁ (f y) * (c₂ • expI3 (Φ₂ y.2 w.2))) *
              ((c₁ • expEt (Φ₁ w.1 z.1)) * signedSplit s₂ (g z)) *
              (c₂ • expI3 (Φ₂ z.2 w.2)) * (c₂ • expI3 (-Φ₂ x.2 w.2))) := by
            simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
            congr 1; · ring
            · simp only [mul_assoc]
      _ = (((2 * Real.pi) ^ (2 : ℕ) * Real.sqrt |M₁ 0 1| * |M₂ 0 1| ^ (7 / 2 : ℝ)) *
            c₁ ^ (3 : ℕ) * c₂ ^ (3 : ℕ)) •
            ((expEt (M₁ 1 1 * w.1 ^ 2 / (2 * M₁ 0 1) + M₂ 1 1 * ‖w.2‖ ^ 2 / (2 * M₂ 0 1)) *
                expEt (-Φ₁ w.1 x.1) * expEt (Φ₁ w.1 y.1) *
                expEt (-(signVal s₁ * Φ₂ y.2 w.2))) *
              (signedSplit s₁ (f y) * signedSplit s₂ (g z)) *
              (expI3 (-(signVal s₂ * Φ₁ w.1 z.1)) * expI3 (Φ₂ z.2 w.2) *
                expI3 (-Φ₂ x.2 w.2))) := by
            rw [hhy, hhz]; simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
            congr 1; · ring
            · simp only [mul_assoc]
      _ = _ := by
            rw [← expEt_add, ← expEt_add, ← expEt_add, ← expI3_add, ← expI3_add]
            simp only [sub_eq_add_neg]
  rw [hprod_inner, map_smul, signedSplit_mul_expI3_inside, signedSplit_expEt_mul, ← mul_assoc,
    ← expEt_add]
  have hconst :
      ((2 * Real.pi) ^ (2 : ℕ) * Real.sqrt |M₁ 0 1| * |M₂ 0 1| ^ (7 / 2 : ℝ)) *
          c₁ ^ (3 : ℕ) * c₂ ^ (3 : ℕ) =
        (1 / (2 * Real.pi)) ^ (4 : ℕ) * (1 / |M₁ 0 1|) * (1 / |M₂ 0 1|) := by
    have hpos1 : 0 < 2 * Real.pi * |M₁ 0 1| := mul_pos Real.two_pi_pos (abs_pos.mpr hb₁)
    have hpos2 : 0 < 2 * Real.pi * |M₂ 0 1| := mul_pos Real.two_pi_pos (abs_pos.mpr hb₂)
    have hc1_pow : c₁ ^ (3 : ℕ) = (2 * Real.pi * |M₁ 0 1|) ^ (-(3 / 2 : ℝ)) := by
      dsimp only [c₁]
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hpos1.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hpos1.le]
      congr 1; norm_num
    have hc2_pow : c₂ ^ (3 : ℕ) = (2 * Real.pi * |M₂ 0 1|) ^ (-(9 / 2 : ℝ)) := by
      dsimp only [c₂]; rw [lcstScale_def, ← Real.rpow_natCast, ← Real.rpow_mul hpos2.le]
      congr 1; norm_num
    rw [hc1_pow, hc2_pow, Real.sqrt_eq_rpow,
      Real.mul_rpow (by positivity) (abs_nonneg (M₁ 0 1)),
      Real.mul_rpow (by positivity) (abs_nonneg (M₂ 0 1)), ← Real.rpow_natCast (2 * Real.pi) 2]
    have hpi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
    have hb1_pos : 0 < |M₁ 0 1| := abs_pos.mpr hb₁
    have hb2_pos : 0 < |M₂ 0 1| := abs_pos.mpr hb₂
    calc ((2 * Real.pi) ^ (2 : ℝ) * |M₁ 0 1| ^ (1 / 2 : ℝ) * |M₂ 0 1| ^ (7 / 2 : ℝ)) *
            ((2 * Real.pi) ^ (-(3 / 2 : ℝ)) * |M₁ 0 1| ^ (-(3 / 2 : ℝ))) *
            ((2 * Real.pi) ^ (-(9 / 2 : ℝ)) * |M₂ 0 1| ^ (-(9 / 2 : ℝ)))
        = ((2 * Real.pi) ^ (2 : ℝ) * (2 * Real.pi) ^ (-(3 / 2 : ℝ)) *
              (2 * Real.pi) ^ (-(9 / 2 : ℝ))) *
            (|M₁ 0 1| ^ (1 / 2 : ℝ) * |M₁ 0 1| ^ (-(3 / 2 : ℝ))) *
            (|M₂ 0 1| ^ (7 / 2 : ℝ) * |M₂ 0 1| ^ (-(9 / 2 : ℝ))) := by ring
      _ = (2 * Real.pi) ^ ((2 : ℝ) + -(3 / 2 : ℝ) + -(9 / 2 : ℝ)) *
            |M₁ 0 1| ^ ((1 / 2 : ℝ) + -(3 / 2 : ℝ)) *
            |M₂ 0 1| ^ ((7 / 2 : ℝ) + -(9 / 2 : ℝ)) := by
            rw [← Real.rpow_add hpi_pos, ← Real.rpow_add hpi_pos,
              ← Real.rpow_add hb1_pos, ← Real.rpow_add hb2_pos]
      _ = (2 * Real.pi) ^ (-((4 : ℕ) : ℝ)) * |M₁ 0 1| ^ (-((1 : ℕ) : ℝ)) *
            |M₂ 0 1| ^ (-((1 : ℕ) : ℝ)) := by norm_num
      _ = (1 / (2 * Real.pi)) ^ (4 : ℕ) * (1 / |M₁ 0 1|) * (1 / |M₂ 0 1|) := by
            rw [Real.rpow_neg hpi_pos.le, Real.rpow_natCast, Real.rpow_neg hb1_pos.le,
              Real.rpow_natCast, Real.rpow_neg hb2_pos.le, Real.rpow_natCast,
              one_div, one_div, one_div, inv_pow]
            simp only [pow_one]
  rw [hconst]; congr 1; rw [← mul_assoc, ← expEt_add]; congr 1
  dsimp only [Φ₁, Φ₂]
  rw [hd₁, hd₂, real_inner_smul_right, inner_sub_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  have h2b₁ : 2 * M₁ 0 1 ≠ 0 := mul_ne_zero two_ne_zero hb₁
  have h2b₂ : 2 * M₂ 0 1 ≠ 0 := mul_ne_zero two_ne_zero hb₂
  simp only [zero_mul, zero_div, add_zero]
  field_simp [hb₁, hb₂, h2b₁, h2b₂]
  ring_nf

private theorem twoSidedLcstConv_signed_term (M₁ M₂ : SL(2, ℝ))
    (hb₁ : M₁ 0 1 ≠ 0) (hb₂ : M₂ 0 1 ≠ 0) (hd₁ : M₁ 1 1 = 0) (hd₂ : M₂ 1 1 = 0)
    (s₁ s₂ s₃ : Bool) {f g : SpaceTime → STA}
    (hg_cont : Continuous g) (hg : Integrable g) (x : SpaceTime)
    (hwy_int : Integrable (fun p : SpaceTime × SpaceTime ↦
      ∫ z : SpaceTime, signedSplit s₃ (lambdaEt M₁ M₂ p.1 * leftKernelNeg M₁ p.1.1 x.1 *
        leftKernel M₁ p.1.1 p.2.1 * signedSplit s₁ (f p.2) * rightKernel M₂ p.2.2 p.1.2 *
        leftKernel M₁ p.1.1 z.1 * signedSplit s₂ (g z) * rightKernel M₂ z.2 p.1.2 *
        rightKernelNeg M₂ x.2 p.1.2)) (volume.prod volume))
    (hsft_slice : ∀ y : SpaceTime, Integrable (sft (fun z' : SpaceTime ↦
      let z : SpaceTime :=
        ((signVal s₂ * signVal s₃) • (x.1 - y.1 - z'.1),
          x.2 - (signVal s₁ * signVal s₃) • y.2 + z'.2)
      expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 + signVal s₂ * signVal s₃ * z.1 ^ 2) +
        M₂ 0 0 / (2 * M₂ 0 1) * (signVal s₃ * ‖x.2‖ ^ 2 - signVal s₁ * ‖y.2‖ ^ 2 -
          signVal s₃ * ‖z.2‖ ^ 2)) *
        signedSplit s₃ (signedSplit s₁ (f y) * signedSplit s₂ (g z))))) :
    (∫ w : SpaceTime, ∫ y : SpaceTime, ∫ z : SpaceTime,
      signedSplit s₃ (lambdaEt M₁ M₂ w * leftKernelNeg M₁ w.1 x.1 *
        leftKernel M₁ w.1 y.1 * signedSplit s₁ (f y) * rightKernel M₂ y.2 w.2 *
        leftKernel M₁ w.1 z.1 * signedSplit s₂ (g z) * rightKernel M₂ z.2 w.2 *
        rightKernelNeg M₂ x.2 w.2)) =
    (|M₂ 0 1| ^ (2 : ℕ)) •
      ∫ y : SpaceTime,
        let z : SpaceTime :=
          ((signVal s₂ * signVal s₃) • (x.1 - y.1),
            x.2 - (signVal s₁ * signVal s₃) • y.2)
        expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 + signVal s₂ * signVal s₃ * z.1 ^ 2) +
          M₂ 0 0 / (2 * M₂ 0 1) * (signVal s₃ * ‖x.2‖ ^ 2 - signVal s₁ * ‖y.2‖ ^ 2 -
            signVal s₃ * ‖z.2‖ ^ 2)) *
          signedSplit s₃ (signedSplit s₁ (f y) * signedSplit s₂ (g z)) := by
  have hwy_int' : Integrable (Function.uncurry fun w y : SpaceTime ↦
      ∫ z : SpaceTime,
        expEt (w.1 / M₁ 0 1 * (x.1 - y.1 - signVal s₂ * signVal s₃ * z.1) +
          ⟪signVal s₁ • y.2 + signVal s₃ • z.2 - signVal s₃ • x.2, (1 / M₂ 0 1) • w.2⟫) *
          (expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 + signVal s₂ * signVal s₃ * z.1 ^ 2) +
            M₂ 0 0 / (2 * M₂ 0 1) * (signVal s₃ * ‖x.2‖ ^ 2 - signVal s₁ * ‖y.2‖ ^ 2 -
              signVal s₃ * ‖z.2‖ ^ 2)) *
            signedSplit s₃ (signedSplit s₁ (f y) * signedSplit s₂ (g z))))
      (volume.prod volume) := by
    have h0 := hwy_int
    simp_rw [twoSidedLcstConv_kernel_shift_identity M₁ M₂ hb₁ hb₂ hd₁ hd₂ s₁ s₂ s₃ f g x,
      integral_smul] at h0
    let c₀ : ℝ := (1 / (2 * Real.pi)) ^ (4 : ℕ) * (1 / |M₁ 0 1|) * (1 / |M₂ 0 1|)
    have hc₀ : c₀ ≠ 0 := by
      dsimp only [c₀]
      positivity
    have h1 := h0.smul c₀⁻¹
    have heq : (c₀⁻¹ • fun p : SpaceTime × SpaceTime ↦ c₀ • ∫ z : SpaceTime,
        expEt (p.1.1 / M₁ 0 1 * (x.1 - p.2.1 - signVal s₂ * signVal s₃ * z.1) +
          ⟪signVal s₁ • p.2.2 + signVal s₃ • z.2 - signVal s₃ • x.2, (1 / M₂ 0 1) • p.1.2⟫) *
          (expEt (M₁ 0 0 / (2 * M₁ 0 1) *
              (p.2.1 ^ 2 - x.1 ^ 2 + signVal s₂ * signVal s₃ * z.1 ^ 2) +
            M₂ 0 0 / (2 * M₂ 0 1) * (signVal s₃ * ‖x.2‖ ^ 2 - signVal s₁ * ‖p.2.2‖ ^ 2 -
              signVal s₃ * ‖z.2‖ ^ 2)) *
            signedSplit s₃ (signedSplit s₁ (f p.2) * signedSplit s₂ (g z)))) =
        Function.uncurry fun w y : SpaceTime ↦
          ∫ z : SpaceTime,
            expEt (w.1 / M₁ 0 1 * (x.1 - y.1 - signVal s₂ * signVal s₃ * z.1) +
              ⟪signVal s₁ • y.2 + signVal s₃ • z.2 - signVal s₃ • x.2, (1 / M₂ 0 1) • w.2⟫) *
              (expEt (M₁ 0 0 / (2 * M₁ 0 1) *
                  (y.1 ^ 2 - x.1 ^ 2 + signVal s₂ * signVal s₃ * z.1 ^ 2) +
                M₂ 0 0 / (2 * M₂ 0 1) * (signVal s₃ * ‖x.2‖ ^ 2 - signVal s₁ * ‖y.2‖ ^ 2 -
                  signVal s₃ * ‖z.2‖ ^ 2)) *
                signedSplit s₃ (signedSplit s₁ (f y) * signedSplit s₂ (g z))) := by
      funext p
      simp only [Pi.smul_apply, inv_smul_smul₀ hc₀, Function.uncurry]
    rwa [heq] at h1
  simp_rw [twoSidedLcstConv_kernel_shift_identity M₁ M₂ hb₁ hb₂ hd₁ hd₂ s₁ s₂ s₃ f g x]
  simp only [integral_smul]
  rw [integral_integral_swap hwy_int']
  have hinner_y : ∀ y : SpaceTime,
      (∫ w : SpaceTime, ∫ z : SpaceTime,
        expEt (w.1 / M₁ 0 1 * (x.1 - y.1 - signVal s₂ * signVal s₃ * z.1) +
          ⟪signVal s₁ • y.2 + signVal s₃ • z.2 - signVal s₃ • x.2, (1 / M₂ 0 1) • w.2⟫) *
          (expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 + signVal s₂ * signVal s₃ * z.1 ^ 2) +
            M₂ 0 0 / (2 * M₂ 0 1) * (signVal s₃ * ‖x.2‖ ^ 2 - signVal s₁ * ‖y.2‖ ^ 2 -
              signVal s₃ * ‖z.2‖ ^ 2)) *
            signedSplit s₃ (signedSplit s₁ (f y) * signedSplit s₂ (g z)))) =
      (((2 * Real.pi) ^ (4 : ℕ)) * (|M₁ 0 1| * |M₂ 0 1| ^ (3 : ℕ))) •
        (let z : SpaceTime :=
          ((signVal s₂ * signVal s₃) • (x.1 - y.1),
            x.2 - (signVal s₁ * signVal s₃) • y.2)
        expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 + signVal s₂ * signVal s₃ * z.1 ^ 2) +
          M₂ 0 0 / (2 * M₂ 0 1) * (signVal s₃ * ‖x.2‖ ^ 2 - signVal s₁ * ‖y.2‖ ^ 2 -
            signVal s₃ * ‖z.2‖ ^ 2)) *
          signedSplit s₃ (signedSplit s₁ (f y) * signedSplit s₂ (g z))) := by
    intro y
    let σt : ℝ := signVal s₂ * signVal s₃
    let σs : ℝ := signVal s₁ * signVal s₃
    have hσt_sq : σt ^ 2 = 1 := by
      dsimp only [σt]
      calc (signVal s₂ * signVal s₃) ^ 2 = signVal s₂ ^ 2 * signVal s₃ ^ 2 := by ring
        _ = 1 := by rw [signVal_sq, signVal_sq, mul_one]
    let zMap : SpaceTime → SpaceTime := fun z' ↦
      (σt • (x.1 - y.1 - z'.1), x.2 - σs • y.2 + z'.2)
    let T₁ := spaceTimeAddRightHomeo (0, x.2 - σs • y.2)
    let T₂ := spaceTimeSignHomeo hσt_sq (by norm_num : (1 : ℝ) ^ 2 = 1)
    let T₃ := spaceTimeAddRightHomeo (x.1 - y.1, 0)
    let T₄ := spaceTimeSignHomeo (by norm_num : (-1 : ℝ) ^ 2 = 1) (by norm_num : (1 : ℝ) ^ 2 = 1)
    let zMapHomeo : SpaceTime ≃ₜ SpaceTime := ((T₄.trans T₃).trans T₂).trans T₁
    have hzMap_eq : ∀ z' : SpaceTime, zMapHomeo z' = zMap z' := by
      intro z'
      dsimp only [zMapHomeo, zMap, T₁, T₂, T₃, T₄, spaceTimeAddRightHomeo, spaceTimeSignHomeo,
        Homeomorph.trans_apply, Homeomorph.coe_addRight]
      rw [Homeomorph.coe_prodCongr, Prod.map_apply, Homeomorph.coe_prodCongr, Prod.map_apply,
        Homeomorph.coe_mulLeft₀, Homeomorph.coe_mulLeft₀]
      have hsmul : ∀ (c : ℝ) (hc : c ≠ 0) (v : EuclideanSpace ℝ (Fin 3)),
          Homeomorph.smulOfNeZero c hc v = c • v := fun _ _ _ ↦ rfl
      rw [hsmul, hsmul]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, smul_eq_mul]
        ring
      · simp only [Prod.snd_add, add_zero, one_smul]
        rw [add_comm]
    have hmpZ : MeasurePreserving (⇑zMapHomeo) volume volume := by
      have mp₄ : MeasurePreserving ⇑T₄ volume volume :=
        measurePreserving_spaceTime_sign (s₁ := -1) (s₂ := 1) (by norm_num) (by norm_num)
      have mp₃ : MeasurePreserving ⇑T₃ volume volume :=
        measurePreserving_spaceTime_add_right (x.1 - y.1, 0)
      have mp₂ : MeasurePreserving ⇑T₂ volume volume :=
        measurePreserving_spaceTime_sign hσt_sq (by norm_num : (1 : ℝ) ^ 2 = 1)
      have mp₁ : MeasurePreserving ⇑T₁ volume volume :=
        measurePreserving_spaceTime_add_right (0, x.2 - σs • y.2)
      have mp₃₄ : MeasurePreserving (⇑T₃ ∘ ⇑T₄) volume volume := mp₃.comp mp₄
      have mp₂₃₄ : MeasurePreserving (⇑T₂ ∘ (⇑T₃ ∘ ⇑T₄)) volume volume := mp₂.comp mp₃₄
      have mp₁₂₃₄ : MeasurePreserving (⇑T₁ ∘ (⇑T₂ ∘ (⇑T₃ ∘ ⇑T₄))) volume volume :=
        mp₁.comp mp₂₃₄
      have hcomp : (⇑zMapHomeo : SpaceTime → SpaceTime) =
          ⇑T₁ ∘ (⇑T₂ ∘ (⇑T₃ ∘ ⇑T₄)) := rfl
      rw [hcomp]
      exact mp₁₂₃₄
    let K : SpaceTime → STA := fun z' ↦
      let z := zMap z'
      expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 + σt * z.1 ^ 2) +
        M₂ 0 0 / (2 * M₂ 0 1) * (signVal s₃ * ‖x.2‖ ^ 2 - signVal s₁ * ‖y.2‖ ^ 2 -
          signVal s₃ * ‖z.2‖ ^ 2)) *
        signedSplit s₃ (signedSplit s₁ (f y) * signedSplit s₂ (g z))
    have hK_split : ∀ z' : SpaceTime, signedSplit s₃ (K z') = K z' := by
      intro z'; dsimp only [K]; rw [signedSplit_expEt_mul]
      cases s₃ <;> simp [signedSplit, splitPlus_idemp, splitMinus_idemp]
    have hK_cont : Continuous K := by
      have hzMap_cont : Continuous zMap := by
        have heq : zMap = zMapHomeo := funext fun z' ↦ (hzMap_eq z').symm
        rw [heq]; exact zMapHomeo.continuous
      exact (continuous_expEt.comp (by fun_prop)).mul
        (signedSplit_continuous.comp ((continuous_const : Continuous fun _ : SpaceTime ↦
          signedSplit s₁ (f y)).mul
            (signedSplit_continuous.comp (hg_cont.comp hzMap_cont))))
    have hK_int : Integrable K := by
      have hg_shift : Integrable (fun z' : SpaceTime ↦ g (zMap z')) := by
        have heq : (fun z' : SpaceTime ↦ g (zMap z')) = fun z' ↦ g (zMapHomeo z') :=
          funext fun z' ↦ by rw [hzMap_eq]
        rw [heq]; exact hmpZ.integrable_comp_of_integrable hg
      refine (hg_shift.norm.const_mul (staMulBound * ‖signedSplit s₁ (f y)‖)).mono' ?_
        (Filter.Eventually.of_forall fun z' ↦ ?_)
      · exact hK_cont.aestronglyMeasurable
      · dsimp only [K]; rw [norm_expEt_mul]
        calc ‖signedSplit s₃ (signedSplit s₁ (f y) * signedSplit s₂ (g (zMap z')))‖
            ≤ ‖signedSplit s₁ (f y) * signedSplit s₂ (g (zMap z'))‖ := norm_signedSplit_le _ _
          _ ≤ staMulBound * ‖signedSplit s₁ (f y)‖ * ‖signedSplit s₂ (g (zMap z'))‖ :=
                sta_norm_mul_le _ _
          _ ≤ staMulBound * ‖signedSplit s₁ (f y)‖ * ‖g (zMap z')‖ :=
                mul_le_mul_of_nonneg_left (norm_signedSplit_le _ _)
                  (mul_nonneg staMulBound_nonneg (norm_nonneg _))
    have hz_chg : ∀ w : SpaceTime,
        (∫ z : SpaceTime,
          expEt (w.1 / M₁ 0 1 * (x.1 - y.1 - σt * z.1) +
            ⟪signVal s₁ • y.2 + signVal s₃ • z.2 - signVal s₃ • x.2, (1 / M₂ 0 1) • w.2⟫) *
            (expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 + σt * z.1 ^ 2) +
              M₂ 0 0 / (2 * M₂ 0 1) * (signVal s₃ * ‖x.2‖ ^ 2 - signVal s₁ * ‖y.2‖ ^ 2 -
                signVal s₃ * ‖z.2‖ ^ 2)) *
              signedSplit s₃ (signedSplit s₁ (f y) * signedSplit s₂ (g z)))) =
        sft K (-w.1 / M₁ 0 1, (1 / M₂ 0 1) • w.2) := by
      intro w
      rw [sft_apply]
      have h1 : ∀ F : SpaceTime → STA,
          (∫ z : SpaceTime, F z) = ∫ z' : SpaceTime, F (zMap z') := by
        intro F
        have heq : (fun z' : SpaceTime ↦ F (zMap z')) = fun z' ↦ F (zMapHomeo z') :=
          funext fun z' ↦ by rw [hzMap_eq]
        rw [heq, ← zMapHomeo.measurableEmbedding.integral_map, hmpZ.map_eq]
      rw [h1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z' ↦ ?_)
      dsimp only
      have hK_eq :
          expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 + σt * (zMap z').1 ^ 2) +
            M₂ 0 0 / (2 * M₂ 0 1) * (signVal s₃ * ‖x.2‖ ^ 2 - signVal s₁ * ‖y.2‖ ^ 2 -
              signVal s₃ * ‖(zMap z').2‖ ^ 2)) *
            signedSplit s₃ (signedSplit s₁ (f y) * signedSplit s₂ (g (zMap z'))) = K z' := rfl
      rw [hK_eq, ← hK_split z', expEt_mul_signedSplit_mul_expI3, hK_split z']; congr 2
      have hσt_mul : σt * (σt * (x.1 - y.1 - z'.1)) = x.1 - y.1 - z'.1 := by
        calc σt * (σt * (x.1 - y.1 - z'.1)) = σt ^ 2 * (x.1 - y.1 - z'.1) := by ring
          _ = x.1 - y.1 - z'.1 := by rw [hσt_sq, one_mul]
      have hs3_σs : signVal s₃ * σs = signVal s₁ := by
        dsimp only [σs]
        calc signVal s₃ * (signVal s₁ * signVal s₃) = signVal s₃ ^ 2 * signVal s₁ := by ring
          _ = signVal s₁ := by rw [signVal_sq, one_mul]
      simp only [zMap, smul_eq_mul, hσt_mul, sub_sub_cancel, smul_add, smul_sub, smul_smul,
        hs3_σs, inner_add_left, inner_sub_left, real_inner_smul_left]
      ring
    have hrew_sft :
        (fun w : SpaceTime ↦ ∫ z : SpaceTime,
          expEt (w.1 / M₁ 0 1 * (x.1 - y.1 - signVal s₂ * signVal s₃ * z.1) +
            ⟪signVal s₁ • y.2 + signVal s₃ • z.2 - signVal s₃ • x.2, (1 / M₂ 0 1) • w.2⟫) *
            (expEt (M₁ 0 0 / (2 * M₁ 0 1) *
                (y.1 ^ 2 - x.1 ^ 2 + signVal s₂ * signVal s₃ * z.1 ^ 2) +
              M₂ 0 0 / (2 * M₂ 0 1) * (signVal s₃ * ‖x.2‖ ^ 2 - signVal s₁ * ‖y.2‖ ^ 2 -
                signVal s₃ * ‖z.2‖ ^ 2)) *
              signedSplit s₃ (signedSplit s₁ (f y) * signedSplit s₂ (g z)))) =
        fun w : SpaceTime ↦ sft K (-w.1 / M₁ 0 1, (1 / M₂ 0 1) • w.2) :=
      funext hz_chg
    rw [hrew_sft]
    have hsc := integral_spaceTime_scale (neg_ne_zero.mpr hb₁) hb₂ (sft K)
    have hrew_w : (fun w : SpaceTime ↦ sft K (-w.1 / M₁ 0 1, (1 / M₂ 0 1) • w.2)) =
        fun w : SpaceTime ↦ sft K (w.1 / (-(M₁ 0 1)), (1 / M₂ 0 1) • w.2) := by
      funext w
      congr 1
      ext
      · field_simp [hb₁]
      · rfl
    rw [hrew_w, hsc, abs_neg]
    have hinv0 := sft_inversion hK_cont hK_int (hsft_slice y) 0
    rw [invSft_apply] at hinv0
    have h0_eq : (∫ u : SpaceTime, expEt (u.1 * (0 : SpaceTime).1) * sft K u *
        expI3 (⟪(0 : SpaceTime).2, u.2⟫)) = ∫ u : SpaceTime, sft K u := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_); simp
    rw [h0_eq] at hinv0
    have h2pi : (2 * Real.pi) ^ (4 : ℕ) ≠ 0 := pow_ne_zero 4 (by positivity)
    have h1 : ((2 * Real.pi) ^ (4 : ℕ)) * ((1 / (2 * Real.pi)) ^ (4 : ℕ)) = 1 := by
      field_simp [h2pi]
    have hinv0' : (∫ u : SpaceTime, sft K u) = ((2 * Real.pi) ^ (4 : ℕ)) • K 0 := by
      rw [← hinv0, smul_smul, h1, one_smul]
    have hK0 : K 0 =
        let z : SpaceTime :=
          ((signVal s₂ * signVal s₃) • (x.1 - y.1),
            x.2 - (signVal s₁ * signVal s₃) • y.2)
        expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 + signVal s₂ * signVal s₃ * z.1 ^ 2) +
          M₂ 0 0 / (2 * M₂ 0 1) * (signVal s₃ * ‖x.2‖ ^ 2 - signVal s₁ * ‖y.2‖ ^ 2 -
            signVal s₃ * ‖z.2‖ ^ 2)) *
          signedSplit s₃ (signedSplit s₁ (f y) * signedSplit s₂ (g z)) := by
      dsimp only [K, zMap, σt, σs]; simp
    rw [hinv0', smul_smul, hK0]
    congr 1; ring
  simp_rw [hinner_y]; rw [integral_smul, smul_smul]; congr 1
  have h2pi : (2 * Real.pi) ^ (4 : ℕ) ≠ 0 := pow_ne_zero 4 (by positivity)
  have hb1_abs : |M₁ 0 1| ≠ 0 := abs_ne_zero.mpr hb₁
  have hb2_abs : |M₂ 0 1| ≠ 0 := abs_ne_zero.mpr hb₂
  field_simp [h2pi, hb1_abs, hb2_abs]

private theorem twoSidedLcstConv_eq_sum_signed_terms (M₁ M₂ : SL(2, ℝ))
    (hb₁ : M₁ 0 1 ≠ 0) (hb₂ : M₂ 0 1 ≠ 0) (hd₁ : M₁ 1 1 = 0) (hd₂ : M₂ 1 1 = 0)
    {f g : SpaceTime → STA} (hf : Integrable f) (hg : Integrable g) (x : SpaceTime)
    (hwy_int : ∀ s₁ s₂ s₃ : Bool, Integrable (fun p : SpaceTime × SpaceTime ↦
      ∫ z : SpaceTime, (if s₃ then splitPlus else splitMinus)
        (lambdaEt M₁ M₂ p.1 * leftKernelNeg M₁ p.1.1 x.1 *
          leftKernel M₁ p.1.1 p.2.1 * (if s₁ then splitPlus else splitMinus) (f p.2) *
          rightKernel M₂ p.2.2 p.1.2 * leftKernel M₁ p.1.1 z.1 *
          (if s₂ then splitPlus else splitMinus) (g z) * rightKernel M₂ z.2 p.1.2 *
          rightKernelNeg M₂ x.2 p.1.2)) (volume.prod volume)) :
    let T : Bool → Bool → Bool → SpaceTime → SpaceTime → SpaceTime → STA :=
      fun s₁ s₂ s₃ w y z ↦
        signedSplit s₃ (lambdaEt M₁ M₂ w * leftKernelNeg M₁ w.1 x.1 *
          leftKernel M₁ w.1 y.1 * signedSplit s₁ (f y) * rightKernel M₂ y.2 w.2 *
          leftKernel M₁ w.1 z.1 * signedSplit s₂ (g z) * rightKernel M₂ z.2 w.2 *
          rightKernelNeg M₂ x.2 w.2)
    twoSidedLcstConv M₁ M₂ f g x =
      (∫ w : SpaceTime, ∫ y : SpaceTime, ∫ z : SpaceTime, T true true true w y z) +
      (∫ w : SpaceTime, ∫ y : SpaceTime, ∫ z : SpaceTime, T true true false w y z) +
      (∫ w : SpaceTime, ∫ y : SpaceTime, ∫ z : SpaceTime, T true false true w y z) +
      (∫ w : SpaceTime, ∫ y : SpaceTime, ∫ z : SpaceTime, T true false false w y z) +
      (∫ w : SpaceTime, ∫ y : SpaceTime, ∫ z : SpaceTime, T false true true w y z) +
      (∫ w : SpaceTime, ∫ y : SpaceTime, ∫ z : SpaceTime, T false true false w y z) +
      (∫ w : SpaceTime, ∫ y : SpaceTime, ∫ z : SpaceTime, T false false true w y z) +
      (∫ w : SpaceTime, ∫ y : SpaceTime, ∫ z : SpaceTime, T false false false w y z) := by
  intro T
  have hsplit_all : ∀ w y z : SpaceTime,
      lambdaEt M₁ M₂ w * leftKernelNeg M₁ w.1 x.1 * leftKernel M₁ w.1 y.1 * f y *
        rightKernel M₂ y.2 w.2 * leftKernel M₁ w.1 z.1 * g z * rightKernel M₂ z.2 w.2 *
        rightKernelNeg M₂ x.2 w.2 =
      T true true true w y z + T true true false w y z +
        T true false true w y z + T true false false w y z +
        T false true true w y z + T false true false w y z +
        T false false true w y z + T false false false w y z := by
    intro w y z; dsimp only [T]
    conv_lhs => rw [← signedSplit_true_add_false (f y), ← signedSplit_true_add_false (g z)]
    have hdist :
        lambdaEt M₁ M₂ w * leftKernelNeg M₁ w.1 x.1 * leftKernel M₁ w.1 y.1 *
          (signedSplit true (f y) + signedSplit false (f y)) *
          rightKernel M₂ y.2 w.2 * leftKernel M₁ w.1 z.1 *
          (signedSplit true (g z) + signedSplit false (g z)) *
          rightKernel M₂ z.2 w.2 * rightKernelNeg M₂ x.2 w.2 =
        (lambdaEt M₁ M₂ w * leftKernelNeg M₁ w.1 x.1 * leftKernel M₁ w.1 y.1 *
            signedSplit true (f y) * rightKernel M₂ y.2 w.2 * leftKernel M₁ w.1 z.1 *
            signedSplit true (g z) * rightKernel M₂ z.2 w.2 * rightKernelNeg M₂ x.2 w.2) +
        (lambdaEt M₁ M₂ w * leftKernelNeg M₁ w.1 x.1 * leftKernel M₁ w.1 y.1 *
            signedSplit true (f y) * rightKernel M₂ y.2 w.2 * leftKernel M₁ w.1 z.1 *
            signedSplit false (g z) * rightKernel M₂ z.2 w.2 * rightKernelNeg M₂ x.2 w.2) +
        (lambdaEt M₁ M₂ w * leftKernelNeg M₁ w.1 x.1 * leftKernel M₁ w.1 y.1 *
            signedSplit false (f y) * rightKernel M₂ y.2 w.2 * leftKernel M₁ w.1 z.1 *
            signedSplit true (g z) * rightKernel M₂ z.2 w.2 * rightKernelNeg M₂ x.2 w.2) +
        (lambdaEt M₁ M₂ w * leftKernelNeg M₁ w.1 x.1 * leftKernel M₁ w.1 y.1 *
            signedSplit false (f y) * rightKernel M₂ y.2 w.2 * leftKernel M₁ w.1 z.1 *
            signedSplit false (g z) * rightKernel M₂ z.2 w.2 * rightKernelNeg M₂ x.2 w.2) := by
      noncomm_ring
    have h11 := (signedSplit_true_add_false
      (lambdaEt M₁ M₂ w * leftKernelNeg M₁ w.1 x.1 * leftKernel M₁ w.1 y.1 *
        signedSplit true (f y) * rightKernel M₂ y.2 w.2 * leftKernel M₁ w.1 z.1 *
        signedSplit true (g z) * rightKernel M₂ z.2 w.2 * rightKernelNeg M₂ x.2 w.2)).symm
    have h10 := (signedSplit_true_add_false
      (lambdaEt M₁ M₂ w * leftKernelNeg M₁ w.1 x.1 * leftKernel M₁ w.1 y.1 *
        signedSplit true (f y) * rightKernel M₂ y.2 w.2 * leftKernel M₁ w.1 z.1 *
        signedSplit false (g z) * rightKernel M₂ z.2 w.2 * rightKernelNeg M₂ x.2 w.2)).symm
    have h01 := (signedSplit_true_add_false
      (lambdaEt M₁ M₂ w * leftKernelNeg M₁ w.1 x.1 * leftKernel M₁ w.1 y.1 *
        signedSplit false (f y) * rightKernel M₂ y.2 w.2 * leftKernel M₁ w.1 z.1 *
        signedSplit true (g z) * rightKernel M₂ z.2 w.2 * rightKernelNeg M₂ x.2 w.2)).symm
    have h00 := (signedSplit_true_add_false
      (lambdaEt M₁ M₂ w * leftKernelNeg M₁ w.1 x.1 * leftKernel M₁ w.1 y.1 *
        signedSplit false (f y) * rightKernel M₂ y.2 w.2 * leftKernel M₁ w.1 z.1 *
        signedSplit false (g z) * rightKernel M₂ z.2 w.2 * rightKernelNeg M₂ x.2 w.2)).symm
    conv_lhs => rw [hdist, h11, h10, h01, h00]
    abel
  have hT_z_int : ∀ s₁ s₂ s₃ : Bool, ∀ w y : SpaceTime,
      Integrable (fun z : SpaceTime ↦ T s₁ s₂ s₃ w y z) := by
    intro s₁ s₂ s₃ w y; dsimp only [T]
    simp_rw [twoSidedLcstConv_kernel_shift_identity M₁ M₂ hb₁ hb₂ hd₁ hd₂ s₁ s₂ s₃ f g x w y]
    refine ((signedSplit_integrable_comp (s := s₂) hg).norm.const_mul
      (|(1 / (2 * Real.pi)) ^ (4 : ℕ) * (1 / |M₁ 0 1|) * (1 / |M₂ 0 1|)| *
        (staMulBound * ‖signedSplit s₁ (f y)‖))).mono' ?_
      (Filter.Eventually.of_forall fun z ↦ ?_)
    · have hcont : Continuous (fun z : SpaceTime ↦
          expEt (w.1 / M₁ 0 1 * (x.1 - y.1 - signVal s₂ * signVal s₃ * z.1) +
            ⟪signVal s₁ • y.2 + signVal s₃ • z.2 - signVal s₃ • x.2, (1 / M₂ 0 1) • w.2⟫) *
          expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 + signVal s₂ * signVal s₃ * z.1 ^ 2) +
            M₂ 0 0 / (2 * M₂ 0 1) * (signVal s₃ * ‖x.2‖ ^ 2 - signVal s₁ * ‖y.2‖ ^ 2 -
              signVal s₃ * ‖z.2‖ ^ 2))) :=
        (continuous_expEt.comp (by fun_prop)).mul (continuous_expEt.comp (by fun_prop))
      have hint_prod : Integrable
          (fun z : SpaceTime ↦ signedSplit s₃ (signedSplit s₁ (f y) * signedSplit s₂ (g z))) := by
        have hbase := (mulLeftSTACLM (signedSplit s₁ (f y))).integrable_comp
          (signedSplit_integrable_comp (s := s₂) hg)
        cases s₃
        · exact splitMinus.toContinuousLinearMap.integrable_comp hbase
        · exact splitPlus.toContinuousLinearMap.integrable_comp hbase
      simp_rw [← mul_assoc]
      exact (hcont.aestronglyMeasurable.mul hint_prod.aestronglyMeasurable).const_smul
        ((1 / (2 * Real.pi)) ^ (4 : ℕ) * (1 / |M₁ 0 1|) * (1 / |M₂ 0 1|))
    · rw [norm_smul, Real.norm_eq_abs, norm_expEt_mul, norm_expEt_mul,
        mul_assoc (|(1 / (2 * Real.pi)) ^ (4 : ℕ) * (1 / |M₁ 0 1|) * (1 / |M₂ 0 1|)|)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc ‖signedSplit s₃ (signedSplit s₁ (f y) * signedSplit s₂ (g z))‖
          ≤ ‖signedSplit s₁ (f y) * signedSplit s₂ (g z)‖ := norm_signedSplit_le _ _
        _ ≤ staMulBound * ‖signedSplit s₁ (f y)‖ * ‖signedSplit s₂ (g z)‖ :=
              sta_norm_mul_le _ _
  have hT_y_int : ∀ s₁ s₂ s₃ : Bool, ∀ w : SpaceTime,
      Integrable (fun y : SpaceTime ↦ ∫ z : SpaceTime, T s₁ s₂ s₃ w y z) := by
    intro s₁ s₂ s₃ w
    let C : ℝ := |(1 / (2 * Real.pi)) ^ (4 : ℕ) * (1 / |M₁ 0 1|) * (1 / |M₂ 0 1|)| *
      (staMulBound * ∫ z : SpaceTime, ‖signedSplit s₂ (g z)‖)
    have hC : 0 ≤ C := mul_nonneg (abs_nonneg _)
      (mul_nonneg staMulBound_nonneg (integral_nonneg fun z ↦ norm_nonneg _))
    refine ((signedSplit_integrable_comp (s := s₁) hf).norm.const_mul C).mono' ?_
      (Filter.Eventually.of_forall fun y ↦ ?_)
    · let fRep := (signedSplit_integrable_comp (s := s₁) hf).aestronglyMeasurable.mk
        (fun y ↦ signedSplit s₁ (f y))
      let gRep := (signedSplit_integrable_comp (s := s₂) hg).aestronglyMeasurable.mk
        (fun z ↦ signedSplit s₂ (g z))
      have hf_sm : StronglyMeasurable fRep :=
        (signedSplit_integrable_comp (s := s₁) hf).aestronglyMeasurable.stronglyMeasurable_mk
      have hg_sm : StronglyMeasurable gRep :=
        (signedSplit_integrable_comp (s := s₂) hg).aestronglyMeasurable.stronglyMeasurable_mk
      have hf_ae : (fun y ↦ signedSplit s₁ (f y)) =ᵐ[volume] fRep :=
        (signedSplit_integrable_comp (s := s₁) hf).aestronglyMeasurable.ae_eq_mk
      have hg_ae : (fun z ↦ signedSplit s₂ (g z)) =ᵐ[volume] gRep :=
        (signedSplit_integrable_comp (s := s₂) hg).aestronglyMeasurable.ae_eq_mk
      let G : SpaceTime × SpaceTime → STA := fun p ↦
        ((1 / (2 * Real.pi)) ^ (4 : ℕ) * (1 / |M₁ 0 1|) * (1 / |M₂ 0 1|)) •
          (expEt (w.1 / M₁ 0 1 * (x.1 - p.1.1 - signVal s₂ * signVal s₃ * p.2.1) +
            ⟪signVal s₁ • p.1.2 + signVal s₃ • p.2.2 - signVal s₃ • x.2, (1 / M₂ 0 1) • w.2⟫) *
            (expEt (M₁ 0 0 / (2 * M₁ 0 1) *
                (p.1.1 ^ 2 - x.1 ^ 2 + signVal s₂ * signVal s₃ * p.2.1 ^ 2) +
              M₂ 0 0 / (2 * M₂ 0 1) * (signVal s₃ * ‖x.2‖ ^ 2 - signVal s₁ * ‖p.1.2‖ ^ 2 -
                signVal s₃ * ‖p.2.2‖ ^ 2)) *
              signedSplit s₃ (fRep p.1 * gRep p.2)))
      have hG_sm : StronglyMeasurable G := by
        have hc1 : StronglyMeasurable (fun p : SpaceTime × SpaceTime ↦
            expEt (w.1 / M₁ 0 1 * (x.1 - p.1.1 - signVal s₂ * signVal s₃ * p.2.1) +
              ⟪signVal s₁ • p.1.2 + signVal s₃ • p.2.2 - signVal s₃ • x.2, (1 / M₂ 0 1) • w.2⟫)) :=
          (continuous_expEt.comp (by fun_prop)).stronglyMeasurable
        have hc2 : StronglyMeasurable (fun p : SpaceTime × SpaceTime ↦
            expEt (M₁ 0 0 / (2 * M₁ 0 1) *
                (p.1.1 ^ 2 - x.1 ^ 2 + signVal s₂ * signVal s₃ * p.2.1 ^ 2) +
              M₂ 0 0 / (2 * M₂ 0 1) * (signVal s₃ * ‖x.2‖ ^ 2 - signVal s₁ * ‖p.1.2‖ ^ 2 -
                signVal s₃ * ‖p.2.2‖ ^ 2))) :=
          (continuous_expEt.comp (by fun_prop)).stronglyMeasurable
        have hprod : StronglyMeasurable (fun p : SpaceTime × SpaceTime ↦
            signedSplit s₃ (fRep p.1 * gRep p.2)) :=
          signedSplit_continuous.comp_stronglyMeasurable
            ((hf_sm.comp_measurable measurable_fst).mul (hg_sm.comp_measurable measurable_snd))
        exact (hc1.mul (hc2.mul hprod)).const_smul
          ((1 / (2 * Real.pi)) ^ (4 : ℕ) * (1 / |M₁ 0 1|) * (1 / |M₂ 0 1|))
      have h_ae_int :
          (fun y : SpaceTime ↦ ∫ z : SpaceTime, G (y, z)) =ᵐ[volume]
            fun y : SpaceTime ↦ ∫ z : SpaceTime, T s₁ s₂ s₃ w y z := by
        filter_upwards [hf_ae] with y hy
        refine integral_congr_ae ?_
        filter_upwards [hg_ae] with z hz
        dsimp only [T, G]
        rw [twoSidedLcstConv_kernel_shift_identity M₁ M₂ hb₁ hb₂ hd₁ hd₂ s₁ s₂ s₃ f g x w y z,
          hy, hz]
      exact hG_sm.integral_prod_right'.aestronglyMeasurable.congr h_ae_int
    · calc ‖∫ z : SpaceTime, T s₁ s₂ s₃ w y z‖
          ≤ ∫ z : SpaceTime, ‖T s₁ s₂ s₃ w y z‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ z : SpaceTime,
              |(1 / (2 * Real.pi)) ^ (4 : ℕ) * (1 / |M₁ 0 1|) * (1 / |M₂ 0 1|)| *
                (staMulBound * ‖signedSplit s₁ (f y)‖) * ‖signedSplit s₂ (g z)‖ := by
            refine integral_mono (hT_z_int s₁ s₂ s₃ w y).norm
              ((signedSplit_integrable_comp (s := s₂) hg).norm.const_mul _) fun z ↦ ?_
            dsimp only [T]
            rw [twoSidedLcstConv_kernel_shift_identity M₁ M₂ hb₁ hb₂ hd₁ hd₂ s₁ s₂ s₃ f g x w y z,
              norm_smul, Real.norm_eq_abs, norm_expEt_mul, norm_expEt_mul,
              mul_assoc (|(1 / (2 * Real.pi)) ^ (4 : ℕ) * (1 / |M₁ 0 1|) * (1 / |M₂ 0 1|)|)]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc ‖signedSplit s₃ (signedSplit s₁ (f y) * signedSplit s₂ (g z))‖
                ≤ ‖signedSplit s₁ (f y) * signedSplit s₂ (g z)‖ := norm_signedSplit_le _ _
              _ ≤ staMulBound * ‖signedSplit s₁ (f y)‖ * ‖signedSplit s₂ (g z)‖ :=
                    sta_norm_mul_le _ _
        _ = C * ‖signedSplit s₁ (f y)‖ := by
            rw [integral_const_mul]
            dsimp only [C]
            ring
  have hT_w_int : ∀ s₁ s₂ s₃ : Bool,
      Integrable (fun w : SpaceTime ↦ ∫ y : SpaceTime, ∫ z : SpaceTime, T s₁ s₂ s₃ w y z) :=
    fun s₁ s₂ s₃ ↦ (hwy_int s₁ s₂ s₃).integral_prod_left
  rw [twoSidedLcstConv_apply]
  have hrew_int : (fun w : SpaceTime ↦ ∫ y : SpaceTime, ∫ z : SpaceTime,
      lambdaEt M₁ M₂ w * leftKernelNeg M₁ w.1 x.1 * leftKernel M₁ w.1 y.1 * f y *
        rightKernel M₂ y.2 w.2 * leftKernel M₁ w.1 z.1 * g z * rightKernel M₂ z.2 w.2 *
        rightKernelNeg M₂ x.2 w.2) =
      fun w : SpaceTime ↦
        (∫ y : SpaceTime, ∫ z : SpaceTime, T true true true w y z) +
        (∫ y : SpaceTime, ∫ z : SpaceTime, T true true false w y z) +
        (∫ y : SpaceTime, ∫ z : SpaceTime, T true false true w y z) +
        (∫ y : SpaceTime, ∫ z : SpaceTime, T true false false w y z) +
        (∫ y : SpaceTime, ∫ z : SpaceTime, T false true true w y z) +
        (∫ y : SpaceTime, ∫ z : SpaceTime, T false true false w y z) +
        (∫ y : SpaceTime, ∫ z : SpaceTime, T false false true w y z) +
        (∫ y : SpaceTime, ∫ z : SpaceTime, T false false false w y z) := by
    funext w
    simp_rw [hsplit_all w]
    have hsum_y : ∀ y : SpaceTime,
        (∫ z : SpaceTime, T true true true w y z + T true true false w y z +
          T true false true w y z + T true false false w y z +
          T false true true w y z + T false true false w y z +
          T false false true w y z + T false false false w y z) =
        (∫ z : SpaceTime, T true true true w y z) +
        (∫ z : SpaceTime, T true true false w y z) +
        (∫ z : SpaceTime, T true false true w y z) +
        (∫ z : SpaceTime, T true false false w y z) +
        (∫ z : SpaceTime, T false true true w y z) +
        (∫ z : SpaceTime, T false true false w y z) +
        (∫ z : SpaceTime, T false false true w y z) +
        (∫ z : SpaceTime, T false false false w y z) := fun y ↦
      integral_sum8 volume _ _ _ _ _ _ _ _
        (hT_z_int true true true w y) (hT_z_int true true false w y)
        (hT_z_int true false true w y) (hT_z_int true false false w y)
        (hT_z_int false true true w y) (hT_z_int false true false w y)
        (hT_z_int false false true w y) (hT_z_int false false false w y)
    simp_rw [hsum_y]
    exact integral_sum8 volume _ _ _ _ _ _ _ _
      (hT_y_int true true true w) (hT_y_int true true false w)
      (hT_y_int true false true w) (hT_y_int true false false w)
      (hT_y_int false true true w) (hT_y_int false true false w)
      (hT_y_int false false true w) (hT_y_int false false false w)
  rw [hrew_int, integral_sum8 volume _ _ _ _ _ _ _ _
    (hT_w_int true true true) (hT_w_int true true false)
    (hT_w_int true false true) (hT_w_int true false false)
    (hT_w_int false true true) (hT_w_int false true false)
    (hT_w_int false false true) (hT_w_int false false false)]

/-- Theorem `\ref{thm5.2}` (general zero-frequency-chirp decomposition,
eqs. `\ref{eq5.8}`–`\ref{eq5.10}`, Erratum 6 repair): when $B_1, B_2 \neq 0$ and
$D_1 = D_2 = 0$, the two-sided LCST convolution $(f \star_N g)(\boldsymbol{x})$ decomposes into
$|B_2|^2$ times the sum of eight $\pm$-projected and reflected space-time convolutions weighted by
the residual quadratic phase factors
$\exp\bigl(e_t(\frac{A_1}{2B_1}(y_t^2 - x_t^2 \pm z_t^2) +
\frac{A_2}{2B_2}(\pm \underline{x}^2 \pm \underline{y}^2 \pm \underline{z}^2))\bigr)$. -/
theorem twoSidedLcstConv_eq_eight_chirped_stConv {M₁ M₂ : SL(2, ℝ)}
    (hb₁ : M₁ 0 1 ≠ 0) (hb₂ : M₂ 0 1 ≠ 0) (hd₁ : M₁ 1 1 = 0) (hd₂ : M₂ 1 1 = 0)
    {f g : SpaceTime → STA}
    (hg_cont : Continuous g) (hf : Integrable f) (hg : Integrable g)
    (x : SpaceTime)
    (hwy_int : ∀ s₁ s₂ s₃ : Bool, Integrable (fun p : SpaceTime × SpaceTime ↦
      ∫ z : SpaceTime, (if s₃ then splitPlus else splitMinus)
        (lambdaEt M₁ M₂ p.1 * leftKernelNeg M₁ p.1.1 x.1 *
          leftKernel M₁ p.1.1 p.2.1 * (if s₁ then splitPlus else splitMinus) (f p.2) *
          rightKernel M₂ p.2.2 p.1.2 * leftKernel M₁ p.1.1 z.1 *
          (if s₂ then splitPlus else splitMinus) (g z) * rightKernel M₂ z.2 p.1.2 *
          rightKernelNeg M₂ x.2 p.1.2)) (volume.prod volume))
    (hsft_slice : ∀ s₁ s₂ s₃ : Bool, ∀ y : SpaceTime, Integrable (sft (fun z' : SpaceTime ↦
      let z : SpaceTime :=
        (((if s₂ then (1 : ℝ) else -1) * (if s₃ then (1 : ℝ) else -1)) • (x.1 - y.1 - z'.1),
          x.2 - ((if s₁ then (1 : ℝ) else -1) * (if s₃ then (1 : ℝ) else -1)) • y.2 + z'.2)
      expEt (M₁ 0 0 / (2 * M₁ 0 1) *
          (y.1 ^ 2 - x.1 ^ 2 +
            (if s₂ then (1 : ℝ) else -1) * (if s₃ then (1 : ℝ) else -1) * z.1 ^ 2) +
        M₂ 0 0 / (2 * M₂ 0 1) *
          ((if s₃ then (1 : ℝ) else -1) * ‖x.2‖ ^ 2 -
            (if s₁ then (1 : ℝ) else -1) * ‖y.2‖ ^ 2 -
            (if s₃ then (1 : ℝ) else -1) * ‖z.2‖ ^ 2)) *
        (if s₃ then splitPlus else splitMinus)
          ((if s₁ then splitPlus else splitMinus) (f y) *
            (if s₂ then splitPlus else splitMinus) (g z))))) :
    twoSidedLcstConv M₁ M₂ f g x =
      (|M₂ 0 1| ^ (2 : ℕ)) •
        (let xRefl : SpaceTime := (x.1, -x.2)
         (∫ y : SpaceTime,
            let z : SpaceTime := x - y
            expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 + z.1 ^ 2) +
              M₂ 0 0 / (2 * M₂ 0 1) * (‖x.2‖ ^ 2 - ‖y.2‖ ^ 2 - ‖z.2‖ ^ 2)) *
              splitPlus (splitPlus (f y) * splitPlus (g z))) +
         (∫ y : SpaceTime,
            let z : SpaceTime := (-(xRefl.1 - y.1), -(xRefl.2 - y.2))
            expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 - z.1 ^ 2) +
              M₂ 0 0 / (2 * M₂ 0 1) * (-‖x.2‖ ^ 2 - ‖y.2‖ ^ 2 + ‖z.2‖ ^ 2)) *
              splitMinus (splitPlus (f y) * reflectST 1 1 (fun u ↦ splitPlus (g u)) (xRefl - y))) +
         (∫ y : SpaceTime,
            let z : SpaceTime := (-(x.1 - y.1), x.2 - y.2)
            expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 - z.1 ^ 2) +
              M₂ 0 0 / (2 * M₂ 0 1) * (‖x.2‖ ^ 2 - ‖y.2‖ ^ 2 - ‖z.2‖ ^ 2)) *
              splitPlus (splitPlus (f y) * reflectST 1 0 (fun u ↦ splitMinus (g u)) (x - y))) +
         (∫ y : SpaceTime,
            let z : SpaceTime := (xRefl.1 - y.1, -(xRefl.2 - y.2))
            expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 + z.1 ^ 2) +
              M₂ 0 0 / (2 * M₂ 0 1) * (-‖x.2‖ ^ 2 - ‖y.2‖ ^ 2 + ‖z.2‖ ^ 2)) *
              splitMinus (splitPlus (f y) * reflectST 0 1 (fun u ↦ splitMinus (g u)) (xRefl - y))) +
         (∫ y : SpaceTime,
            let z : SpaceTime := (xRefl.1 - y.1, -(xRefl.2 - y.2))
            expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 + z.1 ^ 2) +
              M₂ 0 0 / (2 * M₂ 0 1) * (‖x.2‖ ^ 2 + ‖y.2‖ ^ 2 - ‖z.2‖ ^ 2)) *
              splitPlus (splitMinus (f y) * reflectST 0 1 (fun u ↦ splitPlus (g u)) (xRefl - y))) +
         (∫ y : SpaceTime,
            let z : SpaceTime := (-(x.1 - y.1), x.2 - y.2)
            expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 - z.1 ^ 2) +
              M₂ 0 0 / (2 * M₂ 0 1) * (-‖x.2‖ ^ 2 + ‖y.2‖ ^ 2 + ‖z.2‖ ^ 2)) *
              splitMinus (splitMinus (f y) * reflectST 1 0 (fun u ↦ splitPlus (g u)) (x - y))) +
         (∫ y : SpaceTime,
            let z : SpaceTime := (-(xRefl.1 - y.1), -(xRefl.2 - y.2))
            expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 - z.1 ^ 2) +
              M₂ 0 0 / (2 * M₂ 0 1) * (‖x.2‖ ^ 2 + ‖y.2‖ ^ 2 - ‖z.2‖ ^ 2)) *
              splitPlus (splitMinus (f y) * reflectST 1 1 (fun u ↦ splitMinus (g u)) (xRefl - y))) +
         (∫ y : SpaceTime,
            let z : SpaceTime := x - y
            expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 + z.1 ^ 2) +
              M₂ 0 0 / (2 * M₂ 0 1) * (-‖x.2‖ ^ 2 + ‖y.2‖ ^ 2 + ‖z.2‖ ^ 2)) *
              splitMinus (splitMinus (f y) * splitMinus (g z)))) := by
  rw [twoSidedLcstConv_eq_sum_signed_terms M₁ M₂ hb₁ hb₂ hd₁ hd₂ hf hg x hwy_int]
  rw [twoSidedLcstConv_signed_term M₁ M₂ hb₁ hb₂ hd₁ hd₂ true true true hg_cont hg x
      (hwy_int true true true) (hsft_slice true true true),
    twoSidedLcstConv_signed_term M₁ M₂ hb₁ hb₂ hd₁ hd₂ true true false hg_cont hg x
      (hwy_int true true false) (hsft_slice true true false),
    twoSidedLcstConv_signed_term M₁ M₂ hb₁ hb₂ hd₁ hd₂ true false true hg_cont hg x
      (hwy_int true false true) (hsft_slice true false true),
    twoSidedLcstConv_signed_term M₁ M₂ hb₁ hb₂ hd₁ hd₂ true false false hg_cont hg x
      (hwy_int true false false) (hsft_slice true false false),
    twoSidedLcstConv_signed_term M₁ M₂ hb₁ hb₂ hd₁ hd₂ false true true hg_cont hg x
      (hwy_int false true true) (hsft_slice false true true),
    twoSidedLcstConv_signed_term M₁ M₂ hb₁ hb₂ hd₁ hd₂ false true false hg_cont hg x
      (hwy_int false true false) (hsft_slice false true false),
    twoSidedLcstConv_signed_term M₁ M₂ hb₁ hb₂ hd₁ hd₂ false false true hg_cont hg x
      (hwy_int false false true) (hsft_slice false false true),
    twoSidedLcstConv_signed_term M₁ M₂ hb₁ hb₂ hd₁ hd₂ false false false hg_cont hg x
      (hwy_int false false false) (hsft_slice false false false)]
  simp only [← smul_add]; congr 1
  have hxy_sub : ∀ y : SpaceTime, (x.1 + -y.1, x.2 + -y.2) = x + -y := fun _ ↦ rfl
  simp only [signedSplit, signVal, reflectST_apply, Bool.false_eq_true, one_ne_zero, ite_true,
    ite_false, one_mul, neg_one_mul, neg_neg, one_smul, neg_smul, sub_eq_add_neg,
    Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, neg_add, hxy_sub]

/-- Theorem `\ref{thm5.2}` (zero-diagonal specialization, eq. `\ref{eq5.8}`): when
$A_1 = D_1 = A_2 = D_2 = 0$, all residual quadratic phase factors vanish identically and
$(f \star_N g)(\boldsymbol{x}) = |B_2|^2 (f \star_M g)(\boldsymbol{x})$
(recovering eq. `\ref{eq5.8}` when $|B_2| = 1$). -/
theorem twoSidedLcstConv_eq_eight_stConv_of_zero_diag {M₁ M₂ : SL(2, ℝ)}
    (hb₁ : M₁ 0 1 ≠ 0) (hb₂ : M₂ 0 1 ≠ 0)
    (ha₁ : M₁ 0 0 = 0) (hd₁ : M₁ 1 1 = 0) (ha₂ : M₂ 0 0 = 0) (hd₂ : M₂ 1 1 = 0)
    {f g : SpaceTime → STA}
    (hg_cont : Continuous g) (hf : Integrable f) (hg : Integrable g)
    (x : SpaceTime)
    (hwy_int : ∀ s₁ s₂ s₃ : Bool, Integrable (fun p : SpaceTime × SpaceTime ↦
      ∫ z : SpaceTime, (if s₃ then splitPlus else splitMinus)
        (lambdaEt M₁ M₂ p.1 * leftKernelNeg M₁ p.1.1 x.1 *
          leftKernel M₁ p.1.1 p.2.1 * (if s₁ then splitPlus else splitMinus) (f p.2) *
          rightKernel M₂ p.2.2 p.1.2 * leftKernel M₁ p.1.1 z.1 *
          (if s₂ then splitPlus else splitMinus) (g z) * rightKernel M₂ z.2 p.1.2 *
          rightKernelNeg M₂ x.2 p.1.2)) (volume.prod volume))
    (hsft_slice : ∀ s₁ s₂ s₃ : Bool, ∀ y : SpaceTime, Integrable (sft (fun z' : SpaceTime ↦
      let z : SpaceTime :=
        (((if s₂ then (1 : ℝ) else -1) * (if s₃ then (1 : ℝ) else -1)) • (x.1 - y.1 - z'.1),
          x.2 - ((if s₁ then (1 : ℝ) else -1) * (if s₃ then (1 : ℝ) else -1)) • y.2 + z'.2)
      (if s₃ then splitPlus else splitMinus)
        ((if s₁ then splitPlus else splitMinus) (f y) *
          (if s₂ then splitPlus else splitMinus) (g z)))))
    (hint_conv : ∀ s₁ s₂ s₃ : Bool, Integrable (fun y : SpaceTime ↦
      let z : SpaceTime :=
        (((if s₂ then (1 : ℝ) else -1) * (if s₃ then (1 : ℝ) else -1)) • (x.1 - y.1),
          x.2 - ((if s₁ then (1 : ℝ) else -1) * (if s₃ then (1 : ℝ) else -1)) • y.2)
      (if s₁ then splitPlus else splitMinus) (f y) *
        (if s₂ then splitPlus else splitMinus) (g z))) :
    twoSidedLcstConv M₁ M₂ f g x = (|M₂ 0 1| ^ (2 : ℕ)) • eightTermSplitConv f g x := by
  have hsft_zero : ∀ s₁ s₂ s₃ : Bool, ∀ y : SpaceTime, Integrable (sft (fun z' : SpaceTime ↦
      let z : SpaceTime :=
        (((if s₂ then (1 : ℝ) else -1) * (if s₃ then (1 : ℝ) else -1)) • (x.1 - y.1 - z'.1),
          x.2 - ((if s₁ then (1 : ℝ) else -1) * (if s₃ then (1 : ℝ) else -1)) • y.2 + z'.2)
      expEt (M₁ 0 0 / (2 * M₁ 0 1) *
          (y.1 ^ 2 - x.1 ^ 2 +
            (if s₂ then (1 : ℝ) else -1) * (if s₃ then (1 : ℝ) else -1) * z.1 ^ 2) +
        M₂ 0 0 / (2 * M₂ 0 1) *
          ((if s₃ then (1 : ℝ) else -1) * ‖x.2‖ ^ 2 -
            (if s₁ then (1 : ℝ) else -1) * ‖y.2‖ ^ 2 -
            (if s₃ then (1 : ℝ) else -1) * ‖z.2‖ ^ 2)) *
        (if s₃ then splitPlus else splitMinus)
          ((if s₁ then splitPlus else splitMinus) (f y) *
            (if s₂ then splitPlus else splitMinus) (g z)))) := by
    intro s₁ s₂ s₃ y
    simpa only [ha₁, ha₂, zero_div, zero_mul, add_zero, expEt_zero, one_mul] using
      hsft_slice s₁ s₂ s₃ y
  rw [twoSidedLcstConv_eq_eight_chirped_stConv hb₁ hb₂ hd₁ hd₂ hg_cont hf hg x hwy_int hsft_zero,
    eightTermSplitConv_apply]
  simp only [ha₁, ha₂, zero_div, zero_mul, add_zero, expEt_zero, one_mul, stConv_apply,
    reflectST_apply, one_ne_zero, ite_true, ite_false, Prod.fst_sub, Prod.snd_sub]
  have hc111 : Integrable (fun y : SpaceTime ↦ splitPlus (f y) * splitPlus (g (x - y))) := by
    have heq : (fun y : SpaceTime ↦ splitPlus (f y) * splitPlus (g (x - y))) =
        fun y : SpaceTime ↦
          let z : SpaceTime :=
            (((if true then (1 : ℝ) else -1) * (if true then (1 : ℝ) else -1)) • (x.1 - y.1),
              x.2 - ((if true then (1 : ℝ) else -1) * (if true then (1 : ℝ) else -1)) • y.2)
          (if true then splitPlus else splitMinus) (f y) *
            (if true then splitPlus else splitMinus) (g z) := by
      funext y; dsimp only; congr 3; ext <;> simp
    rw [heq]; exact hint_conv true true true
  have hc110 : Integrable
      (fun y : SpaceTime ↦
        splitPlus (f y) * splitPlus (g (-(x.1 - y.1), -(-x.2 - y.2)))) := by
    have heq :
        (fun y : SpaceTime ↦ splitPlus (f y) * splitPlus (g (-(x.1 - y.1), -(-x.2 - y.2)))) =
        fun y : SpaceTime ↦
          let z : SpaceTime :=
            (((if true then (1 : ℝ) else -1) * (if false then (1 : ℝ) else -1)) • (x.1 - y.1),
              x.2 - ((if true then (1 : ℝ) else -1) * (if false then (1 : ℝ) else -1)) • y.2)
          (if true then splitPlus else splitMinus) (f y) *
            (if true then splitPlus else splitMinus) (g z) := by
      funext y; dsimp only; congr 3; ext; · simp
      · simp; abel
    rw [heq]; exact hint_conv true true false
  have hc101 : Integrable
      (fun y : SpaceTime ↦ splitPlus (f y) * splitMinus (g (-(x.1 - y.1), x.2 - y.2))) := by
    have heq :
        (fun y : SpaceTime ↦ splitPlus (f y) * splitMinus (g (-(x.1 - y.1), x.2 - y.2))) =
        fun y : SpaceTime ↦
          let z : SpaceTime :=
            (((if false then (1 : ℝ) else -1) * (if true then (1 : ℝ) else -1)) • (x.1 - y.1),
              x.2 - ((if true then (1 : ℝ) else -1) * (if true then (1 : ℝ) else -1)) • y.2)
          (if true then splitPlus else splitMinus) (f y) *
            (if false then splitPlus else splitMinus) (g z) := by
      funext y; dsimp only; congr 3; ext <;> simp
    rw [heq]; exact hint_conv true false true
  have hc100 : Integrable
      (fun y : SpaceTime ↦
        splitPlus (f y) * splitMinus (g (x.1 - y.1, -(-x.2 - y.2)))) := by
    have heq :
        (fun y : SpaceTime ↦ splitPlus (f y) * splitMinus (g (x.1 - y.1, -(-x.2 - y.2)))) =
        fun y : SpaceTime ↦
          let z : SpaceTime :=
            (((if false then (1 : ℝ) else -1) * (if false then (1 : ℝ) else -1)) • (x.1 - y.1),
              x.2 - ((if true then (1 : ℝ) else -1) * (if false then (1 : ℝ) else -1)) • y.2)
          (if true then splitPlus else splitMinus) (f y) *
            (if false then splitPlus else splitMinus) (g z) := by
      funext y; dsimp only; congr 3; ext; · simp
      · simp; abel
    rw [heq]; exact hint_conv true false false
  have hc011 : Integrable
      (fun y : SpaceTime ↦
        splitMinus (f y) * splitPlus (g (x.1 - y.1, -(-x.2 - y.2)))) := by
    have heq :
        (fun y : SpaceTime ↦ splitMinus (f y) * splitPlus (g (x.1 - y.1, -(-x.2 - y.2)))) =
        fun y : SpaceTime ↦
          let z : SpaceTime :=
            (((if true then (1 : ℝ) else -1) * (if true then (1 : ℝ) else -1)) • (x.1 - y.1),
              x.2 - ((if false then (1 : ℝ) else -1) * (if true then (1 : ℝ) else -1)) • y.2)
          (if false then splitPlus else splitMinus) (f y) *
            (if true then splitPlus else splitMinus) (g z) := by
      funext y; dsimp only; congr 3; ext; · simp
      · simp; abel
    rw [heq]; exact hint_conv false true true
  have hc010 : Integrable
      (fun y : SpaceTime ↦ splitMinus (f y) * splitPlus (g (-(x.1 - y.1), x.2 - y.2))) := by
    have heq :
        (fun y : SpaceTime ↦ splitMinus (f y) * splitPlus (g (-(x.1 - y.1), x.2 - y.2))) =
        fun y : SpaceTime ↦
          let z : SpaceTime :=
            (((if true then (1 : ℝ) else -1) * (if false then (1 : ℝ) else -1)) • (x.1 - y.1),
              x.2 - ((if false then (1 : ℝ) else -1) * (if false then (1 : ℝ) else -1)) • y.2)
          (if false then splitPlus else splitMinus) (f y) *
            (if true then splitPlus else splitMinus) (g z) := by
      funext y; dsimp only; congr 3; ext <;> simp
    rw [heq]; exact hint_conv false true false
  have hc001 : Integrable
      (fun y : SpaceTime ↦
        splitMinus (f y) * splitMinus (g (-(x.1 - y.1), -(-x.2 - y.2)))) := by
    have heq :
        (fun y : SpaceTime ↦ splitMinus (f y) * splitMinus (g (-(x.1 - y.1), -(-x.2 - y.2)))) =
        fun y : SpaceTime ↦
          let z : SpaceTime :=
            (((if false then (1 : ℝ) else -1) * (if true then (1 : ℝ) else -1)) • (x.1 - y.1),
              x.2 - ((if false then (1 : ℝ) else -1) * (if true then (1 : ℝ) else -1)) • y.2)
          (if false then splitPlus else splitMinus) (f y) *
            (if false then splitPlus else splitMinus) (g z) := by
      funext y; dsimp only; congr 3; ext; · simp
      · simp; abel
    rw [heq]; exact hint_conv false false true
  have hc000 : Integrable (fun y : SpaceTime ↦ splitMinus (f y) * splitMinus (g (x - y))) := by
    have heq : (fun y : SpaceTime ↦ splitMinus (f y) * splitMinus (g (x - y))) =
        fun y : SpaceTime ↦
          let z : SpaceTime :=
            (((if false then (1 : ℝ) else -1) * (if false then (1 : ℝ) else -1)) • (x.1 - y.1),
              x.2 - ((if false then (1 : ℝ) else -1) * (if false then (1 : ℝ) else -1)) • y.2)
          (if false then splitPlus else splitMinus) (f y) *
            (if false then splitPlus else splitMinus) (g z) := by
      funext y; dsimp only; congr 3; ext <;> simp
    rw [heq]; exact hint_conv false false false
  congr 1
  rw [← splitPlus_integral_comm volume _ hc111,
      ← splitMinus_integral_comm volume _ hc110,
      ← splitPlus_integral_comm volume _ hc101,
      ← splitMinus_integral_comm volume _ hc100,
      ← splitPlus_integral_comm volume _ hc011,
      ← splitMinus_integral_comm volume _ hc010,
      ← splitPlus_integral_comm volume _ hc001,
      ← splitMinus_integral_comm volume _ hc000]

end Papers.arxiv_2405_10990
