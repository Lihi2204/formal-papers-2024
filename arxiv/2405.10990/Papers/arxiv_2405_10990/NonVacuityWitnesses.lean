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

public import Papers.arxiv_2405_10990.GaussianCalculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Joint Non-Vacuity Witnesses for Mustard and One-Sided LCST Theorems

This module provides shared trace, norm, and complex conjugate square-root helpers together with
explicit non-scalar, non-commuting $C\ell_{3,1}$ Gaussian witnesses showing that all hypotheses of
the Mustard and one-sided LCST convolution/product theorems of `arXiv:2405.10990v1` hold jointly
with non-vanishing outputs:

* `Papers.arxiv_2405_10990.nonvacuity_mustardConv_eq_eight_stConv`: Theorem `\ref{thm4.1}`.
* `Papers.arxiv_2405_10990.nonvacuity_lcst_lcstConv`: Theorem `\ref{thm4.2}`.
* `Papers.arxiv_2405_10990.nonvacuity_lcstProdConv_and_spatial_scale`: Theorem `\ref{thm4.3}`.
-/

public section

namespace Papers.arxiv_2405_10990

open MeasureTheory Complex
open scoped RealInnerProductSpace FourierTransform MatrixGroups

/-! ### Shared Algebraic, Norm, and Linearity Helpers -/

private noncomputable instance instContinuousMulSTA : ContinuousMul STA := by
  let _ : NormedSpace ℝ STA := instInnerProductSpaceSTA.toNormedSpace
  have _ : FiniteDimensional ℝ STA := Module.finite_of_finrank_pos (by simp [finrank_sta])
  let m : STA →L[ℝ] STA →L[ℝ] STA := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (LinearMap.mul ℝ STA x).toContinuousLinearMap
      map_add' := fun x y ↦ by ext z; simp
      map_smul' := fun r x ↦ by ext z; simp }
  exact ⟨m.continuous₂⟩

theorem staTrace_e₁₃ : staTrace e₁₃ = 0 := by
  rw [e₁₃_def]; exact staTrace_e₁_mul_e₃

theorem staTrace_e₁₂ : staTrace e₁₂ = 0 := by
  rw [e₁₂_def]; exact staTrace_e₁_mul_e₂

theorem staTrace_e₂₃ : staTrace e₂₃ = 0 := by
  rw [e₂₃_def]; exact staTrace_e₂_mul_e₃

theorem staTrace_eₜ_mul_e₃ : staTrace (eₜ * e₃) = 0 := by
  have h1 : staTrace (eₜ * e₃) = -staTrace (eₜ * e₃) := by
    calc staTrace (eₜ * e₃) = staTrace (e₃ * eₜ) := staTrace_mul_comm _ _
      _ = -staTrace (eₜ * e₃) := by rw [e₃_mul_eₜ, map_neg]
  linarith

theorem staTrace_e₁₂_mul_e₁ : staTrace (e₁₂ * e₁) = 0 := by
  have h : e₁₂ * e₁ = -e₂ := by
    calc e₁₂ * e₁ = e₁ * (e₂ * e₁) := by rw [e₁₂_def, mul_assoc]
      _ = -(e₁ * e₁) * e₂ := by rw [e₂_mul_e₁]; noncomm_ring
      _ = -e₂ := by rw [e₁_mul_e₁]; noncomm_ring
  rw [h, map_neg, staTrace_e₂, neg_zero]

theorem staTrace_e₁₂_mul_i₃ : staTrace (e₁₂ * i₃) = 0 := by
  have h : e₁₂ * i₃ = -e₃ := by
    calc e₁₂ * i₃ = (e₁ * e₂) * (e₁ * e₂ * e₃) := by rw [e₁₂_def, i₃_def]
      _ = e₁ * (e₂ * e₁) * e₂ * e₃ := by noncomm_ring
      _ = -(e₁ * e₁) * (e₂ * e₂) * e₃ := by rw [e₂_mul_e₁]; noncomm_ring
      _ = -e₃ := by rw [e₁_mul_e₁, e₂_mul_e₂]; noncomm_ring
  rw [h, map_neg, staTrace_e₃, neg_zero]

theorem staTrace_e₂₃_mul_i₃ : staTrace (e₂₃ * i₃) = 0 := by
  have h : e₂₃ * i₃ = -e₁ := by
    calc e₂₃ * i₃ = (e₂ * e₃) * (e₁ * e₂ * e₃) := by rw [e₂₃_def, i₃_def]
      _ = e₂ * (e₃ * e₁) * e₂ * e₃ := by noncomm_ring
      _ = -(e₂ * e₁) * (e₃ * e₂) * e₃ := by rw [e₃_mul_e₁]; noncomm_ring
      _ = -(e₁ * (e₂ * e₂)) * (e₃ * e₃) := by rw [e₂_mul_e₁, e₃_mul_e₂]; noncomm_ring
      _ = -e₁ := by rw [e₂_mul_e₂, e₃_mul_e₃]; noncomm_ring
  rw [h, map_neg, staTrace_e₁, neg_zero]

theorem staTrace_e₁₃_mul_i₃ : staTrace (e₁₃ * i₃) = 0 := by
  have h : e₁₃ * i₃ = e₂ := by
    calc e₁₃ * i₃ = e₁ * (e₃ * e₁) * e₂ * e₃ := by rw [e₁₃_def, i₃_def]; noncomm_ring
      _ = -(e₁ * e₁) * (e₃ * e₂) * e₃ := by rw [e₃_mul_e₁]; noncomm_ring
      _ = e₂ * (e₃ * e₃) := by rw [e₁_mul_e₁, e₃_mul_e₂]; noncomm_ring
      _ = e₂ := by rw [e₃_mul_e₃, mul_one]
  rw [h, staTrace_e₂]

theorem staTrace_e₁₃_mul_eₜ : staTrace (e₁₃ * eₜ) = 0 := by
  have h1 : staTrace (e₁₃ * eₜ) = -staTrace (e₁₃ * eₜ) := by
    have hflip : e₂ * (e₁₃ * eₜ) * e₂ = -(e₁₃ * eₜ) := by
      calc e₂ * (e₁₃ * eₜ) * e₂ = (e₂ * e₁) * e₃ * (eₜ * e₂) := by rw [e₁₃_def]; noncomm_ring
        _ = -(e₁ * e₂) * e₃ * (-(e₂ * eₜ)) := by rw [e₂_mul_e₁, eₜ_mul_e₂]
        _ = e₁ * (e₂ * e₃) * e₂ * eₜ := by noncomm_ring
        _ = -(e₁ * (e₃ * e₂)) * e₂ * eₜ := by rw [e₂_mul_e₃]; noncomm_ring
        _ = -(e₁ * e₃ * (e₂ * e₂) * eₜ) := by noncomm_ring
        _ = -(e₁₃ * eₜ) := by rw [e₂_mul_e₂, e₁₃_def]; noncomm_ring
    calc staTrace (e₁₃ * eₜ) = staTrace ((e₁₃ * eₜ) * (e₂ * e₂)) := by rw [e₂_mul_e₂, mul_one]
      _ = staTrace (((e₁₃ * eₜ) * e₂) * e₂) := by rw [← mul_assoc]
      _ = staTrace (e₂ * ((e₁₃ * eₜ) * e₂)) := staTrace_mul_comm _ _
      _ = staTrace (e₂ * (e₁₃ * eₜ) * e₂) := by rw [← mul_assoc]
      _ = -staTrace (e₁₃ * eₜ) := by rw [hflip, map_neg]
  linarith

theorem staTrace_e₁₂_mul_iₛₜ : staTrace (e₁₂ * iₛₜ) = 0 := by
  have hc : eₜ * e₁₂ = e₁₂ * eₜ := by
    calc eₜ * e₁₂ = (eₜ * e₁) * e₂ := by rw [e₁₂_def, mul_assoc]
      _ = -(e₁ * eₜ) * e₂ := by rw [eₜ_mul_e₁]
      _ = e₁ * (e₂ * eₜ) := by rw [neg_mul, mul_assoc, eₜ_mul_e₂]; noncomm_ring
      _ = e₁₂ * eₜ := by rw [e₁₂_def, mul_assoc]
  have h : e₁₂ * iₛₜ = eₜ * (e₁₂ * i₃) := by
    calc e₁₂ * iₛₜ = (e₁₂ * eₜ) * i₃ := by rw [iₛₜ_def]; noncomm_ring
      _ = (eₜ * e₁₂) * i₃ := by rw [← hc]
      _ = eₜ * (e₁₂ * i₃) := by rw [mul_assoc]
  have h2 : e₁₂ * i₃ = -e₃ := by
    calc e₁₂ * i₃ = e₁ * (e₂ * e₁) * e₂ * e₃ := by rw [e₁₂_def, i₃_def]; noncomm_ring
      _ = -(e₁ * e₁) * (e₂ * e₂) * e₃ := by rw [e₂_mul_e₁]; noncomm_ring
      _ = -e₃ := by rw [e₁_mul_e₁, e₂_mul_e₂]; noncomm_ring
  rw [h, h2, mul_neg, map_neg, staTrace_eₜ_mul_e₃, neg_zero]

theorem staTrace_e₂₃_mul_iₛₜ : staTrace (e₂₃ * iₛₜ) = 0 := by
  have hc : eₜ * e₂₃ = e₂₃ * eₜ := by
    calc eₜ * e₂₃ = (eₜ * e₂) * e₃ := by rw [e₂₃_def, mul_assoc]
      _ = -(e₂ * eₜ) * e₃ := by rw [eₜ_mul_e₂]
      _ = e₂ * (e₃ * eₜ) := by rw [neg_mul, mul_assoc, eₜ_mul_e₃]; noncomm_ring
      _ = e₂₃ * eₜ := by rw [e₂₃_def, mul_assoc]
  have h : e₂₃ * iₛₜ = eₜ * (e₂₃ * i₃) := by
    calc e₂₃ * iₛₜ = (e₂₃ * eₜ) * i₃ := by rw [iₛₜ_def]; noncomm_ring
      _ = (eₜ * e₂₃) * i₃ := by rw [← hc]
      _ = eₜ * (e₂₃ * i₃) := by rw [mul_assoc]
  have h2 : e₂₃ * i₃ = -e₁ := by
    calc e₂₃ * i₃ = e₂ * (e₃ * e₁) * e₂ * e₃ := by rw [e₂₃_def, i₃_def]; noncomm_ring
      _ = -(e₂ * e₁) * (e₃ * e₂) * e₃ := by rw [e₃_mul_e₁]; noncomm_ring
      _ = -(e₁ * (e₂ * e₂)) * (e₃ * e₃) := by rw [e₂_mul_e₁, e₃_mul_e₂]; noncomm_ring
      _ = -e₁ := by rw [e₂_mul_e₂, e₃_mul_e₃]; noncomm_ring
  rw [h, h2, mul_neg, map_neg, staTrace_eₜ_mul_e₁, neg_zero]

theorem staTrace_e₁₃_mul_iₛₜ : staTrace (e₁₃ * iₛₜ) = 0 := by
  have hc : eₜ * e₁₃ = e₁₃ * eₜ := by
    calc eₜ * e₁₃ = (eₜ * e₁) * e₃ := by rw [e₁₃_def, mul_assoc]
      _ = -(e₁ * eₜ) * e₃ := by rw [eₜ_mul_e₁]
      _ = e₁ * (e₃ * eₜ) := by rw [neg_mul, mul_assoc, eₜ_mul_e₃]; noncomm_ring
      _ = e₁₃ * eₜ := by rw [e₁₃_def, mul_assoc]
  have h : e₁₃ * iₛₜ = eₜ * (e₁₃ * i₃) := by
    calc e₁₃ * iₛₜ = (e₁₃ * eₜ) * i₃ := by rw [iₛₜ_def]; noncomm_ring
      _ = (eₜ * e₁₃) * i₃ := by rw [← hc]
      _ = eₜ * (e₁₃ * i₃) := by rw [mul_assoc]
  have h2 : e₁₃ * i₃ = e₂ := by
    calc e₁₃ * i₃ = e₁ * (e₃ * e₁) * e₂ * e₃ := by rw [e₁₃_def, i₃_def]; noncomm_ring
      _ = -(e₁ * e₁) * (e₃ * e₂) * e₃ := by rw [e₃_mul_e₁]; noncomm_ring
      _ = e₂ * (e₃ * e₃) := by rw [e₁_mul_e₁, e₃_mul_e₂]; noncomm_ring
      _ = e₂ := by rw [e₃_mul_e₃, mul_one]
  rw [h, h2, staTrace_eₜ_mul_e₂]

theorem norm_one_sta : ‖(1 : STA)‖ = 1 := by
  rw [norm_eq_staNorm, staNorm_def, staNormSq_def, staInner_def, principalReverse_one,
    mul_one, staTrace_one, Real.sqrt_one]

theorem norm_e₁_sta : ‖(e₁ : STA)‖ = 1 := by
  rw [norm_eq_staNorm, staNorm_def, staNormSq_def, staInner_def, principalReverse_e₁,
    e₁_mul_e₁, staTrace_one, Real.sqrt_one]

theorem norm_eₜ_sta : ‖(eₜ : STA)‖ = 1 := by
  rw [norm_eq_staNorm, staNorm_def, staNormSq_def, staInner_def, principalReverse_eₜ,
    mul_neg, eₜ_mul_eₜ, neg_neg, staTrace_one, Real.sqrt_one]

theorem norm_unit_mul (g w : STA) (hg : principalReverse g * g = 1) : ‖g * w‖ = ‖w‖ := by
  rw [norm_eq_staNorm, norm_eq_staNorm, staNorm_def, staNorm_def]
  congr 1
  simp only [staNormSq_def, staInner_def, principalReverse_mul]
  calc staTrace (g * w * (principalReverse w * principalReverse g))
      = staTrace ((g * (w * principalReverse w)) * principalReverse g) := by noncomm_ring
    _ = staTrace (principalReverse g * (g * (w * principalReverse w))) := staTrace_mul_comm _ _
    _ = staTrace ((principalReverse g * g) * (w * principalReverse w)) := by noncomm_ring
    _ = staTrace (w * principalReverse w) := by rw [hg, one_mul]

theorem norm_mul_unit (w g : STA) (hg : g * principalReverse g = 1) : ‖w * g‖ = ‖w‖ := by
  rw [norm_eq_staNorm, norm_eq_staNorm, staNorm_def, staNorm_def]
  congr 1
  simp only [staNormSq_def, staInner_def, principalReverse_mul]
  calc staTrace (w * g * (principalReverse g * principalReverse w))
      = staTrace (w * (g * principalReverse g) * principalReverse w) := by noncomm_ring
    _ = staTrace (w * principalReverse w) := by rw [hg, mul_one]

theorem abs_staTrace_le_norm (a : STA) : |staTrace a| ≤ ‖a‖ := by
  have h : staTrace a = @inner ℝ STA _ a (1 : STA) := by
    rw [inner_eq_staInner, staInner_def, principalReverse_one, mul_one]
  have hle := abs_real_inner_le_norm a (1 : STA)
  rw [norm_one_sta, mul_one, ← h] at hle
  exact hle

theorem abs_staTrace_eₜ_mul_le_norm (a : STA) : |staTrace (eₜ * a)| ≤ ‖a‖ := by
  have h : staTrace (eₜ * a) = @inner ℝ STA _ a (-eₜ) := by
    rw [inner_eq_staInner, staInner_def, map_neg, principalReverse_eₜ, neg_neg, staTrace_mul_comm]
  rw [h]
  have hne : ‖(-eₜ : STA)‖ = 1 := by rw [norm_neg, norm_eₜ_sta]
  simpa [hne] using abs_real_inner_le_norm a (-eₜ)

theorem norm_splitPlus_le (h : STA) : ‖splitPlus h‖ ≤ ‖h‖ := by
  have hsq : ‖splitPlus h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    rw [norm_eq_staNorm, norm_eq_staNorm, staNorm_sq, staNorm_sq,
      staNormSq_eq_splitPlus_add_splitMinus h]
    linarith [staNormSq_nonneg (splitMinus h)]
  nlinarith [norm_nonneg (splitPlus h), norm_nonneg h]

theorem norm_splitMinus_le (h : STA) : ‖splitMinus h‖ ≤ ‖h‖ := by
  have hsq : ‖splitMinus h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    rw [norm_eq_staNorm, norm_eq_staNorm, staNorm_sq, staNorm_sq,
      staNormSq_eq_splitPlus_add_splitMinus h]
    linarith [staNormSq_nonneg (splitPlus h)]
  nlinarith [norm_nonneg (splitMinus h), norm_nonneg h]

theorem sft_add_of_integrable {φ₁ φ₂ : SpaceTime → STA}
    (h₁ : Integrable φ₁) (h₂ : Integrable φ₂) (w : SpaceTime) :
    sft (fun x ↦ φ₁ x + φ₂ x) w = sft φ₁ w + sft φ₂ w := by
  have hi : ∀ φ : SpaceTime → STA, Integrable φ →
      Integrable (fun x : SpaceTime ↦ expEt (-w.1 * x.1) * φ x * expI3 (-⟪x.2, w.2⟫)) := by
    intro φ hφ
    refine hφ.norm.mono' ?_ (.of_forall fun x ↦ le_of_eq (norm_expEt_mul_mul_expI3 _ _ _))
    have hc1 : Continuous (fun x : SpaceTime ↦ expEt (-w.1 * x.1)) :=
      continuous_expEt.comp (continuous_const.mul continuous_fst)
    have hc2 : Continuous (fun x : SpaceTime ↦ expI3 (-⟪x.2, w.2⟫)) :=
      continuous_expI3.comp (continuous_snd.inner continuous_const).neg
    exact (hc1.aestronglyMeasurable.mul hφ.aestronglyMeasurable).mul hc2.aestronglyMeasurable
  rw [sft_apply, sft_apply, sft_apply, ← integral_add (hi φ₁ h₁) (hi φ₂ h₂)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  noncomm_ring

theorem invSft_add_of_integrable {φ₁ φ₂ : SpaceTime → STA}
    (h₁ : Integrable φ₁) (h₂ : Integrable φ₂) (x : SpaceTime) :
    invSft (fun w ↦ φ₁ w + φ₂ w) x = invSft φ₁ x + invSft φ₂ x := by
  have hi : ∀ φ : SpaceTime → STA, Integrable φ →
      Integrable (fun w : SpaceTime ↦ expEt (w.1 * x.1) * φ w * expI3 (⟪x.2, w.2⟫)) := by
    intro φ hφ
    refine hφ.norm.mono' ?_ (.of_forall fun w ↦ le_of_eq (norm_expEt_mul_mul_expI3 _ _ _))
    have hc1 : Continuous (fun w : SpaceTime ↦ expEt (w.1 * x.1)) :=
      continuous_expEt.comp (continuous_fst.mul continuous_const)
    have hc2 : Continuous (fun w : SpaceTime ↦ expI3 (⟪x.2, w.2⟫)) :=
      continuous_expI3.comp (continuous_const.inner continuous_snd)
    exact (hc1.aestronglyMeasurable.mul hφ.aestronglyMeasurable).mul hc2.aestronglyMeasurable
  rw [invSft_apply, invSft_apply, invSft_apply, ← smul_add, ← integral_add (hi φ₁ h₁) (hi φ₂ h₂)]
  congr 1
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  noncomm_ring

theorem cpow_half_conj {z : ℂ} (hz : 0 < z.re) :
    (star z) ^ (1 / 2 : ℂ) = star (z ^ (1 / 2 : ℂ)) := by
  set a := (star z) ^ (1 / 2 : ℂ)
  set b := star (z ^ (1 / 2 : ℂ))
  have ha_re : 0 < a.re := re_cpow_half_pos (by simpa using hz)
  have hb_re : 0 < b.re := by simpa [b] using re_cpow_half_pos hz
  have hsq : (a - b) * (a + b) = 0 := by
    have h1 : a ^ 2 = star z := cpow_half_sq
    have h2 : b ^ 2 = star z := by
      dsimp only [b]
      rw [sq, ← star_mul, mul_comm, ← sq, cpow_half_sq]
    calc (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
      _ = star z - star z := by rw [h1, h2]
      _ = 0 := sub_self _
  rcases mul_eq_zero.mp hsq with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hre := congrArg Complex.re hadd
    simp only [Complex.add_re, Complex.zero_re] at hre
    linarith

theorem cpow_three_halves_conj {z : ℂ} (hz : 0 < z.re) :
    (star z) ^ (3 / 2 : ℂ) = star (z ^ (3 / 2 : ℂ)) := by
  rw [cpow_three_halves_eq, cpow_three_halves_eq, cpow_half_conj hz, pow_three, pow_three,
    star_mul, star_mul]
  ring

theorem gaussSftCoeff_conj_two {α₁ α₂ : ℂ} (h₂ : 0 < α₂.re) :
    gaussSftCoeff α₁ (star α₂) =
      (Real.pi / α₁) ^ (1 / 2 : ℂ) * star ((Real.pi / α₂) ^ (3 / 2 : ℂ)) := by
  have hd_re : 0 < (Real.pi / α₂).re := by
    have hne : α₂ ≠ 0 := fun h ↦ by simp [h] at h₂
    rw [div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
    exact mul_pos Real.pi_pos (div_pos h₂ (Complex.normSq_pos.mpr hne))
  have hst : (Real.pi : ℂ) / star α₂ = star ((Real.pi : ℂ) / α₂) := by simp
  rw [gaussSftCoeff_apply, hst, cpow_three_halves_conj hd_re]

/-! ### Main Joint Non-Vacuity Theorems (Mustard and One-Sided LCST) -/

/-- **Joint non-vacuity for Theorem `\ref{thm4.1}`**: the non-scalar non-commuting unit Gaussians
$a(\boldsymbol{y}) = e^{-y_t^2 - \underline{y}^2}(2 + e_t)$ and
$b(\boldsymbol{z}) = e^{-z_t^2 - \underline{z}^2}(2 + e_1)$ satisfy all hypotheses of
`mustardConv_eq_eight_stConv`, with non-vanishing trace $\mathrm{Tr}(a \star_M b)(0) = \pi^2$.
-/
theorem nonvacuity_mustardConv_eq_eight_stConv :
    let u₁ : STA := (2 : ℝ) • (1 : STA) + eₜ
    let u₂ : STA := (2 : ℝ) • (1 : STA) + e₁
    let a : SpaceTime → STA := fun y ↦ gaussReal 1 1 y • u₁
    let b : SpaceTime → STA := fun z ↦ gaussReal 1 1 z • u₂
    ¬Commute u₁ u₂ ∧ ¬Commute u₁ i₃ ∧ ¬Commute u₂ eₜ ∧
      Integrable a ∧ Integrable b ∧
      Continuous (eightTermSplitConv a b) ∧
      Integrable (sft (eightTermSplitConv a b)) ∧
      mustardConv a b 0 = eightTermSplitConv a b 0 ∧
      mustardConv a b 0 ≠ 0 := by
  intro u₁ u₂ a b
  have ha : Integrable a := integrable_gaussReal_smul one_pos one_pos u₁
  have hb : Integrable b := integrable_gaussReal_smul one_pos one_pos u₂
  have h8_eq : eightTermSplitConv a b =
      fun x ↦ gaussReal (1 / 2) (1 / 2) x • ((Real.pi ^ 2 / 4) • (u₁ * u₂)) := by
    funext x
    rw [eightTermSplitConv_gaussReal_one u₁ u₂ x, mul_comm, ← smul_smul]
  have h8_cont : Continuous (eightTermSplitConv a b) := by
    rw [h8_eq]
    exact (continuous_gaussReal (1 / 2) (1 / 2)).smul continuous_const
  have hsft8 : Integrable (sft (eightTermSplitConv a b)) := by
    rw [h8_eq]
    exact integrable_sft_gaussReal (by norm_num) (by norm_num) _
  have hnc12 : ¬Commute u₁ u₂ := by
    intro h
    have hdiff : u₁ * u₂ - u₂ * u₁ = 0 := sub_eq_zero.mpr h.eq
    have heq : u₁ * u₂ - u₂ * u₁ = (2 : ℝ) • (eₜ * e₁) := by
      simp only [u₁, u₂, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        e₁_mul_eₜ]
      module
    rw [heq] at hdiff
    have htr := congrArg (fun z ↦ staTrace (z * (e₁ * eₜ))) hdiff
    have hval : staTrace (((2 : ℝ) • (eₜ * e₁)) * (e₁ * eₜ)) = -2 := by
      rw [smul_mul_assoc, map_smul, smul_eq_mul]
      calc 2 * staTrace ((eₜ * e₁) * (e₁ * eₜ))
          = 2 * staTrace (eₜ * (e₁ * e₁) * eₜ) := by noncomm_ring
        _ = 2 * staTrace (eₜ * eₜ) := by rw [e₁_mul_e₁]; noncomm_ring
        _ = -2 := by rw [eₜ_mul_eₜ, map_neg, staTrace_one]; ring
    rw [hval, zero_mul, map_zero] at htr
    norm_num at htr
  have hnc1i : ¬Commute u₁ i₃ := by
    intro h
    apply not_commute_eₜ_i₃
    have heq : u₁ * i₃ = i₃ * u₁ := h.eq
    simp only [u₁, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at heq
    exact add_left_cancel heq
  have hnc2t : ¬Commute u₂ eₜ := by
    intro h
    have heq : u₂ * eₜ = eₜ * u₂ := h.eq
    simp only [u₂, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at heq
    have h1 := add_left_cancel heq
    rw [e₁_mul_eₜ] at h1
    have htr := congrArg (fun z ↦ staTrace (z * (e₁ * eₜ))) h1
    have h3 : staTrace ((eₜ * e₁) * (e₁ * eₜ)) = -1 := by
      calc staTrace ((eₜ * e₁) * (e₁ * eₜ))
          = staTrace (eₜ * (e₁ * e₁) * eₜ) := by noncomm_ring
        _ = staTrace (eₜ * eₜ) := by rw [e₁_mul_e₁]; noncomm_ring
        _ = -1 := by rw [eₜ_mul_eₜ, map_neg, staTrace_one]
    have h2 : staTrace (-(eₜ * e₁) * (e₁ * eₜ)) = 1 := by
      rw [neg_mul, map_neg, h3, neg_neg]
    linarith
  have hthm := mustardConv_eq_eight_stConv ha hb h8_cont hsft8 0
  have hne : mustardConv a b 0 ≠ 0 := by
    rw [hthm, eightTermSplitConv_gaussReal_one]
    have htr : staTrace ((Real.pi ^ 2 / 4 * gaussReal (1 / 2) (1 / 2) 0) • (u₁ * u₂)) =
        Real.pi ^ 2 := by
      have hg0 : gaussReal (1 / 2) (1 / 2) 0 = 1 := by simp [gaussReal_apply]
      have hu : staTrace (u₁ * u₂) = 4 := by
        have hu_eq : u₁ * u₂ = (4 : ℝ) • (1 : STA) + (2 : ℝ) • e₁ + (2 : ℝ) • eₜ + eₜ * e₁ := by
          simp only [u₁, u₂, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
          module
        rw [hu_eq, map_add, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, staTrace_one, staTrace_e₁, staTrace_eₜ, staTrace_eₜ_mul_e₁]
        ring
      rw [hg0, mul_one, map_smul, smul_eq_mul, hu]
      ring
    intro h0
    rw [h0, map_zero] at htr
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    linarith
  exact ⟨hnc12, hnc1i, hnc2t, ha, hb, h8_cont, hsft8, hthm, hne⟩

/-- **Joint non-vacuity for Theorem `\ref{thm4.2}`**: on $A = \begin{pmatrix} 1 & 1 \\ 0 & 1
\end{pmatrix} \in SL(2, \mathbb{R})$ ($a = b = d = 1 \neq 0$), the unit Gaussians
$f(\boldsymbol{y}) = e^{-y_t^2 - \underline{y}^2}(2 + e_t + e_1)$ (non-commuting with $i_3$) and
$g(\boldsymbol{z}) = e^{-z_t^2 - \underline{z}^2}(2 + e_1)$ (commuting with $i_3$) jointly satisfy
all integrability and commutation hypotheses of `lcst_lcstConv`, with non-vanishing output trace at
$\boldsymbol{w} = 0$. -/
theorem nonvacuity_lcst_lcstConv :
    let A : SL(2, ℝ) := ⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two]; norm_num⟩
    let u₁ : STA := (2 : ℝ) • (1 : STA) + eₜ + e₁
    let u₂ : STA := (2 : ℝ) • (1 : STA) + e₁
    let f : SpaceTime → STA := fun y ↦ gaussReal 1 1 y • u₁
    let g : SpaceTime → STA := fun z ↦ gaussReal 1 1 z • u₂
    let w : SpaceTime := 0
    A 0 1 ≠ 0 ∧ A 0 0 ≠ 0 ∧ A 1 1 ≠ 0 ∧ ¬Commute u₁ i₃ ∧
      Integrable f ∧ Integrable g ∧
      Integrable (fun u ↦
        sft (fun y ↦ f y * expI3 (A 0 0 / (2 * A 0 1) * ‖y.2‖ ^ 2)) u * sft g u) ∧
      Integrable (mustardConv
        (fun y ↦ f y * expI3 (A 0 0 / (2 * A 0 1) * ‖y.2‖ ^ 2)) g) ∧
      Commute (sft g (w.1, (1 / A 0 1) • w.2)) i₃ ∧
      lcst A (lcstConv A f g) w = lcst A f w * sft g (w.1, (1 / A 0 1) • w.2) ∧
      lcst A (lcstConv A f g) w ≠ 0 := by
  intro A u₁ u₂ f g w
  have hb : A 0 1 ≠ 0 := by simp [A]
  have ha00 : A 0 0 ≠ 0 := by simp [A]
  have hd11 : A 1 1 ≠ 0 := by simp [A]
  have hf : Integrable f := integrable_gaussReal_smul one_pos one_pos u₁
  have hg : Integrable g := integrable_gaussReal_smul one_pos one_pos u₂
  have hcomm_u₂ : Commute u₂ i₃ := by
    simpa [u₂] using commute_i₃_of_expansion 2 1 0 0 0 0 0 0
  have hnc1i : ¬Commute u₁ i₃ := by
    intro h
    apply not_commute_eₜ_i₃
    have hc2 : Commute ((2 : ℝ) • (1 : STA) + e₁) i₃ := hcomm_u₂
    have heq : ((2 : ℝ) • (1 : STA) + e₁ + eₜ) * i₃ = i₃ * ((2 : ℝ) • (1 : STA) + e₁ + eₜ) := by
      simpa only [u₁, add_right_comm] using h.eq
    rw [add_mul, mul_add, hc2.eq] at heq
    exact add_left_cancel heq
  let βp : ℂ := (1 : ℂ) + Complex.I / 2
  let βm : ℂ := (1 : ℂ) - Complex.I / 2
  have hβp : 0 < βp.re := by simp [βp]
  have hβm : 0 < βm.re := by simp [βm]
  let fChirp : SpaceTime → STA := fun y ↦ f y * expI3 (A 0 0 / (2 * A 0 1) * ‖y.2‖ ^ 2)
  have hfChirp_eq : fChirp = fun y : SpaceTime ↦
      gaussKern 1 βp y • splitPlus u₁ + gaussKern 1 βm y • splitMinus u₁ := by
    funext y
    have hphase : A 0 0 / (2 * A 0 1) * ‖y.2‖ ^ 2 = (1 / 2 : ℝ) * ‖y.2‖ ^ 2 := by
      simp [A]
    have hu₁ : u₁ = splitPlus u₁ + splitMinus u₁ := (splitPlus_add_splitMinus u₁).symm
    dsimp only [fChirp, f]
    rw [hphase]
    conv_lhs => rw [hu₁, smul_add, add_mul, ← complexSMul_ofReal, ← complexSMul_ofReal]
    rw [complexSMul_splitPlus_mul_expI3, complexSMul_splitMinus_mul_expI3]
    congr 2
    · rw [gaussKern_apply, gaussReal_apply, ofReal_exp, ← Complex.exp_add]
      congr 1
      dsimp only [βp]
      push_cast
      ring
    · rw [gaussKern_apply, gaussReal_apply, ofReal_exp, ← Complex.exp_add]
      congr 1
      dsimp only [βm]
      push_cast
      ring
  have hsft_fChirp : ∀ u : SpaceTime, sft fChirp u =
      (gaussSftCoeff 1 βp * gaussKern (1 / 4) (1 / (4 * βp)) u) • splitPlus u₁ +
        (gaussSftCoeff 1 βm * gaussKern (1 / 4) (1 / (4 * βm)) u) • splitMinus u₁ := by
    intro u
    rw [hfChirp_eq, sft_add_of_integrable
      (integrable_gaussKern_smul one_pos hβp _)
      (integrable_gaussKern_smul one_pos hβm _),
      sft_gaussKern one_pos hβp, sft_gaussKern one_pos hβm]
    simp only [show (1 : ℂ) / (4 * (1 : ℂ)) = (1 / 4 : ℂ) by norm_num]
  have hprod_mul : ∀ (z : ℂ) (r : ℝ) (v₁ v₂ : STA),
      (z • v₁) * (r • v₂) = ((r : ℂ) * z) • (v₁ * v₂) := by
    intro z r v₁ v₂
    have hz_mul : (z • v₁) * v₂ = z • (v₁ * v₂) := by
      simp only [complexSMul_apply, add_mul, smul_mul_assoc, mul_assoc]
    rw [mul_smul_comm, hz_mul, ← complexSMul_ofReal r, smul_smul]
  have hfg_eq : (fun u : SpaceTime ↦ sft fChirp u * sft g u) = fun u : SpaceTime ↦
      gaussKern (1 / 2 : ℂ) (1 / (4 * βp) + 1 / 4) u •
        ((Real.pi ^ 2 * gaussSftCoeff 1 βp) • (splitPlus u₁ * u₂)) +
      gaussKern (1 / 2 : ℂ) (1 / (4 * βm) + 1 / 4) u •
        ((Real.pi ^ 2 * gaussSftCoeff 1 βm) • (splitMinus u₁ * u₂)) := by
    funext u
    have hsg_u : sft g u = (Real.pi ^ 2 * gaussReal (1 / 4) (1 / 4) u) • u₂ :=
      sft_gaussReal_one u₂ u
    rw [hsft_fChirp, hsg_u, add_mul, hprod_mul, hprod_mul, smul_smul, smul_smul]
    have hgk : ∀ γ : ℂ, ((Real.pi ^ 2 * gaussReal (1 / 4) (1 / 4) u : ℝ) : ℂ) *
        (gaussSftCoeff 1 γ * gaussKern (1 / 4) (1 / (4 * γ)) u) =
        gaussKern (1 / 2 : ℂ) (1 / (4 * γ) + 1 / 4) u * (Real.pi ^ 2 * gaussSftCoeff 1 γ) := by
      intro γ
      have h14 : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by norm_num
      have hgr : (gaussReal (1 / 4) (1 / 4) u : ℂ) = gaussKern (1 / 4) (1 / 4) u := by
        rw [← h14, gaussKern_ofReal]
      rw [ofReal_mul, ofReal_pow, hgr]
      calc (Real.pi : ℂ) ^ 2 * gaussKern (1 / 4) (1 / 4) u *
            (gaussSftCoeff 1 γ * gaussKern (1 / 4) (1 / (4 * γ)) u)
          = (gaussKern (1 / 4) (1 / (4 * γ)) u * gaussKern (1 / 4) (1 / 4) u) *
              ((Real.pi : ℂ) ^ 2 * gaussSftCoeff 1 γ) := by ring
        _ = gaussKern (1 / 2 : ℂ) (1 / (4 * γ) + 1 / 4) u *
              ((Real.pi : ℂ) ^ 2 * gaussSftCoeff 1 γ) := by
            rw [gaussKern_mul_gaussKern, show (1 / 4 : ℂ) + 1 / 4 = 1 / 2 by norm_num]
    rw [hgk βp, hgk βm, ← smul_smul, ← smul_smul]
  have h1_re : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  have hp_re : 0 < (1 / (4 * βp) + 1 / 4 : ℂ).re := by
    rw [Complex.add_re]
    have hre := re_inv_four_mul_pos hβp
    linarith [show (1 / 4 : ℂ).re = 1 / 4 by norm_num]
  have hm_re : 0 < (1 / (4 * βm) + 1 / 4 : ℂ).re := by
    rw [Complex.add_re]
    have hre := re_inv_four_mul_pos hβm
    linarith [show (1 / 4 : ℂ).re = 1 / 4 by norm_num]
  have hfg : Integrable (fun u : SpaceTime ↦ sft fChirp u * sft g u) := by
    rw [hfg_eq]
    exact (integrable_gaussKern_smul h1_re hp_re _).add (integrable_gaussKern_smul h1_re hm_re _)
  have hconv : Integrable (mustardConv fChirp g) := by
    have hconv_eq : mustardConv fChirp g = fun x : SpaceTime ↦
        gaussKern (1 / (4 * (1 / 2 : ℂ))) (1 / (4 * (1 / (4 * βp) + 1 / 4))) x •
          ((((1 / (2 * Real.pi)) ^ (4 : ℕ) : ℂ) * gaussSftCoeff (1 / 2) (1 / (4 * βp) + 1 / 4)) •
            ((Real.pi ^ 2 * gaussSftCoeff 1 βp) • (splitPlus u₁ * u₂))) +
        gaussKern (1 / (4 * (1 / 2 : ℂ))) (1 / (4 * (1 / (4 * βm) + 1 / 4))) x •
          ((((1 / (2 * Real.pi)) ^ (4 : ℕ) : ℂ) * gaussSftCoeff (1 / 2) (1 / (4 * βm) + 1 / 4)) •
            ((Real.pi ^ 2 * gaussSftCoeff 1 βm) • (splitMinus u₁ * u₂))) := by
      funext x
      rw [mustardConv_apply, hfg_eq,
        invSft_add_of_integrable (integrable_gaussKern_smul h1_re hp_re _)
          (integrable_gaussKern_smul h1_re hm_re _),
        invSft_gaussKern h1_re hp_re, invSft_gaussKern h1_re hm_re]
      simp only [smul_smul]
      congr 1
      · congr 1; ring
      · congr 1; ring
    rw [hconv_eq]
    exact (integrable_gaussKern_smul (re_inv_four_mul_pos h1_re)
      (re_inv_four_mul_pos hp_re) _).add
      (integrable_gaussKern_smul (re_inv_four_mul_pos h1_re)
        (re_inv_four_mul_pos hm_re) _)
  have hcomm_spec : Commute (sft g (w.1, (1 / A 0 1) • w.2)) i₃ := by
    rw [sft_gaussReal_one u₂]
    exact hcomm_u₂.smul_left _
  have hthm := lcst_lcstConv hb hf hg hfg hconv w hcomm_spec
  have hne : lcst A (lcstConv A f g) w ≠ 0 := by
    rw [hthm, lcst_eq_sft_chirp hb, show (w.1, (1 / A 0 1) • w.2) = (0 : SpaceTime) by simp [w]]
    have hgk0 : ∀ γ₁ γ₂ : ℂ, gaussKern γ₁ γ₂ 0 = 1 := fun _ _ ↦ by simp [gaussKern_apply]
    have hsg0 : sft g 0 = (Real.pi ^ 2) • u₂ := by
      rw [sft_gaussReal_one]; simp [gaussReal_apply]
    have hexp0 : expI3 (A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2) = 1 := by simp [w]
    rw [hsg0, hexp0, mul_one]
    change lcstScale (A 0 1) • sft fChirp 0 * ((Real.pi ^ 2) • u₂) ≠ 0
    rw [hsft_fChirp 0, hgk0, hgk0, mul_one, mul_one]
    have hpi_half : ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
      have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [div_one, h12, ← ofReal_cpow Real.pi_pos.le, Real.sqrt_eq_rpow]
    have hconj : gaussSftCoeff 1 βm = star (gaussSftCoeff 1 βp) := by
      have hbm : βm = star βp := by
        apply Complex.ext
        · simp [βp, βm]
        · simp [βp, βm]; norm_num
      rw [hbm, gaussSftCoeff_conj_two hβp, gaussSftCoeff_apply, hpi_half, star_mul]
      simp [mul_comm]
    set c₁ : ℂ := gaussSftCoeff 1 βp
    have hc₁_re : 0 < c₁.re := by
      set u := ((Real.pi : ℂ) / βp) ^ (1 / 2 : ℂ)
      have hz_eq : (Real.pi : ℂ) / βp =
          ((4 * Real.pi / 5 : ℝ) : ℂ) - ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
        have hne_β : βp ≠ 0 := fun h0 ↦ by have hr := congrArg Complex.re h0; simp [βp] at hr
        field_simp [hne_β]
        apply Complex.ext
        · simp [βp]; ring
        · simp [βp]; ring
      have hu_re : 0 < u.re := re_cpow_half_pos (by rw [hz_eq]; simp [Real.pi_pos])
      have hu_sq : u ^ 2 = (Real.pi : ℂ) / βp := cpow_half_sq
      have hsq_re : u.re ^ 2 - u.im ^ 2 = 4 * Real.pi / 5 := by
        have h := congrArg Complex.re hu_sq
        rw [hz_eq] at h
        simpa [sq, Complex.mul_re] using h
      have hsq_im : 2 * u.re * u.im = -(2 * Real.pi / 5) := by
        have h := congrArg Complex.im hu_sq
        rw [hz_eq] at h
        simp only [sq, Complex.mul_im, Complex.sub_im, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_zero, zero_sub, Complex.ofReal_re, mul_one] at h
        linarith
      have hu_im : u.im < 0 := by
        have hpi : 0 < 2 * Real.pi / 5 := by positivity [Real.pi_pos]
        nlinarith
      have hrel : u.re ^ 2 - u.im ^ 2 = 4 * u.re * (-u.im) := by linarith
      have h4 : 4 * (-u.im) ≤ u.re := by nlinarith [sq_nonneg u.im]
      have hcub_re : 0 < (u ^ 3).re := by
        have hc : (u ^ 3).re = u.re * (u.re ^ 2 - 3 * u.im ^ 2) := by
          simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]; ring
        rw [hc]
        exact mul_pos hu_re (by nlinarith)
      have hc_eq : c₁ = ((Real.sqrt Real.pi : ℝ) : ℂ) * (u ^ 3) := by
        dsimp only [c₁]
        rw [gaussSftCoeff_apply, hpi_half, cpow_three_halves_eq]
      rw [hc_eq, re_ofReal_mul]
      exact mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hcub_re
    have hcomb : c₁ • splitPlus u₁ + star c₁ • splitMinus u₁ =
        c₁.re • u₁ - c₁.im • (u₁ * i₃) := by
      have h1 : splitPlus u₁ + splitMinus u₁ = u₁ := splitPlus_add_splitMinus u₁
      have h2 : splitPlus u₁ - splitMinus u₁ = eₜ * u₁ * i₃ := by
        simp only [splitPlus_apply, splitMinus_apply, ← smul_sub]
        have hsub : (u₁ + eₜ * u₁ * i₃) - (u₁ - eₜ * u₁ * i₃) = (2 : ℝ) • (eₜ * u₁ * i₃) := by
          module
        rw [hsub, smul_smul]
        norm_num
      have h3 : eₜ * (eₜ * u₁ * i₃) = -(u₁ * i₃) := by
        calc eₜ * (eₜ * u₁ * i₃) = (eₜ * eₜ) * u₁ * i₃ := by noncomm_ring
          _ = -(u₁ * i₃) := by rw [eₜ_mul_eₜ]; noncomm_ring
      rw [complexSMul_apply, complexSMul_apply, Complex.star_def, Complex.conj_re, Complex.conj_im]
      calc (c₁.re • splitPlus u₁ + c₁.im • (eₜ * splitPlus u₁)) +
            (c₁.re • splitMinus u₁ + (-c₁.im) • (eₜ * splitMinus u₁))
          = c₁.re • (splitPlus u₁ + splitMinus u₁) +
              c₁.im • (eₜ * (splitPlus u₁ - splitMinus u₁)) := by
              rw [smul_add, mul_sub, neg_smul, smul_sub]; abel
        _ = c₁.re • u₁ + c₁.im • (-(u₁ * i₃)) := by rw [h1, h2, h3]
        _ = c₁.re • u₁ - c₁.im • (u₁ * i₃) := by rw [smul_neg, sub_eq_add_neg]
    have htr1 : staTrace (u₁ * u₂) = 5 := by
      have heq : u₁ * u₂ = (5 : ℝ) • (1 : STA) + (4 : ℝ) • e₁ + (2 : ℝ) • eₜ + eₜ * e₁ := by
        have h5 : (4 : ℝ) • (1 : STA) + e₁ * e₁ = (5 : ℝ) • (1 : STA) := by
          rw [e₁_mul_e₁]; module
        calc u₁ * u₂
            = (2 : ℝ) • ((2 : ℝ) • (1 : STA) + e₁) + eₜ * ((2 : ℝ) • (1 : STA) + e₁) +
                e₁ * ((2 : ℝ) • (1 : STA) + e₁) := by
                simp only [u₁, u₂, add_mul, smul_mul_assoc, one_mul]
          _ = (4 : ℝ) • (1 : STA) + e₁ * e₁ + (4 : ℝ) • e₁ + (2 : ℝ) • eₜ + eₜ * e₁ := by
                simp only [mul_add, mul_smul_comm, mul_one]; module
          _ = (5 : ℝ) • (1 : STA) + (4 : ℝ) • e₁ + (2 : ℝ) • eₜ + eₜ * e₁ := by rw [h5]
      rw [heq, map_add, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, staTrace_one, staTrace_e₁, staTrace_eₜ, staTrace_eₜ_mul_e₁]
      ring
    have htr2 : staTrace ((u₁ * i₃) * u₂) = 0 := by
      have hi1 : i₃ * e₁ = e₂₃ := by
        calc i₃ * e₁ = (e₁ * e₂ * e₃) * e₁ := by rw [i₃_def]
          _ = e₁ * e₂ * (e₃ * e₁) := by rw [mul_assoc]
          _ = e₁ * e₂ * (-(e₁ * e₃)) := by rw [e₃_mul_e₁]
          _ = -(e₁ * (e₂ * e₁) * e₃) := by noncomm_ring
          _ = (e₁ * e₁) * (e₂ * e₃) := by rw [e₂_mul_e₁]; noncomm_ring
          _ = e₂₃ := by rw [e₁_mul_e₁, e₂₃_def]; noncomm_ring
      have het_e23 : eₜ * e₂₃ = eₜ * e₂ * e₃ := by rw [e₂₃_def, mul_assoc]
      have heq : (u₁ * i₃) * u₂ =
          (4 : ℝ) • i₃ + (2 : ℝ) • e₂₃ + (2 : ℝ) • iₛₜ + eₜ * e₂ * e₃ +
            (2 : ℝ) • (e₁ * i₃) + (e₁ * e₂₃) := by
        have hee : e₁ * i₃ * e₁ = i₃ := by
          rw [mul_assoc, hi1]
          calc e₁ * e₂₃ = e₁ * e₂ * e₃ := by rw [e₂₃_def]; noncomm_ring
            _ = i₃ := by rw [i₃_def]
        calc (u₁ * i₃) * u₂
            = ((2 : ℝ) • i₃ + iₛₜ + e₁ * i₃) * ((2 : ℝ) • (1 : STA) + e₁) := by
                dsimp only [u₁, u₂]
                simp only [add_mul, smul_mul_assoc, one_mul, iₛₜ_def]
          _ = (4 : ℝ) • i₃ + (2 : ℝ) • (i₃ * e₁) + (2 : ℝ) • iₛₜ + iₛₜ * e₁ +
                (2 : ℝ) • (e₁ * i₃) + (e₁ * i₃) * e₁ := by
                simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one]; module
          _ = (4 : ℝ) • i₃ + (2 : ℝ) • e₂₃ + (2 : ℝ) • iₛₜ + (eₜ * e₂ * e₃) +
                (2 : ℝ) • (e₁ * i₃) + i₃ := by
                rw [hi1, iₛₜ_def, mul_assoc eₜ i₃ e₁, hi1, het_e23, hee]
          _ = (4 : ℝ) • i₃ + (2 : ℝ) • e₂₃ + (2 : ℝ) • iₛₜ + eₜ * e₂ * e₃ +
                (2 : ℝ) • (e₁ * i₃) + (e₁ * e₂₃) := by
                have he123 : e₁ * e₂₃ = i₃ := by rw [e₂₃_def, i₃_def]; noncomm_ring
                rw [he123]
      have h1i : staTrace (e₁ * i₃) = 0 := by rw [staTrace_mul_comm, hi1, staTrace_e₂₃]
      have he123 : staTrace (e₁ * e₂₃) = 0 := by
        have h : e₁ * e₂₃ = i₃ := by rw [e₂₃_def, i₃_def]; noncomm_ring
        rw [h, staTrace_i₃]
      rw [heq, map_add, map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul,
        map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, staTrace_i₃, staTrace_e₂₃,
        staTrace_iₛₜ, staTrace_eₜ_mul_e₂_mul_e₃, h1i, he123]
      ring
    rw [hconj, hcomb]
    have htr : staTrace ((lcstScale (A 0 1) • (c₁.re • u₁ - c₁.im • (u₁ * i₃))) *
        ((Real.pi ^ 2) • u₂)) =
        lcstScale (A 0 1) * Real.pi ^ 2 * (5 * c₁.re) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, map_smul, smul_eq_mul,
        sub_mul, smul_mul_assoc, smul_mul_assoc, map_sub, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul, htr1, htr2]
      ring
    intro h0
    rw [h0, map_zero] at htr
    have hpos : 0 < lcstScale (A 0 1) * Real.pi ^ 2 * (5 * c₁.re) :=
      mul_pos (mul_pos (lcstScale_pos hb) (sq_pos_of_pos Real.pi_pos)) (by linarith)
    linarith
  exact ⟨hb, ha00, hd11, hnc1i, hf, hg, hfg, hconv, hcomm_spec, hthm, hne⟩

/-- **Joint non-vacuity for Theorem `\ref{thm4.3}`**: on the fully non-diagonal matrix
$A = \begin{pmatrix} 3 & 2 \\ 1 & 1 \end{pmatrix} \in SL(2, \mathbb{R})$, the pre-chirped
non-commuting unit Gaussian $f(\boldsymbol{x}) = e^{-x_t^2 - \underline{x}^2}(2 + e_t + e_{12})
e^{-i_3 \frac{3}{4}\underline{x}^2}$ and $g(\boldsymbol{z}) = e^{-z_t^2 - \underline{z}^2}
(2 + e_1)$ satisfy every hypothesis of `lcstProdConv_lcst_sft` and `lcst_mul_spatial_scale`
jointly, with non-vanishing output at $\boldsymbol{w} = 0$. -/
theorem nonvacuity_lcstProdConv_and_spatial_scale :
    let A : SL(2, ℝ) := ⟨!![3, 2; 1, 1], by rw [Matrix.det_fin_two]; norm_num⟩
    let u₁ : STA := (2 : ℝ) • (1 : STA) + eₜ + e₁₂
    let u₂ : STA := (2 : ℝ) • (1 : STA) + e₁
    let f : SpaceTime → STA := fun x ↦
      (gaussReal 1 1 x • u₁) * expI3 (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2))
    let g : SpaceTime → STA := fun z ↦ gaussReal 1 1 z • u₂
    let w : SpaceTime := 0
    A 0 1 ≠ 0 ∧ A 0 0 ≠ 0 ∧ A 1 0 ≠ 0 ∧ A 1 1 ≠ 0 ∧
      ¬Commute (f 0) i₃ ∧ ¬Commute u₂ eₜ ∧
      Continuous g ∧ Integrable f ∧ Integrable g ∧ Integrable (sft g) ∧
      (∀ x : SpaceTime, Commute (f x * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) eₜ) ∧
      (∀ v : SpaceTime, Commute (sft g v) i₃) ∧
      (∀ x : SpaceTime, Commute (g x) i₃) ∧
      lcstProdConv A (lcst A f) (sft g) w =
        ((2 * Real.pi) ^ (4 : ℕ)) •
          lcst A (fun x ↦ f x * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2) *
            g (x.1, (1 / A 0 1) • x.2) * expI3 (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2))) w ∧
      lcst A (fun x ↦ f x * g (x.1, (1 / A 0 1) • x.2)) w =
        ((1 / (2 * Real.pi)) ^ (4 : ℕ)) • lcstProdConv A (lcst A f) (sft g) w ∧
      lcst A (fun x ↦ f x * g (x.1, (1 / A 0 1) • x.2)) w ≠ 0 := by
  intro A u₁ u₂ f g w
  have hb : A 0 1 ≠ 0 := by simp [A]
  have ha00 : A 0 0 ≠ 0 := by simp [A]
  have hc10 : A 1 0 ≠ 0 := by simp [A]
  have hd11 : A 1 1 ≠ 0 := by simp [A]
  have hf_cancel : ∀ x : SpaceTime,
      f x * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2) = gaussReal 1 1 x • u₁ := by
    intro x
    dsimp only [f]
    rw [mul_assoc, expI3_neg_mul, mul_one]
  have hcomm_u₁_et : Commute u₁ eₜ := by
    simpa [u₁] using commute_eₜ_of_expansion 2 1 1 0 0 0 0 0
  have hcomm_u₂_i₃ : Commute u₂ i₃ := by
    simpa [u₂] using commute_i₃_of_expansion 2 1 0 0 0 0 0 0
  have hf_comm : ∀ x : SpaceTime,
      Commute (f x * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) eₜ := fun x ↦ by
    rw [hf_cancel x]
    exact hcomm_u₁_et.smul_left _
  have hsg_comm : ∀ v : SpaceTime, Commute (sft g v) i₃ := fun v ↦ by
    rw [sft_gaussReal_one]
    exact hcomm_u₂_i₃.smul_left _
  have hg_comm : ∀ x : SpaceTime, Commute (g x) i₃ := fun x ↦ hcomm_u₂_i₃.smul_left _
  have hnc_f0_i₃ : ¬Commute (f 0) i₃ := by
    have hf0 : f 0 = u₁ := by
      have hg0 : gaussReal 1 1 0 = 1 := by simp [gaussReal_apply]
      simp [f, hg0]
    rw [hf0]
    intro h
    apply not_commute_eₜ_i₃
    have hc12 : Commute ((2 : ℝ) • (1 : STA) + e₁₂) i₃ := by
      simpa using commute_i₃_of_expansion 2 0 0 0 1 0 0 0
    have heq : ((2 : ℝ) • (1 : STA) + eₜ + e₁₂) * i₃ = i₃ * ((2 : ℝ) • (1 : STA) + eₜ + e₁₂) :=
      h.eq
    have heq' : ((2 : ℝ) • (1 : STA) + e₁₂ + eₜ) * i₃ = i₃ * ((2 : ℝ) • (1 : STA) + e₁₂ + eₜ) := by
      calc ((2 : ℝ) • (1 : STA) + e₁₂ + eₜ) * i₃ = ((2 : ℝ) • (1 : STA) + eₜ + e₁₂) * i₃ := by
            congr 1; abel
        _ = i₃ * ((2 : ℝ) • (1 : STA) + eₜ + e₁₂) := heq
        _ = i₃ * ((2 : ℝ) • (1 : STA) + e₁₂ + eₜ) := by congr 1; abel
    rw [add_mul, mul_add, hc12.eq] at heq'
    exact add_left_cancel heq'
  have hnc_u2_et : ¬Commute u₂ eₜ := by
    intro h
    have heq : u₂ * eₜ = eₜ * u₂ := h.eq
    simp only [u₂, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at heq
    have h1 := add_left_cancel heq
    rw [e₁_mul_eₜ] at h1
    have htr := congrArg (fun z ↦ staTrace (z * (e₁ * eₜ))) h1
    have h3 : staTrace ((eₜ * e₁) * (e₁ * eₜ)) = -1 := by
      calc staTrace ((eₜ * e₁) * (e₁ * eₜ))
          = staTrace (eₜ * (e₁ * e₁) * eₜ) := by noncomm_ring
        _ = staTrace (eₜ * eₜ) := by rw [e₁_mul_e₁]; noncomm_ring
        _ = -1 := by rw [eₜ_mul_eₜ, map_neg, staTrace_one]
    have h2 : staTrace (-(eₜ * e₁) * (e₁ * eₜ)) = 1 := by
      rw [neg_mul, map_neg, h3, neg_neg]
    linarith
  have hg_cont : Continuous g := (continuous_gaussReal 1 1).smul continuous_const
  have hf_int : Integrable f := by
    refine (integrable_gaussReal_smul one_pos one_pos u₁).norm.mono' ?_ (.of_forall fun x ↦ ?_)
    · have hc1 : Continuous (fun x : SpaceTime ↦ gaussReal 1 1 x • u₁) :=
        (continuous_gaussReal 1 1).smul continuous_const
      have hc2 : Continuous (fun x : SpaceTime ↦ expI3 (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2))) :=
        continuous_expI3.comp (by fun_prop)
      exact (hc1.mul hc2).aestronglyMeasurable
    · exact le_of_eq (norm_mul_expI3 _ _)
  have hg_int : Integrable g := integrable_gaussReal_smul one_pos one_pos u₂
  have hsg_int : Integrable (sft g) := integrable_sft_gaussReal one_pos one_pos u₂
  have hthm1 := lcstProdConv_lcst_sft hb hg_cont hf_int hg_int hsg_int hf_comm hsg_comm w
  have hthm2 := lcst_mul_spatial_scale hb hg_cont hf_int hg_int hsg_int hf_comm hsg_comm hg_comm w
  have hne : lcst A (fun x ↦ f x * g (x.1, (1 / A 0 1) • x.2)) w ≠ 0 := by
    rw [lcst_apply_of_b_ne_zero hb]
    have hrew : (fun x : SpaceTime ↦
          expEt (-w.1 * x.1) * (f x * g (x.1, (1 / A 0 1) • x.2)) * lcstKernel A x.2 w.2) =
        fun x : SpaceTime ↦
          lcstScale (A 0 1) • (gaussReal 2 (5 / 4) x • (u₁ * u₂)) := by
      funext x
      have hcomm_exp : expI3 (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) * u₂ *
            expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2) = u₂ := by
        have hc := (commute_expI3_of_commute_i₃ hcomm_u₂_i₃
          (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2))).eq
        calc expI3 (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) * u₂ *
              expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)
            = u₂ * expI3 (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) *
                expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2) := by rw [hc]
          _ = u₂ := by rw [mul_assoc, expI3_neg_mul, mul_one]
      have hg_prod : gaussReal 1 1 x * gaussReal 1 1 (x.1, (1 / A 0 1) • x.2) =
          gaussReal 2 (5 / 4) x := by
        rw [gaussReal_apply, gaussReal_apply, gaussReal_apply, ← Real.exp_add]
        congr 1
        have h12 : A 0 1 = 2 := by simp [A]
        rw [h12, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow]
        ring
      have h0_exp : (-((0 : SpaceTime).1)) * x.1 = 0 := by simp
      have h0_ker : (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2 +
          A 1 1 / (2 * A 0 1) * ‖(0 : SpaceTime).2‖ ^ 2 -
          ⟪x.2, (0 : SpaceTime).2⟫ / A 0 1) = A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2 := by
        simp
      dsimp only [w, f, g]
      rw [lcstKernel_apply, h0_exp, expEt_zero, one_mul, h0_ker]
      calc (gaussReal 1 1 x • u₁ * expI3 (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2))) *
              (gaussReal 1 1 (x.1, (1 / A 0 1) • x.2) • u₂) *
              (lcstScale (A 0 1) • expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2))
          = (lcstScale (A 0 1) * (gaussReal 1 1 x * gaussReal 1 1 (x.1, (1 / A 0 1) • x.2))) •
              (u₁ * (expI3 (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) * u₂ *
                expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2))) := by
              simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
              congr 1; · ring
              · noncomm_ring
        _ = lcstScale (A 0 1) • (gaussReal 2 (5 / 4) x • (u₁ * u₂)) := by
            rw [hcomm_exp, hg_prod, smul_smul]
    rw [hrew, integral_smul]
    have hint_sft : ∫ x : SpaceTime, gaussReal 2 (5 / 4) x • (u₁ * u₂) =
        ((Real.pi / 2) ^ (1 / 2 : ℝ) * (Real.pi / (5 / 4)) ^ (3 / 2 : ℝ)) • (u₁ * u₂) := by
      have hs0 := sft_gaussReal (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 5 / 4)
        (u₁ * u₂) 0
      have hlhs : sft (fun x : SpaceTime ↦ gaussReal 2 (5 / 4) x • (u₁ * u₂)) 0 =
          ∫ x : SpaceTime, gaussReal 2 (5 / 4) x • (u₁ * u₂) := by
        rw [sft_apply]; simp
      have hr0 : gaussReal (1 / (4 * 2)) (1 / (4 * (5 / 4))) 0 = 1 := by simp [gaussReal_apply]
      rw [hlhs, hr0, mul_one] at hs0
      exact hs0
    rw [hint_sft, smul_smul]
    have htr_u : staTrace (u₁ * u₂) = 4 := by
      have hu_eq : u₁ * u₂ = (4 : ℝ) • (1 : STA) + (2 : ℝ) • e₁ + (2 : ℝ) • eₜ + eₜ * e₁ +
          (2 : ℝ) • e₁₂ + e₁₂ * e₁ := by
        simp only [u₁, u₂, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
        module
      rw [hu_eq, map_add, map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul,
        map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, staTrace_one, staTrace_e₁,
        staTrace_eₜ, staTrace_eₜ_mul_e₁, staTrace_e₁₂, staTrace_e₁₂_mul_e₁]
      ring
    intro h0
    have htr := congrArg staTrace h0
    rw [map_smul, smul_eq_mul, htr_u, map_zero] at htr
    have hpos1 : 0 < (Real.pi / 2) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    have hpos2 : 0 < (Real.pi / (5 / 4)) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    have hpos : 0 < lcstScale (A 0 1) *
        ((Real.pi / 2) ^ (1 / 2 : ℝ) * (Real.pi / (5 / 4)) ^ (3 / 2 : ℝ)) * 4 := by
      have := lcstScale_pos hb
      positivity
    linarith
  exact ⟨hb, ha00, hc10, hd11, hnc_f0_i₃, hnc_u2_et, hg_cont, hf_int, hg_int, hsg_int,
    hf_comm, hsg_comm, hg_comm, hthm1, hthm2, hne⟩

end Papers.arxiv_2405_10990
