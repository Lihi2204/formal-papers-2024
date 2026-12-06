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

public import Papers.arxiv_2405_10990.NonVacuityWitnesses
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2405_10990.TwoSidedGaussBridge
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Joint Non-Vacuity Witness for the Two-Sided LCST Product Theorem

This module proves that all integrability hypotheses of `twoSidedLcst_twoSidedLcstConv`
(Theorem `\ref{thm5.3}`, eq. `\ref{eq5.11}`) are jointly satisfied on non-commuting $C\ell_{3,1}$
Gaussian signals with non-vanishing output trace at $\boldsymbol{w} = 0$:

* `Papers.arxiv_2405_10990.nonvacuity_twoSidedLcst_twoSidedLcstConv`: witness using
  $M_1 = \begin{pmatrix} 1 & 1 \\ -1 & 0 \end{pmatrix}$,
  $M_2 = \begin{pmatrix} 1 & 2 \\ -1/2 & 0 \end{pmatrix}$, $u_1 = 2 + e_{12}$, and
  $u_2 = 2 + e_{23}$.
-/

public section

namespace Papers.arxiv_2405_10990

open MeasureTheory Complex
open scoped RealInnerProductSpace FourierTransform MatrixGroups

/-! ### Private Algebraic, Continuity, and Fractional-Power Helpers -/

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

private noncomputable def mulRightSTACLM (c : STA) : STA →L[ℝ] STA :=
  (LinearMap.mulRight ℝ c).toContinuousLinearMap

private theorem cpow_half_beta1_bounds :
    let β₁ : ℂ := (1 : ℂ) - Complex.I * ((1 / 2 : ℝ) : ℂ)
    let w₁ : ℂ := ((Real.pi : ℂ) / β₁) ^ (1 / 2 : ℂ)
    0 < w₁.re ∧ 0 < w₁.im ∧ 4 * w₁.im ≤ w₁.re := by
  intro β₁ w₁
  have hz_eq : (Real.pi : ℂ) / β₁ =
      ((4 * Real.pi / 5 : ℝ) : ℂ) + ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    have hne : β₁ ≠ 0 := fun h0 ↦ by have hr := congrArg Complex.re h0; simp [β₁] at hr
    field_simp [hne]
    apply Complex.ext
    · simp [β₁]; ring
    · simp [β₁]; ring
  have hw_re : 0 < w₁.re := re_cpow_half_pos (by rw [hz_eq]; simp [Real.pi_pos])
  have hw_sq : w₁ ^ 2 = (Real.pi : ℂ) / β₁ := cpow_half_sq
  have hsq_re : w₁.re ^ 2 - w₁.im ^ 2 = 4 * Real.pi / 5 := by
    have h := congrArg Complex.re hw_sq
    rw [hz_eq] at h
    simpa [sq, Complex.mul_re] using h
  have hsq_im : 2 * w₁.re * w₁.im = 2 * Real.pi / 5 := by
    have h := congrArg Complex.im hw_sq
    rw [hz_eq] at h
    simp only [sq, Complex.mul_im, Complex.add_im, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, add_zero, Complex.ofReal_re, mul_one] at h
    linarith
  have hw_im : 0 < w₁.im := by
    have hpi : 0 < 2 * Real.pi / 5 := by positivity [Real.pi_pos]
    nlinarith
  have hrel : w₁.re ^ 2 - w₁.im ^ 2 = 4 * w₁.re * w₁.im := by linarith
  have h4 : 4 * w₁.im ≤ w₁.re := by nlinarith [sq_nonneg w₁.im]
  exact ⟨hw_re, hw_im, h4⟩

private theorem cpow_three_halves_beta2_bounds :
    let β₂ : ℂ := (1 : ℂ) + Complex.I * ((1 / 4 : ℝ) : ℂ)
    let z : ℂ := ((Real.pi : ℂ) / β₂) ^ (3 / 2 : ℂ)
    0 < z.re ∧ z.im < 0 ∧ 5 * (-z.im) ≤ 2 * z.re := by
  intro β₂ z
  set u := ((Real.pi : ℂ) / β₂) ^ (1 / 2 : ℂ)
  have hz_eq : (Real.pi : ℂ) / β₂ =
      ((16 * Real.pi / 17 : ℝ) : ℂ) - ((4 * Real.pi / 17 : ℝ) : ℂ) * Complex.I := by
    have hne : β₂ ≠ 0 := fun h0 ↦ by have hr := congrArg Complex.re h0; simp [β₂] at hr
    field_simp [hne]
    apply Complex.ext
    · simp [β₂]; ring
    · simp [β₂]; ring
  have hu_re : 0 < u.re := re_cpow_half_pos (by rw [hz_eq]; simp [Real.pi_pos])
  have hu_sq : u ^ 2 = (Real.pi : ℂ) / β₂ := cpow_half_sq
  have hsq_re : u.re ^ 2 - u.im ^ 2 = 16 * Real.pi / 17 := by
    have h := congrArg Complex.re hu_sq
    rw [hz_eq] at h
    simpa [sq, Complex.mul_re] using h
  have hsq_im : 2 * u.re * u.im = -(4 * Real.pi / 17) := by
    have h := congrArg Complex.im hu_sq
    rw [hz_eq] at h
    simp only [sq, Complex.mul_im, Complex.sub_im, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_sub, Complex.ofReal_re, mul_one] at h
    linarith
  have hu_im : u.im < 0 := by
    have hpi : 0 < 4 * Real.pi / 17 := by positivity [Real.pi_pos]
    nlinarith
  have hrel : u.re ^ 2 - u.im ^ 2 = 8 * u.re * (-u.im) := by linarith
  have h8 : 8 * (-u.im) ≤ u.re := by nlinarith [sq_nonneg u.im]
  have hpow : z = u ^ 3 := cpow_three_halves_eq
  have hz_re_eq : z.re = u.re * (u.re ^ 2 - 3 * u.im ^ 2) := by
    rw [hpow]
    simp only [pow_three, Complex.mul_re, Complex.mul_im]
    ring
  have hz_im_eq : z.im = u.im * (3 * u.re ^ 2 - u.im ^ 2) := by
    rw [hpow]
    simp only [pow_three, Complex.mul_re, Complex.mul_im]
    ring
  have hz_re : 0 < z.re := by
    rw [hz_re_eq]
    exact mul_pos hu_re (by nlinarith)
  have hz_im : z.im < 0 := by
    rw [hz_im_eq]
    nlinarith
  have hratio : 5 * (-z.im) ≤ 2 * z.re := by
    rw [hz_re_eq, hz_im_eq]
    have hd1 : 0 ≤ u.re - 8 * (-u.im) := by linarith
    have hd2 : 0 ≤ -u.im := by linarith
    nlinarith [mul_nonneg hu_re.le hd1, mul_nonneg hd2 hd1, sq_nonneg u.im]
  exact ⟨hz_re, hz_im, hratio⟩

private theorem gaussSftCoeff_twosided_bounds :
    let β₁ : ℂ := (1 : ℂ) - Complex.I * ((1 / 2 : ℝ) : ℂ)
    let β₂p : ℂ := (1 : ℂ) + Complex.I * ((1 / 4 : ℝ) : ℂ)
    let β₂m : ℂ := (1 : ℂ) - Complex.I * ((1 / 4 : ℝ) : ℂ)
    let cp := gaussSftCoeff β₁ β₂p
    let cm := gaussSftCoeff β₁ β₂m
    0 < cp.re * cm.re - (cp.im ^ 2 + cm.im ^ 2) / 2 := by
  intro β₁ β₂p β₂m cp cm
  set w₁ : ℂ := ((Real.pi : ℂ) / β₁) ^ (1 / 2 : ℂ)
  set z : ℂ := ((Real.pi : ℂ) / β₂p) ^ (3 / 2 : ℂ)
  rcases cpow_half_beta1_bounds with ⟨hw₁_re, hw₁_im, hw₁_4⟩
  rcases cpow_three_halves_beta2_bounds with ⟨hz_re, hz_im, hz_ratio⟩
  have hβ₂p_re : 0 < β₂p.re := by simp [β₂p]
  have hconj : β₂m = star β₂p := Complex.ext (by simp [β₂p, β₂m]) (by simp [β₂p, β₂m])
  have hcp_eq : cp = w₁ * z := by rw [show cp = gaussSftCoeff β₁ β₂p from rfl, gaussSftCoeff_apply]
  have hcm_eq : cm = w₁ * star z := by
    dsimp only [cm]
    rw [hconj, gaussSftCoeff_conj_two hβ₂p_re]
  have hval : cp.re * cm.re - (cp.im ^ 2 + cm.im ^ 2) / 2 =
      (w₁.re ^ 2 - w₁.im ^ 2) * (z.re ^ 2 - z.im ^ 2) - 2 * w₁.im ^ 2 * z.im ^ 2 := by
    rw [hcp_eq, hcm_eq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [hval]
  have h1 : 16 * w₁.im ^ 2 ≤ w₁.re ^ 2 := by nlinarith
  have h2 : 25 * z.im ^ 2 ≤ 4 * z.re ^ 2 := by nlinarith
  have hp₁ : (15 / 16 : ℝ) * w₁.re ^ 2 ≤ w₁.re ^ 2 - w₁.im ^ 2 := by linarith
  have hp₂ : (21 / 25 : ℝ) * z.re ^ 2 ≤ z.re ^ 2 - z.im ^ 2 := by linarith
  have hm₁ : 2 * w₁.im ^ 2 * z.im ^ 2 ≤ (1 / 50 : ℝ) * w₁.re ^ 2 * z.re ^ 2 := by
    have hmw : w₁.im ^ 2 ≤ (1 / 16 : ℝ) * w₁.re ^ 2 := by linarith
    have hmz : z.im ^ 2 ≤ (4 / 25 : ℝ) * z.re ^ 2 := by linarith
    have hmul : w₁.im ^ 2 * z.im ^ 2 ≤ ((1 / 16 : ℝ) * w₁.re ^ 2) * ((4 / 25 : ℝ) * z.re ^ 2) :=
      mul_le_mul hmw hmz (sq_nonneg _) (by positivity)
    linarith
  have hp : ((15 / 16 : ℝ) * w₁.re ^ 2) * ((21 / 25 : ℝ) * z.re ^ 2) ≤
      (w₁.re ^ 2 - w₁.im ^ 2) * (z.re ^ 2 - z.im ^ 2) :=
    mul_le_mul hp₁ hp₂ (by positivity) (le_trans (by positivity) hp₁)
  have hwz_pos : 0 < w₁.re ^ 2 * z.re ^ 2 := mul_pos (sq_pos_of_pos hw₁_re) (sq_pos_of_pos hz_re)
  linarith

private theorem star_gaussKern (γ₁ γ₂ : ℂ) (w : SpaceTime) :
    star (gaussKern γ₁ γ₂ w) = gaussKern (star γ₁) (star γ₂) w := by
  rw [gaussKern_apply, gaussKern_apply, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_sub, map_mul, map_neg, map_pow, Complex.conj_ofReal]

private theorem complexSMul_mul_left_comm_et {a : STA} (ha : Commute a eₜ) (z : ℂ) (b : STA) :
    a * (z • b) = z • (a * b) := by
  rw [complexSMul_apply, complexSMul_apply, mul_add, mul_smul_comm, mul_smul_comm,
    ← mul_assoc, ha.eq, mul_assoc]

private theorem complexSMul_mul_left_anticomm_et {a : STA} (ha : a * eₜ = -(eₜ * a))
    (z : ℂ) (b : STA) : a * (z • b) = star z • (a * b) := by
  rw [complexSMul_apply, complexSMul_apply, Complex.star_def, Complex.conj_re, Complex.conj_im,
    mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc, ha, neg_mul, smul_neg, neg_smul,
    mul_assoc]

private theorem complexSMul_mul_right (z : ℂ) (a b : STA) : (z • a) * b = z • (a * b) := by
  simp only [complexSMul_apply, add_mul, smul_mul_assoc, mul_assoc]

private theorem invTwoSidedLcst_integrand_int {M₁ M₂ : SL(2, ℝ)}
    (hb₁ : M₁ 0 1 ≠ 0) (hb₂ : M₂ 0 1 ≠ 0) {F : SpaceTime → STA} (hF : Integrable F)
    (x : SpaceTime) :
    Integrable (fun w : SpaceTime ↦
      leftKernelNeg M₁ w.1 x.1 * F w * rightKernelNeg M₂ x.2 w.2) := by
  refine (hF.norm.const_mul
    ((1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) * lcstScale (M₂ 0 1))).mono' ?_
    (.of_forall fun w ↦ ?_)
  · have hk1 : Continuous (fun w : SpaceTime ↦ leftKernelNeg M₁ w.1 x.1) := by
      have heq : (fun w : SpaceTime ↦ leftKernelNeg M₁ w.1 x.1) =
          fun w ↦ (1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) •
            expEt (-((M₁ 0 0 * x.1 ^ 2 + M₁ 1 1 * w.1 ^ 2 - 2 * x.1 * w.1) / (2 * M₁ 0 1))) :=
        funext fun w ↦ leftKernelNeg_apply _ _ _
      have hθ1 : Continuous (fun w : SpaceTime ↦
          -((M₁ 0 0 * x.1 ^ 2 + M₁ 1 1 * w.1 ^ 2 - 2 * x.1 * w.1) / (2 * M₁ 0 1))) := by
        fun_prop
      rw [heq]
      exact (continuous_const : Continuous fun _ : SpaceTime ↦
        1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)).smul (continuous_expEt.comp hθ1)
    have hk2 : Continuous (fun w : SpaceTime ↦ rightKernelNeg M₂ x.2 w.2) := by
      have heq : (fun w : SpaceTime ↦ rightKernelNeg M₂ x.2 w.2) =
          fun w ↦ lcstScale (M₂ 0 1) • expI3 (-(M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2 +
            M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2 - ⟪x.2, w.2⟫ / M₂ 0 1)) :=
        funext fun w ↦ by rw [rightKernelNeg_apply, lcstKernelNeg_apply]
      have hθ2 : Continuous (fun w : SpaceTime ↦
          -(M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2 +
            M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2 - ⟪x.2, w.2⟫ / M₂ 0 1)) := by
        fun_prop
      rw [heq]
      exact (continuous_const : Continuous fun _ : SpaceTime ↦
        lcstScale (M₂ 0 1)).smul (continuous_expI3.comp hθ2)
    exact (hk1.aestronglyMeasurable.mul hF.aestronglyMeasurable).mul hk2.aestronglyMeasurable
  · rw [leftKernelNeg_apply, rightKernelNeg_apply, lcstKernelNeg_apply, smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, smul_smul, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (by positivity) (lcstScale_pos hb₂).le),
      norm_expEt_mul_mul_expI3]

private theorem invTwoSidedLcst_add {M₁ M₂ : SL(2, ℝ)}
    (hb₁ : M₁ 0 1 ≠ 0) (hb₂ : M₂ 0 1 ≠ 0) {F₁ F₂ : SpaceTime → STA}
    (h₁ : Integrable F₁) (h₂ : Integrable F₂) (x : SpaceTime) :
    invTwoSidedLcst M₁ M₂ (fun w ↦ F₁ w + F₂ w) x =
      invTwoSidedLcst M₁ M₂ F₁ x + invTwoSidedLcst M₁ M₂ F₂ x := by
  rw [invTwoSidedLcst_apply, invTwoSidedLcst_apply, invTwoSidedLcst_apply,
    ← integral_add (invTwoSidedLcst_integrand_int hb₁ hb₂ h₁ x)
      (invTwoSidedLcst_integrand_int hb₁ hb₂ h₂ x)]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  noncomm_ring

private theorem integrable_invTwoSidedLcst_gaussKern {M₁ M₂ : SL(2, ℝ)}
    (hb₁ : M₁ 0 1 ≠ 0) (hb₂ : M₂ 0 1 ≠ 0) (hd₁ : M₁ 1 1 = 0) (hd₂ : M₂ 1 1 = 0)
    {γ₁ γ₂ : ℂ} (hγ₁ : 0 < γ₁.re) (hγ₂ : 0 < γ₂.re) (v : STA) :
    Integrable (invTwoSidedLcst M₁ M₂ (fun w ↦ gaussKern γ₁ γ₂ w • v)) := by
  let c : ℝ := (1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) * lcstScale (M₂ 0 1) *
    (|M₁ 0 1| * |M₂ 0 1| ^ (3 : ℕ)) * ((2 * Real.pi) ^ (4 : ℕ))
  let α₁ : ℂ := γ₁ * (M₁ 0 1 : ℂ) ^ 2
  let α₂ : ℂ := γ₂ * (M₂ 0 1 : ℂ) ^ 2
  have hα₁ : 0 < α₁.re := by
    have hr : α₁ = γ₁ * ((M₁ 0 1 ^ 2 : ℝ) : ℂ) := by dsimp only [α₁]; push_cast; rfl
    rw [hr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_pos hγ₁ (sq_pos_of_ne_zero hb₁)
  have hα₂ : 0 < α₂.re := by
    have hr : α₂ = γ₂ * ((M₂ 0 1 ^ 2 : ℝ) : ℂ) := by dsimp only [α₂]; push_cast; rfl
    rw [hr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_pos hγ₂ (sq_pos_of_ne_zero hb₂)
  let c₀ : ℂ := ((1 / (2 * Real.pi)) ^ (4 : ℕ) : ℂ) * gaussSftCoeff α₁ α₂
  have heq : invTwoSidedLcst M₁ M₂ (fun w ↦ gaussKern γ₁ γ₂ w • v) = fun x : SpaceTime ↦
      c • (expEt (-(M₁ 0 0 * x.1 ^ 2 / (2 * M₁ 0 1))) *
        (gaussKern (1 / (4 * α₁)) (1 / (4 * α₂)) x • (c₀ • v)) *
        expI3 (-(M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2))) := by
    funext x
    rw [invTwoSidedLcst_apply]
    have hrew : (fun w : SpaceTime ↦ leftKernelNeg M₁ w.1 x.1 *
          (gaussKern γ₁ γ₂ w • v) * rightKernelNeg M₂ x.2 w.2) =
        fun w : SpaceTime ↦ ((1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) * lcstScale (M₂ 0 1)) •
          (expEt (-(M₁ 0 0 * x.1 ^ 2 / (2 * M₁ 0 1))) *
            (expEt ((w.1 / M₁ 0 1) * x.1) *
              (gaussKern α₁ α₂ (w.1 / M₁ 0 1, (1 / M₂ 0 1) • w.2) • v) *
              expI3 (⟪x.2, (1 / M₂ 0 1) • w.2⟫)) *
            expI3 (-(M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2))) := by
      funext w
      have hg_eq : gaussKern γ₁ γ₂ w = gaussKern α₁ α₂ (w.1 / M₁ 0 1, (1 / M₂ 0 1) • w.2) := by
        rw [gaussKern_scale]
        congr 1
        · dsimp only [α₁]; field_simp [hb₁]
        · dsimp only [α₂]; field_simp [hb₂]
      rw [hg_eq, leftKernelNeg_apply, rightKernelNeg_apply, lcstKernelNeg_apply, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1
      have hL : expEt (-((M₁ 0 0 * x.1 ^ 2 + M₁ 1 1 * w.1 ^ 2 - 2 * x.1 * w.1) /
            (2 * M₁ 0 1))) =
          expEt (-(M₁ 0 0 * x.1 ^ 2 / (2 * M₁ 0 1))) * expEt ((w.1 / M₁ 0 1) * x.1) := by
        rw [← expEt_add, hd₁]
        congr 1
        field_simp [hb₁]
        ring
      have hR : expI3 (-(M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2 +
            M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2 - ⟪x.2, w.2⟫ / M₂ 0 1)) =
          expI3 (⟪x.2, (1 / M₂ 0 1) • w.2⟫) * expI3 (-(M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2)) := by
        rw [← expI3_add, hd₂, real_inner_smul_right]
        congr 1
        field_simp [hb₂]
        ring
      rw [hL, hR]
      noncomm_ring
    let e : SpaceTime ≃ₜ SpaceTime := Homeomorph.prodCongr
      (Homeomorph.mulLeft₀ (M₁ 0 1)⁻¹ (inv_ne_zero hb₁))
      (Homeomorph.smulOfNeZero (M₂ 0 1)⁻¹ (inv_ne_zero hb₂))
    have hmap : Measure.map e volume =
        ENNReal.ofReal (|M₁ 0 1| * |M₂ 0 1| ^ (3 : ℕ)) • volume := by
      have h1 : Measure.map (Homeomorph.mulLeft₀ (M₁ 0 1)⁻¹ (inv_ne_zero hb₁))
          (volume : Measure ℝ) = ENNReal.ofReal |M₁ 0 1| • volume := by
        simpa [inv_inv] using Real.map_volume_mul_left (inv_ne_zero hb₁)
      have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
      have h2 : Measure.map (Homeomorph.smulOfNeZero (α := EuclideanSpace ℝ (Fin 3))
            (M₂ 0 1)⁻¹ (inv_ne_zero hb₂)) (volume : Measure (EuclideanSpace ℝ (Fin 3))) =
          ENNReal.ofReal (|M₂ 0 1| ^ (3 : ℕ)) • volume := by
        have hsm := Measure.map_addHaar_smul
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (inv_ne_zero hb₂)
        simpa [hfin, inv_pow, inv_inv, abs_pow] using hsm
      rw [Measure.volume_eq_prod, show (e : SpaceTime → SpaceTime) =
        Prod.map (Homeomorph.mulLeft₀ (M₁ 0 1)⁻¹ (inv_ne_zero hb₁))
          (Homeomorph.smulOfNeZero (M₂ 0 1)⁻¹ (inv_ne_zero hb₂)) from rfl,
        ← Measure.map_prod_map volume volume
          (Homeomorph.continuous _).measurable (Homeomorph.continuous _).measurable,
        h1, h2, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
        ← ENNReal.ofReal_mul (abs_nonneg _)]
    have hscale : ∀ F : SpaceTime → STA,
        (∫ w : SpaceTime, F (w.1 / M₁ 0 1, (1 / M₂ 0 1) • w.2)) =
          (|M₁ 0 1| * |M₂ 0 1| ^ (3 : ℕ)) • ∫ u : SpaceTime, F u := by
      intro F
      have hfn : (fun w : SpaceTime ↦ F (w.1 / M₁ 0 1, (1 / M₂ 0 1) • w.2)) =
          fun w ↦ F (e w) := by
        funext w
        congr 1
        exact Prod.ext (by simp [e, div_eq_inv_mul]) (by simp [e, div_eq_inv_mul])
      rw [hfn, ← e.measurableEmbedding.integral_map, hmap, integral_smul_measure,
        ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))]
    have hu_int : Integrable (fun u : SpaceTime ↦
        expEt (u.1 * x.1) * (gaussKern α₁ α₂ u • v) * expI3 (⟪x.2, u.2⟫)) := by
      refine (integrable_gaussKern_smul hα₁ hα₂ v).norm.mono' ?_
        (.of_forall fun u ↦ le_of_eq (norm_expEt_mul_mul_expI3 _ _ _))
      have hc1 : Continuous (fun u : SpaceTime ↦ expEt (u.1 * x.1)) :=
        continuous_expEt.comp (continuous_fst.mul continuous_const)
      have hc2 : Continuous (fun u : SpaceTime ↦ expI3 (⟪x.2, u.2⟫)) :=
        continuous_expI3.comp (continuous_const.inner continuous_snd)
      have hc3 : Continuous (fun u : SpaceTime ↦ gaussKern α₁ α₂ u • v) := by
        simp_rw [complexSMul_apply]
        exact ((Complex.continuous_re.comp (continuous_gaussKern α₁ α₂)).smul continuous_const).add
          ((Complex.continuous_im.comp (continuous_gaussKern α₁ α₂)).smul continuous_const)
      exact (hc1.aestronglyMeasurable.mul hc3.aestronglyMeasurable).mul hc2.aestronglyMeasurable
    let L := mulLeftSTACLM (expEt (-(M₁ 0 0 * x.1 ^ 2 / (2 * M₁ 0 1))))
    let R := mulRightSTACLM (expI3 (-(M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2)))
    have hLR : ∀ u : SpaceTime, (fun w : SpaceTime ↦
        expEt (-(M₁ 0 0 * x.1 ^ 2 / (2 * M₁ 0 1))) *
          (expEt ((w.1 / M₁ 0 1) * x.1) *
            (gaussKern α₁ α₂ (w.1 / M₁ 0 1, (1 / M₂ 0 1) • w.2) • v) *
            expI3 (⟪x.2, (1 / M₂ 0 1) • w.2⟫)) *
          expI3 (-(M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2))) u =
        R (L (expEt ((u.1 / M₁ 0 1) * x.1) *
          (gaussKern α₁ α₂ (u.1 / M₁ 0 1, (1 / M₂ 0 1) • u.2) • v) *
          expI3 (⟪x.2, (1 / M₂ 0 1) • u.2⟫))) := fun _ ↦ rfl
    have hu_sc : Integrable (fun w : SpaceTime ↦
        expEt ((w.1 / M₁ 0 1) * x.1) *
          (gaussKern α₁ α₂ (w.1 / M₁ 0 1, (1 / M₂ 0 1) • w.2) • v) *
          expI3 (⟪x.2, (1 / M₂ 0 1) • w.2⟫)) := by
      have hfn : (fun w : SpaceTime ↦
          expEt ((w.1 / M₁ 0 1) * x.1) *
            (gaussKern α₁ α₂ (w.1 / M₁ 0 1, (1 / M₂ 0 1) • w.2) • v) *
            expI3 (⟪x.2, (1 / M₂ 0 1) • w.2⟫)) =
          (fun u : SpaceTime ↦
            expEt (u.1 * x.1) * (gaussKern α₁ α₂ u • v) * expI3 (⟪x.2, u.2⟫)) ∘ e := by
        funext w
        dsimp only [Function.comp_apply]
        have he1 : w.1 / M₁ 0 1 = (e w).1 := by simp [e, div_eq_inv_mul]
        have he2 : (1 / M₂ 0 1) • w.2 = (e w).2 := by simp [e, div_eq_inv_mul]
        have he_eq : (w.1 / M₁ 0 1, (1 / M₂ 0 1) • w.2) = e w := Prod.ext he1 he2
        rw [he_eq, he1, he2]
      rw [hfn, ← e.measurableEmbedding.integrable_map_iff, hmap]
      exact hu_int.smul_measure ENNReal.ofReal_ne_top
    rw [hrew, integral_smul]
    simp_rw [hLR]
    rw [R.integral_comp_comm (L.integrable_comp hu_sc), L.integral_comp_comm hu_sc]
    dsimp only [L, R, mulLeftSTACLM, mulRightSTACLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rw [hscale (fun u : SpaceTime ↦
      expEt (u.1 * x.1) * (gaussKern α₁ α₂ u • v) * expI3 (⟪x.2, u.2⟫))]
    have hinv := invSft_gaussKern hα₁ hα₂ v x
    have h2pi : (2 * Real.pi) ^ (4 : ℕ) ≠ 0 := pow_ne_zero 4 (by positivity)
    have h1 : ((2 * Real.pi) ^ (4 : ℕ)) * ((1 / (2 * Real.pi)) ^ (4 : ℕ)) = 1 := by
      field_simp [h2pi]
    have hint_eq : (∫ u : SpaceTime,
          expEt (u.1 * x.1) * (gaussKern α₁ α₂ u • v) * expI3 (⟪x.2, u.2⟫)) =
        ((2 * Real.pi) ^ (4 : ℕ)) •
          (gaussKern (1 / (4 * α₁)) (1 / (4 * α₂)) x • (c₀ • v)) := by
      calc ∫ u : SpaceTime, expEt (u.1 * x.1) * (gaussKern α₁ α₂ u • v) * expI3 (⟪x.2, u.2⟫)
          = (((2 * Real.pi) ^ (4 : ℕ)) * ((1 / (2 * Real.pi)) ^ (4 : ℕ))) •
              ∫ u : SpaceTime,
                expEt (u.1 * x.1) * (gaussKern α₁ α₂ u • v) * expI3 (⟪x.2, u.2⟫) := by
              rw [h1, one_smul]
        _ = ((2 * Real.pi) ^ (4 : ℕ)) •
              invSft (fun w ↦ gaussKern α₁ α₂ w • v) x := by rw [← smul_smul, ← invSft_apply]
        _ = ((2 * Real.pi) ^ (4 : ℕ)) •
              (gaussKern (1 / (4 * α₁)) (1 / (4 * α₂)) x • (c₀ • v)) := by
              rw [hinv, smul_smul]
              congr 2
              dsimp only [c₀]
              ring
    rw [hint_eq]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
    congr 1
    dsimp only [c]
    ring
  rw [heq]
  have hint_g : Integrable (fun x : SpaceTime ↦
      gaussKern (1 / (4 * α₁)) (1 / (4 * α₂)) x • (c₀ • v)) :=
    integrable_gaussKern_smul (re_inv_four_mul_pos hα₁) (re_inv_four_mul_pos hα₂) _
  refine (hint_g.norm.const_mul |c|).mono' ?_ (.of_forall fun x ↦ ?_)
  · have hc1 : Continuous (fun x : SpaceTime ↦ expEt (-(M₁ 0 0 * x.1 ^ 2 / (2 * M₁ 0 1)))) :=
      continuous_expEt.comp (by fun_prop)
    have hc2 : Continuous (fun x : SpaceTime ↦ expI3 (-(M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2))) :=
      continuous_expI3.comp (by fun_prop)
    exact ((hc1.aestronglyMeasurable.mul hint_g.aestronglyMeasurable).mul
      hc2.aestronglyMeasurable).const_smul c
  · rw [norm_smul, Real.norm_eq_abs, norm_expEt_mul_mul_expI3]

/-! ### Main Joint Non-Vacuity Theorem (Two-Sided LCST Product Theorem) -/

/-- **Joint non-vacuity for Theorem `\ref{thm5.3}`**:
on $M_1 = \begin{pmatrix} 1 & 1 \\ -1 & 0 \end{pmatrix}$ and
$M_2 = \begin{pmatrix} 1 & 2 \\ -1/2 & 0 \end{pmatrix}$, the non-commuting unit Gaussians
$f(\boldsymbol{y}) = e^{-y_t^2 - \underline{y}^2}(2 + e_{12})$ and
$g(\boldsymbol{z}) = e^{-z_t^2 - \underline{z}^2}(2 + e_{23})$ jointly satisfy every hypothesis
of `twoSidedLcst_twoSidedLcstConv` with non-vanishing output at $\boldsymbol{w} = 0$. -/
theorem nonvacuity_twoSidedLcst_twoSidedLcstConv :
    let M₁ : SL(2, ℝ) := ⟨!![1, 1; -1, 0], by rw [Matrix.det_fin_two]; norm_num⟩
    let M₂ : SL(2, ℝ) := ⟨!![1, 2; -1 / 2, 0], by rw [Matrix.det_fin_two]; norm_num⟩
    let u₁ : STA := (2 : ℝ) • (1 : STA) + e₁₂
    let u₂ : STA := (2 : ℝ) • (1 : STA) + e₂₃
    let f : SpaceTime → STA := fun y ↦ gaussReal 1 1 y • u₁
    let g : SpaceTime → STA := fun z ↦ gaussReal 1 1 z • u₂
    let w : SpaceTime := 0
    M₁ 0 1 ≠ 0 ∧ M₂ 0 1 ≠ 0 ∧ M₁ 0 0 ≠ 0 ∧ M₂ 0 0 ≠ 0 ∧
      ¬Commute u₁ u₂ ∧ ¬Commute u₁ e₁ ∧
      Integrable f ∧ Integrable g ∧
      Integrable (fun w' ↦
        lambdaEt M₁ M₂ w' * twoSidedLcst M₁ M₂ f w' * twoSidedLcst M₁ M₂ g w') ∧
      Integrable (twoSidedLcstConv M₁ M₂ f g) ∧
      twoSidedLcst M₁ M₂ (twoSidedLcstConv M₁ M₂ f g) w =
        lambdaEt M₁ M₂ w * twoSidedLcst M₁ M₂ f w * twoSidedLcst M₁ M₂ g w ∧
      twoSidedLcst M₁ M₂ (twoSidedLcstConv M₁ M₂ f g) w ≠ 0 := by
  intro M₁ M₂ u₁ u₂ f g w
  have hb₁ : M₁ 0 1 ≠ 0 := by simp [M₁]
  have hb₂ : M₂ 0 1 ≠ 0 := by simp [M₂]
  have ha₁ : M₁ 0 0 ≠ 0 := by simp [M₁]
  have ha₂ : M₂ 0 0 ≠ 0 := by simp [M₂]
  have hd₁ : M₁ 1 1 = 0 := by simp [M₁]
  have hd₂ : M₂ 1 1 = 0 := by simp [M₂]
  have he₁₂_mul_e₂₃ : e₁₂ * e₂₃ = e₁₃ := by
    calc e₁₂ * e₂₃ = e₁ * (e₂ * e₂) * e₃ := by rw [e₁₂_def, e₂₃_def]; noncomm_ring
      _ = e₁₃ := by rw [e₂_mul_e₂, e₁₃_def]; noncomm_ring
  have he₂₃_mul_e₁₂ : e₂₃ * e₁₂ = -e₁₃ := by
    calc e₂₃ * e₁₂ = e₂ * (e₃ * e₁) * e₂ := by rw [e₂₃_def, e₁₂_def]; noncomm_ring
      _ = -(e₂ * e₁ * (e₃ * e₂)) := by rw [e₃_mul_e₁]; noncomm_ring
      _ = e₂ * e₁ * e₂ * e₃ := by rw [e₃_mul_e₂]; noncomm_ring
      _ = -(e₁ * (e₂ * e₂) * e₃) := by rw [e₂_mul_e₁]; noncomm_ring
      _ = -e₁₃ := by rw [e₂_mul_e₂, e₁₃_def]; noncomm_ring
  have he₁₃_sq : e₁₃ * e₁₃ = -1 := by
    calc e₁₃ * e₁₃ = e₁ * (e₃ * e₁) * e₃ := by rw [e₁₃_def]; noncomm_ring
      _ = -(e₁ * e₁) * (e₃ * e₃) := by rw [e₃_mul_e₁]; noncomm_ring
      _ = -1 := by rw [e₁_mul_e₁, e₃_mul_e₃]; noncomm_ring
  have hnc12 : ¬Commute u₁ u₂ := by
    intro h
    have hdiff : u₁ * u₂ - u₂ * u₁ = 0 := sub_eq_zero.mpr h.eq
    have heq : u₁ * u₂ - u₂ * u₁ = (2 : ℝ) • e₁₃ := by
      simp only [u₁, u₂, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        he₁₂_mul_e₂₃, he₂₃_mul_e₁₂]
      module
    rw [heq] at hdiff
    have htr := congrArg (fun z ↦ staTrace (z * e₁₃)) hdiff
    rw [zero_mul, map_zero, smul_mul_assoc, map_smul, smul_eq_mul, he₁₃_sq, map_neg,
      staTrace_one] at htr
    norm_num at htr
  have hnc1e1 : ¬Commute u₁ e₁ := by
    intro h
    have hdiff : u₁ * e₁ - e₁ * u₁ = 0 := sub_eq_zero.mpr h.eq
    have he₁_e₁₂ : e₁ * e₁₂ = e₂ := by rw [e₁₂_def, ← mul_assoc, e₁_mul_e₁, one_mul]
    have he₁₂_e₁ : e₁₂ * e₁ = -e₂ := by
      rw [e₁₂_def, mul_assoc, e₂_mul_e₁, mul_neg, ← mul_assoc, e₁_mul_e₁, one_mul]
    have heq : u₁ * e₁ - e₁ * u₁ = (-2 : ℝ) • e₂ := by
      simp only [u₁, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        he₁_e₁₂, he₁₂_e₁]
      module
    rw [heq] at hdiff
    have htr := congrArg (fun z ↦ staTrace (z * e₂)) hdiff
    rw [zero_mul, map_zero, smul_mul_assoc, map_smul, smul_eq_mul, e₂_mul_e₂,
      staTrace_one] at htr
    norm_num at htr
  have hf : Integrable f := integrable_gaussReal_smul one_pos one_pos u₁
  have hg : Integrable g := integrable_gaussReal_smul one_pos one_pos u₂
  let c₀ : ℝ := (1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) * lcstScale (M₂ 0 1)
  let cLam : ℝ := (2 * Real.pi) ^ (2 : ℕ) * Real.sqrt |M₁ 0 1| * |M₂ 0 1| ^ (7 / 2 : ℝ)
  let β₁ : ℂ := (1 : ℂ) - Complex.I * ((M₁ 0 0 / (2 * M₁ 0 1) : ℝ) : ℂ)
  let β₂p : ℂ := (1 : ℂ) + Complex.I * ((M₂ 0 0 / (2 * M₂ 0 1) : ℝ) : ℂ)
  let β₂m : ℂ := (1 : ℂ) - Complex.I * ((M₂ 0 0 / (2 * M₂ 0 1) : ℝ) : ℂ)
  let γ₁ : ℂ := (1 / (4 * β₁)) / (M₁ 0 1 : ℂ) ^ 2
  let γ₂p : ℂ := (1 / (4 * β₂p)) / (M₂ 0 1 : ℂ) ^ 2
  let γ₂m : ℂ := (1 / (4 * β₂m)) / (M₂ 0 1 : ℂ) ^ 2
  let cp : ℂ := gaussSftCoeff β₁ β₂p
  let cm : ℂ := gaussSftCoeff β₁ β₂m
  have hβ₁_re : 0 < β₁.re := by
    rw [show β₁.re = 1 from by
      rw [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]; ring]
    exact one_pos
  have hβ₂p_re : 0 < β₂p.re := by
    rw [show β₂p.re = 1 from by
      rw [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]; ring]
    exact one_pos
  have hβ₂m_re : 0 < β₂m.re := by
    rw [show β₂m.re = 1 from by
      rw [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]; ring]
    exact one_pos
  have hγ₁ : 0 < γ₁.re := re_div_sq_pos (re_inv_four_mul_pos hβ₁_re) hb₁
  have hγ₂p : 0 < γ₂p.re := re_div_sq_pos (re_inv_four_mul_pos hβ₂p_re) hb₂
  have hγ₂m : 0 < γ₂m.re := re_div_sq_pos (re_inv_four_mul_pos hβ₂m_re) hb₂
  have hstar_γ₁ : 0 < (star γ₁).re := by simpa using hγ₁
  have hstar_γ₂p : 0 < (star γ₂p).re := by simpa using hγ₂p
  have hstar_γ₂m : 0 < (star γ₂m).re := by simpa using hγ₂m
  have hcomm_u₁_eₜ : Commute u₁ eₜ := by
    simpa [u₁] using commute_eₜ_of_expansion 2 0 1 0 0 0 0 0
  have hcomm_u₁_i₃ : Commute u₁ i₃ := by
    simpa [u₁] using commute_i₃_of_expansion 2 0 0 0 1 0 0 0
  have hcomm_u₂_eₜ : Commute u₂ eₜ := by
    simpa [u₂] using commute_eₜ_of_expansion 2 0 0 1 0 0 0 0
  have hcomm_u₂_i₃ : Commute u₂ i₃ := by
    simpa [u₂] using commute_i₃_of_expansion 2 0 0 0 0 1 0 0
  have hsp1_p : splitPlus u₁ = (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • (u₁ * iₛₜ) := by
    rw [splitPlus_apply, hcomm_u₁_eₜ.symm.eq, mul_assoc, ← iₛₜ_def, smul_add]
  have hsp1_m : splitMinus u₁ = (1 / 2 : ℝ) • u₁ - (1 / 2 : ℝ) • (u₁ * iₛₜ) := by
    rw [splitMinus_apply, hcomm_u₁_eₜ.symm.eq, mul_assoc, ← iₛₜ_def, smul_sub]
  have hac_u₁_iₛₜ : (u₁ * iₛₜ) * eₜ = -(eₜ * (u₁ * iₛₜ)) := by
    have hiₛₜ_eₜ : iₛₜ * eₜ = -(eₜ * iₛₜ) := by
      calc iₛₜ * eₜ = (eₜ * i₃) * eₜ := by rw [iₛₜ_def]
        _ = eₜ * (-(eₜ * i₃)) := by rw [mul_assoc, i₃_mul_eₜ]
        _ = -(eₜ * iₛₜ) := by rw [iₛₜ_def]; noncomm_ring
    calc (u₁ * iₛₜ) * eₜ = u₁ * (iₛₜ * eₜ) := by rw [mul_assoc]
      _ = -(u₁ * eₜ * iₛₜ) := by rw [hiₛₜ_eₜ]; noncomm_ring
      _ = -(eₜ * (u₁ * iₛₜ)) := by rw [hcomm_u₁_eₜ.eq]; noncomm_ring
  have htwo_f : ∀ w' : SpaceTime, twoSidedLcst M₁ M₂ f w' =
      (gaussKern γ₁ γ₂p w' • (((c₀ / 2 : ℝ) : ℂ) * cp) • u₁ +
       gaussKern γ₁ γ₂m w' • (((c₀ / 2 : ℝ) : ℂ) * cm) • u₁) +
      (gaussKern γ₁ γ₂p w' • (((c₀ / 2 : ℝ) : ℂ) * cp) • (u₁ * iₛₜ) +
       gaussKern γ₁ γ₂m w' • (-(((c₀ / 2 : ℝ) : ℂ) * cm)) • (u₁ * iₛₜ)) := by
    intro w'
    rw [twoSidedLcst_gaussReal_one hb₁ hb₂ u₁ w']
    simp only [hd₁, hd₂, zero_mul, zero_div, expEt_zero, one_mul, expI3_zero, mul_one,
      hsp1_p, hsp1_m, smul_add, ← complexSMul_ofReal, smul_smul, sub_eq_add_neg]
    simp only [← neg_smul]
    simp_rw [smul_smul]
    have hreord : ∀ (a b c d : ℂ) (x y : STA),
        a • x + b • y + (c • x + d • y) = (a • x + c • x) + (b • y + d • y) :=
      fun _ _ _ _ _ _ ↦ by abel
    rw [hreord]
    congr 3
    · dsimp only [c₀, γ₁, γ₂p, β₁, β₂p, cp]; push_cast; ring
    · dsimp only [c₀, γ₁, γ₂m, β₁, β₂m, cm]; push_cast; ring
    · dsimp only [c₀, γ₁, γ₂p, β₁, β₂p, cp]; push_cast; ring
    · dsimp only [c₀, γ₁, γ₂m, β₁, β₂m, cm]; push_cast; ring
  have htwo_g : ∀ w' : SpaceTime, twoSidedLcst M₁ M₂ g w' =
      gaussKern γ₁ γ₂p w' • (((c₀ : ℝ) : ℂ) * cp) • splitPlus u₂ +
      gaussKern γ₁ γ₂m w' • (((c₀ : ℝ) : ℂ) * cm) • splitMinus u₂ := by
    intro w'
    rw [twoSidedLcst_gaussReal_one hb₁ hb₂ u₂ w']
    simp only [hd₁, hd₂, zero_mul, zero_div, expEt_zero, one_mul, expI3_zero, mul_one, smul_add]
    rw [← complexSMul_ofReal c₀, ← complexSMul_ofReal c₀]
    simp_rw [smul_smul]
    congr 2 <;> ring
  have hmul_c : ∀ (α₁ α₂ β₁' β₂' c₁ c₂ : ℂ) (b : STA) (w' : SpaceTime),
      (gaussKern α₁ α₂ w' • (c₁ • u₁)) * (gaussKern β₁' β₂' w' • (c₂ • b)) =
      gaussKern (α₁ + β₁') (α₂ + β₂') w' • ((c₁ * c₂) • (u₁ * b)) := by
    intro α₁ α₂ β₁' β₂' c₁ c₂ b w'
    rw [complexSMul_mul_right, complexSMul_mul_right,
      complexSMul_mul_left_comm_et hcomm_u₁_eₜ, complexSMul_mul_left_comm_et hcomm_u₁_eₜ,
      ← gaussKern_mul_gaussKern]
    simp_rw [smul_smul]
    congr 1
    ring
  have hmul_ac : ∀ (α₁ α₂ β₁' β₂' c₁ c₂ : ℂ) (b : STA) (w' : SpaceTime),
      (gaussKern α₁ α₂ w' • (c₁ • (u₁ * iₛₜ))) * (gaussKern β₁' β₂' w' • (c₂ • b)) =
      gaussKern (α₁ + star β₁') (α₂ + star β₂') w' •
        ((c₁ * star c₂) • ((u₁ * iₛₜ) * b)) := by
    intro α₁ α₂ β₁' β₂' c₁ c₂ b w'
    rw [complexSMul_mul_right, complexSMul_mul_right,
      complexSMul_mul_left_anticomm_et hac_u₁_iₛₜ, complexSMul_mul_left_anticomm_et hac_u₁_iₛₜ,
      star_gaussKern, ← gaussKern_mul_gaussKern]
    simp_rw [smul_smul]
    congr 1
    ring
  let term : (ℂ × ℂ × ℂ) → STA → SpaceTime → STA := fun p v w' ↦
    gaussKern p.1 p.2.1 w' • ((p.2.2) • v)
  let cfp : ℂ := ((c₀ / 2 : ℝ) : ℂ) * cp
  let cfm : ℂ := ((c₀ / 2 : ℝ) : ℂ) * cm
  let cgp : ℂ := ((c₀ : ℝ) : ℂ) * cp
  let cgm : ℂ := ((c₀ : ℝ) : ℂ) * cm
  let lC : ℂ := (cLam : ℂ)
  have hH_eq : (fun w' : SpaceTime ↦
        lambdaEt M₁ M₂ w' * twoSidedLcst M₁ M₂ f w' * twoSidedLcst M₁ M₂ g w') =
      fun w' : SpaceTime ↦
        ((term (γ₁ + γ₁, γ₂p + γ₂p, lC * (cfp * cgp)) (u₁ * splitPlus u₂) w' +
          term (γ₁ + γ₁, γ₂p + γ₂m, lC * (cfp * cgm)) (u₁ * splitMinus u₂) w') +
         (term (γ₁ + γ₁, γ₂m + γ₂p, lC * (cfm * cgp)) (u₁ * splitPlus u₂) w' +
          term (γ₁ + γ₁, γ₂m + γ₂m, lC * (cfm * cgm)) (u₁ * splitMinus u₂) w')) +
        ((term (γ₁ + star γ₁, γ₂p + star γ₂p, lC * (cfp * star cgp))
            ((u₁ * iₛₜ) * splitPlus u₂) w' +
          term (γ₁ + star γ₁, γ₂p + star γ₂m, lC * (cfp * star cgm))
            ((u₁ * iₛₜ) * splitMinus u₂) w') +
         (term (γ₁ + star γ₁, γ₂m + star γ₂p, lC * ((-cfm) * star cgp))
            ((u₁ * iₛₜ) * splitPlus u₂) w' +
          term (γ₁ + star γ₁, γ₂m + star γ₂m, lC * ((-cfm) * star cgm))
            ((u₁ * iₛₜ) * splitMinus u₂) w')) := by
    funext w'
    have hlam_eq : lambdaEt M₁ M₂ w' = (cLam : ℂ) • (1 : STA) := by
      rw [lambdaEt_apply, hd₁, hd₂]
      simp only [zero_mul, zero_div, add_zero, expEt_zero, ← complexSMul_ofReal]
      rfl
    have hpull : ∀ (α₁ α₂ c : ℂ) (v : STA),
        (cLam : ℂ) • (gaussKern α₁ α₂ w' • (c • v)) = term (α₁, α₂, lC * c) v w' := by
      intro α₁ α₂ c v
      dsimp only [term, lC]
      simp_rw [smul_smul]
      congr 1
      ring
    rw [hlam_eq, htwo_f w', htwo_g w', complexSMul_mul_right, one_mul, complexSMul_mul_right]
    simp only [mul_add, add_mul, smul_add]
    rw [hmul_c, hmul_c, hmul_c, hmul_c, hmul_ac, hmul_ac, hmul_ac, hmul_ac]
    simp_rw [hpull]
    abel
  have hterm_int : ∀ {α₁ α₂ : ℂ} (_h1 : 0 < α₁.re) (_h2 : 0 < α₂.re) (c : ℂ) (v : STA),
      Integrable (term (α₁, α₂, c) v) := by
    intro α₁ α₂ h1 h2 c v
    exact integrable_gaussKern_smul h1 h2 (c • v)
  have hfg : Integrable (fun w' : SpaceTime ↦
      lambdaEt M₁ M₂ w' * twoSidedLcst M₁ M₂ f w' * twoSidedLcst M₁ M₂ g w') := by
    rw [hH_eq]
    exact (((hterm_int (add_pos hγ₁ hγ₁) (add_pos hγ₂p hγ₂p) _ _).add
        (hterm_int (add_pos hγ₁ hγ₁) (add_pos hγ₂p hγ₂m) _ _)).add
      ((hterm_int (add_pos hγ₁ hγ₁) (add_pos hγ₂m hγ₂p) _ _).add
        (hterm_int (add_pos hγ₁ hγ₁) (add_pos hγ₂m hγ₂m) _ _))).add
      (((hterm_int (add_pos hγ₁ hstar_γ₁) (add_pos hγ₂p hstar_γ₂p) _ _).add
        (hterm_int (add_pos hγ₁ hstar_γ₁) (add_pos hγ₂p hstar_γ₂m) _ _)).add
        ((hterm_int (add_pos hγ₁ hstar_γ₁) (add_pos hγ₂m hstar_γ₂p) _ _).add
          (hterm_int (add_pos hγ₁ hstar_γ₁) (add_pos hγ₂m hstar_γ₂m) _ _)))
  have hconv : Integrable (twoSidedLcstConv M₁ M₂ f g) := by
    have hbr : twoSidedLcstConv M₁ M₂ f g =
        invTwoSidedLcst M₁ M₂ (fun w' ↦
          lambdaEt M₁ M₂ w' * twoSidedLcst M₁ M₂ f w' * twoSidedLcst M₁ M₂ g w') :=
      funext (twoSided_conv_eq_inv_of_integrable hb₁ hb₂ hf hg)
    rw [hbr, hH_eq]
    have hinv_sum : ∀ {F₁ F₂ : SpaceTime → STA}, Integrable F₁ → Integrable F₂ →
        Integrable (invTwoSidedLcst M₁ M₂ F₁) → Integrable (invTwoSidedLcst M₁ M₂ F₂) →
        Integrable (invTwoSidedLcst M₁ M₂ (fun w' ↦ F₁ w' + F₂ w')) := by
      intro F₁ F₂ h1 h2 hi1 hi2
      have heq : invTwoSidedLcst M₁ M₂ (fun w' ↦ F₁ w' + F₂ w') =
          fun x ↦ invTwoSidedLcst M₁ M₂ F₁ x + invTwoSidedLcst M₁ M₂ F₂ x :=
        funext (invTwoSidedLcst_add hb₁ hb₂ h1 h2)
      rw [heq]
      exact hi1.add hi2
    have hinv_term : ∀ {α₁ α₂ : ℂ} (_h1 : 0 < α₁.re) (_h2 : 0 < α₂.re) (c : ℂ) (v : STA),
        Integrable (invTwoSidedLcst M₁ M₂ (term (α₁, α₂, c) v)) := fun h1 h2 c v ↦
      integrable_invTwoSidedLcst_gaussKern hb₁ hb₂ hd₁ hd₂ h1 h2 (c • v)
    refine hinv_sum ?_ ?_
      (hinv_sum ?_ ?_
        (hinv_sum (hterm_int (add_pos hγ₁ hγ₁) (add_pos hγ₂p hγ₂p) _ _)
          (hterm_int (add_pos hγ₁ hγ₁) (add_pos hγ₂p hγ₂m) _ _)
          (hinv_term (add_pos hγ₁ hγ₁) (add_pos hγ₂p hγ₂p) _ _)
          (hinv_term (add_pos hγ₁ hγ₁) (add_pos hγ₂p hγ₂m) _ _))
        (hinv_sum (hterm_int (add_pos hγ₁ hγ₁) (add_pos hγ₂m hγ₂p) _ _)
          (hterm_int (add_pos hγ₁ hγ₁) (add_pos hγ₂m hγ₂m) _ _)
          (hinv_term (add_pos hγ₁ hγ₁) (add_pos hγ₂m hγ₂p) _ _)
          (hinv_term (add_pos hγ₁ hγ₁) (add_pos hγ₂m hγ₂m) _ _)))
      (hinv_sum ?_ ?_
        (hinv_sum (hterm_int (add_pos hγ₁ hstar_γ₁) (add_pos hγ₂p hstar_γ₂p) _ _)
          (hterm_int (add_pos hγ₁ hstar_γ₁) (add_pos hγ₂p hstar_γ₂m) _ _)
          (hinv_term (add_pos hγ₁ hstar_γ₁) (add_pos hγ₂p hstar_γ₂p) _ _)
          (hinv_term (add_pos hγ₁ hstar_γ₁) (add_pos hγ₂p hstar_γ₂m) _ _))
        (hinv_sum (hterm_int (add_pos hγ₁ hstar_γ₁) (add_pos hγ₂m hstar_γ₂p) _ _)
          (hterm_int (add_pos hγ₁ hstar_γ₁) (add_pos hγ₂m hstar_γ₂m) _ _)
          (hinv_term (add_pos hγ₁ hstar_γ₁) (add_pos hγ₂m hstar_γ₂p) _ _)
          (hinv_term (add_pos hγ₁ hstar_γ₁) (add_pos hγ₂m hstar_γ₂m) _ _)))
    · exact ((hterm_int (add_pos hγ₁ hγ₁) (add_pos hγ₂p hγ₂p) _ _).add
        (hterm_int (add_pos hγ₁ hγ₁) (add_pos hγ₂p hγ₂m) _ _)).add
        ((hterm_int (add_pos hγ₁ hγ₁) (add_pos hγ₂m hγ₂p) _ _).add
          (hterm_int (add_pos hγ₁ hγ₁) (add_pos hγ₂m hγ₂m) _ _))
    · exact ((hterm_int (add_pos hγ₁ hstar_γ₁) (add_pos hγ₂p hstar_γ₂p) _ _).add
        (hterm_int (add_pos hγ₁ hstar_γ₁) (add_pos hγ₂p hstar_γ₂m) _ _)).add
        ((hterm_int (add_pos hγ₁ hstar_γ₁) (add_pos hγ₂m hstar_γ₂p) _ _).add
          (hterm_int (add_pos hγ₁ hstar_γ₁) (add_pos hγ₂m hstar_γ₂m) _ _))
    · exact (hterm_int (add_pos hγ₁ hγ₁) (add_pos hγ₂p hγ₂p) _ _).add
        (hterm_int (add_pos hγ₁ hγ₁) (add_pos hγ₂p hγ₂m) _ _)
    · exact (hterm_int (add_pos hγ₁ hγ₁) (add_pos hγ₂m hγ₂p) _ _).add
        (hterm_int (add_pos hγ₁ hγ₁) (add_pos hγ₂m hγ₂m) _ _)
    · exact (hterm_int (add_pos hγ₁ hstar_γ₁) (add_pos hγ₂p hstar_γ₂p) _ _).add
        (hterm_int (add_pos hγ₁ hstar_γ₁) (add_pos hγ₂p hstar_γ₂m) _ _)
    · exact (hterm_int (add_pos hγ₁ hstar_γ₁) (add_pos hγ₂m hstar_γ₂p) _ _).add
        (hterm_int (add_pos hγ₁ hstar_γ₁) (add_pos hγ₂m hstar_γ₂m) _ _)
  have hthm := twoSidedLcst_twoSidedLcstConv hb₁ hb₂ hf hg hfg hconv w
  have hne : twoSidedLcst M₁ M₂ (twoSidedLcstConv M₁ M₂ f g) w ≠ 0 := by
    rw [hthm]
    have hsp1_1 : ∀ u : STA, Commute u eₜ → Commute u i₃ →
        splitPlus u = u * splitPlus (1 : STA) := by
      intro u he _hi
      rw [splitPlus_apply, splitPlus_apply, he.symm.eq, mul_assoc,
        mul_one, mul_smul_comm, mul_add, mul_one]
    have hsm1_1 : ∀ u : STA, Commute u eₜ → Commute u i₃ →
        splitMinus u = u * splitMinus (1 : STA) := by
      intro u he _hi
      rw [splitMinus_apply, splitMinus_apply, he.symm.eq, mul_assoc,
        mul_one, mul_smul_comm, mul_sub, mul_one]
    have hcomm_p1 : Commute (splitPlus (1 : STA)) u₂ := by
      rw [splitPlus_apply, mul_one]
      have hi1 : iₛₜ * u₂ = u₂ * iₛₜ := by
        calc iₛₜ * u₂ = (eₜ * i₃) * u₂ := by rw [iₛₜ_def]
          _ = eₜ * (u₂ * i₃) := by rw [mul_assoc, hcomm_u₂_i₃.symm.eq]
          _ = u₂ * (eₜ * i₃) := by rw [← mul_assoc, hcomm_u₂_eₜ.symm.eq, mul_assoc]
          _ = u₂ * iₛₜ := by rw [iₛₜ_def]
      simp only [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
        one_mul, mul_one, ← iₛₜ_def, hi1]
    have hcomm_m1 : Commute (splitMinus (1 : STA)) u₂ := by
      rw [splitMinus_apply, mul_one]
      have hi1 : iₛₜ * u₂ = u₂ * iₛₜ := by
        calc iₛₜ * u₂ = (eₜ * i₃) * u₂ := by rw [iₛₜ_def]
          _ = eₜ * (u₂ * i₃) := by rw [mul_assoc, hcomm_u₂_i₃.symm.eq]
          _ = u₂ * (eₜ * i₃) := by rw [← mul_assoc, hcomm_u₂_eₜ.symm.eq, mul_assoc]
          _ = u₂ * iₛₜ := by rw [iₛₜ_def]
      simp only [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
        one_mul, mul_one, ← iₛₜ_def, hi1]
    set q : STA := cp • splitPlus (1 : STA) + cm • splitMinus (1 : STA)
    have htw0_f : twoSidedLcst M₁ M₂ f w = c₀ • (u₁ * q) := by
      rw [twoSidedLcst_gaussReal_one hb₁ hb₂ u₁ w]
      simp only [w, Prod.fst_zero, Prod.snd_zero, zero_pow two_ne_zero, mul_zero, zero_div,
        expEt_zero, one_mul, norm_zero, expI3_zero, mul_one, gaussKern_apply, Complex.ofReal_zero,
        sub_zero, Complex.exp_zero, one_smul]
      have h1c : cp • splitPlus u₁ + cm • splitMinus u₁ = u₁ * q := by
        rw [hsp1_1 u₁ hcomm_u₁_eₜ hcomm_u₁_i₃,
          hsm1_1 u₁ hcomm_u₁_eₜ hcomm_u₁_i₃,
          ← complexSMul_mul_left_comm_et hcomm_u₁_eₜ cp (splitPlus 1),
          ← complexSMul_mul_left_comm_et hcomm_u₁_eₜ cm (splitMinus 1), ← mul_add]
      rw [h1c]
    have htw0_g : twoSidedLcst M₁ M₂ g w = c₀ • (u₂ * q) := by
      rw [twoSidedLcst_gaussReal_one hb₁ hb₂ u₂ w]
      simp only [w, Prod.fst_zero, Prod.snd_zero, zero_pow two_ne_zero, mul_zero, zero_div,
        expEt_zero, one_mul, norm_zero, expI3_zero, mul_one, gaussKern_apply, Complex.ofReal_zero,
        sub_zero, Complex.exp_zero, one_smul]
      have h1c : cp • splitPlus u₂ + cm • splitMinus u₂ = u₂ * q := by
        rw [hsp1_1 u₂ hcomm_u₂_eₜ hcomm_u₂_i₃,
          hsm1_1 u₂ hcomm_u₂_eₜ hcomm_u₂_i₃,
          ← complexSMul_mul_left_comm_et hcomm_u₂_eₜ cp (splitPlus 1),
          ← complexSMul_mul_left_comm_et hcomm_u₂_eₜ cm (splitMinus 1), ← mul_add]
      rw [h1c]
    have hcomm_q_u₂ : q * u₂ = u₂ * q := by
      have hc1 : ∀ (c : ℂ) (v : STA), Commute v u₂ → (c • v) * u₂ = u₂ * (c • v) := by
        intro c v hvu
        rw [complexSMul_mul_right, complexSMul_mul_left_comm_et hcomm_u₂_eₜ, hvu.eq]
      dsimp only [q]
      rw [add_mul, hc1 cp _ hcomm_p1, hc1 cm _ hcomm_m1, ← mul_add]
    have hlam0 : lambdaEt M₁ M₂ w = cLam • (1 : STA) := by
      rw [lambdaEt_apply]
      simp [w, hd₁, hd₂, cLam]
    have hprod_val : lambdaEt M₁ M₂ w * twoSidedLcst M₁ M₂ f w * twoSidedLcst M₁ M₂ g w =
        (cLam * c₀ ^ 2) • ((u₁ * u₂) * (q * q)) := by
      rw [hlam0, htw0_f, htw0_g]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
      congr 1
      · ring
      · calc (u₁ * q) * (u₂ * q) = u₁ * (q * u₂) * q := by noncomm_ring
          _ = u₁ * (u₂ * q) * q := by rw [hcomm_q_u₂]
          _ = (u₁ * u₂) * (q * q) := by noncomm_ring
    let a₀ : ℝ := (cp.re + cm.re) / 2
    let aₜ : ℝ := (cp.im + cm.im) / 2
    let a₃ : ℝ := (cm.im - cp.im) / 2
    let a₄ : ℝ := (cp.re - cm.re) / 2
    have hq_exp : q = a₀ • (1 : STA) + aₜ • eₜ + a₃ • i₃ + a₄ • iₛₜ := by
      have het_ist : eₜ * iₛₜ = -i₃ := by rw [iₛₜ_def, ← mul_assoc, eₜ_mul_eₜ, neg_one_mul]
      dsimp only [q]
      rw [complexSMul_apply, complexSMul_apply, splitPlus_apply, splitMinus_apply, mul_one,
        ← iₛₜ_def, mul_smul_comm, mul_smul_comm, mul_add, mul_sub, mul_one, het_ist]
      simp only [smul_add, smul_sub, smul_smul, smul_neg]
      dsimp only [a₀, aₜ, a₃, a₄]
      module
    have heₜ_iₛₜ : eₜ * iₛₜ = -i₃ := by rw [iₛₜ_def, ← mul_assoc, eₜ_mul_eₜ, neg_one_mul]
    have hiₛₜ_eₜ : iₛₜ * eₜ = i₃ := by
      calc iₛₜ * eₜ = eₜ * (i₃ * eₜ) := by rw [iₛₜ_def, mul_assoc]
        _ = -(eₜ * eₜ) * i₃ := by rw [i₃_mul_eₜ]; noncomm_ring
        _ = i₃ := by rw [eₜ_mul_eₜ]; noncomm_ring
    have hi₃_iₛₜ : i₃ * iₛₜ = eₜ := by
      calc i₃ * iₛₜ = (i₃ * eₜ) * i₃ := by rw [iₛₜ_def]; noncomm_ring
        _ = -eₜ * (i₃ * i₃) := by rw [i₃_mul_eₜ]; noncomm_ring
        _ = eₜ := by rw [i₃_mul_i₃]; noncomm_ring
    have hiₛₜ_i₃ : iₛₜ * i₃ = -eₜ := by rw [iₛₜ_def, mul_assoc, i₃_mul_i₃, mul_neg, mul_one]
    have hq_sq : q * q = (a₀ ^ 2 - aₜ ^ 2 - a₃ ^ 2 - a₄ ^ 2) • (1 : STA) +
        (2 * a₀ * aₜ) • eₜ + (2 * a₀ * a₃) • i₃ + (2 * a₀ * a₄) • iₛₜ := by
      rw [hq_exp]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        eₜ_mul_eₜ, i₃_mul_i₃, iₛₜ_mul_iₛₜ, i₃_mul_eₜ, heₜ_iₛₜ, hiₛₜ_eₜ, hi₃_iₛₜ, hiₛₜ_i₃]
      module
    have hu12_eq : u₁ * u₂ = (4 : ℝ) • (1 : STA) + (2 : ℝ) • e₁₂ + (2 : ℝ) • e₂₃ + e₁₃ := by
      dsimp only [u₁, u₂]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, he₁₂_mul_e₂₃]
      module
    have htr_e12_et : staTrace (e₁₂ * eₜ) = 0 := by
      rw [staTrace_mul_comm, e₁₂_def, ← mul_assoc]; exact staTrace_eₜ_mul_e₁_mul_e₂
    have htr_e23_et : staTrace (e₂₃ * eₜ) = 0 := by
      rw [staTrace_mul_comm, e₂₃_def, ← mul_assoc]; exact staTrace_eₜ_mul_e₂_mul_e₃
    have htr_prod : staTrace ((u₁ * u₂) * (q * q)) =
        4 * (a₀ ^ 2 - aₜ ^ 2 - a₃ ^ 2 - a₄ ^ 2) := by
      rw [hu12_eq, hq_sq]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        map_add, map_smul, smul_eq_mul, staTrace_one, staTrace_eₜ, staTrace_i₃, staTrace_iₛₜ,
        staTrace_e₁₂, staTrace_e₂₃, staTrace_e₁₃, htr_e12_et, htr_e23_et, staTrace_e₁₃_mul_eₜ,
        staTrace_e₁₂_mul_i₃, staTrace_e₂₃_mul_i₃, staTrace_e₁₃_mul_i₃,
        staTrace_e₁₂_mul_iₛₜ, staTrace_e₂₃_mul_iₛₜ, staTrace_e₁₃_mul_iₛₜ]
      ring
    have halg : 4 * (a₀ ^ 2 - aₜ ^ 2 - a₃ ^ 2 - a₄ ^ 2) =
        4 * (cp.re * cm.re - (cp.im ^ 2 + cm.im ^ 2) / 2) := by
      dsimp only [a₀, aₜ, a₃, a₄]; ring
    have hcp_pos : 0 < cp.re * cm.re - (cp.im ^ 2 + cm.im ^ 2) / 2 := by
      have hm1 : M₁ 0 0 / (2 * M₁ 0 1) = 1 / 2 := by simp [M₁]
      have hm2 : M₂ 0 0 / (2 * M₂ 0 1) = 1 / 4 := by simp [M₂]; norm_num
      have hb_eq : β₁ = (1 : ℂ) - Complex.I * ((1 / 2 : ℝ) : ℂ) := by simp [β₁, hm1]
      have hp_eq : β₂p = (1 : ℂ) + Complex.I * ((1 / 4 : ℝ) : ℂ) := by simp [β₂p, hm2]
      have hm_eq : β₂m = (1 : ℂ) - Complex.I * ((1 / 4 : ℝ) : ℂ) := by simp [β₂m, hm2]
      simpa only [cp, cm, hb_eq, hp_eq, hm_eq] using gaussSftCoeff_twosided_bounds
    have hpos_scal : 0 < cLam * c₀ ^ 2 := by
      have hsc : 0 < lcstScale (M₂ 0 1) := lcstScale_pos hb₂
      have hb1_pos : 0 < |M₁ 0 1| := abs_pos.mpr hb₁
      have hb2_pos : 0 < |M₂ 0 1| := abs_pos.mpr hb₂
      positivity
    intro h0
    have htr := congrArg staTrace h0
    rw [hprod_val, map_smul, smul_eq_mul, htr_prod, halg, map_zero] at htr
    nlinarith
  exact ⟨hb₁, hb₂, ha₁, ha₂, hnc12, hnc1e1, hf, hg, hfg, hconv, hthm, hne⟩

end Papers.arxiv_2405_10990
