module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Huang, Dong Ye, "On Sharp Anisotropic
   Hardy Inequalities", arXiv:2411.12322, https://arxiv.org/abs/2411.12322, DOI:
   https://doi.org/10.1093/imrn/rnaf110. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12322.AnisotropicCalculus
public import Papers.arxiv_2411_12322.Defs
public import Papers.arxiv_2411_12322.OptimalParameters

import PaperLib.MeasureTheory.Integral.CylindricalSpherical
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Sharp $L^2$ Anisotropic Hardy Inequalities and Two-Dimensional Anisotropic Leray Inequality

This module establishes the sharp $L^2$ anisotropic Hardy lower bounds of Xia Huang and Dong Ye,
*On sharp anisotropic Hardy inequalities* (`arXiv:2411.12322`, IMRN 2025, DOI
`10.1093/imrn/rnaf110`):

* `l2_hardy_weight_identity`: pointwise divergence quotient identity on `anisotropicOpen n k`
  expressing `-div(V ∇f) / f` for `V(x) = ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β)` and
  `f(x) = ‖projSub n k x‖ ^ θ * ‖x‖ ^ λ` in terms of `quadG1` and `quadH2`.
* `anisotropic_hardy_l2_general_open`, `anisotropic_hardy_l2_general`, and
  `anisotropic_hardy_l2_general_eLpNorm`: general-codimension $L^2$ anisotropic Hardy inequality
  with constant `sharpConstL2 n k α β` for `1 ≤ k < n` in integral and `eLpNorm` forms.
* `anisotropic_hardy_l2` and `anisotropic_hardy_l2_eLpNorm`: codimension-one $L^2$ anisotropic
  Hardy inequality (Theorem 1.1 lower bound) in integral and `eLpNorm` forms.
* `anisotropic_hardy_l2_neg_half`, `anisotropic_hardy_l2_three_neg_half`, and
  `anisotropic_hardy_l2_three_li_yan`: Remark 2.2 specializations (equations `\label{1.1}`, and
  `\label{0.1}`).
* `leray_div_identity` and `anisotropic_leray_disc_two`: Remark 2.3 pointwise divergence identity
  and two-dimensional anisotropic Leray inequality on the open unit disc
  `Metric.ball 0 1 ⊆ EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2411_12322

/-! ### 1. Pointwise Divergence Quotient Identity and General-$k$ $L^2$ Hardy Inequality -/

section GeneralL2Hardy

/-- Pointwise divergence quotient identity on `anisotropicOpen n k` (`k ≤ n`) for the $L^2$ weight
`V(x) = ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β)` and test weight
`f(x) = ‖projSub n k x‖ ^ θ * ‖x‖ ^ lam`. -/
theorem l2_hardy_weight_identity {n k : ℕ} (hk : k ≤ n) (α β θ lam : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ anisotropicOpen n k) :
    -euclideanDiv
        (fun y ↦ (‖projSub n k y‖ ^ (2 * α + 2) * ‖y‖ ^ (2 * β)) •
          gradient (fun z ↦ ‖projSub n k z‖ ^ θ * ‖z‖ ^ lam) y) x /
        (‖projSub n k x‖ ^ θ * ‖x‖ ^ lam) =
      quadG1 n k α β θ lam * (‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β)) +
        quadH2 n α β θ lam *
          (‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β - 2) * ‖projOrth n k x‖ ^ 2) := by
  have hs : 0 < ‖projSub n k x‖ := norm_pos_iff.mpr hx
  have hr : 0 < ‖x‖ := norm_pos_of_projSub_ne_zero hx
  let A₁ : ℝ := 2 * α + θ
  let B₁ : ℝ := 2 * β + lam
  let A₂ : ℝ := 2 * α + θ + 2
  let B₂ : ℝ := 2 * β + lam - 2
  let F₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ (‖projSub n k y‖ ^ A₁ * ‖y‖ ^ B₁) • projSub n k y
  let F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ (‖projSub n k y‖ ^ A₂ * ‖y‖ ^ B₂) • y
  have hev : (fun y ↦ (‖projSub n k y‖ ^ (2 * α + 2) * ‖y‖ ^ (2 * β)) •
      gradient (fun z ↦ ‖projSub n k z‖ ^ θ * ‖z‖ ^ lam) y) =ᶠ[𝓝 x]
      fun y ↦ θ • F₁ y + lam • F₂ y := by
    filter_upwards [(isOpen_anisotropicOpen n k).mem_nhds hx] with y hy
    have hys : 0 < ‖projSub n k y‖ := norm_pos_iff.mpr hy
    have hyr : 0 < ‖y‖ := norm_pos_of_projSub_ne_zero hy
    rw [(hasGradientAt_anisotropic_weight (A := θ) (B := lam) hy).gradient,
      smul_add, smul_smul, smul_smul]
    dsimp only [F₁, F₂]
    rw [smul_smul, smul_smul]
    congr 1
    · congr 1
      have h1 : ‖projSub n k y‖ ^ (2 * α + 2) * ‖projSub n k y‖ ^ (θ - 2) =
          ‖projSub n k y‖ ^ A₁ := by
        rw [← Real.rpow_add hys]; congr 1; dsimp only [A₁]; ring
      have h2 : ‖y‖ ^ (2 * β) * ‖y‖ ^ lam = ‖y‖ ^ B₁ := by
        rw [← Real.rpow_add hyr]
      calc ‖projSub n k y‖ ^ (2 * α + 2) * ‖y‖ ^ (2 * β) *
            (θ * ‖projSub n k y‖ ^ (θ - 2) * ‖y‖ ^ lam)
          = θ * ((‖projSub n k y‖ ^ (2 * α + 2) * ‖projSub n k y‖ ^ (θ - 2)) *
              (‖y‖ ^ (2 * β) * ‖y‖ ^ lam)) := by ring
        _ = θ * (‖projSub n k y‖ ^ A₁ * ‖y‖ ^ B₁) := by rw [h1, h2]
    · congr 1
      have h1 : ‖projSub n k y‖ ^ (2 * α + 2) * ‖projSub n k y‖ ^ θ =
          ‖projSub n k y‖ ^ A₂ := by
        rw [← Real.rpow_add hys]; congr 1; dsimp only [A₂]; ring
      have h2 : ‖y‖ ^ (2 * β) * ‖y‖ ^ (lam - 2) = ‖y‖ ^ B₂ := by
        rw [← Real.rpow_add hyr]; congr 1; dsimp only [B₂]; ring
      calc ‖projSub n k y‖ ^ (2 * α + 2) * ‖y‖ ^ (2 * β) *
            (lam * ‖projSub n k y‖ ^ θ * ‖y‖ ^ (lam - 2))
          = lam * ((‖projSub n k y‖ ^ (2 * α + 2) * ‖projSub n k y‖ ^ θ) *
              (‖y‖ ^ (2 * β) * ‖y‖ ^ (lam - 2))) := by ring
        _ = lam * (‖projSub n k y‖ ^ A₂ * ‖y‖ ^ B₂) := by rw [h1, h2]
  have hF₁_diff : DifferentiableAt ℝ (fun y ↦ θ • F₁ y) x :=
    ((hasGradientAt_anisotropic_weight (A := A₁) (B := B₁) hx).differentiableAt.smul
      (projSub n k).differentiableAt).const_smul θ
  have hF₂_diff : DifferentiableAt ℝ (fun y ↦ lam • F₂ y) x :=
    ((hasGradientAt_anisotropic_weight (A := A₂) (B := B₂) hx).differentiableAt.smul
      differentiableAt_id).const_smul lam
  rw [euclideanDiv_congr_of_eventuallyEq hev, euclideanDiv_add hF₁_diff hF₂_diff,
    euclideanDiv_const_smul, euclideanDiv_const_smul]
  dsimp only [F₁, F₂]
  rw [euclideanDiv_weight_projSub_smul hk A₁ B₁ hx, euclideanDiv_weight_id_smul A₂ B₂ hx]
  have hA₁_div : ‖projSub n k x‖ ^ A₁ = ‖projSub n k x‖ ^ (2 * α) * ‖projSub n k x‖ ^ θ := by
    rw [← Real.rpow_add hs]
  have hB₁_div : ‖x‖ ^ B₁ = ‖x‖ ^ (2 * β) * ‖x‖ ^ lam := by
    rw [← Real.rpow_add hr]
  have hA₁2_div : ‖projSub n k x‖ ^ (A₁ + 2) =
      ‖projSub n k x‖ ^ (2 * α) * ‖projSub n k x‖ ^ θ * ‖projSub n k x‖ ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add hs, ← Real.rpow_add hs]
  have hB₁2_div : ‖x‖ ^ (B₁ - 2) = ‖x‖ ^ (2 * β - 2) * ‖x‖ ^ lam := by
    rw [← Real.rpow_add hr]; congr 1; dsimp only [B₁]; ring
  have hA₂_eq : A₂ = A₁ + 2 := rfl
  have hB₂_eq : B₂ = B₁ - 2 := rfl
  have hf_ne : ‖projSub n k x‖ ^ θ * ‖x‖ ^ lam ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hs θ).ne' (Real.rpow_pos_of_pos hr lam).ne'
  have hpyth : ‖projSub n k x‖ ^ 2 = ‖x‖ ^ 2 - ‖projOrth n k x‖ ^ 2 := by
    linarith [norm_sq_eq_projSub_sq_add_projOrth_sq n k x]
  have hr2 : ‖x‖ ^ (2 * β - 2) * ‖x‖ ^ 2 = ‖x‖ ^ (2 * β) := by
    rw [← Real.rpow_two, ← Real.rpow_add hr]; congr 1; ring
  rw [hA₂_eq, hB₂_eq, hA₁_div, hB₁_div, hA₁2_div, hB₁2_div, quadG1_def, quadH_def, quadH2_def]
  rw [div_eq_iff hf_ne]
  have hr2' : ‖x‖ ^ (2 * β - 2) * ‖projSub n k x‖ ^ 2 =
      ‖x‖ ^ (2 * β) - ‖x‖ ^ (2 * β - 2) * ‖projOrth n k x‖ ^ 2 := by
    rw [hpyth]; linarith [hr2]
  dsimp only [A₁, B₁]
  linear_combination
    -(lam * (n + 2 * α + 2 * β + 2 * θ + lam) + 2 * β * θ) *
      ‖projSub n k x‖ ^ (2 * α) * (‖projSub n k x‖ ^ θ * ‖x‖ ^ lam) * hr2'

/-- General-codimension $L^2$ anisotropic Hardy inequality on the open complement
`anisotropicOpen n k` (`k ≤ n`) for compactly supported `C¹` functions vanishing near
`{projSub n k x = 0}`. -/
theorem anisotropic_hardy_l2_general_open {n k : ℕ} (hk : k ≤ n) (α β : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u)
    (hsub : tsupport u ⊆ anisotropicOpen n k) :
    sharpConstL2 n k α β *
        ∫ x, ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * u x ^ 2 ≤
      ∫ x, ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) * ‖gradient u x‖ ^ 2 := by
  obtain ⟨θ, lam, hH2, hG1⟩ := exists_theta_lambda_eq_sharpConstL2 (n := n) (k := k) (α := α)
    (β := β) hk
  let V : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β)
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖projSub n k x‖ ^ θ * ‖x‖ ^ lam
  have hV_cd : ContDiffOn ℝ 1 V (anisotropicOpen n k) :=
    (contDiffOn_norm_projSub_rpow n k (2 * α + 2)).mul
      (contDiffOn_norm_rpow_anisotropic n k (2 * β))
  have hV_nn : ∀ x ∈ anisotropicOpen n k, 0 ≤ V x := fun x _ ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hf_cd : ContDiffOn ℝ 2 f (anisotropicOpen n k) :=
    (contDiffOn_norm_projSub_rpow n k θ).mul (contDiffOn_norm_rpow_anisotropic n k lam)
  have hf_pos : ∀ x ∈ anisotropicOpen n k, 0 < f x := fun x hx ↦
    mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) θ)
      (Real.rpow_pos_of_pos (norm_pos_of_projSub_ne_zero hx) lam)
  have hineq := setIntegral_mul_norm_gradient_sq_ge_quotient (μ := volume)
    (isOpen_anisotropicOpen n k) hV_cd hV_nn hf_cd hf_pos hu hsupp hsub
  have hlhs_eq :
      -(∫ x in anisotropicOpen n k,
          (euclideanDiv (fun y ↦ V y • gradient f y) x / f x) * u x ^ 2) =
        sharpConstL2 n k α β *
          ∫ x in anisotropicOpen n k, ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * u x ^ 2 := by
    rw [← integral_neg, ← integral_const_mul]
    refine setIntegral_congr_fun (isOpen_anisotropicOpen n k).measurableSet fun x hx ↦ ?_
    have hid := l2_hardy_weight_identity hk α β θ lam hx
    rw [hH2, hG1, zero_mul, add_zero] at hid
    calc -((euclideanDiv (fun y ↦ V y • gradient f y) x / f x) * u x ^ 2)
        = (-euclideanDiv (fun y ↦ V y • gradient f y) x / f x) * u x ^ 2 := by ring
      _ = sharpConstL2 n k α β * (‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β)) * u x ^ 2 := by
          rw [hid]
      _ = sharpConstL2 n k α β * (‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * u x ^ 2) := by
          ring
  rw [hlhs_eq] at hineq
  have hset1 :
      ∫ x in anisotropicOpen n k, ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * u x ^ 2 =
        ∫ x, ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * u x ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsub h)
      simp [hu0]
  have hset2 :
      ∫ x in anisotropicOpen n k, V x * ‖gradient u x‖ ^ 2 =
        ∫ x, ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) * ‖gradient u x‖ ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have hgu0 : gradient u x = 0 := TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (hsub h)
      simp [V, hgu0]
  rwa [hset1, hset2] at hineq

/-- General-codimension $L^2$ anisotropic Hardy inequality on `EuclideanSpace ℝ (Fin n)` for
`1 ≤ k < n`, `0 < k + 2 * α`, and `-n < 2 * (α + β)`. -/
theorem anisotropic_hardy_l2_general {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {α β : ℝ}
    (hα : 0 < (k : ℝ) + 2 * α) (hαβ : -(n : ℝ) < 2 * (α + β))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    sharpConstL2 n k α β *
        ∫ x, ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * u x ^ 2 ≤
      ∫ x, ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) * ‖gradient u x‖ ^ 2 := by
  have hext := anisotropic_hardy_extend_to_all hk1 hkn (p := 2) (α := α) (β := β)
    (C := sharpConstL2 n k α β) (by norm_num) hα hαβ
    (fun v hv hv_supp hv_sub ↦ by
      have h := anisotropic_hardy_l2_general_open hkn.le α β hv hv_supp hv_sub
      have h1 : ∀ x : EuclideanSpace ℝ (Fin n),
          ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * |v x| ^ (2 : ℝ) =
            ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * v x ^ 2 := fun x ↦ by
        rw [Real.rpow_two, sq_abs]
      have h2 : ∀ x : EuclideanSpace ℝ (Fin n),
          ‖projSub n k x‖ ^ (2 * (α + 1)) * ‖x‖ ^ (2 * β) * ‖gradient v x‖ ^ (2 : ℝ) =
            ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) * ‖gradient v x‖ ^ 2 := fun x ↦ by
        rw [Real.rpow_two, show (2 : ℝ) * (α + 1) = 2 * α + 2 by ring]
      simpa only [h1, h2] using h)
    hu hsupp
  have h1 : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * |u x| ^ (2 : ℝ) =
        ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * u x ^ 2 := fun x ↦ by
    rw [Real.rpow_two, sq_abs]
  have h2 : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖projSub n k x‖ ^ (2 * (α + 1)) * ‖x‖ ^ (2 * β) * ‖gradient u x‖ ^ (2 : ℝ) =
        ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) * ‖gradient u x‖ ^ 2 := fun x ↦ by
    rw [Real.rpow_two, show (2 : ℝ) * (α + 1) = 2 * α + 2 by ring]
  simpa only [h1, h2] using hext

/-- Equivalent `eLpNorm` form of `anisotropic_hardy_l2_general` at `p = 2`:
`√(sharpConstL2 n k α β) * ‖|x|^β |y|^α u‖_{L²} ≤ ‖|x|^β |y|^{α+1} ∇u‖_{L²}`. -/
theorem anisotropic_hardy_l2_general_eLpNorm {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {α β : ℝ}
    (hα : 0 < (k : ℝ) + 2 * α) (hαβ : -(n : ℝ) < 2 * (α + β))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    ENNReal.ofReal (Real.sqrt (sharpConstL2 n k α β)) *
        eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖x‖ ^ β * ‖projSub n k x‖ ^ α * u x) 2 volume ≤
      eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦
        (‖x‖ ^ β * ‖projSub n k x‖ ^ (α + 1)) • gradient u x) 2 volume := by
  have hC_nn : 0 ≤ sharpConstL2 n k α β := (sharpConstL2_pos hkn.le hα hαβ).le
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ β * ‖projSub n k x‖ ^ α * u x
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ (‖x‖ ^ β * ‖projSub n k x‖ ^ (α + 1)) • gradient u x
  have hf_norm : ∀ x, ‖f x‖ ^ (2 : ℝ) = ‖projSub n k x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * u x ^ 2 :=
    fun x ↦ by
      dsimp only [f]
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
        show (‖x‖ ^ β) ^ 2 = ‖x‖ ^ (2 * β) by
          rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), mul_comm],
        show (‖projSub n k x‖ ^ α) ^ 2 = ‖projSub n k x‖ ^ (2 * α) by
          rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), mul_comm]]
      ring
  have hg_norm : ∀ x, ‖g x‖ ^ (2 : ℝ) =
      ‖projSub n k x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) * ‖gradient u x‖ ^ 2 := fun x ↦ by
    dsimp only [g]
    rw [Real.rpow_two, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)), mul_pow, mul_pow,
      show (‖x‖ ^ β) ^ 2 = ‖x‖ ^ (2 * β) by
        rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), mul_comm],
      show (‖projSub n k x‖ ^ (α + 1)) ^ 2 = ‖projSub n k x‖ ^ (2 * α + 2) by
        rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring]
    ring
  have hf_meas : AEStronglyMeasurable f volume :=
    (((continuous_norm.measurable.pow_const β).mul
      ((continuous_norm.comp (projSub n k).continuous).measurable.pow_const α)).mul
      hu.continuous.measurable).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g volume :=
    (((continuous_norm.measurable.pow_const β).mul
      ((continuous_norm.comp (projSub n k).continuous).measurable.pow_const (α + 1))).smul
      (hu.continuous_gradient one_ne_zero).measurable).aestronglyMeasurable
  have hf_int : Integrable (fun x ↦ ‖f x‖ ^ (2 : ℝ)) volume := by
    simp_rw [hf_norm]
    exact integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn (by linarith) (by linarith)
      (hu.continuous.pow 2) (hsupp.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num))
  have hg_int : Integrable (fun x ↦ ‖g x‖ ^ (2 : ℝ)) volume := by
    simp_rw [hg_norm]
    exact integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn (by linarith) (by linarith)
      ((hu.continuous_gradient one_ne_zero).norm.pow 2)
      (hsupp.mono_of_forall_gradient fun _ _ hgu ↦ by simp [hgu])
  have hiff := eLpNorm_le_iff_integral_rpow_le (μ := volume) (p := 2)
    (C := sharpConstL2 n k α β) two_pos hC_nn hf_meas hg_meas hf_int hg_int
  have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  rw [h2, ← Real.sqrt_eq_rpow] at hiff
  refine hiff.mpr ?_
  simp_rw [hf_norm, hg_norm]
  exact anisotropic_hardy_l2_general hk1 hkn hα hαβ hu hsupp

/-- Codimension-one $L^2$ anisotropic Hardy inequality: for `2 ≤ n`, `1 - n < 2 * α`, and
`-n < 2 * (α + β)`,
`sharpConstL2Prime n α β * ∫ |x'|^{2α} |x|^{2β} u² ≤ ∫ |x'|^{2α+2} |x|^{2β} |∇u|²`. -/
theorem anisotropic_hardy_l2 {n : ℕ} (hn : 2 ≤ n) {α β : ℝ}
    (hα : 1 - (n : ℝ) < 2 * α) (hαβ : -(n : ℝ) < 2 * (α + β))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    sharpConstL2Prime n α β *
        ∫ x, ‖projPrime n x‖ ^ (2 * α) * ‖x‖ ^ (2 * β) * u x ^ 2 ≤
      ∫ x, ‖projPrime n x‖ ^ (2 * α + 2) * ‖x‖ ^ (2 * β) * ‖gradient u x‖ ^ 2 := by
  have hk1 : 1 ≤ n - 1 := by omega
  have hkn : n - 1 < n := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [← sharpConstL2_sub_one_eq hn α β, projPrime_def]
  exact anisotropic_hardy_l2_general hk1 hkn (by linarith) hαβ hu hsupp

/-- Equivalent `eLpNorm` form of `anisotropic_hardy_l2` at `p = 2`:
`√(sharpConstL2Prime n α β) * ‖|x|^β |x'|^α u‖_{L²} ≤ ‖|x|^β |x'|^{α+1} ∇u‖_{L²}`. -/
theorem anisotropic_hardy_l2_eLpNorm {n : ℕ} (hn : 2 ≤ n) {α β : ℝ}
    (hα : 1 - (n : ℝ) < 2 * α) (hαβ : -(n : ℝ) < 2 * (α + β))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    ENNReal.ofReal (Real.sqrt (sharpConstL2Prime n α β)) *
        eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖x‖ ^ β * ‖projPrime n x‖ ^ α * u x) 2 volume ≤
      eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦
        (‖x‖ ^ β * ‖projPrime n x‖ ^ (α + 1)) • gradient u x) 2 volume := by
  have hk1 : 1 ≤ n - 1 := by omega
  have hkn : n - 1 < n := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [← sharpConstL2_sub_one_eq hn α β, projPrime_def]
  exact anisotropic_hardy_l2_general_eLpNorm hk1 hkn (by linarith) hαβ hu hsupp

end GeneralL2Hardy

/-! ### 2. Remark 2.2 Specializations (`α = β = -1/2` and Li–Yan Estimates) -/

section Remark22

/-- Explicit $L^2$ anisotropic Hardy inequality for `3 ≤ n` and `α = β = -1 / 2`:
`(((n : ℝ) ^ 2 - 6 * n + 6) / 4 + √(2 * n - 3) / 2) * ∫ u² / (|x'| |x|) ≤ ∫ (|x'|/|x|) |∇u|²`. -/
theorem anisotropic_hardy_l2_neg_half {n : ℕ} (hn : 3 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    (((n : ℝ) ^ 2 - 6 * n + 6) / 4 + Real.sqrt (2 * n - 3) / 2) *
        ∫ x, u x ^ 2 / (‖projPrime n x‖ * ‖x‖) ≤
      ∫ x, (‖projPrime n x‖ / ‖x‖) * ‖gradient u x‖ ^ 2 := by
  have hn2 : 2 ≤ n := by omega
  have hnR : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have h := anisotropic_hardy_l2 hn2 (α := -1 / 2) (β := -1 / 2) (by linarith) (by linarith)
    hu hsupp
  rw [sharpConstL2Prime_neg_half hn] at h
  have h1 : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖projPrime n x‖ ^ (2 * (-1 / 2 : ℝ)) * ‖x‖ ^ (2 * (-1 / 2 : ℝ)) * u x ^ 2 =
        u x ^ 2 / (‖projPrime n x‖ * ‖x‖) := fun x ↦ by
    have hm1 : (2 : ℝ) * (-1 / 2) = -1 := by norm_num
    rw [hm1, Real.rpow_neg_one, Real.rpow_neg_one, div_eq_mul_inv, mul_inv]
    ring
  have h2 : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖projPrime n x‖ ^ (2 * (-1 / 2 : ℝ) + 2) * ‖x‖ ^ (2 * (-1 / 2 : ℝ)) * ‖gradient u x‖ ^ 2 =
        (‖projPrime n x‖ / ‖x‖) * ‖gradient u x‖ ^ 2 := fun x ↦ by
    have hm1 : (2 : ℝ) * (-1 / 2) = -1 := by norm_num
    have hp1 : (2 : ℝ) * (-1 / 2) + 2 = 1 := by norm_num
    rw [hp1, hm1, Real.rpow_one, Real.rpow_neg_one, div_eq_mul_inv]
  simpa only [h1, h2] using h

/-- Explicit $L^2$ anisotropic Hardy inequality at `n = 3` and `α = β = -1 / 2` with sharp constant
`(2 * √3 - 3) / 4`. -/
theorem anisotropic_hardy_l2_three_neg_half
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    ((2 * Real.sqrt 3 - 3) / 4) * ∫ x, u x ^ 2 / (‖projPrime 3 x‖ * ‖x‖) ≤
      ∫ x, (‖projPrime 3 x‖ / ‖x‖) * ‖gradient u x‖ ^ 2 := by
  have h := anisotropic_hardy_l2_neg_half (le_refl 3) hu hsupp
  convert h using 2
  norm_num
  ring

/-- Three-dimensional Li–Yan inequality with explicit constant `(2 * √3 - 3) / 4`: since
`‖projPrime 3 x‖ ≤ ‖x‖`, `anisotropic_hardy_l2_three_neg_half` implies
`((2 * √3 - 3) / 4) * ∫ u² / (|x'| |x|) ≤ ∫ |∇u|²`. -/
theorem anisotropic_hardy_l2_three_li_yan
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    ((2 * Real.sqrt 3 - 3) / 4) * ∫ x, u x ^ 2 / (‖projPrime 3 x‖ * ‖x‖) ≤
      ∫ x, ‖gradient u x‖ ^ 2 := by
  refine (anisotropic_hardy_l2_three_neg_half hu hsupp).trans ?_
  have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (‖projPrime 3 x‖ / ‖x‖) * ‖gradient u x‖ ^ 2) := by
    have h := integrable_anisotropic_weight_mul_of_hasCompactSupport (n := 3) (k := 2)
      (by omega) (by omega) (a := 1) (b := -1) (by norm_num) (by norm_num)
      ((hu.continuous_gradient one_ne_zero).norm.pow 2)
      (hsupp.mono_of_forall_gradient fun _ _ hgu ↦ by simp [hgu])
    refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.pow_apply]
    rw [projPrime_def, show (3 - 1 : ℕ) = 2 by rfl, Real.rpow_one, Real.rpow_neg_one,
      div_eq_mul_inv]
  have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖gradient u x‖ ^ 2) :=
    ((hu.continuous_gradient one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
      (hsupp.mono_of_forall_gradient fun _ _ hgu ↦ by simp [hgu])
  refine integral_mono hint1 hint2 fun x ↦ ?_
  have hle : ‖projPrime 3 x‖ / ‖x‖ ≤ 1 := by
    by_cases hx : x = 0
    · simp [hx]
    · exact (div_le_one (norm_pos_iff.mpr hx)).mpr (norm_projSub_le 3 2 x)
  calc (‖projPrime 3 x‖ / ‖x‖) * ‖gradient u x‖ ^ 2
      ≤ 1 * ‖gradient u x‖ ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    _ = ‖gradient u x‖ ^ 2 := one_mul _

end Remark22

/-! ### 3. Remark 2.3: Two-Dimensional Anisotropic Leray Inequality on the Unit Disc -/

section Remark23

/-- On `EuclideanSpace ℝ (Fin 2)`, `‖projSub 2 1 x‖ = |x 0|`. -/
private lemma norm_projSub_two_one (x : EuclideanSpace ℝ (Fin 2)) :
    ‖projSub 2 1 x‖ = |x 0| := by
  have hsq : ‖projSub 2 1 x‖ ^ 2 = |x 0| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, sq_abs]
    simp [projSub_apply]
  nlinarith [norm_nonneg (projSub 2 1 x), abs_nonneg (x 0)]

/-- Smooth regularized weight `s_ε(x) = √((x 0)² + ε²)` on `EuclideanSpace ℝ (Fin 2)`. -/
private def lerayRegS (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt ((x 0) ^ 2 + ε ^ 2)

/-- Gradient of `y ↦ y 0` on `EuclideanSpace ℝ (Fin 2)`. -/
private lemma hasGradientAt_coord_zero (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hclm :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := x)
  refine hclm.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

/-- Gradient of `lerayRegS ε` on `EuclideanSpace ℝ (Fin 2)` for `0 < ε`. -/
private lemma hasGradientAt_lerayRegS {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (lerayRegS ε)
      ((x 0 / lerayRegS ε x) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := by
  have hpos : 0 < (x 0) ^ 2 + ε ^ 2 := by positivity
  have hproj := hasGradientAt_coord_zero x
  have hsq : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2 + ε ^ 2)
      ((2 * x 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := by
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ε ^ 2) (2 * x 0) (x 0) := by
      simpa using (hasDerivAt_pow 2 (x 0)).add_const (ε ^ 2)
    simpa [Function.comp_def] using
      hd.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) hproj
  have hcomp := (Real.hasDerivAt_sqrt hpos.ne').comp_hasGradientAt
    (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2 + ε ^ 2) hsq
  rw [Function.comp_def] at hcomp
  change HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt ((y 0) ^ 2 + ε ^ 2)) _ x
  convert hcomp using 1
  rw [smul_smul, lerayRegS]
  congr 1
  have hs_ne : Real.sqrt ((x 0) ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hs_ne]

/-- Gradient of `y ↦ |y 0|` at `x : EuclideanSpace ℝ (Fin 2)` with `x 0 ≠ 0`. -/
private lemma hasGradientAt_abs_coord_zero {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x 0 ≠ 0) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ |y 0|)
      ((x 0 / |x 0|) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := by
  have hproj := hasGradientAt_coord_zero x
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  rcases lt_or_gt_of_ne hx0 with hlt | hgt
  · have hev : (fun y : EuclideanSpace ℝ (Fin 2) ↦ |y 0|) =ᶠ[𝓝 x] fun y ↦ -(y 0) := by
      filter_upwards [(isOpen_Iio.preimage hcont).mem_nhds hlt] with y hy
      exact abs_of_neg hy
    have hneg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 0))
        ((-1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := by
      simpa [Function.comp_def] using
        (hasDerivAt_neg (x 0)).comp_hasGradientAt
          (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) hproj
    rw [hasGradientAt_iff_hasFDerivAt] at hneg ⊢
    have hdiv : x 0 / |x 0| = -1 := by
      rw [abs_of_neg hlt, div_neg, div_self hx0]
    rw [hdiv]
    exact hneg.congr_of_eventuallyEq hev
  · have hev : (fun y : EuclideanSpace ℝ (Fin 2) ↦ |y 0|) =ᶠ[𝓝 x] fun y ↦ y 0 := by
      filter_upwards [(isOpen_Ioi.preimage hcont).mem_nhds hgt] with y hy
      exact abs_of_pos hy
    rw [hasGradientAt_iff_hasFDerivAt] at hproj ⊢
    have hdiv : x 0 / |x 0| = 1 := by
      rw [abs_of_pos hgt, div_self hx0]
    rw [hdiv, one_smul]
    exact hproj.congr_of_eventuallyEq hev

/-- Shared divergence quotient calculation for any positive `C¹` weight `S` satisfying
`∇S(x) = (x 0 / S x) • e₀` and `f(x) = √(-Real.log ‖x‖)` on `Metric.ball 0 1 \ {0}`. -/
private lemma leray_div_identity_aux {S : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0})
    (hSx : 0 < S x)
    (hSgrad : HasGradientAt S
      ((x 0 / S x) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x) :
    -euclideanDiv
        (fun y ↦ (S y / ‖y‖) •
          gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (-Real.log ‖z‖)) y) x /
        Real.sqrt (-Real.log ‖x‖) =
      S x / (4 * ‖x‖ ^ 3 * (Real.log ‖x‖) ^ 2) -
        (S x ^ 2 - (x 0) ^ 2) / (2 * S x * ‖x‖ ^ 3 * (-Real.log ‖x‖)) := by
  have hΩ_open : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0}) :=
    Metric.isOpen_ball.sdiff isClosed_singleton
  have hx0 : x ≠ 0 := hx.2
  have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hnx_lt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
  have hlog_neg : Real.log ‖x‖ < 0 := Real.log_neg hnx_pos hnx_lt
  have hmlog_pos : 0 < -Real.log ‖x‖ := neg_pos.mpr hlog_neg
  have hfx_pos : 0 < Real.sqrt (-Real.log ‖x‖) := Real.sqrt_pos.mpr hmlog_pos
  let g : ℝ → ℝ := fun r ↦ -(2 * r ^ 3 * Real.sqrt (-Real.log r))⁻¹
  have hg_deriv : HasDerivAt g
      ((3 / 2) * (‖x‖ ^ 4 * Real.sqrt (-Real.log ‖x‖))⁻¹ -
        (1 / 4) * (‖x‖ ^ 4 * (-Real.log ‖x‖) * Real.sqrt (-Real.log ‖x‖))⁻¹) ‖x‖ := by
    have hlog_d : HasDerivAt (fun r : ℝ ↦ -Real.log r) (-‖x‖⁻¹) ‖x‖ :=
      (Real.hasDerivAt_log hnx_pos.ne').neg
    have hsqrt_d : HasDerivAt (fun r : ℝ ↦ Real.sqrt (-Real.log r))
        (-(2 * ‖x‖ * Real.sqrt (-Real.log ‖x‖))⁻¹) ‖x‖ := by
      have hc := (Real.hasDerivAt_sqrt hmlog_pos.ne').comp ‖x‖ hlog_d
      rw [Function.comp_def] at hc
      convert hc using 1
      field_simp [hnx_pos.ne', hfx_pos.ne']
    have hpow_d : HasDerivAt (fun r : ℝ ↦ 2 * r ^ 3) (6 * ‖x‖ ^ 2) ‖x‖ := by
      have h3 := (hasDerivAt_pow 3 ‖x‖).const_mul (2 : ℝ)
      convert h3 using 1
      ring
    have hden_d : HasDerivAt (fun r : ℝ ↦ 2 * r ^ 3 * Real.sqrt (-Real.log r))
        (6 * ‖x‖ ^ 2 * Real.sqrt (-Real.log ‖x‖) +
          2 * ‖x‖ ^ 3 * (-(2 * ‖x‖ * Real.sqrt (-Real.log ‖x‖))⁻¹)) ‖x‖ :=
      hpow_d.mul hsqrt_d
    have hden_ne : 2 * ‖x‖ ^ 3 * Real.sqrt (-Real.log ‖x‖) ≠ 0 := by positivity
    have hinv_d := (hden_d.inv hden_ne).neg
    convert hinv_d using 1
    have hsq : Real.sqrt (-Real.log ‖x‖) ^ 2 = -Real.log ‖x‖ := Real.sq_sqrt hmlog_pos.le
    field_simp [hnx_pos.ne', hfx_pos.ne', hmlog_pos.ne', hlog_neg.ne]
    nlinarith [hsq]
  have hgrad_f : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0},
      gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (-Real.log ‖z‖)) y =
        (-(2 * ‖y‖ ^ 2 * Real.sqrt (-Real.log ‖y‖))⁻¹) • y := fun y hy ↦ by
    have hy0 : y ≠ 0 := hy.2
    have hny_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hny_lt : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy.1
    have hmlog_y : 0 < -Real.log ‖y‖ := neg_pos.mpr (Real.log_neg hny_pos hny_lt)
    have hfy_pos : 0 < Real.sqrt (-Real.log ‖y‖) := Real.sqrt_pos.mpr hmlog_y
    have hnorm_g : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) (‖y‖⁻¹ • y) y := by
      have h1 := hasGradientAt_norm_rpow (b := 1) hy0
      simpa only [Real.rpow_one, one_mul, show (1 : ℝ) - 2 = -1 by norm_num,
        Real.rpow_neg_one] using h1
    have hlog_dy : HasDerivAt (fun r : ℝ ↦ -Real.log r) (-‖y‖⁻¹) ‖y‖ :=
      (Real.hasDerivAt_log hny_pos.ne').neg
    have hsqrt_d : HasDerivAt (fun r : ℝ ↦ Real.sqrt (-Real.log r))
        (-(2 * ‖y‖ * Real.sqrt (-Real.log ‖y‖))⁻¹) ‖y‖ := by
      have hc := (Real.hasDerivAt_sqrt hmlog_y.ne').comp ‖y‖ hlog_dy
      rw [Function.comp_def] at hc
      convert hc using 1
      field_simp [hny_pos.ne', hfy_pos.ne']
    have hcomp := hsqrt_d.comp_hasGradientAt
      (g := fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) hnorm_g
    rw [Function.comp_def] at hcomp
    rw [hcomp.gradient, smul_smul]
    congr 1
    field_simp [hny_pos.ne', hfy_pos.ne']
  have hev : (fun y ↦ (S y / ‖y‖) •
      gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (-Real.log ‖z‖)) y) =ᶠ[𝓝 x]
      fun y ↦ (S y * g ‖y‖) • id y := by
    filter_upwards [hΩ_open.mem_nhds hx] with y hy
    have hny_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy.2
    have hny_lt : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy.1
    have hfy_pos : 0 < Real.sqrt (-Real.log ‖y‖) :=
      Real.sqrt_pos.mpr (neg_pos.mpr (Real.log_neg hny_pos hny_lt))
    rw [hgrad_f y hy, smul_smul, id_eq]
    congr 1
    dsimp only [g]
    field_simp [hny_pos.ne', hfy_pos.ne']
  have hg_grad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ g ‖y‖)
      (((3 / 2) * (‖x‖ ^ 4 * Real.sqrt (-Real.log ‖x‖))⁻¹ -
        (1 / 4) * (‖x‖ ^ 4 * (-Real.log ‖x‖) * Real.sqrt (-Real.log ‖x‖))⁻¹) •
        (‖x‖⁻¹ • x)) x := by
    have hnorm_g : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) (‖x‖⁻¹ • x) x := by
      have h1 := hasGradientAt_norm_rpow (b := 1) hx0
      simpa only [Real.rpow_one, one_mul, show (1 : ℝ) - 2 = -1 by norm_num,
        Real.rpow_neg_one] using h1
    exact hg_deriv.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) hnorm_g
  have hprod_grad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ S y * g ‖y‖)
      ((g ‖x‖) • ((x 0 / S x) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (S x) •
          (((3 / 2) * (‖x‖ ^ 4 * Real.sqrt (-Real.log ‖x‖))⁻¹ -
            (1 / 4) * (‖x‖ ^ 4 * (-Real.log ‖x‖) * Real.sqrt (-Real.log ‖x‖))⁻¹) •
            (‖x‖⁻¹ • x))) x := by
    have h1 := hSgrad.hasFDerivAt
    have h2 := hg_grad.hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (h1.mul h2).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left]
    ring
  rw [euclideanDiv_congr_of_eventuallyEq hev,
    euclideanDiv_smul_fun hprod_grad.differentiableAt differentiableAt_id,
    hprod_grad.gradient,
    show euclideanDiv (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = (2 : ℝ) by
      rw [euclideanDiv_id_eq_finrank, finrank_euclideanSpace_fin]; norm_num,
    id_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul,
    real_inner_self_eq_norm_sq]
  dsimp only [g]
  have hf_sq : Real.sqrt (-Real.log ‖x‖) ^ 2 = -Real.log ‖x‖ := Real.sq_sqrt hmlog_pos.le
  field_simp [hSx.ne', hnx_pos.ne', hfx_pos.ne', hmlog_pos.ne', hlog_neg.ne]
  rw [hf_sq]
  ring

/-- Pointwise anisotropic Leray divergence identity on the punctured unit disc away from
`{x 0 = 0}`: the weight `V(x) = |x 0| / ‖x‖` and `f(x) = √(-Real.log ‖x‖)` satisfy
`-div(V ∇f) / f = |x 0| / (4 * ‖x‖ ^ 3 * (Real.log ‖x‖) ^ 2)`. -/
theorem leray_div_identity {x : EuclideanSpace ℝ (Fin 2)} (hx1 : ‖x‖ < 1) (hx0 : x 0 ≠ 0) :
    -euclideanDiv
        (fun y ↦ (|y 0| / ‖y‖) •
          gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (-Real.log ‖z‖)) y) x /
        Real.sqrt (-Real.log ‖x‖) =
      |x 0| / (4 * ‖x‖ ^ 3 * (Real.log ‖x‖) ^ 2) := by
  have hx_ne : x ≠ 0 := fun h ↦ hx0 (by simp [h])
  have hx_mem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0} :=
    ⟨by simpa [Metric.mem_ball, dist_zero_right] using hx1, hx_ne⟩
  have h := leray_div_identity_aux (S := fun y ↦ |y 0|) hx_mem (abs_pos.mpr hx0)
    (hasGradientAt_abs_coord_zero hx0)
  rw [sq_abs, sub_self, zero_div, sub_zero] at h
  exact h

/-- Exact divergence quotient identity for the regularized Leray weight
`V_ε(x) = lerayRegS ε x / ‖x‖` and `f(x) = √(-Real.log ‖x‖)` on `Metric.ball 0 1 \ {0}`. -/
private lemma leray_reg_div_identity {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0}) :
    -euclideanDiv
        (fun y ↦ (lerayRegS ε y / ‖y‖) •
          gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (-Real.log ‖z‖)) y) x /
        Real.sqrt (-Real.log ‖x‖) =
      lerayRegS ε x / (4 * ‖x‖ ^ 3 * (Real.log ‖x‖) ^ 2) -
        ε ^ 2 / (2 * lerayRegS ε x * ‖x‖ ^ 3 * (-Real.log ‖x‖)) := by
  have hsx_pos : 0 < lerayRegS ε x := Real.sqrt_pos.mpr (by positivity)
  have h := leray_div_identity_aux (S := lerayRegS ε) hx hsx_pos (hasGradientAt_lerayRegS hε x)
  have hs_sq : lerayRegS ε x ^ 2 - (x 0) ^ 2 = ε ^ 2 := by
    rw [lerayRegS, Real.sq_sqrt (by positivity)]; ring
  rwa [hs_sq] at h

/-- Anisotropic Leray inequality on the punctured unit disc `Metric.ball 0 1 \ {0}`, obtained by
sending `ε → 0⁺` in the regularized Leray quotient inequality. -/
private lemma anisotropic_leray_disc_two_punctured {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u)
    (hsub : tsupport u ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0}) :
    (1 / 4 : ℝ) *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (|x 0| / (‖x‖ ^ 3 * (Real.log ‖x‖) ^ 2)) * u x ^ 2 ≤
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (|x 0| / ‖x‖) * ‖gradient u x‖ ^ 2 := by
  let Ω₀ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1 \ {0}
  have hΩ_open : IsOpen Ω₀ := Metric.isOpen_ball.sdiff isClosed_singleton
  have hΩ_ae : (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume] Metric.ball 0 1 :=
    sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (measure_singleton 0))
  rw [← setIntegral_congr_set hΩ_ae, ← setIntegral_congr_set hΩ_ae]
  have hf_cd : ContDiffOn ℝ 2
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (-Real.log ‖z‖)) Ω₀ := by
    have hnorm : ContDiffOn ℝ 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) Ω₀ :=
      contDiffOn_id.norm ℝ fun z hz ↦ hz.2
    have hlog : ContDiffOn ℝ 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦ -Real.log ‖z‖) Ω₀ :=
      (hnorm.log fun z hz ↦ norm_ne_zero_iff.mpr hz.2).neg
    exact hlog.sqrt fun z hz ↦ by
      have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
      have hlt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz.1
      exact (neg_pos.mpr (Real.log_neg hnz hlt)).ne'
  have hf_pos : ∀ x ∈ Ω₀, 0 < Real.sqrt (-Real.log ‖x‖) := fun x hx ↦
    Real.sqrt_pos.mpr (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hx.2)
      (by simpa [Metric.mem_ball, dist_zero_right] using hx.1)))
  have hcont_to_int : ∀ {F : EuclideanSpace ℝ (Fin 2) → ℝ}, ContinuousOn F Ω₀ →
      HasCompactSupport F → tsupport F ⊆ Ω₀ → IntegrableOn F Ω₀ := by
    intro F hF hFs hFsub
    have hFc : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ by
      by_cases hx : x ∈ Ω₀
      · exact hF.continuousAt (hΩ_open.mem_nhds hx)
      · exact continuousAt_const.congr
          (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hFsub h)).symm
    exact (hFc.integrable_of_hasCompactSupport hFs).integrableOn
  have hsupp_sub_u : ∀ {G : EuclideanSpace ℝ (Fin 2) → ℝ}, (∀ x, u x = 0 → G x = 0) →
      HasCompactSupport G ∧ tsupport G ⊆ Ω₀ := by
    intro G hG
    refine ⟨hsupp.mono' fun x hx ↦ by_contra fun h ↦
      hx (hG x (image_eq_zero_of_notMem_tsupport h)), ?_⟩
    refine (closure_mono (s := Function.support G) (t := Function.support u) fun x hx ↦ ?_).trans
      hsub
    exact mt (hG x) (Function.mem_support.mp hx)
  have hsupp_sub_gu : ∀ {G : EuclideanSpace ℝ (Fin 2) → ℝ},
      (∀ x, gradient u x = 0 → G x = 0) → HasCompactSupport G ∧ tsupport G ⊆ Ω₀ := by
    intro G hG
    refine ⟨hsupp.mono_of_forall_gradient fun x _ hgx ↦ hG x hgx, ?_⟩
    refine (closure_minimal (s := Function.support G) (fun x hx ↦ by_contra fun hu' ↦
      Function.mem_support.mp hx (hG x (TauCeti.gradient_of_notMem_tsupport hu')))
      (isClosed_tsupport u)).trans hsub
  have hnorm_c : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) Ω₀ :=
    continuous_norm.continuousOn
  have hlog_c : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖x‖) Ω₀ :=
    hnorm_c.log fun x hx ↦ norm_ne_zero_iff.mpr hx.2
  have hcoord_c : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0|) Ω₀ :=
    ((EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.abs).continuousOn
  have hint_lhs : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (|x 0| / (4 * ‖x‖ ^ 3 * (Real.log ‖x‖) ^ 2)) * u x ^ 2) Ω₀ := by
    obtain ⟨hs, hts⟩ := hsupp_sub_u (G := fun x ↦
      (|x 0| / (4 * ‖x‖ ^ 3 * (Real.log ‖x‖) ^ 2)) * u x ^ 2) fun x hx ↦ by simp [hx]
    refine hcont_to_int ?_ hs hts
    refine (hcoord_c.div ((continuousOn_const.mul (hnorm_c.pow 3)).mul (hlog_c.pow 2))
      fun x hx ↦ ?_).mul (hu.continuous.pow 2).continuousOn
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
    have hlt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
    exact mul_ne_zero (by positivity : (0 : ℝ) < 4 * ‖x‖ ^ 3).ne'
      (pow_ne_zero 2 (Real.log_neg hnx hlt).ne)
  have hint_err1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      u x ^ 2 / (2 * ‖x‖ ^ 3 * (-Real.log ‖x‖))) Ω₀ := by
    obtain ⟨hs, hts⟩ := hsupp_sub_u (G := fun x ↦
      u x ^ 2 / (2 * ‖x‖ ^ 3 * (-Real.log ‖x‖))) fun x hx ↦ by simp [hx]
    refine hcont_to_int ?_ hs hts
    refine (hu.continuous.pow 2).continuousOn.div
      ((continuousOn_const.mul (hnorm_c.pow 3)).mul hlog_c.neg) fun x hx ↦ ?_
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
    have hlt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
    exact mul_ne_zero (by positivity : (0 : ℝ) < 2 * ‖x‖ ^ 3).ne'
      (neg_pos.mpr (Real.log_neg hnx hlt)).ne'
  have hint_rhs : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (|x 0| / ‖x‖) * ‖gradient u x‖ ^ 2) Ω₀ := by
    obtain ⟨hs, hts⟩ := hsupp_sub_gu (G := fun x ↦
      (|x 0| / ‖x‖) * ‖gradient u x‖ ^ 2) fun x hx ↦ by simp [hx]
    exact hcont_to_int ((hcoord_c.div hnorm_c fun x hx ↦ norm_ne_zero_iff.mpr hx.2).mul
      ((hu.continuous_gradient one_ne_zero).norm.pow 2).continuousOn) hs hts
  have hint_err2 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖gradient u x‖ ^ 2 / ‖x‖) Ω₀ := by
    obtain ⟨hs, hts⟩ := hsupp_sub_gu (G := fun x ↦ ‖gradient u x‖ ^ 2 / ‖x‖) fun x hx ↦ by simp [hx]
    exact hcont_to_int ((((hu.continuous_gradient one_ne_zero).norm.pow 2).continuousOn).div
      hnorm_c fun x hx ↦ norm_ne_zero_iff.mpr hx.2) hs hts
  set E₁ : ℝ := ∫ x in Ω₀, u x ^ 2 / (2 * ‖x‖ ^ 3 * (-Real.log ‖x‖))
  set E₂ : ℝ := ∫ x in Ω₀, ‖gradient u x‖ ^ 2 / ‖x‖
  have hE1_nn : 0 ≤ E₁ := setIntegral_nonneg hΩ_open.measurableSet fun x hx ↦ by
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
    have hlt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
    have hml : 0 < -Real.log ‖x‖ := neg_pos.mpr (Real.log_neg hnx hlt)
    positivity
  have hE2_nn : 0 ≤ E₂ := setIntegral_nonneg hΩ_open.measurableSet fun _ _ ↦ by positivity
  have hfor_eps : ∀ ε > 0,
      (1 / 4 : ℝ) * ∫ x in Ω₀, (|x 0| / (‖x‖ ^ 3 * (Real.log ‖x‖) ^ 2)) * u x ^ 2 ≤
        (∫ x in Ω₀, (|x 0| / ‖x‖) * ‖gradient u x‖ ^ 2) + ε * (E₁ + E₂) := fun ε hε ↦ by
    have hS_cd : ContDiffOn ℝ 1 (lerayRegS ε) Ω₀ := by
      have hp : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2 + ε ^ 2) :=
        ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.pow 2).add
          contDiff_const
      exact (hp.sqrt fun y ↦ by positivity).contDiffOn
    have hV_cd : ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ lerayRegS ε y / ‖y‖) Ω₀ :=
      hS_cd.div (contDiffOn_id.norm ℝ fun y hy ↦ hy.2) fun y hy ↦ norm_ne_zero_iff.mpr hy.2
    have hV_nn : ∀ x ∈ Ω₀, 0 ≤ lerayRegS ε x / ‖x‖ := fun x _ ↦
      div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have hq := setIntegral_mul_norm_gradient_sq_ge_quotient (μ := volume)
      hΩ_open hV_cd hV_nn hf_cd hf_pos hu hsupp hsub
    rw [← integral_neg] at hq
    have hlhs_rew :
        ∫ x in Ω₀, -((euclideanDiv (fun y ↦ (lerayRegS ε y / ‖y‖) •
          gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (-Real.log ‖z‖)) y) x /
            Real.sqrt (-Real.log ‖x‖)) * u x ^ 2) =
        ∫ x in Ω₀, (lerayRegS ε x / (4 * ‖x‖ ^ 3 * (Real.log ‖x‖) ^ 2) -
          ε ^ 2 / (2 * lerayRegS ε x * ‖x‖ ^ 3 * (-Real.log ‖x‖))) * u x ^ 2 := by
      refine setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ ?_
      rw [← leray_reg_div_identity hε hx]
      ring
    rw [hlhs_rew] at hq
    have hint_qlhs : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (lerayRegS ε x / (4 * ‖x‖ ^ 3 * (Real.log ‖x‖) ^ 2) -
          ε ^ 2 / (2 * lerayRegS ε x * ‖x‖ ^ 3 * (-Real.log ‖x‖))) * u x ^ 2) Ω₀ := by
      obtain ⟨hs, hts⟩ := hsupp_sub_u (G := fun x ↦
        (lerayRegS ε x / (4 * ‖x‖ ^ 3 * (Real.log ‖x‖) ^ 2) -
          ε ^ 2 / (2 * lerayRegS ε x * ‖x‖ ^ 3 * (-Real.log ‖x‖))) * u x ^ 2)
        fun x hx ↦ by simp [hx]
      refine hcont_to_int ?_ hs hts
      refine ((hS_cd.continuousOn.div
        ((continuousOn_const.mul (hnorm_c.pow 3)).mul (hlog_c.pow 2)) fun x hx ↦ ?_).sub
        (continuousOn_const.div
          (((continuousOn_const.mul hS_cd.continuousOn).mul (hnorm_c.pow 3)).mul hlog_c.neg)
          fun x hx ↦ ?_)).mul (hu.continuous.pow 2).continuousOn
      · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
        have hlt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
        exact mul_ne_zero (by positivity : (0 : ℝ) < 4 * ‖x‖ ^ 3).ne'
          (pow_ne_zero 2 (Real.log_neg hnx hlt).ne)
      · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
        have hlt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
        have hSpos : 0 < lerayRegS ε x := Real.sqrt_pos.mpr (by positivity)
        have hml : 0 < -Real.log ‖x‖ := neg_pos.mpr (Real.log_neg hnx hlt)
        exact (by positivity : (0 : ℝ) < 2 * lerayRegS ε x * ‖x‖ ^ 3 * (-Real.log ‖x‖)).ne'
    have hint_qrhs : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (lerayRegS ε x / ‖x‖) * ‖gradient u x‖ ^ 2) Ω₀ := by
      obtain ⟨hs, hts⟩ := hsupp_sub_gu (G := fun x ↦
        (lerayRegS ε x / ‖x‖) * ‖gradient u x‖ ^ 2) fun x hx ↦ by simp [hx]
      exact hcont_to_int (hV_cd.continuousOn.mul
        ((hu.continuous_gradient one_ne_zero).norm.pow 2).continuousOn) hs hts
    have hlow : (∫ x in Ω₀, (|x 0| / (4 * ‖x‖ ^ 3 * (Real.log ‖x‖) ^ 2)) * u x ^ 2) - ε * E₁ ≤
        ∫ x in Ω₀, (lerayRegS ε x / (4 * ‖x‖ ^ 3 * (Real.log ‖x‖) ^ 2) -
          ε ^ 2 / (2 * lerayRegS ε x * ‖x‖ ^ 3 * (-Real.log ‖x‖))) * u x ^ 2 := by
      rw [show ε * E₁ = ∫ x in Ω₀, ε * (u x ^ 2 / (2 * ‖x‖ ^ 3 * (-Real.log ‖x‖))) from
        (integral_const_mul ε _).symm, ← integral_sub hint_lhs (hint_err1.const_mul ε)]
      refine setIntegral_mono_on (hint_lhs.sub (hint_err1.const_mul ε)) hint_qlhs
        hΩ_open.measurableSet fun x hx ↦ ?_
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
      have hlt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
      have hml : 0 < -Real.log ‖x‖ := neg_pos.mpr (Real.log_neg hnx hlt)
      have hS_ge_abs : |x 0| ≤ lerayRegS ε x := by
        rw [lerayRegS, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      have hS_ge_eps : ε ≤ lerayRegS ε x := by
        calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
          _ ≤ lerayRegS ε x := Real.sqrt_le_sqrt (by linarith [sq_nonneg (x 0)])
      have h1 : (|x 0| / (4 * ‖x‖ ^ 3 * (Real.log ‖x‖) ^ 2)) * u x ^ 2 ≤
          (lerayRegS ε x / (4 * ‖x‖ ^ 3 * (Real.log ‖x‖) ^ 2)) * u x ^ 2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hS_ge_abs (by positivity))
          (sq_nonneg _)
      have h2 : (ε ^ 2 / (2 * lerayRegS ε x * ‖x‖ ^ 3 * (-Real.log ‖x‖))) * u x ^ 2 ≤
          ε * (u x ^ 2 / (2 * ‖x‖ ^ 3 * (-Real.log ‖x‖))) := by
        have hfrac : ε ^ 2 / lerayRegS ε x ≤ ε := by
          rw [div_le_iff₀ (lt_of_lt_of_le hε hS_ge_eps)]
          nlinarith
        calc (ε ^ 2 / (2 * lerayRegS ε x * ‖x‖ ^ 3 * (-Real.log ‖x‖))) * u x ^ 2
            = (ε ^ 2 / lerayRegS ε x) * (u x ^ 2 / (2 * ‖x‖ ^ 3 * (-Real.log ‖x‖))) := by ring
          _ ≤ ε * (u x ^ 2 / (2 * ‖x‖ ^ 3 * (-Real.log ‖x‖))) :=
              mul_le_mul_of_nonneg_right hfrac (by positivity)
      linarith
    have hhigh : (∫ x in Ω₀, (lerayRegS ε x / ‖x‖) * ‖gradient u x‖ ^ 2) ≤
        (∫ x in Ω₀, (|x 0| / ‖x‖) * ‖gradient u x‖ ^ 2) + ε * E₂ := by
      rw [show ε * E₂ = ∫ x in Ω₀, ε * (‖gradient u x‖ ^ 2 / ‖x‖) from
        (integral_const_mul ε _).symm, ← integral_add hint_rhs (hint_err2.const_mul ε)]
      refine setIntegral_mono_on hint_qrhs (hint_rhs.add (hint_err2.const_mul ε))
        hΩ_open.measurableSet fun x hx ↦ ?_
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
      have hS_le : lerayRegS ε x ≤ |x 0| + ε := by
        rw [lerayRegS]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        nlinarith [sq_abs (x 0), abs_nonneg (x 0), hε]
      calc (lerayRegS ε x / ‖x‖) * ‖gradient u x‖ ^ 2
          ≤ ((|x 0| + ε) / ‖x‖) * ‖gradient u x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hS_le hnx.le) (sq_nonneg _)
        _ = (|x 0| / ‖x‖) * ‖gradient u x‖ ^ 2 + ε * (‖gradient u x‖ ^ 2 / ‖x‖) := by ring
    have hfour : (1 / 4 : ℝ) * ∫ x in Ω₀, (|x 0| / (‖x‖ ^ 3 * (Real.log ‖x‖) ^ 2)) * u x ^ 2 =
        ∫ x in Ω₀, (|x 0| / (4 * ‖x‖ ^ 3 * (Real.log ‖x‖) ^ 2)) * u x ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ ?_
      ring
    linarith
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hE_pos : 0 < E₁ + E₂ + 1 := by linarith
  have hε_pos : 0 < η / (E₁ + E₂ + 1) := div_pos hη hE_pos
  have hstep := hfor_eps (η / (E₁ + E₂ + 1)) hε_pos
  have hmul : η / (E₁ + E₂ + 1) * (E₁ + E₂) ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hE_pos]
    nlinarith
  linarith

/-- Integrability of `r ↦ (r * (Real.log r) ^ 2)⁻¹` on `Ioo 0 R` for `0 < R < 1`. -/
private lemma integrableOn_inv_mul_log_sq_Ioo {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    IntegrableOn (fun r : ℝ ↦ (r * (Real.log r) ^ 2)⁻¹) (Ioo 0 R) := by
  have hIoc : IntegrableOn (fun r : ℝ ↦ (r * (Real.log r) ^ 2)⁻¹) (Ioc 0 R) := by
    let a : ℕ → ℝ := fun n ↦ R / ((n : ℝ) + 2)
    have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ div_pos hR0 (by positivity)
    have ha_lt : ∀ n : ℕ, a n < R := fun n ↦
      (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr (by nlinarith)
    have ha_tendsto : Tendsto a atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcont : ∀ n : ℕ, ContinuousOn (fun r : ℝ ↦ (r * (Real.log r) ^ 2)⁻¹) (Icc (a n) R) :=
      fun n ↦ ContinuousOn.inv₀
        (continuousOn_id.mul ((continuousOn_id.log fun r (hr : r ∈ Icc (a n) R) ↦
          (lt_of_lt_of_le (ha_pos n) hr.1).ne').pow 2))
        fun r hr ↦ by
          have hr0 : 0 < r := lt_of_lt_of_le (ha_pos n) hr.1
          have hr1 : r < 1 := lt_of_le_of_lt hr.2 hR1
          exact mul_ne_zero hr0.ne' (pow_ne_zero 2 (Real.log_neg hr0 hr1).ne)
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := (-Real.log R)⁻¹)
      (fun n ↦ (hcont n |>.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
      ha_tendsto (Filter.Eventually.of_forall fun n ↦ ?_)
    have hderiv : ∀ r ∈ uIcc (a n) R,
        HasDerivAt (fun t : ℝ ↦ -(Real.log t)⁻¹) ((r * (Real.log r) ^ 2)⁻¹) r := fun r hr ↦ by
      rw [uIcc_of_le (ha_lt n).le] at hr
      have hr0 : 0 < r := lt_of_lt_of_le (ha_pos n) hr.1
      have hr1 : r < 1 := lt_of_le_of_lt hr.2 hR1
      have hlog_ne : Real.log r ≠ 0 := (Real.log_neg hr0 hr1).ne
      have hd := ((Real.hasDerivAt_log hr0.ne').inv hlog_ne).neg
      convert hd using 1
      field_simp [hr0.ne', hlog_ne]
    have hnorm_eq : ∫ r in Ioc (a n) R, ‖(r * (Real.log r) ^ 2)⁻¹‖ =
        ∫ r in (a n)..R, (r * (Real.log r) ^ 2)⁻¹ := by
      rw [intervalIntegral.integral_of_le (ha_lt n).le]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hr0 : 0 < r := lt_trans (ha_pos n) hr.1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hnorm_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hcont n).intervalIntegrable_of_Icc (ha_lt n).le)]
    have hneg_a : 0 < (-Real.log (a n))⁻¹ :=
      inv_pos.mpr (neg_pos.mpr (Real.log_neg (ha_pos n) (lt_trans (ha_lt n) hR1)))
    have halg : -(Real.log R)⁻¹ - -(Real.log (a n))⁻¹ =
        (-Real.log R)⁻¹ - (-Real.log (a n))⁻¹ := by
      rw [inv_neg, inv_neg]
    linarith
  exact hIoc.mono_set Ioo_subset_Ioc_self

/-- Logarithmic radial cutoff `ψ_δ(x) = dyadicCutoff (log ‖x‖ / log δ)` vanishing on
`closedBall 0 (δ ^ 2)` and identically `1` on `{δ ≤ ‖x‖}` for `δ ∈ (0, 1 / 2)`. -/
private def lerayLogCutoff (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x = 0 then 0 else Real.dyadicCutoff (Real.log ‖x‖ / Real.log δ)

/-- Smoothness of `lerayLogCutoff δ` for `0 < δ < 1 / 2`. -/
private lemma contDiff_lerayLogCutoff {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ContDiff ℝ 1 (lerayLogCutoff δ) := by
  have hlogδ : Real.log δ < 0 := Real.log_neg hδ0 (by linarith)
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hlt : ‖x‖ < δ ^ 2
  · have hev : lerayLogCutoff δ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_Iio.preimage continuous_norm).mem_nhds hlt] with y hy
      by_cases hy0 : y = 0
      · simp [lerayLogCutoff, hy0]
      · simp only [lerayLogCutoff, hy0, ↓reduceIte]
        have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have hlog_le : Real.log ‖y‖ ≤ 2 * Real.log δ := by
          calc Real.log ‖y‖ ≤ Real.log (δ ^ 2) := Real.log_le_log hny hy.out.le
            _ = 2 * Real.log δ := by rw [Real.log_pow]; norm_num
        have h2le : 2 ≤ Real.log ‖y‖ / Real.log δ := (le_div_iff_of_neg hlogδ).mpr hlog_le
        exact Real.dyadicCutoff_eq_zero_of_le h2le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hx0 : x ≠ 0 := by
      intro h0
      simp only [h0, norm_zero] at hlt
      exact hlt (by positivity)
    have hev : lerayLogCutoff δ =ᶠ[𝓝 x]
        fun y ↦ Real.dyadicCutoff (Real.log ‖y‖ / Real.log δ) := by
      filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
      simp [lerayLogCutoff, hy]
    have hcd : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Real.dyadicCutoff (Real.log ‖y‖ / Real.log δ)) x :=
      (Real.contDiff_dyadicCutoff (n := 1)).contDiffAt.comp x
        (((contDiffAt_id.norm ℝ hx0).log (norm_ne_zero_iff.mpr hx0)).div_const (Real.log δ))
    exact hcd.congr_of_eventuallyEq hev

/-- Two-dimensional anisotropic Leray inequality on the open unit disc
`Metric.ball 0 1 ⊆ EuclideanSpace ℝ (Fin 2)` with sharp constant `1 / 4`. -/
theorem anisotropic_leray_disc_two {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u)
    (hball : tsupport u ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (1 / 4 : ℝ) *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (|x 0| / (‖x‖ ^ 3 * (Real.log ‖x‖) ^ 2)) * u x ^ 2 ≤
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (|x 0| / ‖x‖) * ‖gradient u x‖ ^ 2 := by
  -- Find R ∈ (0, 1) with tsupport u ⊆ Metric.ball 0 R
  have hR_ex : ∃ R : ℝ, 0 < R ∧ R < 1 ∧ tsupport u ⊆ Metric.ball 0 R := by
    by_cases hempty : (tsupport u).Nonempty
    · obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
        hsupp.exists_isMaxOn hempty continuous_norm.continuousOn
      have hx₀_lt : ‖x₀‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hball hx₀_mem
      refine ⟨(‖x₀‖ + 1) / 2, by linarith [norm_nonneg x₀], by linarith, fun x hx ↦ ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hle : ‖x‖ ≤ ‖x₀‖ := hx₀_max hx
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact ⟨1 / 2, by norm_num, by norm_num, by simp [hempty]⟩
  obtain ⟨R, hR0, hR1, hRsub⟩ := hR_ex
  obtain ⟨U₀, hU₀⟩ := hsupp.exists_bound_of_continuous hu.continuous
  obtain ⟨G₀, hG₀⟩ := (hsupp.mono_of_forall_gradient fun _ _ h ↦ h).exists_bound_of_continuous
    (hu.continuous_gradient one_ne_zero)
  set U : ℝ := max 0 U₀
  set G : ℝ := max 0 G₀
  have hU_nn : 0 ≤ U := le_max_left _ _
  have hG_nn : 0 ≤ G := le_max_left _ _
  have hU_bd : ∀ x, |u x| ≤ U := fun x ↦
    (Real.norm_eq_abs _).symm.trans_le ((hU₀ x).trans (le_max_right _ _))
  have hG_bd : ∀ x, ‖gradient u x‖ ≤ G := fun x ↦ (hG₀ x).trans (le_max_right _ _)
  -- Step 1: Integrability of the LHS integrand on Metric.ball 0 1
  have hdom_ball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (‖x‖ ^ 2 * (Real.log ‖x‖) ^ 2)⁻¹) (Metric.ball 0 R) := by
    have hset : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R =ᵐ[volume]
        {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ∈ Ioo (0 : ℝ) R} := by
      have heq : {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ∈ Ioo (0 : ℝ) R} =
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ {0} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_sdiff, Metric.mem_ball, dist_zero_right,
          Set.mem_singleton_iff, norm_pos_iff]
        tauto
      rw [heq]
      exact (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right
        (measure_singleton 0))).symm
    rw [integrableOn_congr_set_ae hset]
    have hmeas : Measurable (Function.uncurry fun (_ r : ℝ) ↦ (r ^ 2 * (Real.log r) ^ 2)⁻¹) :=
      ((measurable_snd.pow_const 2).mul
        ((Real.measurable_log.comp measurable_snd).pow_const 2)).inv
    rw [integrableOn_anisotropic_spherical_iff (n := 2) (k := 1) (by omega) (by omega)
      measurableSet_Ioo hmeas]
    have hinter : Ioi (0 : ℝ) ∩ Ioo 0 R = Ioo 0 R := Set.inter_eq_right.mpr fun _ h ↦ h.1
    rw [hinter]
    have hprod : IntegrableOn (fun q : ℝ × ℝ ↦ (q.1 * (Real.log q.1) ^ 2)⁻¹ * (1 : ℝ))
        (Ioo 0 R ×ˢ Ioo 0 (Real.pi / 2)) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (integrableOn_inv_mul_log_sq_Ioo hR0 hR1).mul_prod
        (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    refine hprod.congr_fun (fun q hq ↦ ?_) (measurableSet_Ioo.prod measurableSet_Ioo)
    have hr0 : 0 < q.1 := hq.1.1
    simp only [Nat.reduceSub, pow_one, pow_zero, mul_one]
    field_simp [hr0.ne']
  have hlhs_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (|x 0| / (‖x‖ ^ 3 * (Real.log ‖x‖) ^ 2)) * u x ^ 2) (Metric.ball 0 1) := by
    have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (|x 0| / (‖x‖ ^ 3 * (Real.log ‖x‖) ^ 2)) * u x ^ 2) (volume.restrict (Metric.ball 0 1)) :=
      ((((EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.abs.measurable.div
          ((continuous_norm.measurable.pow_const 3).mul
            ((Real.measurable_log.comp continuous_norm.measurable).pow_const 2))).mul
        (hu.continuous.pow 2).measurable)).aestronglyMeasurable
    have hdom : IntegrableOn ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
        (fun x ↦ U ^ 2 * (‖x‖ ^ 2 * (Real.log ‖x‖) ^ 2)⁻¹)) (Metric.ball 0 1) := by
      have h1 : Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
          (fun x ↦ U ^ 2 * (‖x‖ ^ 2 * (Real.log ‖x‖) ^ 2)⁻¹)) :=
        (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
          (hdom_ball.const_mul (U ^ 2))
      exact h1.integrableOn
    refine hdom.mono' hmeas
      (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun x _ ↦ ?_)
    by_cases hxR : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R
    · rw [Set.indicator_of_mem hxR, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hle_x : |x 0| ≤ ‖x‖ := by
          rw [← norm_projSub_two_one]; exact norm_projSub_le 2 1 x
        have hu2 : u x ^ 2 ≤ U ^ 2 := by
          rw [← sq_abs (u x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hU_bd x) 2
        calc (|x 0| / (‖x‖ ^ 3 * (Real.log ‖x‖) ^ 2)) * u x ^ 2
            ≤ (‖x‖ / (‖x‖ ^ 3 * (Real.log ‖x‖) ^ 2)) * U ^ 2 :=
              mul_le_mul (div_le_div_of_nonneg_right hle_x (by positivity)) hu2 (sq_nonneg _)
                (by positivity)
          _ = U ^ 2 * (‖x‖ ^ 2 * (Real.log ‖x‖) ^ 2)⁻¹ := by
              field_simp [hnx.ne']
    · have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxR (hRsub h)
      rw [Set.indicator_of_notMem hxR, hu0]; simp
  -- Step 2: Cutoff limit δ → 0⁺
  obtain ⟨M, hM0, hM⟩ := Real.exists_abs_deriv_dyadicCutoff_le
  have hgrad_cut : ∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 → ∀ x : EuclideanSpace ℝ (Fin 2),
      (‖x‖ < δ ^ 2 ∨ δ < ‖x‖ → gradient (lerayLogCutoff δ) x = 0) ∧
      (x ≠ 0 → ‖gradient (lerayLogCutoff δ) x‖ ≤ M / (|Real.log δ| * ‖x‖)) := by
    intro δ hδ0 hδ1 x
    have hlogδ : Real.log δ < 0 := Real.log_neg hδ0 (by linarith)
    constructor
    · rintro (hlt | hgt)
      · have hev : lerayLogCutoff δ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isOpen_Iio.preimage continuous_norm).mem_nhds hlt] with y hy
          by_cases hy0 : y = 0
          · simp [lerayLogCutoff, hy0]
          · simp only [lerayLogCutoff, hy0, ↓reduceIte]
            have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
            have hlog_le : Real.log ‖y‖ ≤ 2 * Real.log δ := by
              calc Real.log ‖y‖ ≤ Real.log (δ ^ 2) := Real.log_le_log hny hy.out.le
                _ = 2 * Real.log δ := by rw [Real.log_pow]; norm_num
            exact Real.dyadicCutoff_eq_zero_of_le ((le_div_iff_of_neg hlogδ).mpr hlog_le)
        rw [gradient, hev.fderiv_eq]; simp
      · have hev : lerayLogCutoff δ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
          filter_upwards [(isOpen_Ioi.preimage continuous_norm).mem_nhds hgt] with y hy
          have hy0 : y ≠ 0 := norm_pos_iff.mp (lt_trans hδ0 hy)
          simp only [lerayLogCutoff, hy0, ↓reduceIte]
          have hlog_ge : Real.log δ ≤ Real.log ‖y‖ := Real.log_le_log hδ0 hy.out.le
          exact Real.dyadicCutoff_eq_one_of_le ((div_le_one_of_neg hlogδ).mpr hlog_ge)
        rw [gradient, hev.fderiv_eq]; simp
    · intro hx0
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hev : lerayLogCutoff δ =ᶠ[𝓝 x]
          fun y ↦ Real.dyadicCutoff (Real.log ‖y‖ / Real.log δ) := by
        filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
        simp [lerayLogCutoff, hy]
      have hnorm_g : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
        have h1 := hasGradientAt_norm_rpow (b := 1) hx0
        simpa only [Real.rpow_one, one_mul, show (1 : ℝ) - 2 = -1 by norm_num,
          Real.rpow_neg_one] using h1
      have houter : HasDerivAt (fun r : ℝ ↦ Real.dyadicCutoff (Real.log r / Real.log δ))
          (deriv Real.dyadicCutoff (Real.log ‖x‖ / Real.log δ) * (‖x‖ * Real.log δ)⁻¹) ‖x‖ := by
        have hd1 : HasDerivAt (fun r : ℝ ↦ Real.log r / Real.log δ)
            (‖x‖ * Real.log δ)⁻¹ ‖x‖ := by
          have h := (Real.hasDerivAt_log hnx.ne').div_const (Real.log δ)
          convert h using 1; rw [mul_inv, div_eq_mul_inv]
        exact (((Real.contDiff_dyadicCutoff (n := 1)).differentiable one_ne_zero _).hasDerivAt).comp
          ‖x‖ hd1
      have hcomp := houter.comp_hasGradientAt
        (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) hnorm_g
      rw [Function.comp_def] at hcomp
      rw [gradient, hev.fderiv_eq, ← gradient, hcomp.gradient, smul_smul, norm_smul,
        Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_mul, abs_inv, abs_of_pos hnx]
      calc |deriv Real.dyadicCutoff (Real.log ‖x‖ / Real.log δ)| *
            (‖x‖ * |Real.log δ|)⁻¹ * ‖x‖⁻¹ * ‖x‖
          = |deriv Real.dyadicCutoff (Real.log ‖x‖ / Real.log δ)| / (|Real.log δ| * ‖x‖) := by
            field_simp [hnx.ne', (abs_pos.mpr hlogδ.ne).ne']
        _ ≤ M / (|Real.log δ| * ‖x‖) :=
            div_le_div_of_nonneg_right (hM _) (by positivity)
  -- LHS converges by DCT as δ → 0⁺
  have hlhs_lim : Tendsto
      (fun δ : ℝ ↦ (1 / 4 : ℝ) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (|x 0| / (‖x‖ ^ 3 * (Real.log ‖x‖) ^ 2)) * (u x * lerayLogCutoff δ x) ^ 2)
      (𝓝[>] 0)
      (𝓝 ((1 / 4 : ℝ) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (|x 0| / (‖x‖ ^ 3 * (Real.log ‖x‖) ^ 2)) * u x ^ 2)) := by
    refine Tendsto.const_mul (1 / 4 : ℝ) ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ (|x 0| / (‖x‖ ^ 3 * (Real.log ‖x‖) ^ 2)) * u x ^ 2) ?_ ?_ hlhs_int ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
      have hcut_c : Continuous (lerayLogCutoff δ) :=
        (contDiff_lerayLogCutoff hδ.1 hδ.2).continuous
      exact ((((EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.abs.measurable.div
          ((continuous_norm.measurable.pow_const 3).mul
            ((Real.measurable_log.comp continuous_norm.measurable).pow_const 2))).mul
        ((hu.continuous.mul hcut_c).pow 2).measurable)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ _
      refine Filter.Eventually.of_forall fun x ↦ ?_
      have hcut_nn : 0 ≤ lerayLogCutoff δ x := by
        unfold lerayLogCutoff
        split_ifs
        · exact le_rfl
        · exact Real.dyadicCutoff_nonneg _
      have hcut_le : lerayLogCutoff δ x ≤ 1 := by
        unfold lerayLogCutoff
        split_ifs
        · exact zero_le_one
        · exact Real.dyadicCutoff_le_one _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsq1 : lerayLogCutoff δ x ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (u x)]
    · have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume.restrict (Metric.ball 0 1), x ≠ 0 :=
        ae_restrict_of_ae (by rw [ae_iff]; simp)
      filter_upwards [hae] with x hx0
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_min hnx (by norm_num : (0 : ℝ) < 1 / 2))] with δ hδ
      have hδ1 : δ < 1 / 2 := lt_of_lt_of_le hδ.2 (min_le_right _ _)
      have hδx : δ < ‖x‖ := lt_of_lt_of_le hδ.2 (min_le_left _ _)
      have hlogδ : Real.log δ < 0 := Real.log_neg hδ.1 (by linarith)
      have hcut1 : lerayLogCutoff δ x = 1 := by
        simp only [lerayLogCutoff, hx0, ↓reduceIte]
        exact Real.dyadicCutoff_eq_one_of_le
          ((div_le_one_of_neg hlogδ).mpr (Real.log_le_log hδ.1 hδx.le))
      rw [hcut1, mul_one]
  -- RHS upper bound tending to ∫_{B²} (|x 0| / ‖x‖) ‖∇u x‖² as δ → 0⁺
  set ω2 : ℝ := TauCeti.roundSphereVolume 0 * TauCeti.roundSphereVolume 0 * (Real.pi / 2)
  have hω2_pos : 0 < ω2 := by
    have := TauCeti.roundSphereVolume_pos 0
    have := Real.pi_pos
    positivity
  let rhsErr : ℝ → ℝ := fun δ ↦
    2 * G ^ 2 * ω2 * (δ ^ 2 / 2) + 2 * U ^ 2 * M ^ 2 * ω2 / |Real.log δ|
  have hrhs_err_lim : Tendsto rhsErr (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ ↦ 2 * G ^ 2 * ω2 * (δ ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) := by
      have h0 := (((continuous_id.pow 2).div_const 2).const_mul (2 * G ^ 2 * ω2)).continuousAt
        (x := (0 : ℝ))
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun δ : ℝ ↦ 2 * U ^ 2 * M ^ 2 * ω2 / |Real.log δ|) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    simpa using h1.add h2
  have hrhs_lim : Tendsto
      (fun δ : ℝ ↦ (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (|x 0| / ‖x‖) * ‖gradient u x‖ ^ 2) + rhsErr δ)
      (𝓝[>] 0)
      (𝓝 (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (|x 0| / ‖x‖) * ‖gradient u x‖ ^ 2)) := by
    simpa using tendsto_const_nhds.add hrhs_err_lim
  refine le_of_tendsto_of_tendsto hlhs_lim hrhs_lim ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ < 1 / 2 := hδ.2
  have hlogδ : Real.log δ < 0 := Real.log_neg hδ0 (by linarith)
  have hcut_cd : ContDiff ℝ 1 (lerayLogCutoff δ) := contDiff_lerayLogCutoff hδ0 hδ1
  have hsub_δ : tsupport (fun x ↦ u x * lerayLogCutoff δ x) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0} := by
    refine subset_sdiff.mpr
      ⟨(tsupport_mul_subset_left (f := u) (g := lerayLogCutoff δ)).trans hball, ?_⟩
    rw [disjoint_singleton_right]
    intro h0mem
    have hsub_cl : Function.support (fun x ↦ u x * lerayLogCutoff δ x) ⊆
        {x : EuclideanSpace ℝ (Fin 2) | δ ^ 2 ≤ ‖x‖} := fun x hx ↦ by
      by_contra hlt
      simp only [Set.mem_ofPred_eq, not_le] at hlt
      apply hx
      have hcut0 : lerayLogCutoff δ x = 0 := by
        by_cases hx0 : x = 0
        · simp [lerayLogCutoff, hx0]
        · simp only [lerayLogCutoff, hx0, ↓reduceIte]
          have hlog_le : Real.log ‖x‖ ≤ 2 * Real.log δ := by
            calc Real.log ‖x‖ ≤ Real.log (δ ^ 2) := Real.log_le_log (norm_pos_iff.mpr hx0) hlt.le
              _ = 2 * Real.log δ := by rw [Real.log_pow]; norm_num
          exact Real.dyadicCutoff_eq_zero_of_le ((le_div_iff_of_neg hlogδ).mpr hlog_le)
      simp [hcut0]
    have hmem_cl : (0 : EuclideanSpace ℝ (Fin 2)) ∈ {x | δ ^ 2 ≤ ‖x‖} :=
      closure_minimal hsub_cl (isClosed_Ici.preimage continuous_norm) h0mem
    simp only [Set.mem_ofPred_eq, norm_zero] at hmem_cl
    linarith [sq_pos_of_pos hδ0]
  have hpunc := anisotropic_leray_disc_two_punctured (hu.mul hcut_cd) hsupp.mul_right hsub_δ
  refine hpunc.trans ?_
  -- Bound ∫_{B²} (|x 0| / ‖x‖) ‖∇(u * ψ_δ) x‖² ≤ ∫_{B²} (|x 0| / ‖x‖) ‖∇u x‖² + rhsErr δ
  have hint_u_rhs : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (|x 0| / ‖x‖) * ‖gradient u x‖ ^ 2) (Metric.ball 0 1) := by
    have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (|x 0| / ‖x‖) * ‖gradient u x‖ ^ 2) (volume.restrict (Metric.ball 0 1)) :=
      (((EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.abs.measurable.div
          continuous_norm.measurable).mul
        ((hu.continuous_gradient one_ne_zero).norm.pow 2).measurable).aestronglyMeasurable
    refine (integrableOn_const (C := G ^ 2) (hs := measure_ball_lt_top.ne)).mono' hmeas
      (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun x _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hle1 : |x 0| / ‖x‖ ≤ 1 := by
      by_cases hx0 : x = 0
      · simp [hx0]
      · exact (div_le_one (norm_pos_iff.mpr hx0)).mpr
          (by rw [← norm_projSub_two_one]; exact norm_projSub_le 2 1 x)
    calc (|x 0| / ‖x‖) * ‖gradient u x‖ ^ 2
        ≤ 1 * G ^ 2 := mul_le_mul hle1 (pow_le_pow_left₀ (norm_nonneg _) (hG_bd x) 2)
          (sq_nonneg _) zero_le_one
      _ = G ^ 2 := one_mul _
  have hint_prod_rhs : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (|x 0| / ‖x‖) * ‖gradient (fun y ↦ u y * lerayLogCutoff δ y) x‖ ^ 2) (Metric.ball 0 1) := by
    obtain ⟨B, hB⟩ :=
      ((hsupp.mul_right).mono_of_forall_gradient fun _ _ h ↦ h).exists_bound_of_continuous
        ((hu.mul hcut_cd).continuous_gradient one_ne_zero)
    have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (|x 0| / ‖x‖) * ‖gradient (fun y ↦ u y * lerayLogCutoff δ y) x‖ ^ 2)
        (volume.restrict (Metric.ball 0 1)) :=
      Measurable.aestronglyMeasurable <|
        (((EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.abs.measurable.div
            continuous_norm.measurable).mul
          (((hu.mul hcut_cd).continuous_gradient one_ne_zero).norm.pow 2).measurable)
    refine (integrableOn_const (C := max 0 B ^ 2) (hs := measure_ball_lt_top.ne)).mono' hmeas
      (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun x _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hle1 : |x 0| / ‖x‖ ≤ 1 := by
      by_cases hx0 : x = 0
      · simp [hx0]
      · exact (div_le_one (norm_pos_iff.mpr hx0)).mpr
          (by rw [← norm_projSub_two_one]; exact norm_projSub_le 2 1 x)
    calc (|x 0| / ‖x‖) * ‖gradient (fun y ↦ u y * lerayLogCutoff δ y) x‖ ^ 2
        ≤ 1 * max 0 B ^ 2 := mul_le_mul hle1
          (pow_le_pow_left₀ (norm_nonneg _) ((hB x).trans (le_max_right 0 B)) 2)
          (sq_nonneg _) zero_le_one
      _ = max 0 B ^ 2 := one_mul _
  -- Exact spherical evaluation of the two error integrals
  let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x | ‖x‖ ∈ Ioo (0 : ℝ) δ}
  let S₂ : Set (EuclideanSpace ℝ (Fin 2)) := {x | ‖x‖ ∈ Ioo (δ ^ 2) δ}
  have hS₁_meas : MeasurableSet S₁ := measurableSet_Ioo.preimage continuous_norm.measurable
  have hS₂_meas : MeasurableSet S₂ := measurableSet_Ioo.preimage continuous_norm.measurable
  have hint_S₁ : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) S₁ := by
    have hsub1 : S₁ ⊆ Metric.ball 0 δ := fun x hx ↦ by
      simpa [Metric.mem_ball, dist_zero_right] using hx.2
    exact (integrableOn_const (hs := measure_ball_lt_top.ne)).mono_set hsub1
  have hvol_S₁ : ∫ _ in S₁, (1 : ℝ) = ω2 * (δ ^ 2 / 2) := by
    have hmeas1 : Measurable (Function.uncurry fun (_ _ : ℝ) ↦ (1 : ℝ)) := measurable_const
    have hprod1 : IntegrableOn (fun q : ℝ × ℝ ↦
        q.1 ^ (2 - 1) * Real.sin q.2 ^ (1 - 1) * Real.cos q.2 ^ (2 - 1 - 1) * (1 : ℝ))
        ((Ioi (0 : ℝ) ∩ Ioo 0 δ) ×ˢ Ioo 0 (Real.pi / 2)) := by
      have hinter : Ioi (0 : ℝ) ∩ Ioo 0 δ = Ioo 0 δ := Set.inter_eq_right.mpr fun _ h ↦ h.1
      rw [hinter]
      have hid_int : IntegrableOn (fun r : ℝ ↦ r) (Ioo 0 δ) :=
        (continuousOn_id.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hmul_int : IntegrableOn (fun q : ℝ × ℝ ↦ q.1 * (1 : ℝ))
          (Ioo 0 δ ×ˢ Ioo 0 (Real.pi / 2)) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact hid_int.mul_prod (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      exact hmul_int.congr_fun (fun q _ ↦ by simp) (measurableSet_Ioo.prod measurableSet_Ioo)
    have hsph := setIntegral_anisotropic_spherical (n := 2) (k := 1) (by omega) (by omega)
      measurableSet_Ioo hmeas1 hprod1
    have hinter : Ioi (0 : ℝ) ∩ Ioo 0 δ = Ioo 0 δ := Set.inter_eq_right.mpr fun _ h ↦ h.1
    rw [hinter] at hsph
    change ∫ x in S₁, (1 : ℝ) = _
    rw [hsph]
    have hinner : ∀ r : ℝ, ∫ φ in Ioo (0 : ℝ) (Real.pi / 2),
        r ^ (2 - 1) * Real.sin φ ^ (1 - 1) * Real.cos φ ^ (2 - 1 - 1) * 1 =
        r * (Real.pi / 2) := fun r ↦ by
      simp only [Nat.reduceSub, pow_one, pow_zero, mul_one, setIntegral_const, smul_eq_mul,
        Measure.real_def, Real.volume_Ioo, sub_zero]
      rw [ENNReal.toReal_ofReal (div_nonneg Real.pi_pos.le zero_le_two)]
      ring
    simp_rw [hinner, integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hδ0.le, integral_id, zero_pow two_ne_zero, sub_zero]
    dsimp only [ω2]
    ring
  have hS₂_sub : S₂ ⊆ {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ∈ Ioo (δ ^ 2) δ} := Subset.rfl
  have hδ2_lt : δ ^ 2 < δ := by nlinarith
  have hprod2 : IntegrableOn (fun q : ℝ × ℝ ↦
      q.1 ^ (2 - 1) * Real.sin q.2 ^ (1 - 1) * Real.cos q.2 ^ (2 - 1 - 1) * (q.1 ^ 2)⁻¹)
      ((Ioi (0 : ℝ) ∩ Ioo (δ ^ 2) δ) ×ˢ Ioo 0 (Real.pi / 2)) := by
    have hinter : Ioi (0 : ℝ) ∩ Ioo (δ ^ 2) δ = Ioo (δ ^ 2) δ :=
      Set.inter_eq_right.mpr fun _ h ↦ lt_trans (sq_pos_of_pos hδ0) h.1
    rw [hinter]
    have hinv_int : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioo (δ ^ 2) δ) :=
      ((continuousOn_inv₀.mono fun r (hr : r ∈ Icc (δ ^ 2) δ) ↦
        (lt_of_lt_of_le (sq_pos_of_pos hδ0) hr.1).ne').integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hmul_int : IntegrableOn (fun q : ℝ × ℝ ↦ q.1⁻¹ * (1 : ℝ))
        (Ioo (δ ^ 2) δ ×ˢ Ioo 0 (Real.pi / 2)) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hinv_int.mul_prod (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    exact hmul_int.congr_fun
      (fun q hq ↦ by
        have hr0 : 0 < q.1 := lt_trans (sq_pos_of_pos hδ0) hq.1.1
        simp only [Nat.reduceSub, pow_one, pow_zero, mul_one]
        field_simp [hr0.ne']) (measurableSet_Ioo.prod measurableSet_Ioo)
  have hint_S₂ : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (‖x‖ ^ 2)⁻¹) S₂ := by
    have hmeas2 : Measurable (Function.uncurry fun (_ r : ℝ) ↦ (r ^ 2)⁻¹) :=
      (measurable_snd.pow_const 2).inv
    exact (integrableOn_anisotropic_spherical_iff (n := 2) (k := 1) (by omega) (by omega)
      measurableSet_Ioo hmeas2).mpr hprod2
  have hint_S₂_val : ∫ x in S₂, (‖x‖ ^ 2)⁻¹ = ω2 * |Real.log δ| := by
    have hmeas2 : Measurable (Function.uncurry fun (_ r : ℝ) ↦ (r ^ 2)⁻¹) :=
      (measurable_snd.pow_const 2).inv
    have hsph := setIntegral_anisotropic_spherical (n := 2) (k := 1) (by omega) (by omega)
      measurableSet_Ioo hmeas2 hprod2
    have hinter : Ioi (0 : ℝ) ∩ Ioo (δ ^ 2) δ = Ioo (δ ^ 2) δ :=
      Set.inter_eq_right.mpr fun _ h ↦ lt_trans (sq_pos_of_pos hδ0) h.1
    rw [hinter] at hsph
    change ∫ x in S₂, (‖x‖ ^ 2)⁻¹ = _
    rw [hsph]
    have hinner : ∀ r ∈ Ioo (δ ^ 2) δ, ∫ φ in Ioo (0 : ℝ) (Real.pi / 2),
        r ^ (2 - 1) * Real.sin φ ^ (1 - 1) * Real.cos φ ^ (2 - 1 - 1) * (r ^ 2)⁻¹ =
        r⁻¹ * (Real.pi / 2) := fun r hr ↦ by
      have hr0 : 0 < r := lt_trans (sq_pos_of_pos hδ0) hr.1
      simp only [Nat.reduceSub, pow_one, pow_zero, mul_one, setIntegral_const, smul_eq_mul,
        Measure.real_def, Real.volume_Ioo, sub_zero]
      rw [ENNReal.toReal_ofReal (div_nonneg Real.pi_pos.le zero_le_two)]
      field_simp [hr0.ne']
    rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_mul_const,
      ← integral_Ioc_eq_integral_Ioo, setIntegral_Ioc_inv (sq_pos_of_pos hδ0) hδ2_lt.le,
      show δ / δ ^ 2 = δ⁻¹ by field_simp [hδ0.ne'], Real.log_inv, abs_of_neg hlogδ]
    dsimp only [ω2]
    ring
  -- Pointwise domination on Metric.ball 0 1 a.e. (away from {0} and spheres ‖x‖ = δ, ‖x‖ = δ²)
  have hnull_spheres : volume ({0} ∪ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) δ ∪
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (δ ^ 2)) = 0 := by
    refine measure_union_null (measure_union_null (measure_singleton 0) ?_) ?_
    · exact Measure.addHaar_sphere volume 0 δ
    · exact Measure.addHaar_sphere volume 0 (δ ^ 2)
  let dom : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    (|x 0| / ‖x‖) * ‖gradient u x‖ ^ 2 +
      S₁.indicator (fun _ ↦ 2 * G ^ 2) x +
      S₂.indicator (fun y ↦ 2 * U ^ 2 * M ^ 2 / (Real.log δ) ^ 2 * (‖y‖ ^ 2)⁻¹) x
  have hint_ind1 : IntegrableOn (S₁.indicator (fun _ ↦ 2 * G ^ 2)) (Metric.ball 0 1) :=
    ((integrable_indicator_iff hS₁_meas).mpr
      (hint_S₁.const_mul (2 * G ^ 2))).integrableOn.congr_fun
      (fun x _ ↦ by simp [Set.indicator_apply]) Metric.isOpen_ball.measurableSet
  have hint_ind2 : IntegrableOn
      (S₂.indicator (fun y ↦ 2 * U ^ 2 * M ^ 2 / (Real.log δ) ^ 2 * (‖y‖ ^ 2)⁻¹))
      (Metric.ball 0 1) :=
    ((integrable_indicator_iff hS₂_meas).mpr
      (hint_S₂.const_mul (2 * U ^ 2 * M ^ 2 / (Real.log δ) ^ 2))).integrableOn
  have hint_12 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (|x 0| / ‖x‖) * ‖gradient u x‖ ^ 2 + S₁.indicator (fun _ ↦ 2 * G ^ 2) x)
      (Metric.ball 0 1) :=
    hint_u_rhs.add hint_ind1
  have hdom_int : IntegrableOn dom (Metric.ball 0 1) :=
    hint_12.add hint_ind2
  have hmono : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (|x 0| / ‖x‖) * ‖gradient (fun y ↦ u y * lerayLogCutoff δ y) x‖ ^ 2) ≤
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, dom x := by
    refine setIntegral_mono_ae_restrict hint_prod_rhs hdom_int ?_
    have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume.restrict (Metric.ball 0 1),
        x ∉ ({0} ∪ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) δ ∪
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (δ ^ 2)) :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull_spheres)
    filter_upwards [hae] with x hx
    simp only [Set.mem_union, Set.mem_singleton_iff, Metric.mem_sphere, dist_zero_right,
      not_or] at hx
    rcases hx with ⟨⟨hx0, hne_δ⟩, hne_δ2⟩
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hgrad_prod : gradient (fun y ↦ u y * lerayLogCutoff δ y) x =
        lerayLogCutoff δ x • gradient u x + u x • gradient (lerayLogCutoff δ) x := by
      have hg1 := (hu.differentiable one_ne_zero x).hasGradientAt
      have hg2 := (hcut_cd.differentiable one_ne_zero x).hasGradientAt
      rw [hasGradientAt_iff_hasFDerivAt] at hg1 hg2
      apply HasGradientAt.gradient
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (hg1.mul hg2).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left]
      ring
    rcases lt_or_gt_of_ne hne_δ with hlt_δ | hgt_δ
    · have hS1_mem : x ∈ S₁ := ⟨hnx, hlt_δ⟩
      have hcut_le : |lerayLogCutoff δ x| ≤ 1 := by
        unfold lerayLogCutoff
        simp only [hx0, ↓reduceIte]
        rw [abs_of_nonneg (Real.dyadicCutoff_nonneg _)]
        exact Real.dyadicCutoff_le_one _
      have hle1 : |x 0| / ‖x‖ ≤ 1 :=
        (div_le_one hnx).mpr (by rw [← norm_projSub_two_one]; exact norm_projSub_le 2 1 x)
      have hnorm2 : ‖gradient (fun y ↦ u y * lerayLogCutoff δ y) x‖ ^ 2 ≤
          2 * G ^ 2 + 2 * U ^ 2 * ‖gradient (lerayLogCutoff δ) x‖ ^ 2 := by
        rw [hgrad_prod]
        have htri : ‖lerayLogCutoff δ x • gradient u x + u x • gradient (lerayLogCutoff δ) x‖ ^ 2 ≤
            2 * ‖lerayLogCutoff δ x • gradient u x‖ ^ 2 +
              2 * ‖u x • gradient (lerayLogCutoff δ) x‖ ^ 2 := by
          have h1 := norm_add_le (lerayLogCutoff δ x • gradient u x)
            (u x • gradient (lerayLogCutoff δ) x)
          have h2 : (‖lerayLogCutoff δ x • gradient u x‖ +
              ‖u x • gradient (lerayLogCutoff δ) x‖) ^ 2 ≤
              2 * ‖lerayLogCutoff δ x • gradient u x‖ ^ 2 +
                2 * ‖u x • gradient (lerayLogCutoff δ) x‖ ^ 2 := by
            nlinarith [sq_nonneg (‖lerayLogCutoff δ x • gradient u x‖ -
              ‖u x • gradient (lerayLogCutoff δ) x‖)]
          exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
        have ht1 : ‖lerayLogCutoff δ x • gradient u x‖ ^ 2 ≤ G ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow]
          have h1 : |lerayLogCutoff δ x| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (lerayLogCutoff δ x)]
          have h2 : ‖gradient u x‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hG_bd x) 2
          nlinarith [sq_nonneg ‖gradient u x‖]
        have ht2 : ‖u x • gradient (lerayLogCutoff δ) x‖ ^ 2 ≤
            U ^ 2 * ‖gradient (lerayLogCutoff δ) x‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) (hU_bd x) 2) (sq_nonneg _)
        linarith
      have hterm2_le : 2 * U ^ 2 * ‖gradient (lerayLogCutoff δ) x‖ ^ 2 ≤
          S₂.indicator (fun y ↦ 2 * U ^ 2 * M ^ 2 / (Real.log δ) ^ 2 * (‖y‖ ^ 2)⁻¹) x := by
        rcases lt_or_gt_of_ne hne_δ2 with hlt_δ2 | hgt_δ2
        · rw [(hgrad_cut hδ0 hδ1 x).1 (Or.inl hlt_δ2), norm_zero, zero_pow two_ne_zero, mul_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ by positivity) x
        · have hS2_mem : x ∈ S₂ := ⟨hgt_δ2, hlt_δ⟩
          rw [Set.indicator_of_mem hS2_mem]
          have hgb := (hgrad_cut hδ0 hδ1 x).2 hx0
          have hgb2 : ‖gradient (lerayLogCutoff δ) x‖ ^ 2 ≤
              (M / (|Real.log δ| * ‖x‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hgb 2
          calc 2 * U ^ 2 * ‖gradient (lerayLogCutoff δ) x‖ ^ 2
              ≤ 2 * U ^ 2 * (M / (|Real.log δ| * ‖x‖)) ^ 2 :=
                mul_le_mul_of_nonneg_left hgb2 (by positivity)
            _ = 2 * U ^ 2 * M ^ 2 / (Real.log δ) ^ 2 * (‖x‖ ^ 2)⁻¹ := by
                rw [div_pow, mul_pow, sq_abs]; ring
      dsimp only [dom]
      rw [Set.indicator_of_mem hS1_mem]
      calc (|x 0| / ‖x‖) * ‖gradient (fun y ↦ u y * lerayLogCutoff δ y) x‖ ^ 2
          ≤ 1 * (2 * G ^ 2 + 2 * U ^ 2 * ‖gradient (lerayLogCutoff δ) x‖ ^ 2) :=
            mul_le_mul hle1 hnorm2 (sq_nonneg _) zero_le_one
        _ ≤ (|x 0| / ‖x‖) * ‖gradient u x‖ ^ 2 + 2 * G ^ 2 +
              S₂.indicator (fun y ↦ 2 * U ^ 2 * M ^ 2 / (Real.log δ) ^ 2 * (‖y‖ ^ 2)⁻¹) x := by
            linarith [show 0 ≤ (|x 0| / ‖x‖) * ‖gradient u x‖ ^ 2 by positivity]
    · have hcut1 : lerayLogCutoff δ x = 1 := by
        simp only [lerayLogCutoff, hx0, ↓reduceIte]
        exact Real.dyadicCutoff_eq_one_of_le
          ((div_le_one_of_neg hlogδ).mpr (Real.log_le_log hδ0 hgt_δ.le))
      have hgc0 : gradient (lerayLogCutoff δ) x = 0 := (hgrad_cut hδ0 hδ1 x).1 (Or.inr hgt_δ)
      rw [hgrad_prod, hcut1, one_smul, hgc0, smul_zero, add_zero]
      dsimp only [dom]
      linarith [Set.indicator_nonneg (s := S₁) (f := fun _ ↦ 2 * G ^ 2)
          (fun _ _ ↦ by positivity) x,
        Set.indicator_nonneg (s := S₂)
          (f := fun y ↦ 2 * U ^ 2 * M ^ 2 / (Real.log δ) ^ 2 * (‖y‖ ^ 2)⁻¹)
          (fun _ _ ↦ by positivity) x]
  refine hmono.trans ?_
  have hS1_sub_B : S₁ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]; linarith [hx.2]
  have hS2_sub_B : S₂ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]; linarith [hx.2]
  have hI1 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      S₁.indicator (fun _ ↦ 2 * G ^ 2) x = 2 * G ^ 2 * ω2 * (δ ^ 2 / 2) := by
    rw [setIntegral_indicator hS₁_meas, Set.inter_eq_right.mpr hS1_sub_B,
      show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ 2 * G ^ 2) = fun _ ↦ (2 * G ^ 2) * (1 : ℝ) by
        ext; ring, integral_const_mul, hvol_S₁]
    ring
  have hI2 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      S₂.indicator (fun y ↦ 2 * U ^ 2 * M ^ 2 / (Real.log δ) ^ 2 * (‖y‖ ^ 2)⁻¹) x =
      2 * U ^ 2 * M ^ 2 * ω2 / |Real.log δ| := by
    rw [setIntegral_indicator hS₂_meas, Set.inter_eq_right.mpr hS2_sub_B, integral_const_mul,
      hint_S₂_val]
    have hlog_ne : |Real.log δ| ≠ 0 := (abs_pos.mpr hlogδ.ne).ne'
    rw [← sq_abs (Real.log δ)]
    field_simp [hlog_ne]
  have hdom_eval : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, dom x =
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (|x 0| / ‖x‖) * ‖gradient u x‖ ^ 2) + rhsErr δ := by
    dsimp only [dom, rhsErr]
    rw [integral_add hint_12 hint_ind2, integral_add hint_u_rhs hint_ind1,
      hI1, hI2, add_assoc]
  exact hdom_eval.le

end Remark23

end Papers.arxiv_2411_12322
