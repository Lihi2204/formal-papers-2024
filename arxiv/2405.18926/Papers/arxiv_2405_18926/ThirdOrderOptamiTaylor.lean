module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slavomír Hanzely, Farshed Abdukhakimov,
   Martin Takáč, "Newton Method Revisited: Global Convergence Rates up to $\mathcal
   {O}\left(k^{-3} \right)$ for Stepsize Schedules and Linesearch Procedures", arXiv:2405.18926
   (v2), https://arxiv.org/abs/2405.18926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18926.HolderTaylorBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Third-Order Local-Norm Taylor Polynomial and Majorization Bounds

Third-order Taylor polynomial `localThirdOrderTaylor`, regularized third-order model
`regThirdOrderModel`, and third-order Taylor remainder/majorization bounds on
`EuclideanSpace ℝ (Fin d)` (`UN.tex`, `arXiv:2405.18926v2`).

## Main declarations

- `Papers.arxiv_2405_18926.localThirdOrderTaylor`,
  `Papers.arxiv_2405_18926.regThirdOrderModel`,
  `Papers.arxiv_2405_18926.IsLocalThirdDerivHolder.abs_sub_localThirdOrderTaylor_le`,
  `Papers.arxiv_2405_18926.IsLocalThirdDerivHolder.le_regThirdOrderModel`,
  `Papers.arxiv_2405_18926.IsLocalThirdDerivHolder.regThirdOrderModel_le`.
-/

public section

namespace Papers.arxiv_2405_18926

open Optimization Set
open scoped ContDiff Gradient InnerProductSpace

section ThirdOrderOptamiModel

variable {d : ℕ}

/-- Third-order Taylor polynomial `Φ^{(3)}_x(y) = secondOrderTaylor f x y + (1 / 6) *
⟪thirdDerivVec f x (y - x) (y - x), y - x⟫_ℝ` centered at `x`. -/
noncomputable def localThirdOrderTaylor (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  secondOrderTaylor f x y + (1 / 6 : ℝ) * ⟪thirdDerivVec f x (y - x) (y - x), y - x⟫_ℝ

lemma localThirdOrderTaylor_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    localThirdOrderTaylor f x y =
      secondOrderTaylor f x y + (1 / 6 : ℝ) * ⟪thirdDerivVec f x (y - x) (y - x), y - x⟫_ℝ := by
  unfold localThirdOrderTaylor; rfl

@[simp, grind =]
lemma localThirdOrderTaylor_self (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : localThirdOrderTaylor f x x = f x := by
  simp [localThirdOrderTaylor_def]

/-- Regularized third-order local-norm model
`Φ^{(3)}_x(y) + (σ / (3 + ν)) * ‖y - x‖_x ^ (3 + ν)` centered at `x`. -/
noncomputable def regThirdOrderModel (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ ν : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  localThirdOrderTaylor f x y + (σ / (3 + ν)) * localNorm f x (y - x) ^ (3 + ν)

lemma regThirdOrderModel_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ ν : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    regThirdOrderModel f σ ν x y =
      localThirdOrderTaylor f x y + (σ / (3 + ν)) * localNorm f x (y - x) ^ (3 + ν) := by
  unfold regThirdOrderModel; rfl

@[simp, grind =]
lemma regThirdOrderModel_self (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ ν : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : regThirdOrderModel f σ ν x x = f x := by
  rw [regThirdOrderModel_def, localThirdOrderTaylor_self, sub_self, localNorm_zero]
  by_cases h : 3 + ν = 0
  · simp [h]
  · rw [Real.zero_rpow h, mul_zero, add_zero]

@[simp]
lemma regThirdOrderModel_zero_sigma (f : EuclideanSpace ℝ (Fin d) → ℝ) (ν : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    regThirdOrderModel f 0 ν x y = localThirdOrderTaylor f x y := by simp [regThirdOrderModel_def]

/-- Function-value third-order Taylor remainder under third-order local-norm Hölder continuity. -/
theorem IsLocalThirdDerivHolder.abs_sub_localThirdOrderTaylor_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν M_q : ℝ}
    (hf : IsLocalThirdDerivHolder f ν M_q) (x y : EuclideanSpace ℝ (Fin d)) :
    |f y - localThirdOrderTaylor f x y| ≤
      (M_q / ((1 + ν) * (2 + ν) * (3 + ν))) * localNorm f x (y - x) ^ (3 + ν) := by
  let w := y - x
  let r := localNorm f x w
  have hr : 0 ≤ r := localNorm_nonneg f x w
  have h1ν : 0 < 1 + ν := by linarith [hf.nu_nonneg]
  have h2ν : 0 < 2 + ν := by linarith [hf.nu_nonneg]
  have h3ν : 0 < 3 + ν := by linarith [hf.nu_nonneg]
  let φ : ℝ → ℝ := fun τ ↦ f (x + τ • w) - τ * ⟪gradient f x, w⟫_ℝ -
    (τ ^ 2 / 2) * localNorm f x w ^ 2 - (τ ^ 3 / 6) * ⟪thirdDerivVec f x w w, w⟫_ℝ
  let φ' : ℝ → ℝ := fun τ ↦ ⟪gradient f (x + τ • w) - gradient f x - τ • gradHessian f x w -
    (τ ^ 2 / 2) • thirdDerivVec f x w w, w⟫_ℝ
  have hderiv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • w) w t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const w).const_add x
    have h1 : HasDerivAt (fun τ : ℝ ↦ f (x + τ • w)) ⟪gradient f (x + t • w), w⟫_ℝ t := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        (hf.hasPosDefHessian.differentiable (x + t • w)).hasGradientAt.hasFDerivAt
          |>.comp_hasDerivAt t hline
    have h2 : HasDerivAt (fun τ : ℝ ↦ τ * ⟪gradient f x, w⟫_ℝ) ⟪gradient f x, w⟫_ℝ t := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const ⟪gradient f x, w⟫_ℝ
    have h3 : HasDerivAt (fun τ : ℝ ↦ (τ ^ 2 / 2) * localNorm f x w ^ 2)
        (t * localNorm f x w ^ 2) t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring) |>.mul_const _
    have h4 : HasDerivAt (fun τ : ℝ ↦ (τ ^ 3 / 6) * ⟪thirdDerivVec f x w w, w⟫_ℝ)
        ((t ^ 2 / 2) * ⟪thirdDerivVec f x w w, w⟫_ℝ) t :=
      ((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by ring) |>.mul_const _
    refine (((h1.sub h2).sub h3).sub h4).congr_deriv ?_
    rw [hf.hasPosDefHessian.localNorm_sq x w]
    simp only [φ', inner_sub_left, inner_smul_left, conj_trivial]
  let K : ℝ := (M_q / ((1 + ν) * (2 + ν))) * r ^ (3 + ν)
  let C : ℝ := K / (3 + ν)
  have hdiff_eq : φ 1 - φ 0 = f y - localThirdOrderTaylor f x y := by
    dsimp [φ, w]; rw [localThirdOrderTaylor_def, secondOrderTaylor_def]
    simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, add_sub_cancel]; ring
  have hmaj : ∀ t ∈ Ioo (0 : ℝ) 1, |φ' t| ≤ K * t ^ (2 + ν) := fun t ht ↦ by
    have hmid := hf.localDualNorm_grad_sub_taylor2_le x (x + t • w)
    have htd_eq : (1 / 2 : ℝ) • thirdDerivVec f x (t • w) (t • w) =
        (t ^ 2 / 2) • thirdDerivVec f x w w := by
      rw [thirdDerivVec_smul_left, thirdDerivVec_smul_right, smul_smul, smul_smul]; congr 1; ring
    rw [add_sub_cancel_left, map_smul, htd_eq, localNorm_smul, abs_of_pos ht.1] at hmid
    calc |φ' t| ≤ localDualNorm f x (gradient f (x + t • w) - gradient f x -
          t • gradHessian f x w - (t ^ 2 / 2) • thirdDerivVec f x w w) * r :=
          hf.hasPosDefHessian.abs_inner_le_localDualNorm_mul_localNorm x _ w
      _ ≤ ((M_q / ((1 + ν) * (2 + ν))) * (t * r) ^ (2 + ν)) * r :=
          mul_le_mul_of_nonneg_right hmid hr
      _ = K * t ^ (2 + ν) := by
          have hr_pow : r ^ (2 + ν) * r = r ^ (3 + ν) := by
            rcases eq_or_lt_of_le hr with hr0 | hr_pos
            · rw [← hr0, mul_zero, Real.zero_rpow (by linarith)]
            · conv_rhs =>
                rw [show (3 + ν : ℝ) = (2 + ν) + 1 by ring, Real.rpow_add hr_pos, Real.rpow_one]
          have hmul : (t ^ (2 + ν) * r ^ (2 + ν)) * r = r ^ (3 + ν) * t ^ (2 + ν) := by
            rw [mul_assoc, hr_pow, mul_comm]
          rw [Real.mul_rpow ht.1.le hr]
          calc M_q / ((1 + ν) * (2 + ν)) * (t ^ (2 + ν) * r ^ (2 + ν)) * r
              = M_q / ((1 + ν) * (2 + ν)) * ((t ^ (2 + ν) * r ^ (2 + ν)) * r) := by ring
            _ = K * t ^ (2 + ν) := by rw [hmul]; dsimp [K]; ring
  have hrpow_deriv : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ C * τ ^ (3 + ν)) (K * t ^ (2 + ν)) t :=
    fun t ↦ by
      have hd := (Real.hasDerivAt_rpow_const (x := t)
        (Or.inr (by linarith : (1 : ℝ) ≤ 3 + ν))).const_mul C
      refine hd.congr_deriv ?_
      rw [show (3 + ν : ℝ) - 1 = 2 + ν by ring, ← mul_assoc]
      dsimp [C]; rw [div_mul_cancel₀ _ h3ν.ne']
  have hanti : AntitoneOn (fun τ : ℝ ↦ φ τ - C * τ ^ (3 + ν)) (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ ((hderiv t).fun_sub (hrpow_deriv t)).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((hderiv t).fun_sub (hrpow_deriv t)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [((hderiv t).fun_sub (hrpow_deriv t)).deriv]
    linarith [(abs_le.mp (hmaj t ht)).2]
  have hmono : MonotoneOn (fun τ : ℝ ↦ φ τ + C * τ ^ (3 + ν)) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ ((hderiv t).fun_add (hrpow_deriv t)).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((hderiv t).fun_add (hrpow_deriv t)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [((hderiv t).fun_add (hrpow_deriv t)).deriv]
    linarith [(abs_le.mp (hmaj t ht)).1]
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hup : φ 1 - C * (1 : ℝ) ^ (3 + ν) ≤ φ 0 - C * (0 : ℝ) ^ (3 + ν) :=
    hanti h0_mem h1_mem zero_le_one
  have hlo : φ 0 + C * (0 : ℝ) ^ (3 + ν) ≤ φ 1 + C * (1 : ℝ) ^ (3 + ν) :=
    hmono h0_mem h1_mem zero_le_one
  rw [Real.zero_rpow h3ν.ne', Real.one_rpow, mul_zero, mul_one] at hup hlo
  have hC_eq : C = (M_q / ((1 + ν) * (2 + ν) * (3 + ν))) * r ^ (3 + ν) := by
    dsimp [C, K]; rw [mul_div_right_comm, div_div]
  rw [← hdiff_eq, ← hC_eq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Majorization `f y ≤ regThirdOrderModel f σ ν x y` under `IsLocalThirdDerivHolder f ν M_q`
when `M_q / ((1 + ν) * (2 + ν)) ≤ σ`. -/
theorem IsLocalThirdDerivHolder.le_regThirdOrderModel
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν M_q σ : ℝ} (hf : IsLocalThirdDerivHolder f ν M_q)
    (hσ : M_q / ((1 + ν) * (2 + ν)) ≤ σ) (x y : EuclideanSpace ℝ (Fin d)) :
    f y ≤ regThirdOrderModel f σ ν x y := by
  have h3ν : 0 < 3 + ν := by linarith [hf.nu_nonneg]
  have hrem := (abs_le.mp (hf.abs_sub_localThirdOrderTaylor_le x y)).2
  have hcoef : M_q / ((1 + ν) * (2 + ν) * (3 + ν)) ≤ σ / (3 + ν) := by
    rw [← div_div]; exact div_le_div_of_nonneg_right hσ h3ν.le
  have hmul := mul_le_mul_of_nonneg_right hcoef
    (Real.rpow_nonneg (localNorm_nonneg f x (y - x)) (3 + ν))
  rw [regThirdOrderModel_def]; linarith

/-- Upper bound on `regThirdOrderModel` in terms of `f y` and `localNorm f x (y - x) ^ (3 + ν)`. -/
theorem IsLocalThirdDerivHolder.regThirdOrderModel_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν M_q : ℝ}
    (hf : IsLocalThirdDerivHolder f ν M_q) (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    regThirdOrderModel f σ ν x y ≤ f y + (M_q / ((1 + ν) * (2 + ν) * (3 + ν)) + σ / (3 + ν)) *
      localNorm f x (y - x) ^ (3 + ν) := by
  have hrem := (abs_le.mp (hf.abs_sub_localThirdOrderTaylor_le x y)).1
  rw [regThirdOrderModel_def]; linarith


end ThirdOrderOptamiModel

end Papers.arxiv_2405_18926
