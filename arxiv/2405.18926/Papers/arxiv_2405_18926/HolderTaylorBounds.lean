module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slavomír Hanzely, Farshed Abdukhakimov,
   Martin Takáč, "Newton Method Revisited: Global Convergence Rates up to $\mathcal
   {O}\left(k^{-3} \right)$ for Stepsize Schedules and Linesearch Procedures", arXiv:2405.18926
   (v1), https://arxiv.org/abs/2405.18926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18926.HolderDefs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Log-Convexity and Taylor Remainder Bounds Under Local-Norm Hölder Smoothness

Log-convexity in the Hölder exponent, first- and second-order integral remainder bounds, and
function-value quadratic Taylor bounds on `EuclideanSpace ℝ (Fin d)`
(`UN.tex`, `arXiv:2405.18926v1`).

## Main declarations

- `Papers.arxiv_2405_18926.IsLocalHessianHolder.log_convex`,
  `Papers.arxiv_2405_18926.IsLocalThirdDerivHolder.log_convex`,
  `Papers.arxiv_2405_18926.IsLocalHolderSmooth.log_convex`,
  `Papers.arxiv_2405_18926.IsLocalHessianHolder.localDualNorm_grad_sub_hessian_le`,
  `Papers.arxiv_2405_18926.IsLocalHessianHolder.abs_sub_secondOrderTaylor_le`,
  `Papers.arxiv_2405_18926.IsLocalThirdDerivHolder.localDualNorm_hessian_sub_thirdDeriv_le`,
  `Papers.arxiv_2405_18926.IsLocalThirdDerivHolder.abs_localNorm_sq_sub_le`,
  `Papers.arxiv_2405_18926.IsLocalThirdDerivHolder.localDualNorm_grad_sub_taylor2_le`.

## Source correspondence

- `UN.tex` (`arXiv:2405.18926v1`):
  - Section 3.1 (Proposition 1 `\label{prop:holder_eq}`, lines 357–384, proof lines 1457–1492):
    log-convexity lemmas and Taylor remainder bounds.
-/

public section

open Optimization Set
open scoped ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2405_18926

/-! ### Log-convexity in the Hölder exponent -/

section LogConvexity

variable {d : ℕ}

private lemma le_rpow_convex_comb {A L₁ L₂ r C ν₁ ν ν₂ : ℝ}
    (hA : 0 ≤ A) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hν₁ : ν₁ ≤ ν) (hν₂ : ν ≤ ν₂) (hν₁₂ : ν₁ < ν₂)
    (h1 : A ≤ L₁ * r ^ ν₁ * C) (h2 : A ≤ L₂ * r ^ ν₂ * C) (h0 : r = 0 → A = 0) :
    A ≤ (L₁ ^ ((ν₂ - ν) / (ν₂ - ν₁)) * L₂ ^ ((ν - ν₁) / (ν₂ - ν₁))) * r ^ ν * C := by
  let lam : ℝ := (ν₂ - ν) / (ν₂ - ν₁)
  let μ : ℝ := (ν - ν₁) / (ν₂ - ν₁)
  have hden : 0 < ν₂ - ν₁ := sub_pos.mpr hν₁₂
  have hlam : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hν₂) hden.le
  have hμ : 0 ≤ μ := div_nonneg (sub_nonneg.mpr hν₁) hden.le
  have hsum : lam + μ = 1 := by dsimp [lam, μ]; field_simp [hden.ne']; ring
  have hnu : lam * ν₁ + μ * ν₂ = ν := by dsimp [lam, μ]; field_simp [hden.ne']; ring
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [h0 rfl]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hL₁ lam) (Real.rpow_nonneg hL₂ μ))
      (Real.rpow_nonneg le_rfl ν)) hC
  · rcases eq_or_lt_of_le hL₁ with rfl | hL₁_pos
    · rcases eq_or_lt_of_le hν₂ with rfl | hν₂_lt
      · have hlam0 : lam = 0 := by simp [lam]
        have hμ1 : μ = 1 := by linarith
        simpa [lam, μ, hlam0, hμ1] using h2
      · have hlam_pos : 0 < lam := div_pos (sub_pos.mpr hν₂_lt) hden
        have hA0 : A = 0 := by
          have : A ≤ 0 := by simpa using h1
          linarith
        rw [hA0, Real.zero_rpow hlam_pos.ne', zero_mul, zero_mul, zero_mul]
    · rcases eq_or_lt_of_le hL₂ with rfl | hL₂_pos
      · rcases eq_or_lt_of_le hν₁ with rfl | hν₁_lt
        · have hμ0 : μ = 0 := by simp [μ]
          have hlam1 : lam = 1 := by linarith
          simpa [lam, μ, hlam1, hμ0] using h1
        · have hμ_pos : 0 < μ := div_pos (sub_pos.mpr hν₁_lt) hden
          have hA0 : A = 0 := by
            have : A ≤ 0 := by simpa using h2
            linarith
          rw [hA0, Real.zero_rpow hμ_pos.ne', mul_zero, zero_mul, zero_mul]
      · rcases eq_or_lt_of_le hC with rfl | hC_pos
        · have hA0 : A = 0 := by
            have : A ≤ 0 := by simpa using h1
            linarith
          rw [hA0, mul_zero]
        · have h1r : A ^ lam ≤ (L₁ * r ^ ν₁ * C) ^ lam := Real.rpow_le_rpow hA h1 hlam
          have h2r : A ^ μ ≤ (L₂ * r ^ ν₂ * C) ^ μ := Real.rpow_le_rpow hA h2 hμ
          have hmul := mul_le_mul h1r h2r (Real.rpow_nonneg hA μ)
            (Real.rpow_nonneg (mul_nonneg (mul_nonneg hL₁ (Real.rpow_nonneg hr_pos.le ν₁)) hC) lam)
          have hlhs : A ^ lam * A ^ μ = A := by
            rcases eq_or_lt_of_le hA with rfl | hA_pos
            · rcases eq_or_lt_of_le hlam with hlam0 | hlam_pos
              · have hμ1 : μ = 1 := by linarith
                simp [← hlam0, hμ1]
              · simp [Real.zero_rpow hlam_pos.ne']
            · rw [← Real.rpow_add hA_pos, hsum, Real.rpow_one]
          rw [hlhs,
            Real.mul_rpow (mul_nonneg hL₁ (Real.rpow_nonneg hr_pos.le ν₁)) hC,
            Real.mul_rpow hL₁ (Real.rpow_nonneg hr_pos.le ν₁),
            Real.mul_rpow (mul_nonneg hL₂ (Real.rpow_nonneg hr_pos.le ν₂)) hC,
            Real.mul_rpow hL₂ (Real.rpow_nonneg hr_pos.le ν₂),
            ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hr_pos.le] at hmul
          refine hmul.trans_eq ?_
          have hC_eq : C ^ lam * C ^ μ = C := by
            rw [← Real.rpow_add hC_pos, hsum, Real.rpow_one]
          have hr_eq : r ^ (ν₁ * lam) * r ^ (ν₂ * μ) = r ^ ν := by
            rw [← Real.rpow_add hr_pos]; congr 1; linarith
          calc (L₁ ^ lam * r ^ (ν₁ * lam) * C ^ lam) * (L₂ ^ μ * r ^ (ν₂ * μ) * C ^ μ)
              = (L₁ ^ lam * L₂ ^ μ) * (r ^ (ν₁ * lam) * r ^ (ν₂ * μ)) * (C ^ lam * C ^ μ) := by
                ring
            _ = (L₁ ^ lam * L₂ ^ μ) * r ^ ν * C := by rw [hr_eq, hC_eq]

/-- Log-convexity of `IsLocalHessianHolder` in the Hölder exponent `ν`. -/
theorem IsLocalHessianHolder.log_convex {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {ν₁ ν ν₂ L₁ L₂ : ℝ} (h1 : IsLocalHessianHolder f ν₁ L₁) (h2 : IsLocalHessianHolder f ν₂ L₂)
    (hν₁ : ν₁ ≤ ν) (hν₂ : ν ≤ ν₂) (hν₁₂ : ν₁ < ν₂) :
    IsLocalHessianHolder f ν
      (L₁ ^ ((ν₂ - ν) / (ν₂ - ν₁)) * L₂ ^ ((ν - ν₁) / (ν₂ - ν₁))) := by
  refine isLocalHessianHolder_iff.mpr
    ⟨h1.hasPosDefHessian, ⟨h1.nu_nonneg.trans hν₁, hν₂.trans h2.nu_le_one⟩, ?_, ?_⟩
  · exact mul_nonneg (Real.rpow_nonneg h1.nonneg _) (Real.rpow_nonneg h2.nonneg _)
  · intro x y h
    refine le_rpow_convex_comb (localDualNorm_nonneg _ _ _) h1.nonneg h2.nonneg
      (localNorm_nonneg _ _ _) (localNorm_nonneg _ _ _) hν₁ hν₂ hν₁₂
      (h1.localDualNorm_sub_le x y h) (h2.localDualNorm_sub_le x y h) fun hr0 ↦ ?_
    have hxy : x = y := sub_eq_zero.mp ((h1.hasPosDefHessian.localNorm_eq_zero_iff x).mp hr0)
    subst hxy
    simp

/-- Log-convexity specialization for `ν₁ = 0`, `ν₂ = 1` on `IsLocalHessianHolder`. -/
theorem IsLocalHessianHolder.log_convex_zero_one {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {ν L₀ L₁ : ℝ} (h0 : IsLocalHessianHolder f 0 L₀) (h1 : IsLocalHessianHolder f 1 L₁)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    IsLocalHessianHolder f ν (L₀ ^ (1 - ν) * L₁ ^ ν) := by
  simpa using h0.log_convex h1 hν0 hν1 zero_lt_one

/-- Log-convexity of `IsLocalThirdDerivHolder` in the Hölder exponent `ν`. -/
theorem IsLocalThirdDerivHolder.log_convex {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {ν₁ ν ν₂ L₁ L₂ : ℝ} (h1 : IsLocalThirdDerivHolder f ν₁ L₁)
    (h2 : IsLocalThirdDerivHolder f ν₂ L₂) (hν₁ : ν₁ ≤ ν) (hν₂ : ν ≤ ν₂) (hν₁₂ : ν₁ < ν₂) :
    IsLocalThirdDerivHolder f ν
      (L₁ ^ ((ν₂ - ν) / (ν₂ - ν₁)) * L₂ ^ ((ν - ν₁) / (ν₂ - ν₁))) := by
  refine isLocalThirdDerivHolder_iff.mpr
    ⟨h1.contDiff, h1.hasPosDefHessian, ⟨h1.nu_nonneg.trans hν₁, hν₂.trans h2.nu_le_one⟩,
      ?_, ?_⟩
  · exact mul_nonneg (Real.rpow_nonneg h1.nonneg _) (Real.rpow_nonneg h2.nonneg _)
  · intro x y h₁ h₂
    have hC : 0 ≤ localNorm f x h₁ * localNorm f x h₂ :=
      mul_nonneg (localNorm_nonneg _ _ _) (localNorm_nonneg _ _ _)
    have hb1 : localDualNorm f x (thirdDerivVec f x h₁ h₂ - thirdDerivVec f y h₁ h₂) ≤
        L₁ * localNorm f x (x - y) ^ ν₁ * (localNorm f x h₁ * localNorm f x h₂) := by
      simpa [mul_assoc] using h1.localDualNorm_sub_le x y h₁ h₂
    have hb2 : localDualNorm f x (thirdDerivVec f x h₁ h₂ - thirdDerivVec f y h₁ h₂) ≤
        L₂ * localNorm f x (x - y) ^ ν₂ * (localNorm f x h₁ * localNorm f x h₂) := by
      simpa [mul_assoc] using h2.localDualNorm_sub_le x y h₁ h₂
    simpa [mul_assoc] using le_rpow_convex_comb (localDualNorm_nonneg _ _ _) h1.nonneg h2.nonneg
      (localNorm_nonneg _ _ _) hC hν₁ hν₂ hν₁₂ hb1 hb2 fun hr0 ↦ by
        have hxy : x = y := sub_eq_zero.mp ((h1.hasPosDefHessian.localNorm_eq_zero_iff x).mp hr0)
        subst hxy
        simp

/-- Log-convexity specialization for `ν₁ = 0`, `ν₂ = 1` on `IsLocalThirdDerivHolder`. -/
theorem IsLocalThirdDerivHolder.log_convex_zero_one {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {ν L₀ L₁ : ℝ} (h0 : IsLocalThirdDerivHolder f 0 L₀) (h1 : IsLocalThirdDerivHolder f 1 L₁)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    IsLocalThirdDerivHolder f ν (L₀ ^ (1 - ν) * L₁ ^ ν) := by
  simpa using h0.log_convex h1 hν0 hν1 zero_lt_one

/-- Log-convexity of `IsLocalHolderSmooth` in the Hölder exponent `ν` for fixed `p : ℕ`. -/
theorem IsLocalHolderSmooth.log_convex {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℕ} {ν₁ ν ν₂ L₁ L₂ : ℝ} (h1 : IsLocalHolderSmooth f p ν₁ L₁)
    (h2 : IsLocalHolderSmooth f p ν₂ L₂) (hν₁ : ν₁ ≤ ν) (hν₂ : ν ≤ ν₂) (hν₁₂ : ν₁ < ν₂) :
    IsLocalHolderSmooth f p ν
      (L₁ ^ ((ν₂ - ν) / (ν₂ - ν₁)) * L₂ ^ ((ν - ν₁) / (ν₂ - ν₁))) := by
  refine isLocalHolderSmooth_iff.mpr
    ⟨h1.contDiff, h1.hasPosDefHessian, ⟨h1.nu_nonneg.trans hν₁, hν₂.trans h2.nu_le_one⟩,
      mul_nonneg (Real.rpow_nonneg h1.nonneg _) (Real.rpow_nonneg h2.nonneg _), fun x y v ↦ ?_⟩
  refine le_rpow_convex_comb (abs_nonneg _) h1.nonneg h2.nonneg (localNorm_nonneg _ _ _)
    (Finset.prod_nonneg fun i _ ↦ localNorm_nonneg f x (v i)) hν₁ hν₂ hν₁₂
    (h1.abs_iteratedFDeriv_sub_le x y v) (h2.abs_iteratedFDeriv_sub_le x y v) fun hr0 ↦ ?_
  have hxy : x = y := sub_eq_zero.mp ((h1.hasPosDefHessian.localNorm_eq_zero_iff x).mp hr0)
  subst hxy
  simp

/-- Log-convexity specialization for `ν₁ = 0`, `ν₂ = 1` on `IsLocalHolderSmooth`. -/
theorem IsLocalHolderSmooth.log_convex_zero_one {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℕ} {ν L₀ L₁ : ℝ} (h0 : IsLocalHolderSmooth f p 0 L₀)
    (h1 : IsLocalHolderSmooth f p 1 L₁) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    IsLocalHolderSmooth f p ν (L₀ ^ (1 - ν) * L₁ ^ ν) := by
  simpa using h0.log_convex h1 hν0 hν1 zero_lt_one

end LogConvexity

/-! ### Taylor remainder and third-derivative bounds -/

section TaylorRemainder

variable {d : ℕ}

private lemma differentiable_gradient_of_contDiff2 {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : ContDiff ℝ 2 f) : Differentiable ℝ (gradient f) := fun x ↦
  differentiableAt_gradient_iff_differentiableAt_fderiv.mpr
    ((hc.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)

private lemma hasDerivAt_line_val {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (x w : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ f (x + τ • w)) ⟪gradient f (x + t • w), w⟫_ℝ t := by
  have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • w) w t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const w).const_add x
  have hfd := (hf (x + t • w)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hfd

private lemma hasDerivAt_inner_gradient_line_vec {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : ContDiff ℝ 2 f) (x w v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ ⟪gradient f (x + τ • w), v⟫_ℝ)
      ⟪gradHessian f (x + t • w) w, v⟫_ℝ t := by
  have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • w) w t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const w).const_add x
  have hg : HasDerivAt (fun τ : ℝ ↦ gradient f (x + τ • w))
      (gradHessian f (x + t • w) w) t := by
    simpa only [Function.comp_def] using
      (hasFDerivAt_gradHessian (differentiable_gradient_of_contDiff2 hc (x + t • w)))
        |>.comp_hasDerivAt t hline
  simpa using hg.inner ℝ (hasDerivAt_const t v)

private lemma mul_rpow_self_eq {r ν : ℝ} (hr : 0 ≤ r) (hν : 0 ≤ ν) :
    r ^ ν * r = r ^ (1 + ν) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have h1ν : (1 + ν : ℝ) ≠ 0 := by linarith
    rw [mul_zero, Real.zero_rpow h1ν]
  · rw [show (1 + ν : ℝ) = ν + 1 by ring, Real.rpow_add hr_pos ν 1, Real.rpow_one]

private lemma abs_sub_le_of_hasDerivAt_rpow {φ φ' : ℝ → ℝ} {C α : ℝ} (hα : 0 ≤ α)
    (hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t) (hcont : Continuous φ')
    (hmaj : ∀ t ∈ Ioc (0 : ℝ) 1, |φ' t| ≤ C * t ^ α) :
    |φ 1 - φ 0| ≤ C / (1 + α) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  have hmaj_int : IntervalIntegrable (fun t : ℝ ↦ C * t ^ α) MeasureTheory.volume 0 1 :=
    (Real.continuous_rpow_const hα |>.intervalIntegrable 0 1).const_mul C
  have hint := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall fun t ht ↦ by rw [Real.norm_eq_abs]; exact hmaj t ht)
    hmaj_int
  have hα1 : α + 1 ≠ 0 := by linarith
  have hval : ∫ t in (0 : ℝ)..1, C * t ^ α = C / (1 + α) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      Real.one_rpow, Real.zero_rpow hα1, sub_zero, add_comm α 1, mul_one_div]
  rw [hftc, Real.norm_eq_abs] at hint
  exact hint.trans_eq hval

/-- First-order gradient Taylor remainder (Proposition 1) under
second-order local-norm Hölder continuity:
`‖∇f(y) - ∇f(x) - ∇^2 f(x)(y - x)‖_x^* ≤ (L / (1 + ν)) * ‖y - x‖_x ^ (1 + ν)`. -/
theorem IsLocalHessianHolder.localDualNorm_grad_sub_hessian_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ} (hf : IsLocalHessianHolder f ν L)
    (x y : EuclideanSpace ℝ (Fin d)) :
    localDualNorm f x (gradient f y - gradient f x - gradHessian f x (y - x)) ≤
      (L / (1 + ν)) * localNorm f x (y - x) ^ (1 + ν) := by
  let w : EuclideanSpace ℝ (Fin d) := y - x
  let r : ℝ := localNorm f x w
  have hr : 0 ≤ r := localNorm_nonneg f x w
  have h1ν : 0 < 1 + ν := by linarith [hf.nu_nonneg]
  have hB : 0 ≤ (L / (1 + ν)) * r ^ (1 + ν) :=
    mul_nonneg (div_nonneg hf.nonneg h1ν.le) (Real.rpow_nonneg hr _)
  refine (hf.hasPosDefHessian.localDualNorm_le_iff_forall_inner_le x hB).mpr fun v hv ↦ ?_
  let φ : ℝ → ℝ := fun τ ↦ ⟪gradient f (x + τ • w), v⟫_ℝ - τ * ⟪gradHessian f x w, v⟫_ℝ
  let φ' : ℝ → ℝ := fun τ ↦ ⟪gradHessian f (x + τ • w) w - gradHessian f x w, v⟫_ℝ
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t _
    have h1 := hasDerivAt_inner_gradient_line_vec hf.hasPosDefHessian.contDiff x w v t
    have h2 : HasDerivAt (fun τ : ℝ ↦ τ * ⟪gradHessian f x w, v⟫_ℝ) ⟪gradHessian f x w, v⟫_ℝ t := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const ⟪gradHessian f x w, v⟫_ℝ
    exact (h1.sub h2).congr_deriv (by simp only [φ', inner_sub_left])
  have hcont : Continuous φ' := by
    have hcH := continuous_gradHessian_of_contDiff2 hf.hasPosDefHessian.contDiff
    have hline : Continuous (fun τ : ℝ ↦ x + τ • w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact ((hcH.comp hline).clm_apply continuous_const |>.sub continuous_const).inner
      continuous_const
  have hdiff_eq : φ 1 - φ 0 = ⟪gradient f y - gradient f x - gradHessian f x w, v⟫_ℝ := by
    dsimp [φ, w]
    simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero, add_sub_cancel,
      inner_sub_left]
    ring
  have hmaj : ∀ t ∈ Ioc (0 : ℝ) 1, |φ' t| ≤ (L * r ^ (1 + ν)) * t ^ ν := by
    intro t ht
    have hinner : |φ' t| = |⟪gradHessian f x w - gradHessian f (x + t • w) w, v⟫_ℝ| := by
      simpa only [φ', inner_sub_left] using abs_sub_comm ⟪gradHessian f (x + t • w) w, v⟫_ℝ _
    rw [hinner]
    calc |⟪gradHessian f x w - gradHessian f (x + t • w) w, v⟫_ℝ|
        ≤ localDualNorm f x (gradHessian f x w - gradHessian f (x + t • w) w) *
            localNorm f x v :=
          hf.hasPosDefHessian.abs_inner_le_localDualNorm_mul_localNorm x _ v
      _ ≤ (L * localNorm f x (x - (x + t • w)) ^ ν * r) * 1 := by
          refine mul_le_mul (hf.localDualNorm_sub_le x (x + t • w) w) hv
            (localNorm_nonneg f x v) ?_
          exact mul_nonneg (mul_nonneg hf.nonneg (Real.rpow_nonneg (localNorm_nonneg _ _ _) _)) hr
      _ = L * (t * r) ^ ν * r := by
          rw [mul_one, sub_add_cancel_left, localNorm_neg, localNorm_smul, abs_of_pos ht.1]
      _ = (L * r ^ (1 + ν)) * t ^ ν := by
          rw [Real.mul_rpow ht.1.le hr, ← mul_rpow_self_eq hr hf.nu_nonneg]
          ring
  have hres := abs_sub_le_of_hasDerivAt_rpow hf.nu_nonneg hderiv hcont hmaj
  rw [hdiff_eq] at hres
  exact hres.trans_eq (by ring)

/-- Function-value quadratic Taylor remainder under second-order local-norm Hölder continuity:
`|f y - secondOrderTaylor f x y| ≤ (L / ((1 + ν) * (2 + ν))) * ‖y - x‖_x ^ (2 + ν)`. -/
theorem IsLocalHessianHolder.abs_sub_secondOrderTaylor_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ} (hf : IsLocalHessianHolder f ν L)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |f y - secondOrderTaylor f x y| ≤
      (L / ((1 + ν) * (2 + ν))) * localNorm f x (y - x) ^ (2 + ν) := by
  let w : EuclideanSpace ℝ (Fin d) := y - x
  let r : ℝ := localNorm f x w
  have hr : 0 ≤ r := localNorm_nonneg f x w
  have h1ν : 0 < 1 + ν := by linarith [hf.nu_nonneg]
  have h2ν : 0 < 2 + ν := by linarith [hf.nu_nonneg]
  let φ : ℝ → ℝ := fun τ ↦
    f (x + τ • w) - τ * ⟪gradient f x, w⟫_ℝ - (τ ^ 2 / 2) * localNorm f x w ^ 2
  let φ' : ℝ → ℝ := fun τ ↦
    ⟪gradient f (x + τ • w) - gradient f x - τ • gradHessian f x w, w⟫_ℝ
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t _
    have h1 := hasDerivAt_line_val hf.hasPosDefHessian.differentiable x w t
    have h2 : HasDerivAt (fun τ : ℝ ↦ τ * ⟪gradient f x, w⟫_ℝ) ⟪gradient f x, w⟫_ℝ t := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const ⟪gradient f x, w⟫_ℝ
    have h3 : HasDerivAt (fun τ : ℝ ↦ (τ ^ 2 / 2) * localNorm f x w ^ 2)
        (t * localNorm f x w ^ 2) t := by
      have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      exact hsq.mul_const _
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    rw [hf.hasPosDefHessian.localNorm_sq x w]
    simp only [φ', inner_sub_left, inner_smul_left, conj_trivial]
  have hcont : Continuous φ' := by
    have hcg : Continuous (gradient f) :=
      (differentiable_gradient_of_contDiff2 hf.hasPosDefHessian.contDiff).continuous
    have hline : Continuous (fun τ : ℝ ↦ x + τ • w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (((hcg.comp hline).sub continuous_const).sub
      (continuous_id.smul continuous_const)).inner continuous_const
  have hdiff_eq : φ 1 - φ 0 = f y - secondOrderTaylor f x y := by
    dsimp [φ, w]
    rw [secondOrderTaylor_def]
    simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, add_sub_cancel]
    ring
  have hmaj : ∀ t ∈ Ioc (0 : ℝ) 1, |φ' t| ≤ ((L / (1 + ν)) * r ^ (2 + ν)) * t ^ (1 + ν) := by
    intro t ht
    have hmid := hf.localDualNorm_grad_sub_hessian_le x (x + t • w)
    rw [add_sub_cancel_left, map_smul, localNorm_smul, abs_of_pos ht.1] at hmid
    calc |φ' t|
        ≤ localDualNorm f x (gradient f (x + t • w) - gradient f x - t • gradHessian f x w) * r :=
          hf.hasPosDefHessian.abs_inner_le_localDualNorm_mul_localNorm x _ w
      _ ≤ ((L / (1 + ν)) * (t * r) ^ (1 + ν)) * r := mul_le_mul_of_nonneg_right hmid hr
      _ = ((L / (1 + ν)) * r ^ (2 + ν)) * t ^ (1 + ν) := by
          rw [Real.mul_rpow ht.1.le hr]
          have hr_pow : r ^ (1 + ν) * r = r ^ (2 + ν) := by
            rw [show (2 + ν : ℝ) = 1 + (1 + ν) by ring, ← mul_rpow_self_eq hr h1ν.le]
          rw [← hr_pow]
          ring
  have hres := abs_sub_le_of_hasDerivAt_rpow h1ν.le hderiv hcont hmaj
  rw [hdiff_eq] at hres
  exact hres.trans_eq (by dsimp only [r, w]; field_simp [h1ν.ne', h2ν.ne']; ring)

/-- Second-order Hessian remainder (Proposition 1 proof) under
third-order local-norm Hölder continuity:
`‖(∇^2 f(y) - ∇^2 f(x) - ∇^3 f(x)[y - x]) h‖_x^* ≤ (L / (1 + ν)) * ‖y - x‖_x ^ (1 + ν) * ‖h‖_x`. -/
theorem IsLocalThirdDerivHolder.localDualNorm_hessian_sub_thirdDeriv_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ} (hf : IsLocalThirdDerivHolder f ν L)
    (x y h : EuclideanSpace ℝ (Fin d)) :
    localDualNorm f x (gradHessian f y h - gradHessian f x h - thirdDerivVec f x (y - x) h) ≤
      (L / (1 + ν)) * localNorm f x (y - x) ^ (1 + ν) * localNorm f x h := by
  let w : EuclideanSpace ℝ (Fin d) := y - x
  let r : ℝ := localNorm f x w
  let s : ℝ := localNorm f x h
  have hr : 0 ≤ r := localNorm_nonneg f x w
  have hs : 0 ≤ s := localNorm_nonneg f x h
  have h1ν : 0 < 1 + ν := by linarith [hf.nu_nonneg]
  have hB : 0 ≤ (L / (1 + ν)) * r ^ (1 + ν) * s :=
    mul_nonneg (mul_nonneg (div_nonneg hf.nonneg h1ν.le) (Real.rpow_nonneg hr _)) hs
  refine (hf.hasPosDefHessian.localDualNorm_le_iff_forall_inner_le x hB).mpr fun v hv ↦ ?_
  let φ : ℝ → ℝ := fun τ ↦ ⟪gradHessian f (x + τ • w) h, v⟫_ℝ - τ * ⟪thirdDerivVec f x w h, v⟫_ℝ
  let φ' : ℝ → ℝ := fun τ ↦ ⟪thirdDerivVec f (x + τ • w) w h - thirdDerivVec f x w h, v⟫_ℝ
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t _
    have h1 := (hasDerivAt_gradHessian_line hf.contDiff x w h t).inner ℝ (hasDerivAt_const t v)
    have h2 : HasDerivAt (fun τ : ℝ ↦ τ * ⟪thirdDerivVec f x w h, v⟫_ℝ)
        ⟪thirdDerivVec f x w h, v⟫_ℝ t := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const ⟪thirdDerivVec f x w h, v⟫_ℝ
    refine (h1.sub h2).congr_deriv ?_
    simp only [φ', inner_sub_left, inner_zero_right]
    ring
  have hcont : Continuous φ' := by
    have hc3 := continuous_thirdDerivVec hf.contDiff w h
    have hline : Continuous (fun τ : ℝ ↦ x + τ • w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact ((hc3.comp hline).sub continuous_const).inner continuous_const
  have hdiff_eq : φ 1 - φ 0 =
      ⟪gradHessian f y h - gradHessian f x h - thirdDerivVec f x w h, v⟫_ℝ := by
    dsimp [φ, w]
    simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero, add_sub_cancel,
      inner_sub_left]
    ring
  have hmaj : ∀ t ∈ Ioc (0 : ℝ) 1, |φ' t| ≤ (L * r ^ (1 + ν) * s) * t ^ ν := by
    intro t ht
    have hinner : |φ' t| =
        |⟪thirdDerivVec f x w h - thirdDerivVec f (x + t • w) w h, v⟫_ℝ| := by
      simpa only [φ', inner_sub_left] using
        abs_sub_comm ⟪thirdDerivVec f (x + t • w) w h, v⟫_ℝ _
    rw [hinner]
    calc |⟪thirdDerivVec f x w h - thirdDerivVec f (x + t • w) w h, v⟫_ℝ|
        ≤ localDualNorm f x (thirdDerivVec f x w h - thirdDerivVec f (x + t • w) w h) *
            localNorm f x v :=
          hf.hasPosDefHessian.abs_inner_le_localDualNorm_mul_localNorm x _ v
      _ ≤ (L * localNorm f x (x - (x + t • w)) ^ ν * r * s) * 1 := by
          refine mul_le_mul (hf.localDualNorm_sub_le x (x + t • w) w h) hv
            (localNorm_nonneg f x v) ?_
          exact mul_nonneg (mul_nonneg (mul_nonneg hf.nonneg
            (Real.rpow_nonneg (localNorm_nonneg _ _ _) _)) hr) hs
      _ = L * (t * r) ^ ν * r * s := by
          rw [mul_one, sub_add_cancel_left, localNorm_neg, localNorm_smul, abs_of_pos ht.1]
      _ = (L * r ^ (1 + ν) * s) * t ^ ν := by
          rw [Real.mul_rpow ht.1.le hr, ← mul_rpow_self_eq hr hf.nu_nonneg]
          ring
  have hres := abs_sub_le_of_hasDerivAt_rpow hf.nu_nonneg hderiv hcont hmaj
  rw [hdiff_eq] at hres
  exact hres.trans_eq (by ring)

/-- Squared local-norm quadratic expansion remainder under third-order local-norm Hölder
continuity: `|‖h‖_y ^ 2 - ‖h‖_x ^ 2 - ⟪∇^3 f(x)[h, h], y - x⟫_ℝ|` is bounded by
`(L / (1 + ν)) * ‖y - x‖_x ^ (1 + ν) * ‖h‖_x ^ 2`. -/
theorem IsLocalThirdDerivHolder.abs_localNorm_sq_sub_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ} (hf : IsLocalThirdDerivHolder f ν L)
    (x y h : EuclideanSpace ℝ (Fin d)) :
    |localNorm f y h ^ 2 - localNorm f x h ^ 2 - ⟪thirdDerivVec f x h h, y - x⟫_ℝ| ≤
      (L / (1 + ν)) * localNorm f x (y - x) ^ (1 + ν) * localNorm f x h ^ 2 := by
  have hsym3 : ⟪thirdDerivVec f x h h, y - x⟫_ℝ = ⟪thirdDerivVec f x (y - x) h, h⟫_ℝ := by
    rw [inner_thirdDerivVec_swap_right hf.contDiff.contDiffAt h h (y - x),
      thirdDerivVec_comm hf.contDiff.contDiffAt h (y - x)]
  have heq : localNorm f y h ^ 2 - localNorm f x h ^ 2 - ⟪thirdDerivVec f x h h, y - x⟫_ℝ =
      ⟪gradHessian f y h - gradHessian f x h - thirdDerivVec f x (y - x) h, h⟫_ℝ := by
    rw [hf.hasPosDefHessian.localNorm_sq y h, hf.hasPosDefHessian.localNorm_sq x h, hsym3,
      inner_sub_left, inner_sub_left]
  rw [heq]
  calc |⟪gradHessian f y h - gradHessian f x h - thirdDerivVec f x (y - x) h, h⟫_ℝ|
      ≤ localDualNorm f x (gradHessian f y h - gradHessian f x h - thirdDerivVec f x (y - x) h) *
          localNorm f x h :=
        hf.hasPosDefHessian.abs_inner_le_localDualNorm_mul_localNorm x _ h
    _ ≤ ((L / (1 + ν)) * localNorm f x (y - x) ^ (1 + ν) * localNorm f x h) *
          localNorm f x h :=
        mul_le_mul_of_nonneg_right (hf.localDualNorm_hessian_sub_thirdDeriv_le x y h)
          (localNorm_nonneg f x h)
    _ = (L / (1 + ν)) * localNorm f x (y - x) ^ (1 + ν) * localNorm f x h ^ 2 := by ring

/-- Second-order gradient Taylor remainder (Proposition 1) under
third-order local-norm Hölder continuity:
`‖∇f(y) - ∇f(x) - ∇^2 f(x)(y - x) - (1 / 2) • ∇^3 f(x)[y - x, y - x]‖_x^*` is bounded by
`(L / ((1 + ν) * (2 + ν))) * ‖y - x‖_x ^ (2 + ν)`. -/
theorem IsLocalThirdDerivHolder.localDualNorm_grad_sub_taylor2_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ} (hf : IsLocalThirdDerivHolder f ν L)
    (x y : EuclideanSpace ℝ (Fin d)) :
    localDualNorm f x
        (gradient f y - gradient f x - gradHessian f x (y - x) -
          (1 / 2 : ℝ) • thirdDerivVec f x (y - x) (y - x)) ≤
      (L / ((1 + ν) * (2 + ν))) * localNorm f x (y - x) ^ (2 + ν) := by
  let w : EuclideanSpace ℝ (Fin d) := y - x
  let r : ℝ := localNorm f x w
  have hr : 0 ≤ r := localNorm_nonneg f x w
  have h1ν : 0 < 1 + ν := by linarith [hf.nu_nonneg]
  have h2ν : 0 < 2 + ν := by linarith [hf.nu_nonneg]
  have hB : 0 ≤ (L / ((1 + ν) * (2 + ν))) * r ^ (2 + ν) :=
    mul_nonneg (div_nonneg hf.nonneg (mul_nonneg h1ν.le h2ν.le)) (Real.rpow_nonneg hr _)
  refine (hf.hasPosDefHessian.localDualNorm_le_iff_forall_inner_le x hB).mpr fun v hv ↦ ?_
  let φ : ℝ → ℝ := fun τ ↦
    ⟪gradient f (x + τ • w), v⟫_ℝ - τ * ⟪gradHessian f x w, v⟫_ℝ -
      (τ ^ 2 / 2) * ⟪thirdDerivVec f x w w, v⟫_ℝ
  let φ' : ℝ → ℝ := fun τ ↦
    ⟪gradHessian f (x + τ • w) w - gradHessian f x w - τ • thirdDerivVec f x w w, v⟫_ℝ
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t _
    have h1 := hasDerivAt_inner_gradient_line_vec hf.hasPosDefHessian.contDiff x w v t
    have h2 : HasDerivAt (fun τ : ℝ ↦ τ * ⟪gradHessian f x w, v⟫_ℝ) ⟪gradHessian f x w, v⟫_ℝ t := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const ⟪gradHessian f x w, v⟫_ℝ
    have h3 : HasDerivAt (fun τ : ℝ ↦ (τ ^ 2 / 2) * ⟪thirdDerivVec f x w w, v⟫_ℝ)
        (t * ⟪thirdDerivVec f x w w, v⟫_ℝ) t := by
      have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      exact hsq.mul_const _
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    simp only [φ', inner_sub_left, inner_smul_left, conj_trivial]
  have hcont : Continuous φ' := by
    have hcH := continuous_gradHessian_of_contDiff2 hf.hasPosDefHessian.contDiff
    have hline : Continuous (fun τ : ℝ ↦ x + τ • w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (((hcH.comp hline).clm_apply continuous_const |>.sub continuous_const).sub
      (continuous_id.smul continuous_const)).inner continuous_const
  have hdiff_eq : φ 1 - φ 0 =
      ⟪gradient f y - gradient f x - gradHessian f x w -
        (1 / 2 : ℝ) • thirdDerivVec f x w w, v⟫_ℝ := by
    dsimp [φ, w]
    simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, add_sub_cancel, inner_sub_left,
      inner_smul_left, conj_trivial]
    ring
  have hmaj : ∀ t ∈ Ioc (0 : ℝ) 1, |φ' t| ≤ ((L / (1 + ν)) * r ^ (2 + ν)) * t ^ (1 + ν) := by
    intro t ht
    have hlin : t • thirdDerivVec f x w w = thirdDerivVec f x (t • w) w :=
      (thirdDerivVec_smul_left f x t w w).symm
    have hmid := hf.localDualNorm_hessian_sub_thirdDeriv_le x (x + t • w) w
    rw [add_sub_cancel_left, ← hlin, localNorm_smul, abs_of_pos ht.1] at hmid
    calc |φ' t|
        ≤ localDualNorm f x
            (gradHessian f (x + t • w) w - gradHessian f x w - t • thirdDerivVec f x w w) *
            localNorm f x v :=
          hf.hasPosDefHessian.abs_inner_le_localDualNorm_mul_localNorm x _ v
      _ ≤ ((L / (1 + ν)) * (t * r) ^ (1 + ν) * r) * 1 := by
          refine mul_le_mul hmid hv (localNorm_nonneg f x v) ?_
          exact mul_nonneg (mul_nonneg (div_nonneg hf.nonneg h1ν.le)
            (Real.rpow_nonneg (mul_nonneg ht.1.le hr) _)) hr
      _ = ((L / (1 + ν)) * r ^ (2 + ν)) * t ^ (1 + ν) := by
          rw [mul_one, Real.mul_rpow ht.1.le hr]
          have hr_pow : r ^ (1 + ν) * r = r ^ (2 + ν) := by
            rw [show (2 + ν : ℝ) = 1 + (1 + ν) by ring, ← mul_rpow_self_eq hr h1ν.le]
          rw [← hr_pow]
          ring
  have hres := abs_sub_le_of_hasDerivAt_rpow h1ν.le hderiv hcont hmaj
  rw [hdiff_eq] at hres
  exact hres.trans_eq (by dsimp only [r, w]; field_simp [h1ν.ne', h2ν.ne']; ring)

end TaylorRemainder

end Papers.arxiv_2405_18926
