/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqing Wang, Yuan Zhou, "A quantitative
   second order Sobolev regularity for (inhmogeneous) normalized $p(\cdot)$-Laplace equations",
   arXiv:2403.03784v1, https://arxiv.org/abs/2403.03784. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.NormalizedPLaplace.Viscosity

import PaperLib.Analysis.Viscosity.Semijet
import Papers.arxiv_2403_03784.StabilityCalculus
import Papers.arxiv_2403_03784.StabilityCritical
import TauCeti.Analysis.Calculus.Gradient

/-!
# Crandall–Lions Stability from Regularized Normalized $p(\cdot)$-Laplace Equations

Completes the critical-point analysis in the negative-definite regime $p(x_0) < 2$ with
$\lambda_{\max}(D^2 \varphi(x_0)) < 0$ (both the flat-minimum subcase handled via a telescoping
gradient-flow chain and the perturbed-minimum subcase) and establishes Crandall–Lions stability for
locally uniform limits of classical regularized solutions to viscosity solutions of
$-\Delta^N_{p(\cdot)} u = g - u$ on open domains $\Omega \subseteq \mathbb{R}^n$.

## Main declarations

* `isNormalizedPLaplaceViscositySupersolution_of_tendstoLocallyUniformlyOn`.
* `isNormalizedPLaplaceViscositySubsolution_of_tendstoLocallyUniformlyOn`.
* `isNormalizedPLaplaceViscositySolution_of_tendstoLocallyUniformlyOn`.

## Source correspondence

* Section 4 viscosity stability (`\label{vvv}`, `main.tex` L1604–1606) of `arXiv:2403.03784v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_03784

open Filter InnerProductSpace MeasureTheory Metric PaperLib.NormalizedPLaplace Set TauCeti
  TauCeti.PDE Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

section ViscosityStability

private lemma negNormalizedPLaplaceUpper_touch_of_lt_two_neg_maxEig {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {p_k g_k v_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p g u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp_conv : TendstoLocallyUniformlyOn p_k p atTop Ω) (hp_cont : ContinuousOn p Ω)
    (hp_gt1 : ∀ x ∈ Ω, 1 < p x)
    (hg_conv : TendstoLocallyUniformlyOn g_k g atTop Ω) (hg_cont : ContinuousOn g Ω)
    (hv_conv : TendstoLocallyUniformlyOn v_k u atTop Ω)
    (hv_sol : ∀ k, IsClassicalRegNormalizedPLaplaceSolution Ω (p_k k) (g_k k) (ε k) (v_k k))
    (hu_cont : ContinuousOn u Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω)
    (htouch : TouchesFromBelowOn Ω u φ x₀) (hgrad : ∇ φ x₀ = 0)
    (hp_lt2 : p x₀ < 2)
    (hlam_neg : symmMaxEigenvalue (TauCeti.hessianOperator φ x₀) < 0) :
    g x₀ - u x₀ ≤
      negNormalizedPLaplaceUpper (p x₀) (0 : EuclideanSpace ℝ (Fin n))
        (TauCeti.hessianOperator φ x₀) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)
  let X := TauCeti.hessianOperator φ x₀
  let mu0 := -symmMaxEigenvalue X
  have hmu0_pos : 0 < mu0 := neg_pos.mpr hlam_neg
  let δ_seq : ℕ → ℝ := fun j ↦ (min (1 / 2) (mu0 / 2)) / ((j : ℝ) + 1)
  have hdata : ∀ j : ℕ, ∃ (r₀ : ℝ), 0 < r₀ ∧
      (∀ y ∈ closedBall x₀ r₀, y ∈ Ω ∧ φ y ≤ u y) ∧
      let δ := δ_seq j
      let Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ φ y - (δ / 2) * ‖y - x₀‖ ^ 2
      ∃ K ≥ 0,
        (∀ y₁ ∈ closedBall x₀ (r₀ / 2), ∀ y₂ ∈ closedBall x₀ (r₀ / 2),
          (mu0 / 2) * ‖y₂ - y₁‖ ^ 2 ≤ -⟪∇ Φ y₂ - ∇ Φ y₁, y₂ - y₁⟫_ℝ) ∧
        (∀ y ∈ closedBall x₀ (r₀ / 2), ‖TauCeti.hessianOperator Φ y‖ ≤ K) ∧
        (∀ y ∈ ball x₀ r₀,
          ‖TauCeti.hessianOperator Φ y -
            (X - δ • ContinuousLinearMap.id ℝ _)‖ < mu0 / 2) := fun j ↦ by
    let δ := δ_seq j
    obtain ⟨hΦ_cd, _, hΦ_hess⟩ := phi_delta_props hΩ hφ x₀ δ
    let Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ φ y - (δ / 2) * ‖y - x₀‖ ^ 2
    have hΦ_at : ContDiffAt ℝ 2 Φ x₀ := hΦ_cd.contDiffAt (hΩ.mem_nhds hx₀)
    have hhess_cont : ContinuousAt (TauCeti.hessianOperator Φ) x₀ := by
      rw [show TauCeti.hessianOperator Φ = fderiv ℝ (∇ Φ) from
        funext fun y ↦ (TauCeti.fderiv_gradient Φ y).symm]
      exact hΦ_at.continuousAt_fderiv_gradient le_rfl
    have hΦ_x0_hess : TauCeti.hessianOperator Φ x₀ =
        X - δ • ContinuousLinearMap.id ℝ _ := hΦ_hess x₀ hx₀
    have htouch_ev : ∀ᶠ y in 𝓝 x₀, φ y ≤ u y := by
      rw [touchesFromBelowOn_iff] at htouch
      exact (nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hx₀)) ▸ htouch.2.2
    obtain ⟨r₀', hr₀', hr₀'_sub⟩ := Metric.eventually_nhds_iff.mp
      ((show ∀ᶠ y in 𝓝 x₀, y ∈ Ω from hΩ.mem_nhds hx₀).and (htouch_ev.and
        (hhess_cont.eventually (Metric.ball_mem_nhds (TauCeti.hessianOperator Φ x₀)
          (by linarith : 0 < mu0 / 2)))))
    let r₀ := r₀' / 2
    have hr₀ : 0 < r₀ := half_pos hr₀'
    have hcl_sub : ∀ y ∈ closedBall x₀ r₀, y ∈ Ω ∧ φ y ≤ u y := fun y hy ↦ by
      have hd : dist y x₀ < r₀' := lt_of_le_of_lt hy (half_lt_self hr₀')
      exact ⟨(hr₀'_sub hd).1, (hr₀'_sub hd).2.1⟩
    let K : ℝ := ‖X - δ • ContinuousLinearMap.id ℝ _‖ + mu0 / 2
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hball_hes : ∀ y ∈ ball x₀ r₀,
        ‖TauCeti.hessianOperator Φ y - (X - δ • ContinuousLinearMap.id ℝ _)‖ <
          mu0 / 2 := fun y hy ↦ by
      have hd : dist y x₀ < r₀' := lt_trans hy (half_lt_self hr₀')
      simpa [mem_ball, dist_eq_norm, hΦ_x0_hess] using (hr₀'_sub hd).2.2
    have hhess_bnd : ∀ y ∈ closedBall x₀ (r₀ / 2),
        ‖TauCeti.hessianOperator Φ y‖ ≤ K := fun y hy ↦ by
      have hb := hball_hes y (closedBall_subset_ball (half_lt_self hr₀) hy)
      have htri := norm_le_norm_add_norm_sub'
        (TauCeti.hessianOperator Φ y) (X - δ • ContinuousLinearMap.id ℝ _)
      dsimp [K]
      linarith
    have hhess_le : ∀ y ∈ closedBall x₀ (r₀ / 2), ∀ v : EuclideanSpace ℝ (Fin n),
        ⟪TauCeti.hessianOperator Φ y v, v⟫_ℝ ≤ -(mu0 / 2) * ‖v‖ ^ 2 := fun y hy v ↦ by
      by_cases hv : v = 0
      · subst hv; simp
      · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let η := ‖v‖⁻¹ • v
        have hη : ‖η‖ = 1 := by
          simp [η, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le),
            inv_mul_cancel₀ hvn.ne']
        have hmax_diff := abs_symmMaxEigenvalue_sub_le (TauCeti.hessianOperator Φ y)
          (X - δ • ContinuousLinearMap.id ℝ _)
        rw [symmMaxEigenvalue_sub_smul_id hn] at hmax_diff
        have hb := hball_hes y (closedBall_subset_ball (half_lt_self hr₀) hy)
        have hδ_pos : 0 < δ := by dsimp [δ, δ_seq]; positivity
        have hmax_y : symmMaxEigenvalue (TauCeti.hessianOperator Φ y) ≤ -(mu0 / 2) := by
          have := (abs_sub_le_iff.mp hmax_diff).1
          dsimp [mu0] at this ⊢
          linarith
        have hv' : v = ‖v‖ • η := by simp [η, smul_smul, mul_inv_cancel₀ hvn.ne']
        conv_lhs => rw [hv', map_smul, real_inner_smul_left, real_inner_smul_right]
        have hray := inner_le_symmMaxEigenvalue_of_mem_sphere
          (TauCeti.hessianOperator Φ y) (mem_sphere_zero_iff_norm.mpr hη)
        nlinarith [sq_nonneg ‖v‖]
    have hanti : ∀ y₁ ∈ closedBall x₀ (r₀ / 2), ∀ y₂ ∈ closedBall x₀ (r₀ / 2),
        (mu0 / 2) * ‖y₂ - y₁‖ ^ 2 ≤ -⟪∇ Φ y₂ - ∇ Φ y₁, y₂ - y₁⟫_ℝ := fun y₁ hy₁ y₂ hy₂ ↦ by
      have hle := inner_gradient_sub_le_of_hessian_le hr₀
        (hΦ_cd.mono fun y hy ↦ (hcl_sub y (ball_subset_closedBall hy)).1) hhess_le hy₁ hy₂
      linarith
    exact ⟨r₀, hr₀, hcl_sub, K, hK, hanti, hhess_bnd, hball_hes⟩
  choose r_seq hr_seq hcl_seq K_seq hK_seq hanti_seq hhess_bnd_seq _ using hdata
  by_cases hsub4b : ∃ j : ℕ, ∃ (ρ' : ℝ), 0 < ρ' ∧ ρ' < δ_seq j * r_seq j / 4 ∧
      let Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ φ y - (δ_seq j / 2) * ‖y - x₀‖ ^ 2
      ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ', ∀ y ∈ closedBall x₀ (r_seq j / 2),
        IsMinOn (fun t ↦ u t - Φ t - ⟪z, t - x₀⟫_ℝ) (closedBall x₀ (r_seq j / 2)) y →
          ∇ Φ y + z = 0
  · obtain ⟨j, ρ', hρ', _, hflat⟩ := hsub4b
    let δ := δ_seq j
    let r₀ := r_seq j
    have hr₀ : 0 < r₀ := hr_seq j
    have hδ_pos : 0 < δ := by dsimp [δ, δ_seq]; positivity
    obtain ⟨hΦ_cd, hΦ_grad, _⟩ := phi_delta_props hΩ hφ x₀ δ
    let Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ φ y - (δ / 2) * ‖y - x₀‖ ^ 2
    have hmin_ex : ∀ z : EuclideanSpace ℝ (Fin n), ∃ y ∈ closedBall x₀ (r₀ / 2),
        IsMinOn (fun t ↦ u t - Φ t - ⟪z, t - x₀⟫_ℝ) (closedBall x₀ (r₀ / 2)) y := fun z ↦
      (isCompact_closedBall x₀ (r₀ / 2)).exists_isMinOn
        ⟨x₀, mem_closedBall_self (by positivity)⟩
        (((hu_cont.mono fun y hy ↦
          (hcl_seq j y (closedBall_subset_closedBall (by linarith) hy)).1).sub
          (hΦ_cd.continuousOn.mono fun y hy ↦
            (hcl_seq j y (closedBall_subset_closedBall (by linarith) hy)).1)).sub
          ((innerSL ℝ z).continuous.continuousOn.comp
            (continuousOn_id.sub continuousOn_const) fun _ _ ↦ mem_univ _))
    choose y_z hyz_cl hyz_min using hmin_ex
    have hyz_grad : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ', ∇ Φ (y_z z) = -z :=
      fun z hz ↦ eq_neg_of_add_eq_zero_left (hflat z hz (y_z z) (hyz_cl z) (hyz_min z))
    have hyz_zero : y_z 0 = x₀ := by
      have h0 : u (y_z 0) - Φ (y_z 0) - ⟪(0 : EuclideanSpace ℝ (Fin n)), y_z 0 - x₀⟫_ℝ ≤
          u x₀ - Φ x₀ - ⟪(0 : EuclideanSpace ℝ (Fin n)), x₀ - x₀⟫_ℝ :=
        hyz_min 0 (mem_closedBall_self (by positivity : 0 ≤ r₀ / 2))
      have hx0_uφ : u x₀ - Φ x₀ - ⟪(0 : EuclideanSpace ℝ (Fin n)), x₀ - x₀⟫_ℝ = 0 := by
        rw [touchesFromBelowOn_iff] at htouch; simp [Φ, htouch.2.1]
      rw [hx0_uφ] at h0
      have hφ_le :=
        (hcl_seq j (y_z 0) (closedBall_subset_closedBall (by linarith) (hyz_cl 0))).2
      have hsq : (δ / 2) * ‖y_z 0 - x₀‖ ^ 2 ≤ 0 := by
        calc
          (δ / 2) * ‖y_z 0 - x₀‖ ^ 2 = φ (y_z 0) - Φ (y_z 0) := by dsimp [Φ]; ring
          _ ≤ u (y_z 0) - Φ (y_z 0) := by linarith
          _ ≤ 0 := by simpa using h0
      have hnorm0 : ‖y_z 0 - x₀‖ ^ 2 = 0 := le_antisymm
        (nonpos_of_mul_nonpos_right hsq (by positivity)) (sq_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
    have hu_ge_yz : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ', u x₀ ≤ u (y_z z) := by
      intro z hz
      have hbound_N : ∀ N : ℕ, 0 < N →
          u x₀ - u (y_z z) ≤ (K_seq j / 2) * ((2 / mu0) ^ 2 * ‖z‖ ^ 2) / (N : ℝ) := by
        intro N hN
        let z_step : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ((k : ℝ) / (N : ℝ)) • z
        have hz_step_mem : ∀ k ≤ N, z_step k ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ' := by
          intro k hk
          rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
          have hdiv_le : (k : ℝ) / (N : ℝ) ≤ 1 := by
            rw [div_le_one (Nat.cast_pos.mpr hN)]; exact_mod_cast hk
          rw [mem_ball, dist_zero_right] at hz
          calc
            (k : ℝ) / (N : ℝ) * ‖z‖ ≤ 1 * ‖z‖ :=
              mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg _)
            _ < ρ' := by linarith
        have hstep_lip : ∀ k < N, ‖y_z (z_step (k + 1)) - y_z (z_step k)‖ ≤
            (2 / mu0) * (‖z‖ / (N : ℝ)) := fun k hk ↦ by
          have ha := hanti_seq j (y_z (z_step k)) (hyz_cl _)
            (y_z (z_step (k + 1))) (hyz_cl _)
          rw [hyz_grad _ (hz_step_mem k hk.le),
            hyz_grad _ (hz_step_mem (k + 1) hk)] at ha
          have hsub : -z_step (k + 1) - -z_step k = -(z_step (k + 1) - z_step k) := by abel
          rw [hsub, inner_neg_left, neg_neg] at ha
          have hcs : ⟪z_step (k + 1) - z_step k, y_z (z_step (k + 1)) - y_z (z_step k)⟫_ℝ ≤
              (‖z‖ / (N : ℝ)) * ‖y_z (z_step (k + 1)) - y_z (z_step k)‖ := by
            have hdiff_z : z_step (k + 1) - z_step k = (1 / (N : ℝ)) • z := by
              dsimp [z_step]; rw [← sub_smul]; congr 1; push_cast; ring
            calc
              _ ≤ ‖z_step (k + 1) - z_step k‖ *
                  ‖y_z (z_step (k + 1)) - y_z (z_step k)‖ := real_inner_le_norm _ _
              _ = (‖z‖ / (N : ℝ)) * ‖y_z (z_step (k + 1)) - y_z (z_step k)‖ := by
                rw [hdiff_z, norm_smul, Real.norm_of_nonneg (by positivity)]; ring
          have hquad := ha.trans hcs
          rcases eq_or_lt_of_le (norm_nonneg (y_z (z_step (k + 1)) - y_z (z_step k))) with
            h0 | hpos
          · rw [← h0]; positivity
          · rw [sq] at hquad
            have h1 := le_of_mul_le_mul_right (by linarith :
              (mu0 / 2) * ‖y_z (z_step (k + 1)) - y_z (z_step k)‖ *
                ‖y_z (z_step (k + 1)) - y_z (z_step k)‖ ≤
              (‖z‖ / (N : ℝ)) * ‖y_z (z_step (k + 1)) - y_z (z_step k)‖) hpos
            have hdiv : (2 / mu0) * (‖z‖ / (N : ℝ)) = (‖z‖ / (N : ℝ)) / (mu0 / 2) := by
              field_simp [hmu0_pos.ne']
            rw [hdiv]
            exact (le_div_iff₀' (by positivity : 0 < mu0 / 2)).mpr h1
        have hstep_u : ∀ k < N, u (y_z (z_step k)) - u (y_z (z_step (k + 1))) ≤
            (K_seq j / 2) * ((2 / mu0) * (‖z‖ / (N : ℝ))) ^ 2 := fun k hk ↦ by
          have hm : u (y_z (z_step k)) - Φ (y_z (z_step k)) - ⟪z_step k, y_z (z_step k) - x₀⟫_ℝ ≤
              u (y_z (z_step (k + 1))) - Φ (y_z (z_step (k + 1))) -
                ⟪z_step k, y_z (z_step (k + 1)) - x₀⟫_ℝ :=
            hyz_min (z_step k) (hyz_cl (z_step (k + 1)))
          have hzk : ∇ Φ (y_z (z_step k)) = -z_step k :=
            hyz_grad _ (hz_step_mem k hk.le)
          have hrearr : u (y_z (z_step k)) - u (y_z (z_step (k + 1))) ≤
              -(Φ (y_z (z_step (k + 1))) - Φ (y_z (z_step k)) -
                ⟪∇ Φ (y_z (z_step k)), y_z (z_step (k + 1)) - y_z (z_step k)⟫_ℝ) := by
            rw [hzk, inner_neg_left, inner_sub_right]
            rw [inner_sub_right, inner_sub_right] at hm
            linarith
          have htay := sub_inner_gradient_le_of_hessian_norm_le hr₀
            (hΦ_cd.mono fun y hy ↦ (hcl_seq j y (ball_subset_closedBall hy)).1)
            (hhess_bnd_seq j) (hyz_cl (z_step k)) (hyz_cl (z_step (k + 1)))
          have hneg_le := (neg_le_abs _).trans htay
          have hsq_le : ‖y_z (z_step (k + 1)) - y_z (z_step k)‖ ^ 2 ≤
              ((2 / mu0) * (‖z‖ / (N : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hstep_lip k hk) 2
          calc
            u (y_z (z_step k)) - u (y_z (z_step (k + 1))) ≤
                (K_seq j / 2) * ‖y_z (z_step (k + 1)) - y_z (z_step k)‖ ^ 2 :=
              hrearr.trans hneg_le
            _ ≤ (K_seq j / 2) * ((2 / mu0) * (‖z‖ / (N : ℝ))) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_le (div_nonneg (hK_seq j) zero_le_two)
        have htele : u (y_z (z_step 0)) - u (y_z (z_step N)) =
            ∑ k ∈ Finset.range N, (u (y_z (z_step k)) - u (y_z (z_step (k + 1)))) :=
          (Finset.sum_range_sub' (fun k ↦ u (y_z (z_step k))) N).symm
        have hz0 : z_step 0 = 0 := by simp [z_step]
        have hzN : z_step N = z := by
          have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
          simp [z_step, div_self hNr]
        rw [hz0, hyz_zero, hzN] at htele
        calc
          u x₀ - u (y_z z) ≤
              ∑ _k ∈ Finset.range N, (K_seq j / 2) * ((2 / mu0) * (‖z‖ / (N : ℝ))) ^ 2 := by
            rw [htele]
            exact Finset.sum_le_sum fun k hk ↦ hstep_u k (Finset.mem_range.mp hk)
          _ = (K_seq j / 2) * ((2 / mu0) ^ 2 * ‖z‖ ^ 2) / (N : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [hmu0_pos.ne', (Nat.cast_pos.mpr hN).ne']
      have hlim0 : Tendsto (fun N : ℕ ↦ (K_seq j / 2) * ((2 / mu0) ^ 2 * ‖z‖ ^ 2) / (N : ℝ))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hle0 : u x₀ - u (y_z z) ≤ 0 :=
        ge_of_tendsto hlim0 (eventually_atTop.mpr ⟨1, fun N hN ↦ hbound_N N (by omega)⟩)
      linarith
    have hΦ_grad_x0 : ∇ Φ x₀ = 0 := by rw [hΦ_grad x₀ hx₀]; simp [hgrad]
    have hΦ_grad_cont : ContinuousAt (∇ Φ) x₀ :=
      ((hΦ_cd.contDiffAt (hΩ.mem_nhds hx₀)).gradient_right (m := 1) le_rfl).continuousAt
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.eventually_nhds_iff.mp
      ((hΦ_grad_cont.eventually (Metric.ball_mem_nhds (∇ Φ x₀) hρ')).and
        (Metric.ball_mem_nhds x₀ (half_pos hr₀)))
    have hloc_min : ∀ y ∈ ball x₀ r₁, u x₀ ≤ u y := fun y hy ↦ by
      have hy_mem := hr₁_sub (mem_ball.mp hy)
      have hy_r02 : y ∈ closedBall x₀ (r₀ / 2) := ball_subset_closedBall hy_mem.2
      let z := -∇ Φ y
      have hz_ball : z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ' := by
        simpa [z, mem_ball, dist_eq_norm, hΦ_grad_x0] using hy_mem.1
      have ha : (mu0 / 2) * ‖y_z z - y‖ ^ 2 ≤ -⟪∇ Φ (y_z z) - ∇ Φ y, y_z z - y⟫_ℝ :=
        hanti_seq j y hy_r02 (y_z z) (hyz_cl z)
      rw [hyz_grad z hz_ball] at ha
      have hsq0 : (mu0 / 2) * ‖y_z z - y‖ ^ 2 ≤ 0 := by simpa [z] using ha
      have hnorm0 : ‖y_z z - y‖ ^ 2 = 0 := le_antisymm
        (nonpos_of_mul_nonpos_right hsq0 (by positivity)) (sq_nonneg _)
      have hy_eq : y = y_z z :=
        (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))).symm
      rw [hy_eq]
      exact hu_ge_yz z hz_ball
    let ψ₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ u x₀
    have htouch0 : TouchesFromBelowOn Ω u ψ₀ x₀ := by
      rw [touchesFromBelowOn_iff]
      refine ⟨hx₀, rfl, nhdsWithin_le_nhds ?_⟩
      filter_upwards [Metric.ball_mem_nhds x₀ hr₁] with y hy
      exact hloc_min y hy
    obtain ⟨ψ_tilde, xs, _, hp_xs, hlhs_lim, _, hhess_xs, hev⟩ :=
      touches_sub_pow_four_seq hn hΩ hε hp_conv hp_cont hp_gt1 hg_conv hg_cont hv_conv
        hv_sol hx₀ contDiffOn_const htouch0
    have hψ0_hess : TauCeti.hessianOperator ψ₀ x₀ = 0 := by
      rw [← TauCeti.fderiv_gradient]
      have hf : ∇ ψ₀ = 0 := funext fun y ↦ by simp [ψ₀, gradient]
      rw [hf]; simp
    rw [hψ0_hess] at hhess_xs
    have hev_bnd : ∀ᶠ k in atTop,
        g_k k (xs k) - v_k k (xs k) ≤
          -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (TauCeti.hessianOperator ψ_tilde (xs k)).toLinearMap) +
            |p_k k (xs k) - 2| * ‖TauCeti.hessianOperator ψ_tilde (xs k)‖ := by
      filter_upwards [hev] with k hk
      have hrb := (rayleigh_quotient_bound hn (TauCeti.hessianOperator ψ_tilde (xs k))
        (∇ ψ_tilde (xs k)) (hε k)).2.2
      rw [regNormalizedPLaplaceOp_def] at hk
      have hsub_le : -(p_k k (xs k) - 2) *
          (⟪TauCeti.hessianOperator ψ_tilde (xs k) (∇ ψ_tilde (xs k)),
            ∇ ψ_tilde (xs k)⟫_ℝ / (‖∇ ψ_tilde (xs k)‖ ^ 2 + ε k)) ≤
          |p_k k (xs k) - 2| * ‖TauCeti.hessianOperator ψ_tilde (xs k)‖ := by
        have hmul := mul_le_mul_of_nonneg_left hrb (abs_nonneg (p_k k (xs k) - 2))
        calc
          -(p_k k (xs k) - 2) *
              (⟪TauCeti.hessianOperator ψ_tilde (xs k) (∇ ψ_tilde (xs k)),
                ∇ ψ_tilde (xs k)⟫_ℝ / (‖∇ ψ_tilde (xs k)‖ ^ 2 + ε k)) ≤
              |-(p_k k (xs k) - 2) *
                (⟪TauCeti.hessianOperator ψ_tilde (xs k) (∇ ψ_tilde (xs k)),
                  ∇ ψ_tilde (xs k)⟫_ℝ / (‖∇ ψ_tilde (xs k)‖ ^ 2 + ε k))| := le_abs_self _
          _ = |p_k k (xs k) - 2| *
              |⟪TauCeti.hessianOperator ψ_tilde (xs k) (∇ ψ_tilde (xs k)),
                ∇ ψ_tilde (xs k)⟫_ℝ / (‖∇ ψ_tilde (xs k)‖ ^ 2 + ε k)| := by
              rw [abs_mul, abs_neg]
          _ ≤ |p_k k (xs k) - 2| * ‖TauCeti.hessianOperator ψ_tilde (xs k)‖ := hmul
      linarith
    have hrhs_zero : Tendsto (fun k ↦
        -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (TauCeti.hessianOperator ψ_tilde (xs k)).toLinearMap) +
          |p_k k (xs k) - 2| * ‖TauCeti.hessianOperator ψ_tilde (xs k)‖) atTop (𝓝 0) := by
      have htr0 : Tendsto (fun k ↦
          -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (TauCeti.hessianOperator ψ_tilde (xs k)).toLinearMap)) atTop (𝓝 0) := by
        simpa using ((continuous_trace_clm n).continuousAt.tendsto.comp hhess_xs).neg
      have hp_abs : Tendsto (fun k ↦ |p_k k (xs k) - 2|) atTop (𝓝 |p x₀ - 2|) :=
        (hp_xs.sub (tendsto_const_nhds (x := (2 : ℝ)))).abs
      simpa using htr0.add (hp_abs.mul hhess_xs.norm)
    have hle_zero : g x₀ - u x₀ ≤ 0 := le_of_tendsto_of_tendsto hlhs_lim hrhs_zero hev_bnd
    rw [negNormalizedPLaplaceUpper_zero_of_lt_two hp_lt2]
    have htr_le := trace_le_dim_mul_symmMaxEigenvalue hn X
    have hnp : (0 : ℝ) ≤ (n : ℝ) + p x₀ - 2 := by
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [hp_gt1 x₀ hx₀]
    have hnonneg : 0 ≤ -((n : ℝ) + p x₀ - 2) * symmMaxEigenvalue X := by
      have hlam_X_neg : symmMaxEigenvalue X < 0 := hlam_neg
      nlinarith [hnp]
    linarith
  · push Not at hsub4b
    have hδ_step : ∀ j : ℕ, g x₀ - u x₀ ≤
        -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (X - δ_seq j • ContinuousLinearMap.id ℝ _).toLinearMap) -
          (p x₀ - 2) * (symmMaxEigenvalue X - δ_seq j) := fun j ↦ by
      let δ := δ_seq j
      let r₀ := r_seq j
      have hr₀ : 0 < r₀ := hr_seq j
      have hδ_pos : 0 < δ := by dsimp [δ, δ_seq]; positivity
      obtain ⟨hΦ_cd, _, hΦ_hess⟩ := phi_delta_props hΩ hφ x₀ δ
      let Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ φ y - (δ / 2) * ‖y - x₀‖ ^ 2
      have hΦ_at : ContDiffAt ℝ 2 Φ x₀ := hΦ_cd.contDiffAt (hΩ.mem_nhds hx₀)
      have hhess_cont : ContinuousAt (TauCeti.hessianOperator Φ) x₀ := by
        rw [show TauCeti.hessianOperator Φ = fderiv ℝ (∇ Φ) from
          funext fun y ↦ (TauCeti.fderiv_gradient Φ y).symm]
        exact hΦ_at.continuousAt_fderiv_gradient le_rfl
      have hΦ_x0_hess : TauCeti.hessianOperator Φ x₀ =
          X - δ • ContinuousLinearMap.id ℝ _ := hΦ_hess x₀ hx₀
      let ρ_seq : ℕ → ℝ := fun m ↦ (δ * r₀ / 8) / ((m : ℝ) + 1)
      have hpick : ∀ m : ℕ, ∃ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (ρ_seq m),
          ∃ y ∈ closedBall x₀ (r₀ / 2),
            IsMinOn (fun t ↦ u t - Φ t - ⟪z, t - x₀⟫_ℝ) (closedBall x₀ (r₀ / 2)) y ∧
              ∇ Φ y + z ≠ 0 := fun m ↦ by
        have hρm_pos : 0 < ρ_seq m := by dsimp [ρ_seq]; positivity
        have hρm_lt : ρ_seq m < δ * r₀ / 4 := by
          dsimp [ρ_seq]
          exact (div_le_self (by positivity) (by linarith)).trans_lt
            (by linarith [mul_pos hδ_pos hr₀])
        have hc := hsub4b j (ρ_seq m) hρm_pos hρm_lt
        dsimp only at hc
        push Not at hc
        exact hc
      choose z_seq hz_ball y_seq hy_cl hy_min hy_grad_ne using hpick
      have hz_lim : Tendsto z_seq atTop (𝓝 0) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (g := ρ_seq) (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ?_
        · have hzm := hz_ball m
          rw [mem_ball, dist_zero_right] at hzm
          simpa using hzm.le
        · exact tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hy_rad : ∀ m, ‖y_seq m - x₀‖ ≤ (2 / δ) * ‖z_seq m‖ := fun m ↦ by
        have hm0 : u (y_seq m) - Φ (y_seq m) - ⟪z_seq m, y_seq m - x₀⟫_ℝ ≤
            u x₀ - Φ x₀ - ⟪z_seq m, x₀ - x₀⟫_ℝ :=
          hy_min m (mem_closedBall_self (by positivity : 0 ≤ r₀ / 2))
        have hx0_uφ : u x₀ - Φ x₀ - ⟪z_seq m, x₀ - x₀⟫_ℝ = 0 := by
          rw [touchesFromBelowOn_iff] at htouch; simp [Φ, htouch.2.1]
        rw [hx0_uφ] at hm0
        have hφ_le :=
          (hcl_seq j (y_seq m) (closedBall_subset_closedBall (by linarith) (hy_cl m))).2
        have hquad : (δ / 2) * ‖y_seq m - x₀‖ ^ 2 ≤ ‖z_seq m‖ * ‖y_seq m - x₀‖ := by
          calc
            (δ / 2) * ‖y_seq m - x₀‖ ^ 2 = φ (y_seq m) - Φ (y_seq m) := by dsimp [Φ]; ring
            _ ≤ u (y_seq m) - Φ (y_seq m) := by linarith
            _ ≤ ⟪z_seq m, y_seq m - x₀⟫_ℝ := by linarith
            _ ≤ ‖z_seq m‖ * ‖y_seq m - x₀‖ := real_inner_le_norm _ _
        rcases eq_or_lt_of_le (norm_nonneg (y_seq m - x₀)) with h0 | hpos
        · rw [← h0]; positivity
        · rw [sq] at hquad
          have := le_of_mul_le_mul_right (by linarith :
            (δ / 2) * ‖y_seq m - x₀‖ * ‖y_seq m - x₀‖ ≤ ‖z_seq m‖ * ‖y_seq m - x₀‖) hpos
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]; linarith
      have hy_lim : Tendsto y_seq atTop (𝓝 x₀) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) hy_rad ?_
        simpa using (tendsto_const_nhds.mul hz_lim.norm)
      have hy_ball : ∀ m, y_seq m ∈ ball x₀ (r₀ / 2) := fun m ↦ by
        rw [mem_ball, dist_eq_norm]
        have hz_lt : ‖z_seq m‖ < δ * r₀ / 4 := by
          have hρm_lt : ρ_seq m < δ * r₀ / 4 := by
            dsimp [ρ_seq]
            exact (div_le_self (by positivity) (by linarith)).trans_lt
              (by linarith [mul_pos hδ_pos hr₀])
          exact lt_trans (by simpa [mem_ball, dist_zero_right] using hz_ball m) hρm_lt
        calc
          ‖y_seq m - x₀‖ ≤ (2 / δ) * ‖z_seq m‖ := hy_rad m
          _ < (2 / δ) * (δ * r₀ / 4) := mul_lt_mul_of_pos_left hz_lt (by positivity)
          _ = r₀ / 2 := by field_simp [hδ_pos.ne']; ring
      have hm_bound : ∀ m, g (y_seq m) - u (y_seq m) ≤
          negNormalizedPLaplaceUpper (p (y_seq m)) (∇ Φ (y_seq m) + z_seq m)
            (TauCeti.hessianOperator Φ (y_seq m)) := fun m ↦
        perturbed_min_seq_nonzero_grad_step hn hΩ hε hε_lim hp_conv hp_cont hp_gt1
          hg_conv hg_cont hv_conv hv_sol hΦ_cd
          (fun y hy ↦ (hcl_seq j y (closedBall_subset_closedBall (by linarith) hy)).1)
          (hy_ball m) (hy_min m) (hy_grad_ne m)
      have hp_ym : Tendsto (fun m ↦ p (y_seq m)) atTop (𝓝 (p x₀)) :=
        (hp_cont.continuousAt (hΩ.mem_nhds hx₀)).tendsto.comp hy_lim
      have hp_ev : ∀ᶠ m in atTop, p (y_seq m) < 2 :=
        hp_ym.eventually (Iio_mem_nhds hp_lt2)
      have hm_max_bound : ∀ᶠ m in atTop, g (y_seq m) - u (y_seq m) ≤
          -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (TauCeti.hessianOperator Φ (y_seq m)).toLinearMap) -
            (p (y_seq m) - 2) * symmMaxEigenvalue (TauCeti.hessianOperator Φ (y_seq m)) := by
        filter_upwards [hp_ev] with m hpm
        have hm := hm_bound m
        rw [negNormalizedPLaplaceUpper_of_ne_zero _ (hy_grad_ne m),
          regNormalizedPLaplaceOp_def, add_zero] at hm
        let qm := ∇ Φ (y_seq m) + z_seq m
        have hqn : 0 < ‖qm‖ := norm_pos_iff.mpr (hy_grad_ne m)
        let ηm := ‖qm‖⁻¹ • qm
        have hηm : ‖ηm‖ = 1 := by
          simp [ηm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqn.le),
            inv_mul_cancel₀ hqn.ne']
        have hq_eq : ⟪TauCeti.hessianOperator Φ (y_seq m) qm, qm⟫_ℝ / ‖qm‖ ^ 2 =
            ⟪TauCeti.hessianOperator Φ (y_seq m) ηm, ηm⟫_ℝ := by
          have hq' : qm = ‖qm‖ • ηm := by simp [ηm, smul_smul, mul_inv_cancel₀ hqn.ne']
          have hinner : ⟪TauCeti.hessianOperator Φ (y_seq m) qm, qm⟫_ℝ =
              ‖qm‖ ^ 2 * ⟪TauCeti.hessianOperator Φ (y_seq m) ηm, ηm⟫_ℝ := by
            conv_lhs => rw [hq', map_smul, real_inner_smul_left, real_inner_smul_right]
            ring
          rw [hinner]
          field_simp [hqn.ne']
        have hmax_qm := inner_le_symmMaxEigenvalue_of_mem_sphere
          (TauCeti.hessianOperator Φ (y_seq m)) (mem_sphere_zero_iff_norm.mpr hηm)
        rw [← hq_eq] at hmax_qm
        have hmul : (p (y_seq m) - 2) * symmMaxEigenvalue _ ≤ (p (y_seq m) - 2) * _ :=
          mul_le_mul_of_nonpos_left hmax_qm (sub_nonpos.mpr hpm.le)
        linarith
      have hg_ym := (hg_cont.continuousAt (hΩ.mem_nhds hx₀)).tendsto.comp hy_lim
      have hu_ym := (hu_cont.continuousAt (hΩ.mem_nhds hx₀)).tendsto.comp hy_lim
      have hhess_ym := hhess_cont.tendsto.comp hy_lim
      have htr_ym := ((continuous_trace_clm n).continuousAt.tendsto.comp hhess_ym).neg
      have hmax_ym : Tendsto (fun m ↦ symmMaxEigenvalue (TauCeti.hessianOperator Φ (y_seq m)))
          atTop (𝓝 (symmMaxEigenvalue X - δ)) := by
        rw [← symmMaxEigenvalue_sub_smul_id hn X δ, ← hΦ_x0_hess, Metric.tendsto_nhds]
        intro η hη
        filter_upwards [(Metric.tendsto_nhds.mp hhess_ym) η hη] with m hm
        rw [Real.dist_eq]
        rw [dist_eq_norm] at hm
        exact (abs_symmMaxEigenvalue_sub_le _ _).trans_lt hm
      have htr_eq : -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (TauCeti.hessianOperator Φ x₀).toLinearMap) =
          -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (X - δ • ContinuousLinearMap.id ℝ _).toLinearMap) := by
        rw [hΦ_x0_hess]
      have hrhs_ym : Tendsto (fun m ↦
          -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (TauCeti.hessianOperator Φ (y_seq m)).toLinearMap) -
            (p (y_seq m) - 2) * symmMaxEigenvalue (TauCeti.hessianOperator Φ (y_seq m))) atTop
          (𝓝 (-(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (X - δ • ContinuousLinearMap.id ℝ _).toLinearMap) -
              (p x₀ - 2) * (symmMaxEigenvalue X - δ))) := by
        rw [← htr_eq]
        exact htr_ym.sub ((hp_ym.sub (tendsto_const_nhds (x := (2 : ℝ)))).mul hmax_ym)
      exact le_of_tendsto_of_tendsto (hg_ym.sub hu_ym) hrhs_ym hm_max_bound
    have hδ_zero : Tendsto δ_seq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hX_δ_lim : Tendsto (fun j ↦ X - δ_seq j • ContinuousLinearMap.id ℝ _)
        atTop (𝓝 X) := by
      simpa using (tendsto_const_nhds (x := X)).sub
        (hδ_zero.smul_const (ContinuousLinearMap.id ℝ _))
    have hrhs_lim : Tendsto (fun j ↦
        -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (X - δ_seq j • ContinuousLinearMap.id ℝ _).toLinearMap) -
          (p x₀ - 2) * (symmMaxEigenvalue X - δ_seq j)) atTop
        (𝓝 (negNormalizedPLaplaceUpper (p x₀) 0 X)) := by
      rw [negNormalizedPLaplaceUpper_zero_of_lt_two hp_lt2]
      have htr_lim := ((continuous_trace_clm n).continuousAt.tendsto.comp hX_δ_lim).neg
      have hlam_lim : Tendsto (fun j ↦ symmMaxEigenvalue X - δ_seq j) atTop
          (𝓝 (symmMaxEigenvalue X)) := by
        simpa using (tendsto_const_nhds (x := symmMaxEigenvalue X)).sub hδ_zero
      exact htr_lim.sub ((tendsto_const_nhds (x := p x₀ - 2)).mul hlam_lim)
    exact ge_of_tendsto hrhs_lim (Eventually.of_forall hδ_step)

/-- Crandall–Lions stability for classical regularized solutions converging locally uniformly on an
open set $\Omega \subseteq \mathbb{R}^n$: the limit $u$ is a viscosity supersolution of
$-\Delta^N_{p(\cdot)} u = g - u$ in $\Omega$. -/
theorem isNormalizedPLaplaceViscositySupersolution_of_tendstoLocallyUniformlyOn {n : ℕ}
    (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {p_k g_k v_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p g u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp_conv : TendstoLocallyUniformlyOn p_k p atTop Ω) (hp_cont : ContinuousOn p Ω)
    (hp_gt1 : ∀ x ∈ Ω, 1 < p x)
    (hg_conv : TendstoLocallyUniformlyOn g_k g atTop Ω) (hg_cont : ContinuousOn g Ω)
    (hv_conv : TendstoLocallyUniformlyOn v_k u atTop Ω)
    (hv_sol : ∀ k, IsClassicalRegNormalizedPLaplaceSolution Ω (p_k k) (g_k k) (ε k) (v_k k)) :
    IsNormalizedPLaplaceViscositySupersolution Ω p (fun x ↦ g x - u x) u := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)
  have hu_cont : ContinuousOn u Ω :=
    hv_conv.continuousOn (.of_forall fun k ↦
      (isClassicalRegNormalizedPLaplaceSolution_iff.mp (hv_sol k)).1.continuousOn)
  rw [isNormalizedPLaplaceViscositySupersolution_def]
  refine ⟨hu_cont.lowerSemicontinuousOn, fun x₀ hx₀ φ hφ htouch ↦ ?_⟩
  by_cases hgrad : ∇ φ x₀ ≠ 0
  · exact negNormalizedPLaplaceUpper_touch_of_grad_ne_zero hn hΩ hε hε_lim hp_conv hp_cont hp_gt1
      hg_conv hg_cont hv_conv hv_sol hx₀ hφ htouch hgrad
  · push Not at hgrad
    let X := TauCeti.hessianOperator φ x₀
    by_cases heasy : p x₀ = 2 ∨ (2 < p x₀ ∧ symmMinEigenvalue X ≤ 0) ∨
        (p x₀ < 2 ∧ 0 ≤ symmMaxEigenvalue X)
    · simpa [hgrad] using negNormalizedPLaplaceUpper_touch_of_easy_crit hn hΩ hε hp_conv hp_cont
        hp_gt1 hg_conv hg_cont hv_conv hv_sol hx₀ hφ htouch heasy
    · rw [hgrad]
      have hhard : (2 < p x₀ ∧ 0 < symmMinEigenvalue X) ∨
          (p x₀ < 2 ∧ symmMaxEigenvalue X < 0) := by
        rcases lt_trichotomy (p x₀) 2 with hp_lt | hp_eq | hp_gt
        · right
          refine ⟨hp_lt, lt_of_not_ge fun h0 ↦ heasy (Or.inr (Or.inr ⟨hp_lt, h0⟩))⟩
        · exact False.elim (heasy (Or.inl hp_eq))
        · left
          refine ⟨hp_gt, lt_of_not_ge fun h0 ↦ heasy (Or.inr (Or.inl ⟨hp_gt, h0⟩))⟩
      rcases hhard with ⟨hp_gt2, hlam_pos⟩ | ⟨hp_lt2, hlam_neg⟩
      · exact negNormalizedPLaplaceUpper_touch_of_gt_two_pos_minEig hn hΩ hε hε_lim hp_conv
          hp_cont hp_gt1 hg_conv hg_cont hv_conv hv_sol hu_cont hx₀ hφ htouch hgrad hp_gt2
          hlam_pos
      · exact negNormalizedPLaplaceUpper_touch_of_lt_two_neg_maxEig hn hΩ hε hε_lim hp_conv
          hp_cont hp_gt1 hg_conv hg_cont hv_conv hv_sol hu_cont hx₀ hφ htouch hgrad hp_lt2
          hlam_neg

private lemma negNormalizedPLaplaceLower_eq_neg_upper {n : ℕ} (hn : 2 ≤ n)
    (p : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    negNormalizedPLaplaceLower p q X = -negNormalizedPLaplaceUpper p (-q) (-X) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)
  by_cases hq : q = 0
  · subst hq
    rw [neg_zero]
    by_cases hp : 2 ≤ p
    · rw [negNormalizedPLaplaceLower_zero_of_two_le hp,
        negNormalizedPLaplaceUpper_zero_of_two_le hp,
        ContinuousLinearMap.toLinearMap_neg, map_neg, symmMinEigenvalue_neg]
      ring
    · push Not at hp
      rw [negNormalizedPLaplaceLower_zero_of_lt_two hp,
        negNormalizedPLaplaceUpper_zero_of_lt_two hp,
        ContinuousLinearMap.toLinearMap_neg, map_neg, symmMaxEigenvalue_neg]
      ring
  · rw [negNormalizedPLaplaceLower_of_ne_zero p hq,
      negNormalizedPLaplaceUpper_of_ne_zero p (neg_ne_zero.mpr hq),
      regNormalizedPLaplaceOp_neg, neg_neg]

/-- Crandall–Lions stability for classical regularized solutions converging locally uniformly on an
open set $\Omega \subseteq \mathbb{R}^n$: the limit $u$ is a viscosity subsolution of
$-\Delta^N_{p(\cdot)} u = g - u$ in $\Omega$. -/
theorem isNormalizedPLaplaceViscositySubsolution_of_tendstoLocallyUniformlyOn {n : ℕ}
    (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {p_k g_k v_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p g u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp_conv : TendstoLocallyUniformlyOn p_k p atTop Ω) (hp_cont : ContinuousOn p Ω)
    (hp_gt1 : ∀ x ∈ Ω, 1 < p x)
    (hg_conv : TendstoLocallyUniformlyOn g_k g atTop Ω) (hg_cont : ContinuousOn g Ω)
    (hv_conv : TendstoLocallyUniformlyOn v_k u atTop Ω)
    (hv_sol : ∀ k, IsClassicalRegNormalizedPLaplaceSolution Ω (p_k k) (g_k k) (ε k) (v_k k)) :
    IsNormalizedPLaplaceViscositySubsolution Ω p (fun x ↦ g x - u x) u := by
  have hu_cont : ContinuousOn u Ω :=
    hv_conv.continuousOn (.of_forall fun k ↦
      (isClassicalRegNormalizedPLaplaceSolution_iff.mp (hv_sol k)).1.continuousOn)
  have hsuper := isNormalizedPLaplaceViscositySupersolution_of_tendstoLocallyUniformlyOn hn hΩ
    hε hε_lim hp_conv hp_cont hp_gt1
    (uniformContinuous_neg.comp_tendstoLocallyUniformlyOn hg_conv) hg_cont.neg
    (uniformContinuous_neg.comp_tendstoLocallyUniformlyOn hv_conv)
    (fun k ↦ isClassicalRegNormalizedPLaplaceSolution_neg (hv_sol k))
  rw [isNormalizedPLaplaceViscositySubsolution_iff_localMax hΩ]
  refine ⟨hu_cont.upperSemicontinuousOn, fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
  have hsuper_min := ((isNormalizedPLaplaceViscositySupersolution_iff_isLocalMin hΩ).mp hsuper).2
  have hmin : IsLocalMin (fun y ↦ (-u) y - (-φ) y) x₀ :=
    hmax.mono fun y hy ↦ by dsimp at hy ⊢; linarith
  have hres := hsuper_min x₀ hx₀ (-φ) hφ.neg hmin
  have hgrad_neg : ∇ (-φ) x₀ = -∇ φ x₀ := by simp [gradient, fderiv_neg]
  have hhess_neg : TauCeti.hessianOperator (-φ) x₀ = -TauCeti.hessianOperator φ x₀ := by
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
      show ∇ (-φ) = -∇ φ from funext fun t ↦ by simp [gradient, fderiv_neg], fderiv_neg]
  rw [hgrad_neg, hhess_neg] at hres
  rw [negNormalizedPLaplaceLower_eq_neg_upper hn]
  dsimp at hres ⊢
  linarith

/-- Crandall–Lions stability for classical regularized solutions converging locally uniformly on an
open set $\Omega \subseteq \mathbb{R}^n$: the limit $u$ is a viscosity solution of
$-\Delta^N_{p(\cdot)} u = g - u$ in $\Omega$. -/
theorem isNormalizedPLaplaceViscositySolution_of_tendstoLocallyUniformlyOn {n : ℕ}
    (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {p_k g_k v_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p g u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp_conv : TendstoLocallyUniformlyOn p_k p atTop Ω) (hp_cont : ContinuousOn p Ω)
    (hp_gt1 : ∀ x ∈ Ω, 1 < p x)
    (hg_conv : TendstoLocallyUniformlyOn g_k g atTop Ω) (hg_cont : ContinuousOn g Ω)
    (hv_conv : TendstoLocallyUniformlyOn v_k u atTop Ω)
    (hv_sol : ∀ k, IsClassicalRegNormalizedPLaplaceSolution Ω (p_k k) (g_k k) (ε k) (v_k k)) :
    IsNormalizedPLaplaceViscositySolution Ω p (fun x ↦ g x - u x) u := by
  have hu_cont : ContinuousOn u Ω :=
    hv_conv.continuousOn (.of_forall fun k ↦
      (isClassicalRegNormalizedPLaplaceSolution_iff.mp (hv_sol k)).1.continuousOn)
  exact isNormalizedPLaplaceViscositySolution_iff.mpr ⟨hu_cont,
    isNormalizedPLaplaceViscositySupersolution_of_tendstoLocallyUniformlyOn hn hΩ hε hε_lim
      hp_conv hp_cont hp_gt1 hg_conv hg_cont hv_conv hv_sol,
    isNormalizedPLaplaceViscositySubsolution_of_tendstoLocallyUniformlyOn hn hΩ hε hε_lim
      hp_conv hp_cont hp_gt1 hg_conv hg_cont hv_conv hv_sol⟩

end ViscosityStability

end Papers.arxiv_2403_03784
