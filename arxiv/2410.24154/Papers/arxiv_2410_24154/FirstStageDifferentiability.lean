/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Hassaan Hashmi,
   Dionysis Kalogerias, "Data-Driven Learning of Two-Stage Beamformers in Passive IRS-Assisted
   Systems with Inexact Oracles", arXiv:2410.24154 (v1), https://arxiv.org/abs/2410.24154.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_24154.FirstStageRegularity

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# First-Stage Objective Regularity, Differentiability, and Weak Concavity

Formalizes Theorem 1 (`\label{thm: gradient of f}`, `iZoSGA_TWC.tex:229-243`) of Pougkakiotis,
Hashmi, and Kalogerias (`arXiv:2410.24154v1`):

1. **Envelope differentiability and gradient invariance**: at every interior point (`θ ∈ U`
   under `TwoStageAssumptions`, or `θ ∈ interior Θ` under `LiteralTwoStageAssumptions`),
   `secondStageVal` is differentiable with gradient `compGrad F H W* θ ω'` independent of the
   choice of maximizer `W* ∈ secondStageArgMax F W_set H θ ω'`.
2. **First-stage differentiability (`hasGradientAt_firstStageObj`)**: `firstStageObj` is
   differentiable on `U` (resp. `interior Θ`) with
   `∇_θ f(θ) = E[compGrad F H (W*(θ, ω)) θ ω]` for any (even non-measurable) `W*(θ, ω)` taking
   values in `secondStageArgMax` `P`-a.e.
3. **Second-stage weak convexity and first-stage weak concavity**: existence of a positive
   weak-convexity modulus `ρhat > 0` for `secondStageVal` on `U` (and `Θ` under
   `LiteralTwoStageAssumptions`), and `ρ`-weak concavity (and `ρ`-weak convexity) of
   `firstStageObj` for `ρ = max(E[ρtilde], E[ρhat])`, as well as continuity of `∇ f`
   (`continuousOn_gradient_firstStageObj`).

## Main declarations

- `hasGradientAt_secondStageVal`, `compGrad_eq_of_mem_secondStageArgMax`
- `hasGradientAt_firstStageObj`, `gradient_firstStageObj`,
  `hasGradientAt_firstStageObj_interior`, `gradient_firstStageObj_interior`
- `exists_isWeaklyConvexOn_secondStageVal`, `exists_isWeaklyConvexOn_secondStageVal_literal`,
  `isWeaklyConcaveOn_firstStageObj_of_rho`, `isWeaklyConcaveOn_firstStageObj_of_rho_literal`
- `continuousOn_gradient_firstStageObj`, `thm_gradient_firstStageObj`,
  `thm_gradient_firstStageObj_interior`

## Source correspondence

- `iZoSGA_TWC.tex:229-243` (`\label{thm: gradient of f}`, `\eqref{eqn: gradient of f}`, Theorem 1
  and Remark 1): `thm_gradient_firstStageObj`, `thm_gradient_firstStageObj_interior`,
  `hasGradientAt_firstStageObj`, `exists_isWeaklyConvexOn_secondStageVal`,
  `isWeaklyConcaveOn_firstStageObj_of_rho`.

## Formalization Notes

Under `LiteralTwoStageAssumptions` (weak concavity only on compact `Θ`), full-space
differentiability of `firstStageObj` and maximizer-choice invariance of `compGrad` fail at
boundary points `θ ∈ ∂Θ` (`erratum1_counterexample` in `DomainCounterexamples.lean`; see
`README.md#formalization-notes` §1). Both hold on `interior Θ` under
`LiteralTwoStageAssumptions` and on all of `Θ` under `TwoStageAssumptions`.
-/

public section

namespace Papers.arxiv_2410_24154

open Complex Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace NNReal

/-! ### 1. Convexity, Weak Convexity/Concavity, and Majorized Envelope Helpers -/

section EnvelopeAndWeakConvexityHelpers

private lemma hasStrictFDerivAt_half_norm_sq {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [CompleteSpace E'] (c : ℝ) (x : E') :
    HasStrictFDerivAt (fun w : E' ↦ (c / 2) * ‖w‖ ^ 2)
      (InnerProductSpace.toDual ℝ E' (c • x)) x := by
  convert (hasStrictFDerivAt_norm_sq x).const_mul (c / 2) using 1
  ext u
  simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  ring

private lemma hasGradientAt_half_norm_sq {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [CompleteSpace E'] (c : ℝ) (x : E') :
    HasGradientAt (fun w : E' ↦ (c / 2) * ‖w‖ ^ 2) (c • x) x :=
  hasGradientAt_iff_hasFDerivAt.2 (hasStrictFDerivAt_half_norm_sq c x).hasFDerivAt

private lemma inner_sub_le_of_convexOn_hasGradientAt {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [CompleteSpace E'] {s : Set E'} {ψ : E' → ℝ} {g x y : E'}
    (hψ : ConvexOn ℝ s ψ) (hx : x ∈ s) (hy : y ∈ s) (hg : HasGradientAt ψ g x) :
    ⟪g, y - x⟫ ≤ ψ y - ψ x := by
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ (x + t • (y - x)) - ψ x))
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪g, y - x⟫) := by
    have hline := (hasDerivAt_line (v := y - x) hg.hasFDerivAt).tendsto_slope_zero_right
    simpa [smul_eq_mul, InnerProductSpace.toDual_apply_apply] using hline
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t⁻¹ * (ψ (x + t • (y - x)) - ψ x) ≤ ψ y - ψ x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem : x + t • (y - x) = (1 - t) • x + t • y := by module
    have hconv := hψ.2 hx hy (show 0 ≤ 1 - t by linarith [ht.2]) ht.1.le (by ring)
    rw [← hmem] at hconv
    simp only [smul_eq_mul] at hconv
    have hdiff : ψ (x + t • (y - x)) - ψ x ≤ t * (ψ y - ψ x) := by linarith
    calc t⁻¹ * (ψ (x + t • (y - x)) - ψ x) ≤ t⁻¹ * (t * (ψ y - ψ x)) :=
          mul_le_mul_of_nonneg_left hdiff (inv_nonneg.2 ht.1.le)
      _ = ψ y - ψ x := by field_simp [ht.1.ne']
  exact le_of_tendsto htend hev

private lemma quad_lower_upper_of_weaklyConvex_weaklyConcave {E' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E']
    {s : Set E'} {g : E' → ℝ} {ρ₁ ρ₂ : ℝ} {x y gx : E'}
    (hg_wcx : NonsmoothOptimization.IsWeaklyConvexOn ρ₁ s g)
    (hg_wcc : NonsmoothOptimization.IsWeaklyConcaveOn ρ₂ s g)
    (hx : x ∈ s) (hy : y ∈ s) (hgx : HasGradientAt g gx x) :
    g x + ⟪gx, y - x⟫ - (ρ₁ / 2) * ‖y - x‖ ^ 2 ≤ g y ∧
      g y ≤ g x + ⟪gx, y - x⟫ + (ρ₂ / 2) * ‖y - x‖ ^ 2 := by
  have hnorm_id : ‖y‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, y - x⟫ = ‖y - x‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm y x]
    ring
  have h1 : g x + ⟪gx, y - x⟫ - (ρ₁ / 2) * ‖y - x‖ ^ 2 ≤ g y := by
    have hfd1 : HasFDerivAt (fun z ↦ g z + (ρ₁ / 2) * ‖z‖ ^ 2)
        (InnerProductSpace.toDual ℝ E' (gx + ρ₁ • x)) x := by
      convert hgx.hasFDerivAt.fun_add (hasStrictFDerivAt_half_norm_sq ρ₁ x).hasFDerivAt using 1
      simp only [map_add]
    have hgrad1 : HasGradientAt (fun z ↦ g z + (ρ₁ / 2) * ‖z‖ ^ 2) (gx + ρ₁ • x) x :=
      hasGradientAt_iff_hasFDerivAt.2 hfd1
    have hsub := inner_sub_le_of_convexOn_hasGradientAt
      (NonsmoothOptimization.isWeaklyConvexOn_iff.1 hg_wcx) hx hy hgrad1
    rw [inner_add_left, real_inner_smul_left] at hsub
    have hid1 := congrArg ((ρ₁ / 2) * ·) hnorm_id
    linarith
  have h2 : g y ≤ g x + ⟪gx, y - x⟫ + (ρ₂ / 2) * ‖y - x‖ ^ 2 := by
    have hneg_grad : HasGradientAt (-g) (-gx) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      simpa only [map_neg] using hgx.hasFDerivAt.neg
    have hfd2 : HasFDerivAt (fun z ↦ -g z + (ρ₂ / 2) * ‖z‖ ^ 2)
        (InnerProductSpace.toDual ℝ E' (-gx + ρ₂ • x)) x := by
      convert hneg_grad.hasFDerivAt.fun_add
        (hasStrictFDerivAt_half_norm_sq ρ₂ x).hasFDerivAt using 1
      simp only [map_add]
    have hgrad2 : HasGradientAt (fun z ↦ -g z + (ρ₂ / 2) * ‖z‖ ^ 2) (-gx + ρ₂ • x) x :=
      hasGradientAt_iff_hasFDerivAt.2 hfd2
    have hsub := inner_sub_le_of_convexOn_hasGradientAt
      (NonsmoothOptimization.isWeaklyConvexOn_iff.1 hg_wcc) hx hy hgrad2
    rw [inner_add_left, inner_neg_left, real_inner_smul_left] at hsub
    simp only [Pi.neg_apply] at hsub
    have hid2 := congrArg ((ρ₂ / 2) * ·) hnorm_id
    linarith
  exact ⟨h1, h2⟩

private lemma continuousOn_gradient_of_isWeaklyConvexOn_of_isWeaklyConcaveOn
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E']
    {s : Set E'} {g : E' → ℝ} {ρ₁ ρ₂ : ℝ}
    (hs_open : IsOpen s) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hg_wcx : NonsmoothOptimization.IsWeaklyConvexOn ρ₁ s g)
    (hg_wcc : NonsmoothOptimization.IsWeaklyConcaveOn ρ₂ s g)
    (hg_diff : ∀ x ∈ s, DifferentiableAt ℝ g x) :
    ContinuousOn (gradient g) s := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.1 (hs_open.mem_nhds hx)
  have hloc : ∀ y ∈ ball x (δ / 2),
      ‖gradient g y - gradient g x‖ ≤ (2 * ρ₁ + ρ₂) * ‖y - x‖ := fun y hy ↦ by
    by_cases hyx : y = x
    · subst hyx; simp
    have hy_s : y ∈ s := hδ_sub (ball_subset_ball (by linarith) hy)
    have ht_pos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
    set gx := gradient g x
    set gy := gradient g y
    have hgx : HasGradientAt g gx x := (hg_diff x hx).hasGradientAt
    have hgy : HasGradientAt g gy y := (hg_diff y hy_s).hasGradientAt
    by_cases hgd : gy = gx
    · rw [hgd, sub_self, norm_zero]
      exact mul_nonneg (by linarith) (norm_nonneg _)
    set t : ℝ := ‖y - x‖
    set w : E' := (‖gx - gy‖)⁻¹ • (gx - gy)
    have hgd_pos : 0 < ‖gx - gy‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hgd))
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hgd_pos.le), inv_mul_cancel₀ hgd_pos.ne']
    have hgw : ⟪gx - gy, w⟫ = ‖gx - gy‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div,
        sq, mul_div_cancel_right₀ _ hgd_pos.ne']
    have hz_ball : y + t • w ∈ ball x δ := by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      calc ‖(y + t • w) - x‖ = ‖(y - x) + t • w‖ := by congr 1; abel
        _ ≤ ‖y - x‖ + ‖t • w‖ := norm_add_le _ _
        _ = ‖y - x‖ + t * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        _ = 2 * ‖y - x‖ := by rw [hw_norm, mul_one]; ring
        _ < δ := by linarith
    have hz_s : y + t • w ∈ s := hδ_sub hz_ball
    have hq1 := (quad_lower_upper_of_weaklyConvex_weaklyConcave hg_wcx hg_wcc hx hz_s hgx).1
    have hq2 := (quad_lower_upper_of_weaklyConvex_weaklyConcave hg_wcx hg_wcc hy_s hz_s hgy).2
    have hq3 := (quad_lower_upper_of_weaklyConvex_weaklyConcave hg_wcx hg_wcc hx hy_s hgx).2
    have hnorm_z : ‖(y + t • w) - x‖ ^ 2 ≤ 4 * t ^ 2 := by
      have hsub_eq : (y + t • w) - x = (y - x) + t • w := by abel
      rw [hsub_eq, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, hw_norm,
        real_inner_smul_right]
      have hin : ⟪y - x, w⟫ ≤ t := by
        simpa [t, hw_norm] using real_inner_le_norm (y - x) w
      nlinarith
    have hnorm_tw : ‖t • w‖ ^ 2 = t ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hw_norm, mul_one]
    have h1_le : g x + ⟪gx, y - x⟫ + t * ⟪gx, w⟫ - 2 * ρ₁ * t ^ 2 ≤ g (y + t • w) := by
      have hid1 : ⟪gx, (y + t • w) - x⟫ = ⟪gx, y - x⟫ + t * ⟪gx, w⟫ := by
        rw [show (y + t • w) - x = (y - x) + t • w by abel, inner_add_right,
          real_inner_smul_right]
      have hid2 : (ρ₁ / 2) * ‖(y + t • w) - x‖ ^ 2 ≤ 2 * ρ₁ * t ^ 2 := by nlinarith
      linarith
    have h2_le : g (y + t • w) ≤ g y + t * ⟪gy, w⟫ + (ρ₂ / 2) * t ^ 2 := by
      rw [show (y + t • w) - y = t • w by abel, real_inner_smul_right] at hq2
      rw [hnorm_tw] at hq2
      exact hq2
    have hmul : t * ‖gx - gy‖ ≤ (2 * ρ₁ + ρ₂) * t ^ 2 := by
      rw [← hgw, inner_sub_left]
      have : ‖y - x‖ ^ 2 = t ^ 2 := rfl
      linarith
    have hle_div : ‖gx - gy‖ ≤ (2 * ρ₁ + ρ₂) * t := by
      nlinarith [ht_pos]
    rwa [norm_sub_rev gy gx]
  rw [Metric.continuousAt_iff]
  intro ε hε
  let L : ℝ := 2 * ρ₁ + ρ₂ + 1
  have hL : 0 < L := by positivity
  refine ⟨min (δ / 2) (ε / L), lt_min (half_pos hδ_pos) (div_pos hε hL), fun y hy ↦ ?_⟩
  have hy1 : y ∈ ball x (δ / 2) := mem_ball.2 ((mem_ball.1 hy).trans_le (min_le_left _ _))
  have hy2 : dist y x < ε / L := (mem_ball.1 hy).trans_le (min_le_right _ _)
  rw [dist_eq_norm] at hy2 ⊢
  calc ‖gradient g y - gradient g x‖ ≤ (2 * ρ₁ + ρ₂) * ‖y - x‖ := hloc y hy1
    _ ≤ L * ‖y - x‖ := by
        gcongr; simp only [L]; linarith
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hy2 hL
    _ = ε := mul_div_cancel₀ _ hL.ne'

private lemma hasGradientAt_of_weaklyConcaveOn_majorized
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E']
    {s : Set E'} {g p : E' → ℝ} {ρ : ℝ} {θ₀ gp : E'}
    (hs_open : IsOpen s) (hx₀ : θ₀ ∈ s)
    (hg_wcc : NonsmoothOptimization.IsWeaklyConcaveOn ρ s g)
    (hp_le : ∀ θ ∈ s, p θ ≤ g θ) (hp_eq : p θ₀ = g θ₀)
    (hp_diff : HasGradientAt p gp θ₀) :
    HasGradientAt g gp θ₀ := by
  let ψ : E' → ℝ := fun θ ↦ -g θ + (ρ / 2) * ‖θ‖ ^ 2
  let q : E' → ℝ := fun θ ↦ -p θ + (ρ / 2) * ‖θ‖ ^ 2
  let L : E' →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E' (-gp + ρ • θ₀)
  have hψ_conv : ConvexOn ℝ s ψ := NonsmoothOptimization.isWeaklyConcaveOn_iff.1 hg_wcc
  have hψ_le_q : ∀ θ ∈ s, ψ θ ≤ q θ := fun θ hθ ↦ by
    dsimp [ψ, q]; linarith [hp_le θ hθ]
  have hψ_eq_q : ψ θ₀ = q θ₀ := by dsimp [ψ, q]; rw [hp_eq]
  have hq_fd : HasFDerivAt q L θ₀ := by
    have hneg : HasFDerivAt (-p) (InnerProductSpace.toDual ℝ E' (-gp)) θ₀ := by
      simpa only [map_neg] using hp_diff.hasFDerivAt.neg
    have hsum := hneg.add (hasStrictFDerivAt_half_norm_sq ρ θ₀).hasFDerivAt
    convert hsum using 1
    simp only [L, map_add]
  have hψ_fd : HasFDerivAt ψ L θ₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hq_pos := Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO_nhds_zero.1 hq_fd) hc
    have hq_neg : ∀ᶠ h in 𝓝 (0 : E'), ‖q (θ₀ - h) - q θ₀ - L (-h)‖ ≤ c * ‖h‖ := by
      have htend : Tendsto (fun h : E' ↦ -h) (𝓝 0) (𝓝 0) := by
        simpa using continuous_neg.tendsto (0 : E')
      filter_upwards [htend.eventually hq_pos] with h hh
      simpa [sub_eq_add_neg, norm_neg] using hh
    have hmem : ∀ᶠ h in 𝓝 (0 : E'), θ₀ + h ∈ s ∧ θ₀ - h ∈ s := by
      have hp1 : Tendsto (fun h : E' ↦ θ₀ + h) (𝓝 0) (𝓝 θ₀) := by
        simpa using (continuous_const_add θ₀).tendsto (0 : E')
      have hp2 : Tendsto (fun h : E' ↦ θ₀ - h) (𝓝 0) (𝓝 θ₀) := by
        simpa only [sub_zero, id_eq] using (tendsto_id (x := 𝓝 (0 : E'))).const_sub θ₀
      exact (hp1.eventually (hs_open.mem_nhds hx₀)).and (hp2.eventually (hs_open.mem_nhds hx₀))
    filter_upwards [hq_pos, hq_neg, hmem] with h hh_pos hh_neg ⟨hs1, hs2⟩
    have hmid : (1 / 2 : ℝ) • (θ₀ + h) + (1 / 2 : ℝ) • (θ₀ - h) = θ₀ := by module
    have hconv := hψ_conv.2 hs1 hs2
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    rw [hmid] at hconv
    simp only [smul_eq_mul] at hconv
    have h1 : ψ (θ₀ + h) - ψ θ₀ - L h ≤ q (θ₀ + h) - q θ₀ - L h := by
      linarith [hψ_le_q (θ₀ + h) hs1, hψ_eq_q]
    have h2 : -(ψ (θ₀ + h) - ψ θ₀ - L h) ≤ q (θ₀ - h) - q θ₀ - L (-h) := by
      have hLneg : L (-h) = -L h := map_neg L h
      linarith [hconv, hψ_le_q (θ₀ - h) hs2, hψ_eq_q]
    have hb1 : q (θ₀ + h) - q θ₀ - L h ≤ c * ‖h‖ :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hh_pos)
    have hb2 : q (θ₀ - h) - q θ₀ - L (-h) ≤ c * ‖h‖ :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hh_neg)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hdiff_fd : HasFDerivAt (fun θ ↦ -g θ)
      (InnerProductSpace.toDual ℝ E' (-gp)) θ₀ := by
    have hsub := hψ_fd.sub (hasStrictFDerivAt_half_norm_sq ρ θ₀).hasFDerivAt
    convert hsub using 1
    · ext θ; dsimp [ψ]; ring
    · simp only [L, map_add, add_sub_cancel_right]
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hdiff_fd.neg using 1
  · ext θ; simp
  · ext u; simp

private lemma isWeaklyConcaveOn_integral_of_ae {E' Ξ : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [MeasurableSpace Ξ] {P : Measure Ξ}
    {s : Set E'} {g : E' → Ξ → ℝ} {ρ_fn : Ξ → ℝ}
    (hs_conv : Convex ℝ s) (hρ_int : Integrable ρ_fn P)
    (hg_int : ∀ x ∈ s, Integrable (g x) P)
    (hg_wcc : ∀ᵐ ξ ∂P, NonsmoothOptimization.IsWeaklyConcaveOn (ρ_fn ξ) s (fun x ↦ g x ξ)) :
    NonsmoothOptimization.IsWeaklyConcaveOn (∫ ξ, ρ_fn ξ ∂P) s (fun x ↦ ∫ ξ, g x ξ ∂P) := by
  rw [NonsmoothOptimization.isWeaklyConcaveOn_iff]
  refine ⟨hs_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hz : a • x + b • y ∈ s := hs_conv hx hy ha hb hab
  have hneg_int : ∀ z ∈ s, Integrable (fun ξ ↦ -(g z ξ)) P := fun z hz' ↦ (hg_int z hz').neg
  have hquad_int : ∀ z : E', Integrable (fun ξ ↦ (ρ_fn ξ / 2) * ‖z‖ ^ 2) P := fun z ↦
    (hρ_int.div_const 2).mul_const (‖z‖ ^ 2)
  have hψ_int : ∀ z ∈ s, Integrable (fun ξ ↦ -(g z ξ) + (ρ_fn ξ / 2) * ‖z‖ ^ 2) P :=
    fun z hz' ↦ (hneg_int z hz').add (hquad_int z)
  have hψ_eq : ∀ z ∈ s,
      -(∫ ξ, g z ξ ∂P) + ((∫ ξ, ρ_fn ξ ∂P) / 2) * ‖z‖ ^ 2 =
        ∫ ξ, (-(g z ξ) + (ρ_fn ξ / 2) * ‖z‖ ^ 2) ∂P := fun z hz' ↦ by
    rw [integral_add (hneg_int z hz') (hquad_int z), integral_neg, integral_mul_const,
      integral_div]
  rw [hψ_eq (a • x + b • y) hz, hψ_eq x hx, hψ_eq y hy,
    ← integral_const_mul a, ← integral_const_mul b,
    ← integral_add ((hψ_int x hx).const_mul a) ((hψ_int y hy).const_mul b)]
  refine integral_mono_ae (hψ_int _ hz)
    (((hψ_int x hx).const_mul a).add ((hψ_int y hy).const_mul b)) ?_
  filter_upwards [hg_wcc] with ξ hξ
  have hc := (NonsmoothOptimization.isWeaklyConcaveOn_iff.1 hξ).2 hx hy ha hb hab
  simpa only [smul_eq_mul] using hc

private lemma isWeaklyConvexOn_integral_of_ae {E' Ξ : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [MeasurableSpace Ξ] {P : Measure Ξ}
    {s : Set E'} {g : E' → Ξ → ℝ} {ρ_fn : Ξ → ℝ}
    (hs_conv : Convex ℝ s) (hρ_int : Integrable ρ_fn P)
    (hg_int : ∀ x ∈ s, Integrable (g x) P)
    (hg_wcx : ∀ᵐ ξ ∂P, NonsmoothOptimization.IsWeaklyConvexOn (ρ_fn ξ) s (fun x ↦ g x ξ)) :
    NonsmoothOptimization.IsWeaklyConvexOn (∫ ξ, ρ_fn ξ ∂P) s (fun x ↦ ∫ ξ, g x ξ ∂P) := by
  rw [NonsmoothOptimization.isWeaklyConvexOn_iff]
  refine ⟨hs_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hz : a • x + b • y ∈ s := hs_conv hx hy ha hb hab
  have hquad_int : ∀ z : E', Integrable (fun ξ ↦ (ρ_fn ξ / 2) * ‖z‖ ^ 2) P := fun z ↦
    (hρ_int.div_const 2).mul_const (‖z‖ ^ 2)
  have hψ_int : ∀ z ∈ s, Integrable (fun ξ ↦ g z ξ + (ρ_fn ξ / 2) * ‖z‖ ^ 2) P :=
    fun z hz' ↦ (hg_int z hz').add (hquad_int z)
  have hψ_eq : ∀ z ∈ s,
      (∫ ξ, g z ξ ∂P) + ((∫ ξ, ρ_fn ξ ∂P) / 2) * ‖z‖ ^ 2 =
        ∫ ξ, (g z ξ + (ρ_fn ξ / 2) * ‖z‖ ^ 2) ∂P := fun z hz' ↦ by
    rw [integral_add (hg_int z hz') (hquad_int z), integral_mul_const, integral_div]
  rw [hψ_eq (a • x + b • y) hz, hψ_eq x hx, hψ_eq y hy,
    ← integral_const_mul a, ← integral_const_mul b,
    ← integral_add ((hψ_int x hx).const_mul a) ((hψ_int y hy).const_mul b)]
  refine integral_mono_ae (hψ_int _ hz)
    (((hψ_int x hx).const_mul a).add ((hψ_int y hy).const_mul b)) ?_
  filter_upwards [hg_wcx] with ξ hξ
  have hc := (NonsmoothOptimization.isWeaklyConvexOn_iff.1 hξ).2 hx hy ha hb hab
  simpa only [smul_eq_mul] using hc

private lemma integral_pos_of_ae_pos {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {φ : Ξ → ℝ} (hpos : ∀ᵐ ξ ∂P, 0 < φ ξ) (hint : Integrable φ P) :
    0 < ∫ ξ, φ ξ ∂P := by
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h ↦ h.le) hint]
  have hsupp : Function.support φ =ᵐ[P] (Set.univ : Set Ξ) := by
    rw [ae_eq_univ]
    filter_upwards [hpos] with ξ hξ
    simpa [Function.mem_support] using hξ.ne'
  rw [measure_congr hsupp, measure_univ]
  exact one_pos

end EnvelopeAndWeakConvexityHelpers

/-! ### 2. Envelope Differentiability, Gradient Invariance, and First-Stage Gradient -/

section FirstStageGradient

variable {S M_U : ℕ} {Ω Ξ : Type*}

private lemma hasGradientAt_secondStageVal_on
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {s : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {ρ_ω : ℝ} {θ₀ : ParamSpace S} {ω' : Ω} {Wstar : SignalSpace M_U}
    (hF_contDiff : ContDiff ℝ 2 (Function.uncurry F))
    (hW_ne : W_set.Nonempty) (hW_cpct : IsCompact W_set)
    (hs_open : IsOpen s) (hθ₀ : θ₀ ∈ s)
    (hω_diff : DifferentiableAt ℝ (fun θ' ↦ H θ' ω') θ₀)
    (hg_wcc : NonsmoothOptimization.IsWeaklyConcaveOn ρ_ω s
      (fun θ ↦ secondStageVal F W_set H θ ω'))
    (hWstar : Wstar ∈ secondStageArgMax F W_set H θ₀ ω') :
    HasGradientAt (fun θ ↦ secondStageVal F W_set H θ ω')
      (compGrad F H Wstar θ₀ ω') θ₀ := by
  have hF_diff : DifferentiableAt ℝ (F Wstar) (H θ₀ ω') :=
    (hF_contDiff.differentiable (by decide) (Wstar, H θ₀ ω')).comp (H θ₀ ω')
      (differentiableAt_const Wstar |>.prodMk differentiableAt_id)
  refine hasGradientAt_of_weaklyConcaveOn_majorized hs_open hθ₀ hg_wcc ?_ ?_
    (hasGradientAt_compObj hF_diff hω_diff)
  · intro θ _
    exact le_secondStageVal_of_mem
      (nonempty_argMax_of_contDiff H hF_contDiff hW_ne hW_cpct θ ω')
      (mem_secondStageArgMax_iff.1 hWstar).1
  · exact secondStageObj_eq_secondStageVal_of_mem hWstar

private lemma compGrad_eq_of_mem_secondStageArgMax_on
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {s : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {ρ_ω : ℝ} {θ₀ : ParamSpace S} {ω' : Ω} {W₁ W₂ : SignalSpace M_U}
    (hF_contDiff : ContDiff ℝ 2 (Function.uncurry F))
    (hW_ne : W_set.Nonempty) (hW_cpct : IsCompact W_set)
    (hs_open : IsOpen s) (hθ₀ : θ₀ ∈ s)
    (hω_diff : DifferentiableAt ℝ (fun θ' ↦ H θ' ω') θ₀)
    (hg_wcc : NonsmoothOptimization.IsWeaklyConcaveOn ρ_ω s
      (fun θ ↦ secondStageVal F W_set H θ ω'))
    (hW₁ : W₁ ∈ secondStageArgMax F W_set H θ₀ ω')
    (hW₂ : W₂ ∈ secondStageArgMax F W_set H θ₀ ω') :
    compGrad F H W₁ θ₀ ω' = compGrad F H W₂ θ₀ ω' := by
  have h1 := (hasGradientAt_secondStageVal_on hF_contDiff hW_ne hW_cpct hs_open hθ₀
    hω_diff hg_wcc hW₁).gradient
  have h2 := (hasGradientAt_secondStageVal_on hF_contDiff hW_ne hW_cpct hs_open hθ₀
    hω_diff hg_wcc hW₂).gradient
  exact h1.symm.trans h2

/-- Envelope differentiability of `secondStageVal` on `U` under `TwoStageAssumptions`. -/
theorem hasGradientAt_secondStageVal [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} {ω : Ξ → Ω} {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ U) :
    ∀ᵐ ξ ∂P, ∀ Wstar ∈ secondStageArgMax F W_set H θ₀ (ω ξ),
      HasGradientAt (fun θ ↦ secondStageVal F W_set H θ (ω ξ))
        (compGrad F H Wstar θ₀ (ω ξ)) θ₀ := by
  filter_upwards [hA.hH_contDiff, hA.h_weakConcave] with ξ hcd hwcc Wstar hWstar
  exact hasGradientAt_secondStageVal_on hA.hF_contDiff hA.hW_nonempty hA.hW_compact
    hA.hU_open hθ₀ (hcd.differentiable (by decide) θ₀) hwcc hWstar

/-- Interior-domain envelope differentiability of `secondStageVal` under
`LiteralTwoStageAssumptions`. -/
theorem hasGradientAt_secondStageVal_interior [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} {ω : Ξ → Ω} {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : LiteralTwoStageAssumptions F W_set Θ H P ω B_H L_H0 L_H1 ρtilde)
    {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ interior Θ) :
    ∀ᵐ ξ ∂P, ∀ Wstar ∈ secondStageArgMax F W_set H θ₀ (ω ξ),
      HasGradientAt (fun θ ↦ secondStageVal F W_set H θ (ω ξ))
        (compGrad F H Wstar θ₀ (ω ξ)) θ₀ := by
  filter_upwards [hA.hH_contDiff, hA.h_weakConcave] with ξ hcd hwcc Wstar hWstar
  exact hasGradientAt_secondStageVal_on hA.hF_contDiff hA.hW_nonempty hA.hW_compact
    isOpen_interior hθ₀ (hcd.differentiable (by decide) θ₀)
    (hwcc.mono_set interior_subset hA.hΘ_convex.interior) hWstar

/-- Gradient invariance across arbitrary second-stage maximizers `W₁, W₂ ∈ secondStageArgMax` on
`U` under `TwoStageAssumptions`. -/
theorem compGrad_eq_of_mem_secondStageArgMax [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} {ω : Ξ → Ω} {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ U) :
    ∀ᵐ ξ ∂P, ∀ W₁ ∈ secondStageArgMax F W_set H θ₀ (ω ξ),
      ∀ W₂ ∈ secondStageArgMax F W_set H θ₀ (ω ξ),
        compGrad F H W₁ θ₀ (ω ξ) = compGrad F H W₂ θ₀ (ω ξ) := by
  filter_upwards [hA.hH_contDiff, hA.h_weakConcave] with ξ hcd hwcc W₁ h1 W₂ h2
  exact compGrad_eq_of_mem_secondStageArgMax_on hA.hF_contDiff hA.hW_nonempty hA.hW_compact
    hA.hU_open hθ₀ (hcd.differentiable (by decide) θ₀) hwcc h1 h2

/-- Interior-domain gradient invariance across arbitrary second-stage maximizers under
`LiteralTwoStageAssumptions`. -/
theorem compGrad_eq_of_mem_secondStageArgMax_interior [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} {ω : Ξ → Ω} {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : LiteralTwoStageAssumptions F W_set Θ H P ω B_H L_H0 L_H1 ρtilde)
    {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ interior Θ) :
    ∀ᵐ ξ ∂P, ∀ W₁ ∈ secondStageArgMax F W_set H θ₀ (ω ξ),
      ∀ W₂ ∈ secondStageArgMax F W_set H θ₀ (ω ξ),
        compGrad F H W₁ θ₀ (ω ξ) = compGrad F H W₂ θ₀ (ω ξ) := by
  filter_upwards [hA.hH_contDiff, hA.h_weakConcave] with ξ hcd hwcc W₁ h1 W₂ h2
  exact compGrad_eq_of_mem_secondStageArgMax_on hA.hF_contDiff hA.hW_nonempty hA.hW_compact
    isOpen_interior hθ₀ (hcd.differentiable (by decide) θ₀)
    (hwcc.mono_set interior_subset hA.hΘ_convex.interior) h1 h2

private lemma hasGradientAt_firstStageObj_on [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {s : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H B_G : ℝ} {ρtilde : Ω → ℝ}
    (hF_contDiff : ContDiff ℝ 2 (Function.uncurry F))
    (hW_ne : W_set.Nonempty) (hW_cpct : IsCompact W_set)
    (hs_open : IsOpen s) (hω_meas : Measurable ω) (hH_meas : ∀ θ', Measurable (H θ'))
    (hH_bound : ∀ᵐ ξ ∂P, ∀ θ ∈ s, ‖H θ (ω ξ)‖ ≤ B_H)
    (hH_contDiff : ∀ᵐ ξ ∂P, ContDiff ℝ 2 (fun θ ↦ H θ (ω ξ)))
    (hB_G : ∀ᵐ ξ ∂P, ∀ θ ∈ s, ∀ W ∈ W_set, ‖compGrad F H W θ (ω ξ)‖ ≤ B_G)
    (h_wcc : ∀ᵐ ξ ∂P, NonsmoothOptimization.IsWeaklyConcaveOn (ρtilde (ω ξ)) s
      (fun θ ↦ secondStageVal F W_set H θ (ω ξ)))
    (hB_G_pos : 0 < B_G)
    {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ s)
    (Wstar : ParamSpace S → Ω → SignalSpace M_U)
    (hWstar : ∀ᵐ ξ ∂P, Wstar θ₀ (ω ξ) ∈ secondStageArgMax F W_set H θ₀ (ω ξ)) :
    HasGradientAt (firstStageObj F W_set H P ω)
      (∫ ξ, compGrad F H (Wstar θ₀ (ω ξ)) θ₀ (ω ξ) ∂P) θ₀ := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 (hs_open.mem_nhds hθ₀)
  obtain ⟨W₀, hW₀⟩ := id hW_ne
  have hdist : ∀ ξ : Ξ, Metric.infDist W₀
      {W ∈ W_set | IsMaxOn (fun W' ↦ F W' (H θ₀ (ω ξ))) W_set W} ≤
      Metric.diam W_set + 1 := fun ξ ↦ by
    obtain ⟨W₁, hW₁⟩ := nonempty_argMax_of_contDiff H hF_contDiff hW_ne hW_cpct θ₀ (ω ξ)
    have hmem : W₁ ∈ {W ∈ W_set | IsMaxOn (fun W' ↦ F W' (H θ₀ (ω ξ))) W_set W} :=
      mem_secondStageArgMax_iff.1 hW₁
    calc Metric.infDist W₀ {W ∈ W_set | IsMaxOn (fun W' ↦ F W' (H θ₀ (ω ξ))) W_set W}
        ≤ dist W₀ W₁ := Metric.infDist_le_dist_of_mem hmem
      _ ≤ Metric.diam W_set := Metric.dist_le_diam_of_mem hW_cpct.isBounded hW₀ hmem.1
      _ ≤ Metric.diam W_set + 1 := le_add_of_nonneg_right zero_le_one
  obtain ⟨W_meas, hW_meas_m, hW_meas_mem, _⟩ := exists_measurable_secondStageArgMax_near
    hF_contDiff.continuous hW_ne hW_cpct ((hH_meas θ₀).comp hω_meas)
    (measurable_const (a := W₀)) (measurable_const (a := Metric.diam W_set + 1)) hdist
  have hW_mem_set : ∀ᵐ ξ ∂P, W_meas ξ ∈ W_set := Eventually.of_forall fun ξ ↦ (hW_meas_mem ξ).1
  let F' : Ξ → ParamSpace S →L[ℝ] ℝ := fun ξ ↦
    InnerProductSpace.toDual ℝ (ParamSpace S) (compGrad F H (W_meas ξ) θ₀ (ω ξ))
  have hF_meas : ∀ᶠ θ in 𝓝 θ₀,
      AEStronglyMeasurable (fun ξ ↦ secondStageVal F W_set H θ (ω ξ)) P :=
    Eventually.of_forall fun θ ↦
      (measurable_secondStageVal hF_contDiff.continuous hW_ne hW_cpct hω_meas
        hH_meas θ).aestronglyMeasurable
  have hF_int : Integrable (fun ξ ↦ secondStageVal F W_set H θ₀ (ω ξ)) P :=
    integrable_secondStageVal_on hF_contDiff hW_ne hW_cpct hω_meas hH_meas hH_bound hθ₀
  have hF'_meas : AEStronglyMeasurable F' P :=
    (InnerProductSpace.toDual ℝ (ParamSpace S)).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_compGrad hF_contDiff hω_meas hH_meas hW_meas_m.aestronglyMeasurable
        (hH_contDiff.mono fun _ hcd ↦ hcd.differentiable (by decide) θ₀))
  let K : ℝ≥0 := Real.nnabs B_G
  have hK_coe : (K : ℝ) = B_G := by simp [K, Real.coe_nnabs, abs_of_pos hB_G_pos]
  have h_lip : ∀ᵐ ξ ∂P,
      LipschitzOnWith (Real.nnabs B_G) (fun θ ↦ secondStageVal F W_set H θ (ω ξ))
        (ball θ₀ r) := by
    filter_upwards [hH_contDiff, hB_G] with ξ hcd hbg
    refine LipschitzOnWith.of_dist_le_mul fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_
    have hcomp_lip : ∀ W ∈ W_set, LipschitzOnWith K (fun θ ↦ F W (H θ (ω ξ))) (ball θ₀ r) :=
      fun W hW ↦ (convex_ball θ₀ r).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun θ _ ↦ ((hF_contDiff.differentiable (by decide) (W, H θ (ω ξ))).comp (H θ (ω ξ))
          (differentiableAt_const W |>.prodMk differentiableAt_id)).comp θ
            (hcd.differentiable (by decide) θ))
        fun θ hθ ↦ by
          have hF_diff : DifferentiableAt ℝ (F W) (H θ (ω ξ)) :=
            (hF_contDiff.differentiable (by decide) (W, H θ (ω ξ))).comp (H θ (ω ξ))
              (differentiableAt_const W |>.prodMk differentiableAt_id)
          have hgrad := (hasGradientAt_compObj hF_diff
            (hcd.differentiable (by decide) θ)).hasFDerivAt.fderiv
          change ‖fderiv ℝ (fun θ' ↦ F W (H θ' (ω ξ))) θ‖₊ ≤ K
          rw [← NNReal.coe_le_coe, coe_nnNorm, hK_coe, hgrad,
            LinearIsometryEquiv.norm_map]
          exact hbg θ (hr_sub hθ) W hW
    obtain ⟨W₁, hW₁⟩ := nonempty_argMax_of_contDiff H hF_contDiff hW_ne hW_cpct θ₁ (ω ξ)
    obtain ⟨W₂, hW₂⟩ := nonempty_argMax_of_contDiff H hF_contDiff hW_ne hW_cpct θ₂ (ω ξ)
    have hW₁_mem : W₁ ∈ W_set := (mem_secondStageArgMax_iff.1 hW₁).1
    have hW₂_mem : W₂ ∈ W_set := (mem_secondStageArgMax_iff.1 hW₂).1
    have h12 : secondStageVal F W_set H θ₁ (ω ξ) - secondStageVal F W_set H θ₂ (ω ξ) ≤
        B_G * dist θ₁ θ₂ := by
      calc secondStageVal F W_set H θ₁ (ω ξ) - secondStageVal F W_set H θ₂ (ω ξ)
          = F W₁ (H θ₁ (ω ξ)) - secondStageVal F W_set H θ₂ (ω ξ) := by
            rw [secondStageObj_eq_secondStageVal_of_mem hW₁]
        _ ≤ F W₁ (H θ₁ (ω ξ)) - F W₁ (H θ₂ (ω ξ)) := by
            linarith [le_secondStageVal_of_mem
              (nonempty_argMax_of_contDiff H hF_contDiff hW_ne hW_cpct θ₂ (ω ξ)) hW₁_mem]
        _ ≤ ‖F W₁ (H θ₁ (ω ξ)) - F W₁ (H θ₂ (ω ξ))‖ := le_abs_self _
        _ ≤ B_G * dist θ₁ θ₂ := by
            simpa [hK_coe, dist_eq_norm] using (hcomp_lip W₁ hW₁_mem).norm_sub_le hθ₁ hθ₂
    have h21 : secondStageVal F W_set H θ₂ (ω ξ) - secondStageVal F W_set H θ₁ (ω ξ) ≤
        B_G * dist θ₁ θ₂ := by
      calc secondStageVal F W_set H θ₂ (ω ξ) - secondStageVal F W_set H θ₁ (ω ξ)
          = F W₂ (H θ₂ (ω ξ)) - secondStageVal F W_set H θ₁ (ω ξ) := by
            rw [secondStageObj_eq_secondStageVal_of_mem hW₂]
        _ ≤ F W₂ (H θ₂ (ω ξ)) - F W₂ (H θ₁ (ω ξ)) := by
            linarith [le_secondStageVal_of_mem
              (nonempty_argMax_of_contDiff H hF_contDiff hW_ne hW_cpct θ₁ (ω ξ)) hW₂_mem]
        _ ≤ ‖F W₂ (H θ₂ (ω ξ)) - F W₂ (H θ₁ (ω ξ))‖ := le_abs_self _
        _ ≤ B_G * dist θ₁ θ₂ := by
            rw [dist_comm]
            simpa [hK_coe, dist_eq_norm] using (hcomp_lip W₂ hW₂_mem).norm_sub_le hθ₂ hθ₁
    rw [Real.dist_eq, abs_le, Real.coe_nnabs, abs_of_pos hB_G_pos]
    exact ⟨by linarith, by linarith⟩
  have h_diff : ∀ᵐ ξ ∂P, HasFDerivAt (fun θ ↦ secondStageVal F W_set H θ (ω ξ)) (F' ξ) θ₀ := by
    filter_upwards [hH_contDiff, h_wcc] with ξ hcd hwcc
    have hmem : W_meas ξ ∈ secondStageArgMax F W_set H θ₀ (ω ξ) :=
      mem_secondStageArgMax_iff.2 (hW_meas_mem ξ)
    exact (hasGradientAt_secondStageVal_on hF_contDiff hW_ne hW_cpct hs_open hθ₀
      (hcd.differentiable (by decide) θ₀) hwcc hmem).hasFDerivAt
  have hfd := (hasFDerivAt_integral_of_dominated_loc_of_lip (ball_mem_nhds θ₀ hr_pos)
    hF_meas hF_int hF'_meas h_lip (integrable_const B_G) h_diff).2
  have hg_int := integrable_compGradXi_on hF_contDiff hω_meas hH_meas hH_contDiff hB_G
    hW_meas_m.aestronglyMeasurable hW_mem_set hθ₀
  have hae_eq : (fun ξ ↦ compGrad F H (Wstar θ₀ (ω ξ)) θ₀ (ω ξ)) =ᵐ[P]
      (fun ξ ↦ compGrad F H (W_meas ξ) θ₀ (ω ξ)) := by
    filter_upwards [hH_contDiff, h_wcc, hWstar] with ξ hcd hwcc hWs
    have hWm : W_meas ξ ∈ secondStageArgMax F W_set H θ₀ (ω ξ) :=
      mem_secondStageArgMax_iff.2 (hW_meas_mem ξ)
    exact compGrad_eq_of_mem_secondStageArgMax_on hF_contDiff hW_ne hW_cpct hs_open hθ₀
      (hcd.differentiable (by decide) θ₀) hwcc hWs hWm
  have hcomm : ∫ ξ, F' ξ ∂P =
      InnerProductSpace.toDual ℝ (ParamSpace S)
        (∫ ξ, compGrad F H (Wstar θ₀ (ω ξ)) θ₀ (ω ξ) ∂P) := by
    rw [integral_congr_ae hae_eq]
    exact (InnerProductSpace.toDual ℝ (ParamSpace S)).toContinuousLinearMap.integral_comp_comm
      hg_int
  have heq_fsp : firstStageObj F W_set H P ω =
      fun θ ↦ ∫ ξ, secondStageVal F W_set H θ (ω ξ) ∂P := by
    ext θ; exact firstStageObj_def F W_set H P ω θ
  rw [hasGradientAt_iff_hasFDerivAt, ← hcomm, heq_fsp]
  convert hfd using 1

/-- Under `TwoStageAssumptions` and `[IsProbabilityMeasure P]`, for every `θ₀ ∈ U` and any
(possibly non-measurable) selection `Wstar : ParamSpace S → Ω → SignalSpace M_U` satisfying
`Wstar θ₀ (ω ξ) ∈ secondStageArgMax F W_set H θ₀ (ω ξ)` `P`-a.e., `firstStageObj` is
differentiable at `θ₀` with gradient `∫ ξ, compGrad F H (Wstar θ₀ (ω ξ)) θ₀ (ω ξ) ∂P`. -/
theorem hasGradientAt_firstStageObj [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ U)
    (Wstar : ParamSpace S → Ω → SignalSpace M_U)
    (hWstar : ∀ᵐ ξ ∂P, Wstar θ₀ (ω ξ) ∈ secondStageArgMax F W_set H θ₀ (ω ξ)) :
    HasGradientAt (firstStageObj F W_set H P ω)
      (∫ ξ, compGrad F H (Wstar θ₀ (ω ξ)) θ₀ (ω ξ) ∂P) θ₀ :=
  let ⟨_, hB_G_pos, hB_G⟩ := exists_bound_compGrad hA
  hasGradientAt_firstStageObj_on hA.hF_contDiff hA.hW_nonempty hA.hW_compact hA.hU_open
    hA.hω_meas hA.hH_meas hA.hH_bound hA.hH_contDiff hB_G hA.h_weakConcave hB_G_pos hθ₀
    Wstar hWstar

/-- Gradient equality for `firstStageObj` on `U` under `TwoStageAssumptions`. -/
theorem gradient_firstStageObj [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ U)
    (Wstar : ParamSpace S → Ω → SignalSpace M_U)
    (hWstar : ∀ᵐ ξ ∂P, Wstar θ₀ (ω ξ) ∈ secondStageArgMax F W_set H θ₀ (ω ξ)) :
    gradient (firstStageObj F W_set H P ω) θ₀ =
      ∫ ξ, compGrad F H (Wstar θ₀ (ω ξ)) θ₀ (ω ξ) ∂P :=
  (hasGradientAt_firstStageObj hA hθ₀ Wstar hWstar).gradient

/-- Under `LiteralTwoStageAssumptions` and `[IsProbabilityMeasure P]`, for every
`θ₀ ∈ interior Θ` and any `P`-a.e. second-stage maximizer selection `Wstar`, `firstStageObj` has
gradient `∫ ξ, compGrad F H (Wstar θ₀ (ω ξ)) θ₀ (ω ξ) ∂P` at `θ₀`. -/
theorem hasGradientAt_firstStageObj_interior [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : LiteralTwoStageAssumptions F W_set Θ H P ω B_H L_H0 L_H1 ρtilde)
    {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ interior Θ)
    (Wstar : ParamSpace S → Ω → SignalSpace M_U)
    (hWstar : ∀ᵐ ξ ∂P, Wstar θ₀ (ω ξ) ∈ secondStageArgMax F W_set H θ₀ (ω ξ)) :
    HasGradientAt (firstStageObj F W_set H P ω)
      (∫ ξ, compGrad F H (Wstar θ₀ (ω ξ)) θ₀ (ω ξ) ∂P) θ₀ :=
  let ⟨_, hB_G_pos, hB_G⟩ := exists_bound_compGrad_interior hA
  hasGradientAt_firstStageObj_on hA.hF_contDiff hA.hW_nonempty hA.hW_compact isOpen_interior
    hA.hω_meas hA.hH_meas (hA.hH_bound.mono fun _ h θ hθ ↦ h θ (interior_subset hθ))
    hA.hH_contDiff hB_G
    (hA.h_weakConcave.mono fun _ h ↦ h.mono_set interior_subset hA.hΘ_convex.interior)
    hB_G_pos hθ₀ Wstar hWstar

/-- Interior-domain gradient equality for `firstStageObj` under `LiteralTwoStageAssumptions`. -/
theorem gradient_firstStageObj_interior [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : LiteralTwoStageAssumptions F W_set Θ H P ω B_H L_H0 L_H1 ρtilde)
    {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ interior Θ)
    (Wstar : ParamSpace S → Ω → SignalSpace M_U)
    (hWstar : ∀ᵐ ξ ∂P, Wstar θ₀ (ω ξ) ∈ secondStageArgMax F W_set H θ₀ (ω ξ)) :
    gradient (firstStageObj F W_set H P ω) θ₀ =
      ∫ ξ, compGrad F H (Wstar θ₀ (ω ξ)) θ₀ (ω ξ) ∂P :=
  (hasGradientAt_firstStageObj_interior hA hθ₀ Wstar hWstar).gradient

end FirstStageGradient

/-! ### 3. Second-Stage Weak Convexity, First-Stage Weak Concavity, and `C^1` Gradient -/

section WeakConvexityAndContinuity

variable {S M_U : ℕ} {Ω Ξ : Type*}

private lemma isWeaklyConvexOn_secondStageVal_on
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {s : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {B_H L_H0 L_H1 : ℝ}
    (hF_contDiff : ContDiff ℝ 2 (Function.uncurry F))
    (hW_ne : W_set.Nonempty) (hW_cpct : IsCompact W_set)
    (hs_conv : Convex ℝ s) (hL0 : 0 ≤ L_H0) (hL1 : 0 ≤ L_H1) :
    ∃ ρhat : ℝ, 0 < ρhat ∧
      ∀ ω' : Ω, (∀ θ ∈ s, ‖H θ ω'‖ ≤ B_H) → ContDiff ℝ 2 (fun θ ↦ H θ ω') →
        LipschitzOnWith (Real.toNNReal L_H0) (fun θ ↦ H θ ω') s →
        LipschitzOnWith (Real.toNNReal L_H1) (fderiv ℝ (fun θ ↦ H θ ω')) s →
        NonsmoothOptimization.IsWeaklyConvexOn ρhat s
          (fun θ ↦ secondStageVal F W_set H θ ω') := by
  obtain ⟨_, B_F1, L_F1, _, hB_F1, hL_F1, _, hBF_le, hDF_lip⟩ :=
    exists_uniform_bounds_of_contDiff hF_contDiff hW_cpct B_H
  let ρhat : ℝ := L_F1 * L_H0 ^ 2 + B_F1 * L_H1 + 1
  refine ⟨ρhat, by positivity, fun ω' hbd hcd hlip0 hlip1 ↦ ?_⟩
  have : Nonempty ↥W_set := hW_ne.to_subtype
  have hsup_eq : (fun θ ↦ secondStageVal F W_set H θ ω') =
      fun θ ↦ ⨆ W : ↥W_set, F W.1 (H θ ω') := by
    ext θ
    rw [secondStageVal_def, Set.image_eq_range]
    rfl
  rw [hsup_eq]
  refine NonsmoothOptimization.IsWeaklyConvexOn.iSup hs_conv (fun W ↦ ?_) fun θ _ ↦ ?_
  · refine ⟨hs_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    let z : ℝ → ParamSpace S := fun t ↦ y + t • (x - y)
    let φ : ℝ → ℝ := fun t ↦ F W.1 (H (z t) ω') + (ρhat / 2) * ‖z t‖ ^ 2
    have hF_diff : ∀ t : ℝ, DifferentiableAt ℝ (F W.1) (H (z t) ω') := fun t ↦
      (hF_contDiff.differentiable (by decide) (W.1, H (z t) ω')).comp (H (z t) ω')
        (differentiableAt_const W.1 |>.prodMk differentiableAt_id)
    have hz_deriv : ∀ t : ℝ, HasDerivAt z (x - y) t := fun t ↦ by
      simpa [z] using (hasDerivAt_id t |>.smul_const (x - y)).const_add y
    have hderiv : ∀ t : ℝ, HasDerivAt φ
        (⟪compGrad F H W.1 (z t) ω' + ρhat • z t, x - y⟫) t := fun t ↦ by
      have hg1 := (hasGradientAt_compObj (hF_diff t)
        (hcd.differentiable (by decide) (z t))).hasFDerivAt.comp_hasDerivAt t (hz_deriv t)
      have hg2 := (hasGradientAt_half_norm_sq ρhat (z t)).hasFDerivAt.comp_hasDerivAt t
        (hz_deriv t)
      have h12 := hg1.add hg2
      rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
        ← inner_add_left] at h12
      exact h12
    have hφ_cont : ContinuousOn φ (Icc 0 1) :=
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
    have hφ_diff : DifferentiableOn ℝ φ (interior (Icc (0 : ℝ) 1)) :=
      fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn (deriv φ) (interior (Icc (0 : ℝ) 1)) := by
      intro t₁ ht₁ t₂ ht₂ hlt
      have ht₁_icc : t₁ ∈ Icc (0 : ℝ) 1 := interior_subset ht₁
      have ht₂_icc : t₂ ∈ Icc (0 : ℝ) 1 := interior_subset ht₂
      have hz₁_mem : z t₁ ∈ s := by
        have h : z t₁ = (1 - t₁) • y + t₁ • x := by simp only [z]; module
        rw [h]; exact hs_conv hy hx (by linarith [ht₁_icc.2]) ht₁_icc.1 (by ring)
      have hz₂_mem : z t₂ ∈ s := by
        have h : z t₂ = (1 - t₂) • y + t₂ • x := by simp only [z]; module
        rw [h]; exact hs_conv hy hx (by linarith [ht₂_icc.2]) ht₂_icc.1 (by ring)
      rw [(hderiv t₁).deriv, (hderiv t₂).deriv]
      have hz_diff : z t₂ - z t₁ = (t₂ - t₁) • (x - y) := by simp only [z]; module
      have hsub_in : ⟪compGrad F H W.1 (z t₂) ω' + ρhat • z t₂, x - y⟫ -
          ⟪compGrad F H W.1 (z t₁) ω' + ρhat • z t₁, x - y⟫ =
          ⟪compGrad F H W.1 (z t₂) ω' - compGrad F H W.1 (z t₁) ω', x - y⟫ +
            ρhat * (t₂ - t₁) * ‖x - y‖ ^ 2 := by
        rw [← inner_sub_left,
          show (compGrad F H W.1 (z t₂) ω' + ρhat • z t₂) -
            (compGrad F H W.1 (z t₁) ω' + ρhat • z t₁) =
            (compGrad F H W.1 (z t₂) ω' - compGrad F H W.1 (z t₁) ω') +
              ρhat • (z t₂ - z t₁) by module,
          inner_add_left, hz_diff, smul_smul, real_inner_smul_left,
          real_inner_self_eq_norm_sq]
      have hH_d1 := hcd.differentiable (by decide) (z t₁)
      have hH_d2 := hcd.differentiable (by decide) (z t₂)
      have hg1 := (hasGradientAt_compObj (hF_diff t₁) hH_d1).hasFDerivAt.fderiv
      have hg2 := (hasGradientAt_compObj (hF_diff t₂) hH_d2).hasFDerivAt.fderiv
      have hc1 : fderiv ℝ (fun θ' ↦ F W.1 (H θ' ω')) (z t₁) =
          (fderiv ℝ (F W.1) (H (z t₁) ω')).comp (fderiv ℝ (fun θ' ↦ H θ' ω') (z t₁)) :=
        ((hF_diff t₁).hasFDerivAt.comp (z t₁) hH_d1.hasFDerivAt).fderiv
      have hc2 : fderiv ℝ (fun θ' ↦ F W.1 (H θ' ω')) (z t₂) =
          (fderiv ℝ (F W.1) (H (z t₂) ω')).comp (fderiv ℝ (fun θ' ↦ H θ' ω') (z t₂)) :=
        ((hF_diff t₂).hasFDerivAt.comp (z t₂) hH_d2.hasFDerivAt).fderiv
      have hin_eq : ⟪compGrad F H W.1 (z t₂) ω' - compGrad F H W.1 (z t₁) ω', x - y⟫ =
          (fderiv ℝ (F W.1) (H (z t₂) ω') - fderiv ℝ (F W.1) (H (z t₁) ω'))
            (fderiv ℝ (fun θ' ↦ H θ' ω') (z t₂) (x - y)) +
          fderiv ℝ (F W.1) (H (z t₁) ω')
            ((fderiv ℝ (fun θ' ↦ H θ' ω') (z t₂) -
              fderiv ℝ (fun θ' ↦ H θ' ω') (z t₁)) (x - y)) := by
        have h_dual : (InnerProductSpace.toDual ℝ (ParamSpace S))
              (compGrad F H W.1 (z t₂) ω' - compGrad F H W.1 (z t₁) ω') =
            fderiv ℝ (fun θ' ↦ F W.1 (H θ' ω')) (z t₂) -
              fderiv ℝ (fun θ' ↦ F W.1 (H θ' ω')) (z t₁) := by
          rw [LinearIsometryEquiv.map_sub, ← hg1, ← hg2]
        rw [← InnerProductSpace.toDual_apply_apply, h_dual, hc1, hc2, sub_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, sub_apply, sub_apply]
        rw [map_sub (fderiv ℝ (F W.1) (H (z t₁) ω'))]
        ring
      have hH_lip_z : ‖H (z t₂) ω' - H (z t₁) ω'‖ ≤ L_H0 * ((t₂ - t₁) * ‖x - y‖) := by
        have hl := hlip0.norm_sub_le hz₂_mem hz₁_mem
        rw [Real.coe_toNNReal _ hL0, hz_diff, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hlt)]
          at hl
        exact hl
      have hDF_sub : ‖fderiv ℝ (F W.1) (H (z t₂) ω') - fderiv ℝ (F W.1) (H (z t₁) ω')‖ ≤
          L_F1 * (L_H0 * ((t₂ - t₁) * ‖x - y‖)) := by
        have hle := hDF_lip W.1 W.2 W.1 W.2 (H (z t₂) ω') (H (z t₁) ω')
          (hbd _ hz₂_mem) (hbd _ hz₁_mem)
        simp only [sub_self, norm_zero, max_eq_right (norm_nonneg _)] at hle
        exact hle.trans (mul_le_mul_of_nonneg_left hH_lip_z hL_F1.le)
      have hH'_apply : ‖fderiv ℝ (fun θ' ↦ H θ' ω') (z t₂) (x - y)‖ ≤ L_H0 * ‖x - y‖ := by
        simpa [z, Real.coe_toNNReal _ hL0] using
          norm_fderiv_apply_sub_le_of_lipschitzOnWith_segment hs_conv hx hy hlip0
            (fun θ ↦ hcd.differentiable (by decide) θ) ht₂_icc
      have hterm1 : |(fderiv ℝ (F W.1) (H (z t₂) ω') - fderiv ℝ (F W.1) (H (z t₁) ω'))
            (fderiv ℝ (fun θ' ↦ H θ' ω') (z t₂) (x - y))| ≤
          L_F1 * L_H0 ^ 2 * (t₂ - t₁) * ‖x - y‖ ^ 2 := by
        calc |(fderiv ℝ (F W.1) (H (z t₂) ω') - fderiv ℝ (F W.1) (H (z t₁) ω'))
              (fderiv ℝ (fun θ' ↦ H θ' ω') (z t₂) (x - y))|
            ≤ ‖fderiv ℝ (F W.1) (H (z t₂) ω') - fderiv ℝ (F W.1) (H (z t₁) ω')‖ *
                ‖fderiv ℝ (fun θ' ↦ H θ' ω') (z t₂) (x - y)‖ :=
              (Real.norm_eq_abs _).symm.trans_le (ContinuousLinearMap.le_opNorm _ _)
          _ ≤ (L_F1 * (L_H0 * ((t₂ - t₁) * ‖x - y‖))) * (L_H0 * ‖x - y‖) :=
              mul_le_mul hDF_sub hH'_apply (norm_nonneg _)
                (mul_nonneg hL_F1.le (mul_nonneg hL0 (mul_nonneg (sub_nonneg.2 hlt)
                  (norm_nonneg _))))
          _ = L_F1 * L_H0 ^ 2 * (t₂ - t₁) * ‖x - y‖ ^ 2 := by ring
      have hH'_lip : ‖fderiv ℝ (fun θ' ↦ H θ' ω') (z t₂) -
            fderiv ℝ (fun θ' ↦ H θ' ω') (z t₁)‖ ≤
          L_H1 * ((t₂ - t₁) * ‖x - y‖) := by
        have hl := hlip1.norm_sub_le hz₂_mem hz₁_mem
        rw [Real.coe_toNNReal _ hL1, hz_diff, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hlt)]
          at hl
        exact hl
      have hterm2 : |fderiv ℝ (F W.1) (H (z t₁) ω')
            ((fderiv ℝ (fun θ' ↦ H θ' ω') (z t₂) -
              fderiv ℝ (fun θ' ↦ H θ' ω') (z t₁)) (x - y))| ≤
          B_F1 * L_H1 * (t₂ - t₁) * ‖x - y‖ ^ 2 := by
        calc |fderiv ℝ (F W.1) (H (z t₁) ω')
              ((fderiv ℝ (fun θ' ↦ H θ' ω') (z t₂) -
                fderiv ℝ (fun θ' ↦ H θ' ω') (z t₁)) (x - y))|
            ≤ ‖fderiv ℝ (F W.1) (H (z t₁) ω')‖ *
                ‖(fderiv ℝ (fun θ' ↦ H θ' ω') (z t₂) -
                  fderiv ℝ (fun θ' ↦ H θ' ω') (z t₁)) (x - y)‖ :=
              (Real.norm_eq_abs _).symm.trans_le (ContinuousLinearMap.le_opNorm _ _)
          _ ≤ ‖fderiv ℝ (F W.1) (H (z t₁) ω')‖ *
                (‖fderiv ℝ (fun θ' ↦ H θ' ω') (z t₂) -
                  fderiv ℝ (fun θ' ↦ H θ' ω') (z t₁)‖ * ‖x - y‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ B_F1 * (L_H1 * ((t₂ - t₁) * ‖x - y‖) * ‖x - y‖) :=
              mul_le_mul (hBF_le W.1 W.2 _ (hbd _ hz₁_mem))
                (mul_le_mul_of_nonneg_right hH'_lip (norm_nonneg _))
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hB_F1.le
          _ = B_F1 * L_H1 * (t₂ - t₁) * ‖x - y‖ ^ 2 := by ring
      have hneg1 := (neg_le_abs _).trans hterm1
      have hneg2 := (neg_le_abs _).trans hterm2
      have htot : -(L_F1 * L_H0 ^ 2 + B_F1 * L_H1) * (t₂ - t₁) * ‖x - y‖ ^ 2 ≤
          ⟪compGrad F H W.1 (z t₂) ω' - compGrad F H W.1 (z t₁) ω', x - y⟫ := by
        rw [hin_eq]; linarith
      rw [← sub_nonneg, hsub_in]
      have hnn_sq : 0 ≤ (t₂ - t₁) * ‖x - y‖ ^ 2 :=
        mul_nonneg (sub_nonneg.2 hlt) (sq_nonneg _)
      nlinarith [show ρhat ≥ L_F1 * L_H0 ^ 2 + B_F1 * L_H1 by simp [ρhat]]
    have hφ_conv := hmono.convexOn_of_deriv (convex_Icc 0 1) hφ_cont hφ_diff
    have heval := hφ_conv.2 (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
      (show (0 : ℝ) ∈ Icc 0 1 by norm_num) ha hb hab
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at heval
    simpa [φ, z, show y + a • (x - y) = a • x + b • y by
      rw [show b = 1 - a by linarith, sub_smul, one_smul, smul_sub]; abel] using heval
  · obtain ⟨W_max, hW_max⟩ := nonempty_argMax_of_contDiff H hF_contDiff hW_ne hW_cpct θ ω'
    refine ⟨F W_max (H θ ω'), Set.forall_mem_range.2 fun W ↦ ?_⟩
    exact (mem_secondStageArgMax_iff.1 hW_max).2 W.2

/-- Under `TwoStageAssumptions`, there exists a uniform positive modulus `ρhat > 0` such that for
`P`-a.e. `ξ`, `θ ↦ secondStageVal F W_set H θ (ω ξ)` is `ρhat`-weakly convex on `U`. -/
theorem exists_isWeaklyConvexOn_secondStageVal [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} {ω : Ξ → Ω} {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde) :
    ∃ ρhat : ℝ, 0 < ρhat ∧
      ∀ᵐ ξ ∂P, NonsmoothOptimization.IsWeaklyConvexOn ρhat U
        (fun θ ↦ secondStageVal F W_set H θ (ω ξ)) := by
  obtain ⟨ρhat, hρ_pos, hmain⟩ := isWeaklyConvexOn_secondStageVal_on
    hA.hF_contDiff hA.hW_nonempty hA.hW_compact hA.hU_convex hA.hL_H0_nonneg hA.hL_H1_nonneg
  refine ⟨ρhat, hρ_pos, ?_⟩
  filter_upwards [hA.hH_bound, hA.hH_contDiff, hA.hH_lip0, hA.hH_lip1]
    with ξ hbd hcd hl0 hl1
  exact hmain (ω ξ) hbd hcd hl0.lipschitzOnWith hl1.lipschitzOnWith

/-- Under `LiteralTwoStageAssumptions`, there exists `ρhat > 0` such that
`θ ↦ secondStageVal F W_set H θ (ω ξ)` is `ρhat`-weakly convex on `Θ` almost surely. -/
theorem exists_isWeaklyConvexOn_secondStageVal_literal [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} {ω : Ξ → Ω} {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : LiteralTwoStageAssumptions F W_set Θ H P ω B_H L_H0 L_H1 ρtilde) :
    ∃ ρhat : ℝ, 0 < ρhat ∧
      ∀ᵐ ξ ∂P, NonsmoothOptimization.IsWeaklyConvexOn ρhat Θ
        (fun θ ↦ secondStageVal F W_set H θ (ω ξ)) := by
  obtain ⟨ρhat, hρ_pos, hmain⟩ := isWeaklyConvexOn_secondStageVal_on
    hA.hF_contDiff hA.hW_nonempty hA.hW_compact hA.hΘ_convex hA.hL_H0_nonneg hA.hL_H1_nonneg
  refine ⟨ρhat, hρ_pos, ?_⟩
  filter_upwards [hA.hH_bound, hA.hH_contDiff, hA.hH_lip0, hA.hH_lip1]
    with ξ hbd hcd hl0 hl1
  exact hmain (ω ξ) hbd hcd hl0 hl1

/-- For any `ρhat : Ω → ℝ` whose composition `ρhat ∘ ω` is `P`-integrable and witnesses weak
convexity of `secondStageVal` on `U`, `firstStageObj` is both `ρ`-weakly concave and `ρ`-weakly
convex on `U` for `ρ := max (∫ ξ, ρtilde (ω ξ) ∂P) (∫ ξ, ρhat (ω ξ) ∂P) > 0`. -/
theorem isWeaklyConcaveOn_firstStageObj_of_rho [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde ρhat : Ω → ℝ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    (hρhat_int : Integrable (fun ξ ↦ ρhat (ω ξ)) P)
    (h_wcx : ∀ᵐ ξ ∂P, NonsmoothOptimization.IsWeaklyConvexOn (ρhat (ω ξ)) U
      (fun θ ↦ secondStageVal F W_set H θ (ω ξ))) :
    let ρ := max (∫ ξ, ρtilde (ω ξ) ∂P) (∫ ξ, ρhat (ω ξ) ∂P)
    0 < ρ ∧
      NonsmoothOptimization.IsWeaklyConcaveOn ρ U (firstStageObj F W_set H P ω) ∧
      NonsmoothOptimization.IsWeaklyConvexOn ρ U (firstStageObj F W_set H P ω) := by
  intro ρ
  have hρtilde_pos : 0 < ∫ ξ, ρtilde (ω ξ) ∂P :=
    integral_pos_of_ae_pos hA.hρtilde_pos hA.hρtilde_int
  have hwcc_exp : NonsmoothOptimization.IsWeaklyConcaveOn (∫ ξ, ρtilde (ω ξ) ∂P) U
      (firstStageObj F W_set H P ω) := by
    have heq : firstStageObj F W_set H P ω = fun θ ↦ ∫ ξ, secondStageVal F W_set H θ (ω ξ) ∂P :=
      by ext θ; exact firstStageObj_def F W_set H P ω θ
    rw [heq]
    exact isWeaklyConcaveOn_integral_of_ae hA.hU_convex hA.hρtilde_int
      (fun θ hθ ↦ integrable_secondStageVal hA hθ) hA.h_weakConcave
  have hwcx_exp : NonsmoothOptimization.IsWeaklyConvexOn (∫ ξ, ρhat (ω ξ) ∂P) U
      (firstStageObj F W_set H P ω) := by
    have heq : firstStageObj F W_set H P ω = fun θ ↦ ∫ ξ, secondStageVal F W_set H θ (ω ξ) ∂P :=
      by ext θ; exact firstStageObj_def F W_set H P ω θ
    rw [heq]
    exact isWeaklyConvexOn_integral_of_ae hA.hU_convex hρhat_int
      (fun θ hθ ↦ integrable_secondStageVal hA hθ) h_wcx
  refine ⟨lt_of_lt_of_le hρtilde_pos (le_max_left _ _), ?_, ?_⟩
  · exact NonsmoothOptimization.IsWeaklyConvexOn.mono hwcc_exp (le_max_left _ _)
  · exact hwcx_exp.mono (le_max_right _ _)

/-- Verbatim-domain weak concavity and weak convexity of `firstStageObj` on `Θ` under
`LiteralTwoStageAssumptions`. -/
theorem isWeaklyConcaveOn_firstStageObj_of_rho_literal [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde ρhat : Ω → ℝ}
    (hA : LiteralTwoStageAssumptions F W_set Θ H P ω B_H L_H0 L_H1 ρtilde)
    (hρhat_int : Integrable (fun ξ ↦ ρhat (ω ξ)) P)
    (h_wcx : ∀ᵐ ξ ∂P, NonsmoothOptimization.IsWeaklyConvexOn (ρhat (ω ξ)) Θ
      (fun θ ↦ secondStageVal F W_set H θ (ω ξ))) :
    let ρ := max (∫ ξ, ρtilde (ω ξ) ∂P) (∫ ξ, ρhat (ω ξ) ∂P)
    0 < ρ ∧
      NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ (firstStageObj F W_set H P ω) ∧
      NonsmoothOptimization.IsWeaklyConvexOn ρ Θ (firstStageObj F W_set H P ω) := by
  intro ρ
  have hρtilde_pos : 0 < ∫ ξ, ρtilde (ω ξ) ∂P :=
    integral_pos_of_ae_pos hA.hρtilde_pos hA.hρtilde_int
  have hwcc_exp : NonsmoothOptimization.IsWeaklyConcaveOn (∫ ξ, ρtilde (ω ξ) ∂P) Θ
      (firstStageObj F W_set H P ω) := by
    have heq : firstStageObj F W_set H P ω = fun θ ↦ ∫ ξ, secondStageVal F W_set H θ (ω ξ) ∂P :=
      by ext θ; exact firstStageObj_def F W_set H P ω θ
    rw [heq]
    exact isWeaklyConcaveOn_integral_of_ae hA.hΘ_convex hA.hρtilde_int
      (fun θ hθ ↦ integrable_secondStageVal_literal hA hθ) hA.h_weakConcave
  have hwcx_exp : NonsmoothOptimization.IsWeaklyConvexOn (∫ ξ, ρhat (ω ξ) ∂P) Θ
      (firstStageObj F W_set H P ω) := by
    have heq : firstStageObj F W_set H P ω = fun θ ↦ ∫ ξ, secondStageVal F W_set H θ (ω ξ) ∂P :=
      by ext θ; exact firstStageObj_def F W_set H P ω θ
    rw [heq]
    exact isWeaklyConvexOn_integral_of_ae hA.hΘ_convex hρhat_int
      (fun θ hθ ↦ integrable_secondStageVal_literal hA hθ) h_wcx
  refine ⟨lt_of_lt_of_le hρtilde_pos (le_max_left _ _), ?_, ?_⟩
  · exact NonsmoothOptimization.IsWeaklyConvexOn.mono hwcc_exp (le_max_left _ _)
  · exact hwcx_exp.mono (le_max_right _ _)

/-- Continuous differentiability (`ContinuousOn (gradient f) U`, hence on `Θ`) of
`firstStageObj` under `TwoStageAssumptions` and `[IsProbabilityMeasure P]`. -/
theorem continuousOn_gradient_firstStageObj [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde) :
    ContinuousOn (gradient (firstStageObj F W_set H P ω)) U := by
  obtain ⟨ρhat, hρhat_pos, hwcx⟩ := exists_isWeaklyConvexOn_secondStageVal hA
  have hρ_data := isWeaklyConcaveOn_firstStageObj_of_rho (ρhat := fun _ ↦ ρhat)
    hA (integrable_const ρhat) hwcx
  dsimp only at hρ_data
  obtain ⟨hρ_pos, hwcc_f, hwcx_f⟩ := hρ_data
  refine continuousOn_gradient_of_isWeaklyConvexOn_of_isWeaklyConcaveOn hA.hU_open hρ_pos.le
    hρ_pos.le hwcx_f hwcc_f fun θ hθ ↦ ?_
  obtain ⟨W₀, hW₀⟩ := hA.hW_nonempty
  exact (hasGradientAt_firstStageObj hA hθ
    (arbitraryArgMaxSelector F W_set H W₀)
    (Eventually.of_forall fun ξ ↦
      arbitraryArgMaxSelector_mem hA.hF_contDiff hA.hW_nonempty hA.hW_compact W₀ θ
        (ω ξ))).differentiableAt

/-- Interior-domain continuous differentiability (`ContinuousOn (gradient f) (interior Θ)`) under
`LiteralTwoStageAssumptions` and `[IsProbabilityMeasure P]`. -/
theorem continuousOn_gradient_firstStageObj_interior [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : LiteralTwoStageAssumptions F W_set Θ H P ω B_H L_H0 L_H1 ρtilde) :
    ContinuousOn (gradient (firstStageObj F W_set H P ω)) (interior Θ) := by
  obtain ⟨ρhat, hρhat_pos, hwcx⟩ := exists_isWeaklyConvexOn_secondStageVal_literal hA
  have hρ_data := isWeaklyConcaveOn_firstStageObj_of_rho_literal (ρhat := fun _ ↦ ρhat)
    hA (integrable_const ρhat) hwcx
  dsimp only at hρ_data
  obtain ⟨hρ_pos, hwcc_f, hwcx_f⟩ := hρ_data
  refine continuousOn_gradient_of_isWeaklyConvexOn_of_isWeaklyConcaveOn isOpen_interior
    hρ_pos.le hρ_pos.le
    (hwcx_f.mono_set interior_subset hA.hΘ_convex.interior)
    (hwcc_f.mono_set interior_subset hA.hΘ_convex.interior) fun θ hθ ↦ ?_
  obtain ⟨W₀, hW₀⟩ := hA.hW_nonempty
  exact (hasGradientAt_firstStageObj_interior hA hθ
    (arbitraryArgMaxSelector F W_set H W₀)
    (Eventually.of_forall fun ξ ↦
      arbitraryArgMaxSelector_mem hA.hF_contDiff hA.hW_nonempty hA.hW_compact W₀ θ
        (ω ξ))).differentiableAt

/-- Under `TwoStageAssumptions` and `[IsProbabilityMeasure P]`:
1. `firstStageObj` is continuously differentiable on `Θ` with
   `∇_θ f(θ) = E[compGrad F H (W*(θ, ω)) θ ω]` for every (even non-measurable) `W*` taking
   values in `secondStageArgMax` `P`-a.e.
2. There exists a positive constant `ρhat > 0` such that `secondStageVal` is `ρhat`-weakly convex
   on `Θ` `P`-a.e., and for every integrable `ρhat_fn : Ω → ℝ` witnessing weak convexity of
   `secondStageVal`, `firstStageObj` is `ρ`-weakly concave on `Θ` for
   `ρ = max(E[ρtilde], E[ρhat_fn]) > 0`. -/
theorem thm_gradient_firstStageObj [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde) :
    (∀ θ ∈ Θ, ∀ (Wstar : ParamSpace S → Ω → SignalSpace M_U),
      (∀ᵐ ξ ∂P, Wstar θ (ω ξ) ∈ secondStageArgMax F W_set H θ (ω ξ)) →
      HasGradientAt (firstStageObj F W_set H P ω)
        (∫ ξ, compGrad F H (Wstar θ (ω ξ)) θ (ω ξ) ∂P) θ) ∧
    ContinuousOn (gradient (firstStageObj F W_set H P ω)) Θ ∧
    (∃ ρhat : ℝ, 0 < ρhat ∧
      ∀ᵐ ξ ∂P, NonsmoothOptimization.IsWeaklyConvexOn ρhat Θ
        (fun θ ↦ secondStageVal F W_set H θ (ω ξ))) ∧
    (∀ ρhat_fn : Ω → ℝ, Integrable (fun ξ ↦ ρhat_fn (ω ξ)) P →
      (∀ᵐ ξ ∂P, NonsmoothOptimization.IsWeaklyConvexOn (ρhat_fn (ω ξ)) Θ
        (fun θ ↦ secondStageVal F W_set H θ (ω ξ))) →
      let ρ := max (∫ ξ, ρtilde (ω ξ) ∂P) (∫ ξ, ρhat_fn (ω ξ) ∂P)
      0 < ρ ∧ NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ (firstStageObj F W_set H P ω)) := by
  refine ⟨fun θ hθ Wstar hWstar ↦ hasGradientAt_firstStageObj hA (hA.hΘ_subset hθ) Wstar hWstar,
    (continuousOn_gradient_firstStageObj hA).mono hA.hΘ_subset, ?_, ?_⟩
  · obtain ⟨ρhat, hpos, hwcx⟩ := exists_isWeaklyConvexOn_secondStageVal hA
    exact ⟨ρhat, hpos, hwcx.mono fun _ h ↦ h.mono_set hA.hΘ_subset hA.hΘ_convex⟩
  · intro ρhat_fn hint hwcx
    obtain ⟨hpos, hwcc, _⟩ :=
      isWeaklyConcaveOn_firstStageObj_of_rho_literal hA.toLiteral hint hwcx
    exact ⟨hpos, hwcc⟩

/-- Under `LiteralTwoStageAssumptions` and `[IsProbabilityMeasure P]`, `firstStageObj` satisfies
the envelope gradient formula and continuous differentiability on `interior Θ`, while
`secondStageVal` is weakly convex and `firstStageObj` is `ρ`-weakly concave on all of `Θ`. -/
theorem thm_gradient_firstStageObj_interior [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : LiteralTwoStageAssumptions F W_set Θ H P ω B_H L_H0 L_H1 ρtilde) :
    (∀ θ ∈ interior Θ, ∀ (Wstar : ParamSpace S → Ω → SignalSpace M_U),
      (∀ᵐ ξ ∂P, Wstar θ (ω ξ) ∈ secondStageArgMax F W_set H θ (ω ξ)) →
      HasGradientAt (firstStageObj F W_set H P ω)
        (∫ ξ, compGrad F H (Wstar θ (ω ξ)) θ (ω ξ) ∂P) θ) ∧
    ContinuousOn (gradient (firstStageObj F W_set H P ω)) (interior Θ) ∧
    (∃ ρhat : ℝ, 0 < ρhat ∧
      ∀ᵐ ξ ∂P, NonsmoothOptimization.IsWeaklyConvexOn ρhat Θ
        (fun θ ↦ secondStageVal F W_set H θ (ω ξ))) ∧
    (∀ ρhat_fn : Ω → ℝ, Integrable (fun ξ ↦ ρhat_fn (ω ξ)) P →
      (∀ᵐ ξ ∂P, NonsmoothOptimization.IsWeaklyConvexOn (ρhat_fn (ω ξ)) Θ
        (fun θ ↦ secondStageVal F W_set H θ (ω ξ))) →
      let ρ := max (∫ ξ, ρtilde (ω ξ) ∂P) (∫ ξ, ρhat_fn (ω ξ) ∂P)
      0 < ρ ∧ NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ (firstStageObj F W_set H P ω)) := by
  refine ⟨fun θ hθ Wstar hWstar ↦ hasGradientAt_firstStageObj_interior hA hθ Wstar hWstar,
    continuousOn_gradient_firstStageObj_interior hA,
    exists_isWeaklyConvexOn_secondStageVal_literal hA, fun ρhat_fn hint hwcx ↦ ?_⟩
  obtain ⟨hpos, hwcc, _⟩ := isWeaklyConcaveOn_firstStageObj_of_rho_literal hA hint hwcx
  exact ⟨hpos, hwcc⟩

end WeakConvexityAndContinuity

end Papers.arxiv_2410_24154
