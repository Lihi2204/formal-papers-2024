/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Si Yi Meng, Antonio Orvieto, Daniel Yiming
   Cao, Christopher De Sa, "Gradient Descent on Logistic Regression with Non-Separable Data and
   Large Step Sizes", arXiv:2406.05033 (v3), https://arxiv.org/abs/2406.05033v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Cited Results in Calculus and Variational Convex Analysis

Formalizes the background results from implicit differentiation and variational convex analysis
used in the 1D and 2D cycle constructions: the `C^1` implicit function theorem, horizon functions
via `TauCeti.recessionFun`, the asymptotic ray supremum theorem for horizon functions, and
uniqueness and continuity of the parametric `argmin` mapping on `int(dom P)`.

## Main declarations

* `Papers.arxiv_2406_05033.implicit_function_theorem`,
  `Papers.arxiv_2406_05033.implicit_function_theorem_banach`,
  `Papers.arxiv_2406_05033.continuous_implicit_function_banach`: scalar and Banach-space `C^1`
  and continuous-parameter implicit function theorems.
* `Papers.arxiv_2406_05033.horizonFun`: horizon function `f^∞` via `TauCeti.recessionFun`.
* `Papers.arxiv_2406_05033.horizonFun_tendsto_eq_sSup`: ray limit and supremum formula for
  `horizonFun` of a proper, lower semicontinuous, convex functional.
* `Papers.arxiv_2406_05033.existsUnique_isMinOn_of_horizonFun_pos`: existence and uniqueness of
  parametric minimizers when `horizonFun f (x, 0) > 0` for all `x ≠ 0`.
* `Papers.arxiv_2406_05033.continuousOn_argmin_interior`: continuity of the parametric `argmin`
  selection on the interior of its effective domain.

## Source correspondence

Read against `sections/appendix/app-misc.tex` (`arXiv:2406.05033v3`):
* `\label{thm:implicit-function-theorem}` (lines 92–107): `implicit_function_theorem`.
* `\label{defn:horizon-functions}` (lines 114–122): `horizonFun`,
  `horizonFun_eq_recessionFun`, `epigraph_horizonFun_eq_recessionCone`.
* `\label{thm:horizon-functions}` (lines 124–134): `horizonFun_tendsto_eq_sSup`.
* `\label{cor:continuity-of-argmin}` (lines 136–143): `existsUnique_isMinOn_of_horizonFun_pos`,
  `continuousOn_argmin_interior`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology

namespace Papers.arxiv_2406_05033

/-! ### 1. Implicit Function Theorem -/

/-- Scalar `C^1` implicit function theorem (`thm:implicit-function-theorem`): if `G : E × ℝ → ℝ`
is `C^1` near `(x₀, y₀)` with `G (x₀, y₀) = 0` and `(∂G/∂y)(x₀, y₀) ≠ 0`, then there exist an open
neighborhood `I` of `x₀`, an open interval `Set.Ioo a b` containing `y₀`, and a unique `C^1`
function `ω : E → ℝ` on `I` with `ω x₀ = y₀`, `ω x ∈ Ioo a b`, and `G (x, ω x) = 0`. -/
theorem implicit_function_theorem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : E × ℝ → ℝ} {U : Set (E × ℝ)} {x₀ : E} {y₀ : ℝ}
    (hU : IsOpen U) (hmem : (x₀, y₀) ∈ U) (hG : ContDiffOn ℝ 1 G U)
    (h0 : G (x₀, y₀) = 0)
    (hderiv : deriv (fun y : ℝ ↦ G (x₀, y)) y₀ ≠ 0) :
    ∃ (I : Set E) (a b : ℝ) (ω : E → ℝ),
      IsOpen I ∧ x₀ ∈ I ∧ a < y₀ ∧ y₀ < b ∧
      ω x₀ = y₀ ∧ ContDiffOn ℝ 1 ω I ∧
      (∀ x ∈ I, ω x ∈ Set.Ioo a b ∧ G (x, ω x) = 0) ∧
      (∀ x ∈ I, ∀ y ∈ Set.Ioo a b, G (x, y) = 0 → y = ω x) := by
  have hcdf : ContDiffAt ℝ 1 G (x₀, y₀) := hG.contDiffAt (hU.mem_nhds hmem)
  let L : ℝ →L[ℝ] ℝ := fderiv ℝ G (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ E ℝ
  have hLy : HasDerivAt (fun y : ℝ ↦ G (x₀, y)) (L 1) y₀ := by
    have hcomp : HasFDerivAt (fun y : ℝ ↦ G (x₀, y)) L y₀ := by
      have hG_at : HasFDerivAt G (fderiv ℝ G (x₀, y₀)) (x₀, y₀) :=
        (hcdf.differentiableAt (by norm_num)).hasFDerivAt
      have hinr : HasFDerivAt (fun y : ℝ ↦ (x₀, y)) (ContinuousLinearMap.inr ℝ E ℝ) y₀ := by
        simpa [ContinuousLinearMap.inr] using (hasFDerivAt_const x₀ y₀).prodMk (hasFDerivAt_id y₀)
      exact hG_at.comp y₀ hinr
    simpa [ContinuousLinearMap.toSpanSingleton_apply] using hcomp.hasDerivAt
  have hL1 : L 1 = deriv (fun y : ℝ ↦ G (x₀, y)) y₀ := hLy.deriv.symm
  have hLne : L 1 ≠ 0 := by rw [hL1]; exact hderiv
  have hinv : L.IsInvertible := by
    let e : ℝ ≃L[ℝ] ℝ :=
      { toFun := fun t ↦ t * L 1
        invFun := fun t ↦ t * (L 1)⁻¹
        left_inv := fun t ↦ by field_simp [hLne]
        right_inv := fun t ↦ by field_simp [hLne]
        map_add' := fun s t ↦ add_mul s t (L 1)
        map_smul' := fun c t ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
        continuous_toFun := continuous_id.mul continuous_const
        continuous_invFun := continuous_id.mul continuous_const }
    refine ⟨e, ?_⟩
    ext1
    change e _ = L _
    have hLt : ∀ x : ℝ, L x = x * L 1 := fun x ↦ by
      calc L x = L (x • (1 : ℝ)) := by simp
        _ = x • L 1 := L.map_smul x 1
        _ = x * L 1 := smul_eq_mul x (L 1)
    exact (hLt _).symm
  let ω : E → ℝ := hcdf.implicitFunction (by norm_num) hinv
  have hω0 : ω x₀ = y₀ := hcdf.implicitFunction_apply_self (by norm_num) hinv
  have hω_cd : ContDiffAt ℝ 1 ω x₀ := hcdf.contDiffAt_implicitFunction (by norm_num) hinv
  have hω_eq : ∀ᶠ v in 𝓝 (x₀, y₀), G v = 0 ↔ ω v.1 = v.2 := by
    simpa [h0] using hcdf.eventually_apply_eq_iff_implicitFunction (by norm_num) hinv
  have hω_sol : ∀ᶠ x in 𝓝 x₀, G (x, ω x) = 0 := by
    simpa [h0] using hcdf.eventually_apply_implicitFunction (by norm_num) hinv
  obtain ⟨S_cd, hS_cd, hcd_on⟩ := hω_cd.contDiffOn (m := (1 : ℕ)) (le_refl _) (by simp)
  have hprod : {v : E × ℝ | G v = 0 ↔ ω v.1 = v.2} ∈ 𝓝 x₀ ×ˢ 𝓝 y₀ := by
    rwa [← nhds_prod_eq]
  rcases mem_prod_iff.1 hprod with ⟨s₁, hs₁, s₂, hs₂, hs₁₂⟩
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.1 hs₂
  have hω_cont : ContinuousAt ω x₀ := hω_cd.continuousAt
  have hω_ball : {x : E | ω x ∈ Metric.ball y₀ r₂} ∈ 𝓝 x₀ := by
    refine hω_cont.preimage_mem_nhds ?_
    rw [hω0]
    exact Metric.ball_mem_nhds y₀ hr₂_pos
  have hI_nhds : S_cd ∩ s₁ ∩ {x : E | ω x ∈ Metric.ball y₀ r₂} ∩ {x : E | G (x, ω x) = 0} ∈
      𝓝 x₀ :=
    inter_mem (inter_mem (inter_mem hS_cd hs₁) hω_ball) hω_sol
  obtain ⟨I, hI_sub, hI_open, hx₀I⟩ := (_root_.mem_nhds_iff.1 hI_nhds)
  refine ⟨I, y₀ - r₂, y₀ + r₂, ω, hI_open, hx₀I, by linarith, by linarith, hω0,
    hcd_on.mono (fun x hx ↦ (hI_sub hx).1.1.1), fun x hx ↦ ?_, fun x hx y hy hGy ↦ ?_⟩
  · have hmem : ω x ∈ Metric.ball y₀ r₂ := (hI_sub hx).1.2
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hmem
    exact ⟨⟨by linarith, by linarith⟩, (hI_sub hx).2⟩
  · have hy_ball : y ∈ Metric.ball y₀ r₂ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hv : G (x, y) = 0 ↔ ω x = y := hs₁₂ (mk_mem_prod (hI_sub hx).1.1.2 (hr₂_sub hy_ball))
    exact (hv.1 hGy).symm

/-- Vector-valued `C^1` implicit function theorem on complete normed spaces: if `G : E × F → F` is
`C^1` near `(x₀, y₀)` with `G (x₀, y₀) = 0` and `(fderiv ℝ G (x₀, y₀) ∘L .inr ℝ E F)` invertible,
there exist an open neighborhood `I` of `x₀`, a radius `r > 0`, and a unique `C^1` solution map
`ω : E → F` on `I` with `ω x₀ = y₀`, `ω x ∈ ball y₀ r`, and `G (x, ω x) = 0`. -/
theorem implicit_function_theorem_banach
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {G : E × F → F} {U : Set (E × F)} {x₀ : E} {y₀ : F}
    (hU : IsOpen U) (hmem : (x₀, y₀) ∈ U) (hG : ContDiffOn ℝ 1 G U)
    (h0 : G (x₀, y₀) = 0)
    (hinv : (fderiv ℝ G (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ E F).IsInvertible) :
    ∃ (I : Set E) (r : ℝ) (ω : E → F),
      IsOpen I ∧ x₀ ∈ I ∧ 0 < r ∧ ω x₀ = y₀ ∧ ContDiffOn ℝ 1 ω I ∧
      (∀ x ∈ I, ω x ∈ Metric.ball y₀ r ∧ G (x, ω x) = 0) ∧
      (∀ x ∈ I, ∀ y ∈ Metric.ball y₀ r, G (x, y) = 0 → y = ω x) := by
  have hcdf : ContDiffAt ℝ 1 G (x₀, y₀) := hG.contDiffAt (hU.mem_nhds hmem)
  let ω : E → F := hcdf.implicitFunction (by norm_num) hinv
  have hω0 : ω x₀ = y₀ := hcdf.implicitFunction_apply_self (by norm_num) hinv
  have hω_cd : ContDiffAt ℝ 1 ω x₀ := hcdf.contDiffAt_implicitFunction (by norm_num) hinv
  have hω_eq : ∀ᶠ v in 𝓝 (x₀, y₀), G v = 0 ↔ ω v.1 = v.2 := by
    simpa [h0] using hcdf.eventually_apply_eq_iff_implicitFunction (by norm_num) hinv
  have hω_sol : ∀ᶠ x in 𝓝 x₀, G (x, ω x) = 0 := by
    simpa [h0] using hcdf.eventually_apply_implicitFunction (by norm_num) hinv
  obtain ⟨S_cd, hS_cd, hcd_on⟩ := hω_cd.contDiffOn (m := (1 : ℕ)) (le_refl _) (by simp)
  have hprod : {v : E × F | G v = 0 ↔ ω v.1 = v.2} ∈ 𝓝 x₀ ×ˢ 𝓝 y₀ := by
    rwa [← nhds_prod_eq]
  rcases mem_prod_iff.1 hprod with ⟨s₁, hs₁, s₂, hs₂, hs₁₂⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hs₂
  have hω_ball : {x : E | ω x ∈ Metric.ball y₀ r} ∈ 𝓝 x₀ := by
    refine hω_cd.continuousAt.preimage_mem_nhds ?_
    rw [hω0]
    exact Metric.ball_mem_nhds y₀ hr_pos
  have hI_nhds :
      S_cd ∩ s₁ ∩ {x : E | ω x ∈ Metric.ball y₀ r} ∩ {x : E | G (x, ω x) = 0} ∈ 𝓝 x₀ :=
    inter_mem (inter_mem (inter_mem hS_cd hs₁) hω_ball) hω_sol
  obtain ⟨I, hI_sub, hI_open, hx₀I⟩ := _root_.mem_nhds_iff.1 hI_nhds
  refine ⟨I, r, ω, hI_open, hx₀I, hr_pos, hω0,
    hcd_on.mono (fun x hx ↦ (hI_sub hx).1.1.1),
    fun x hx ↦ ⟨(hI_sub hx).1.2, (hI_sub hx).2⟩,
    fun x hx y hy hGy ↦ ?_⟩
  have hv : G (x, y) = 0 ↔ ω x = y := hs₁₂ (mk_mem_prod (hI_sub hx).1.1.2 (hr_sub hy))
  exact (hv.1 hGy).symm

/-- Parametric implicit function theorem requiring only continuity in the parameter `x : E` and
continuous partial Fréchet differentiability in the state `y : F`: if `G : E × F → F` is continuous
on an open neighborhood `U` of `(x₀, y₀)` with `G (x₀, y₀) = 0`, `HasFDerivAt (fun y ↦ G (x, y))
(J (x, y)) y` on `U`, `J` continuous at `(x₀, y₀)`, and `J (x₀, y₀) = A.toContinuousLinearMap` for a
continuous linear equivalence `A : F ≃L[ℝ] F`, then there exist an open neighborhood `I` of `x₀`,
a radius `r > 0`, and a continuous map `ω : E → F` on `I` with `ω x₀ = y₀`, `ω x ∈ closedBall y₀ r`,
and `G (x, ω x) = 0` for all `x ∈ I`. -/
theorem continuous_implicit_function_banach
    {E F : Type*} [MetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {G : E × F → F} {J : E × F → (F →L[ℝ] F)} {U : Set (E × F)}
    {x₀ : E} {y₀ : F} (A : F ≃L[ℝ] F)
    (hU : IsOpen U) (hmem : (x₀, y₀) ∈ U)
    (hG_cont : ContinuousOn G U)
    (hG_fderiv : ∀ p ∈ U, HasFDerivAt (fun y : F ↦ G (p.1, y)) (J p) p.2)
    (hJ_cont : ContinuousAt J (x₀, y₀))
    (h0 : G (x₀, y₀) = 0)
    (hJ0 : J (x₀, y₀) = A.toContinuousLinearMap) :
    ∃ (I : Set E) (r : ℝ) (ω : E → F),
      IsOpen I ∧ x₀ ∈ I ∧ 0 < r ∧ ω x₀ = y₀ ∧ ContinuousOn ω I ∧
      (∀ x ∈ I, ω x ∈ Metric.closedBall y₀ r ∧ G (x, ω x) = 0) ∧
      (∀ x ∈ I, ∀ y ∈ Metric.closedBall y₀ r, G (x, y) = 0 → y = ω x) := by
  let Φ : E → F → F := fun x y ↦ y - A.symm (G (x, y))
  let DΦ : E × F → (F →L[ℝ] F) := fun p ↦
    ContinuousLinearMap.id ℝ F - A.symm.toContinuousLinearMap ∘L J p
  have hDΦ0 : DΦ (x₀, y₀) = 0 := by
    ext v
    simp [DΦ, hJ0]
  have hDΦ_cont : ContinuousAt DΦ (x₀, y₀) := by
    let Lcomp : (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F) :=
      ContinuousLinearMap.compL ℝ F F F A.symm.toContinuousLinearMap
    exact continuousAt_const.sub (Lcomp.continuous.continuousAt.comp hJ_cont)
  obtain ⟨δ₀, hδ₀_pos, hball_U⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hmem)
  have hnorm_half : ∀ᶠ p in 𝓝 (x₀, y₀), ‖DΦ p‖ < (1 / 2 : ℝ) := by
    have hc : ContinuousAt (fun p ↦ ‖DΦ p‖) (x₀, y₀) := continuous_norm.continuousAt.comp hDΦ_cont
    have hlt : ‖DΦ (x₀, y₀)‖ < (1 / 2 : ℝ) := by rw [hDΦ0, norm_zero]; norm_num
    exact hc.eventually (Iio_mem_nhds hlt)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.1 hnorm_half
  let r' : ℝ := min (δ₀ / 2) (δ₁ / 2)
  have hr'_pos : 0 < r' := lt_min (half_pos hδ₀_pos) (half_pos hδ₁_pos)
  have hr'_lt_δ₀ : r' < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  have hr'_lt_δ₁ : r' < δ₁ := (min_le_right _ _).trans_lt (half_lt_self hδ₁_pos)
  let r : ℝ := r' / 2
  have hr_pos : 0 < r := half_pos hr'_pos
  have hr_lt_r' : r < r' := half_lt_self hr'_pos
  have hΦ_fderiv : ∀ x ∈ Metric.ball x₀ r', ∀ y ∈ Metric.ball y₀ r',
      HasFDerivAt (Φ x) (DΦ (x, y)) y := fun x hx y hy ↦ by
    have hp_dist : dist (x, y) (x₀, y₀) < δ₀ := by
      rw [Prod.dist_eq]
      exact max_lt ((Metric.mem_ball.1 hx).trans hr'_lt_δ₀)
        ((Metric.mem_ball.1 hy).trans hr'_lt_δ₀)
    have hpU : (x, y) ∈ U := hball_U (Metric.mem_ball.2 hp_dist)
    exact (hasFDerivAt_id y).sub (A.symm.hasFDerivAt.comp y (hG_fderiv (x, y) hpU))
  have hΦ_lip_ball : ∀ x ∈ Metric.ball x₀ r', ∀ y₁ ∈ Metric.ball y₀ r',
      ∀ y₂ ∈ Metric.ball y₀ r', ‖Φ x y₁ - Φ x y₂‖ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ :=
    fun x hx y₁ hy₁ y₂ hy₂ ↦ by
      refine Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun y hy ↦ (hΦ_fderiv x hx y hy).differentiableAt)
        (fun y hy ↦ ?_) (convex_ball y₀ r') hy₂ hy₁
      rw [(hΦ_fderiv x hx y hy).fderiv]
      have hp_dist : dist (x, y) (x₀, y₀) < δ₁ := by
        rw [Prod.dist_eq]
        exact max_lt ((Metric.mem_ball.1 hx).trans hr'_lt_δ₁)
          ((Metric.mem_ball.1 hy).trans hr'_lt_δ₁)
      exact le_of_lt (hδ₁ (Metric.mem_ball.2 hp_dist))
  have hΦ_lip : ∀ x ∈ Metric.ball x₀ r, ∀ y₁ ∈ Metric.closedBall y₀ r,
      ∀ y₂ ∈ Metric.closedBall y₀ r, ‖Φ x y₁ - Φ x y₂‖ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ :=
    fun x hx y₁ hy₁ y₂ hy₂ ↦
      hΦ_lip_ball x (Metric.ball_subset_ball hr_lt_r'.le hx)
        y₁ (Metric.closedBall_subset_ball hr_lt_r' hy₁)
        y₂ (Metric.closedBall_subset_ball hr_lt_r' hy₂)
  have hΦ_y₀_cont : ContinuousAt (fun x : E ↦ Φ x y₀) x₀ := by
    have hinj : ContinuousAt (fun x : E ↦ (x, y₀)) x₀ :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hGx : ContinuousAt (fun x : E ↦ G (x, y₀)) x₀ :=
      ContinuousAt.comp (hG_cont.continuousAt (hU.mem_nhds hmem)) hinj
    exact continuousAt_const.sub (A.symm.continuous.continuousAt.comp hGx)
  have hΦ_x₀_y₀ : Φ x₀ y₀ = y₀ := by simp [Φ, h0]
  have hev_shift : ∀ᶠ x in 𝓝 x₀, ‖Φ x y₀ - y₀‖ < r / 2 := by
    have hc : ContinuousAt (fun x : E ↦ ‖Φ x y₀ - y₀‖) x₀ :=
      continuous_norm.continuousAt.comp (hΦ_y₀_cont.sub continuousAt_const)
    have hlt : ‖Φ x₀ y₀ - y₀‖ < r / 2 := by
      rw [hΦ_x₀_y₀, sub_self, norm_zero]
      exact half_pos hr_pos
    exact hc.eventually (Iio_mem_nhds hlt)
  obtain ⟨I, hI_sub, hI_open, hx₀I⟩ :=
    _root_.mem_nhds_iff.1 (inter_mem (Metric.ball_mem_nhds x₀ hr_pos) hev_shift)
  let B := Metric.closedBall y₀ r
  have hmaps : ∀ x ∈ I, ∀ y ∈ B, Φ x y ∈ B := fun x hx y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 := hΦ_lip x (hI_sub hx).1 y hy y₀ (Metric.mem_closedBall_self hr_pos.le)
    have h2 : ‖y - y₀‖ ≤ r := by rwa [← dist_eq_norm, ← Metric.mem_closedBall]
    have h3 : ‖Φ x y₀ - y₀‖ < r / 2 := (hI_sub hx).2
    calc ‖Φ x y - y₀‖ = ‖(Φ x y - Φ x y₀) + (Φ x y₀ - y₀)‖ := by abel_nf
      _ ≤ ‖Φ x y - Φ x y₀‖ + ‖Φ x y₀ - y₀‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * r + r / 2 := by linarith
      _ = r := by ring
  have hexists_fp : ∀ x ∈ I, ∃ y ∈ B, Φ x y = y := fun x hx ↦ by
    let seq : ℕ → F := fun n ↦ (Φ x)^[n] y₀
    have hseq_B : ∀ n : ℕ, seq n ∈ B := fun n ↦ by
      induction n with
      | zero => exact Metric.mem_closedBall_self hr_pos.le
      | succ n ih =>
        rw [show seq (n + 1) = Φ x (seq n) from Function.iterate_succ_apply' (Φ x) n y₀]
        exact hmaps x hx (seq n) ih
    have hstep_dist : ∀ n : ℕ, dist (seq n) (seq (n + 1)) ≤ (r / 2) * (1 / 2 : ℝ) ^ n := fun n ↦ by
      induction n with
      | zero =>
        rw [pow_zero, mul_one, dist_comm, dist_eq_norm]
        exact ((hI_sub hx).2).le
      | succ n ih =>
        rw [dist_eq_norm] at ih ⊢
        have h1 : seq (n + 1) = Φ x (seq n) := Function.iterate_succ_apply' (Φ x) n y₀
        have h2 : seq (n + 2) = Φ x (seq (n + 1)) := Function.iterate_succ_apply' (Φ x) (n + 1) y₀
        rw [h1, h2]
        have hlip := hΦ_lip x (hI_sub hx).1 (seq n) (hseq_B n) (seq (n + 1)) (hseq_B (n + 1))
        calc ‖Φ x (seq n) - Φ x (seq (n + 1))‖
            ≤ (1 / 2 : ℝ) * ‖seq n - seq (n + 1)‖ := hlip
          _ ≤ (1 / 2 : ℝ) * ((r / 2) * (1 / 2 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (r / 2) * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
    have hcauchy : CauchySeq seq :=
      cauchySeq_of_le_geometric (1 / 2) (r / 2) (by norm_num) hstep_dist
    obtain ⟨y_lim, hy_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hy_B : y_lim ∈ B :=
      Metric.isClosed_closedBall.mem_of_tendsto hy_lim (Eventually.of_forall hseq_B)
    have hΦ_cont_y : ContinuousAt (Φ x) y_lim :=
      (hΦ_fderiv x (Metric.ball_subset_ball hr_lt_r'.le (hI_sub hx).1)
        y_lim (Metric.closedBall_subset_ball hr_lt_r' hy_B)).continuousAt
    have hlim1 : Tendsto (fun n ↦ seq (n + 1)) atTop (𝓝 y_lim) :=
      hy_lim.comp (tendsto_add_atTop_nat 1)
    have hlim2 : Tendsto (fun n ↦ seq (n + 1)) atTop (𝓝 (Φ x y_lim)) := by
      have hcomp := hΦ_cont_y.tendsto.comp hy_lim
      exact hcomp.congr fun n ↦ (Function.iterate_succ_apply' (Φ x) n y₀).symm
    exact ⟨y_lim, hy_B, tendsto_nhds_unique hlim2 hlim1⟩
  classical
  let ω : E → F := fun x ↦ if hx : x ∈ I then Classical.choose (hexists_fp x hx) else y₀
  have hω_fp : ∀ x ∈ I, ω x ∈ B ∧ Φ x (ω x) = ω x := fun x hx ↦ by
    have hspec := Classical.choose_spec (hexists_fp x hx)
    have hval : ω x = Classical.choose (hexists_fp x hx) := by simp [ω, hx]
    rwa [← hval] at hspec
  have hG_iff : ∀ x y, Φ x y = y ↔ G (x, y) = 0 := fun x y ↦ by
    constructor
    · intro h
      have hsub : A.symm (G (x, y)) = 0 := sub_eq_self.1 h
      exact (ContinuousLinearEquiv.map_eq_zero_iff A.symm).1 hsub
    · intro h; simp [Φ, h]
  have hω_uniq : ∀ x ∈ I, ∀ y ∈ B, G (x, y) = 0 → y = ω x := fun x hx y hy hGy ↦ by
    have hy_fp : Φ x y = y := (hG_iff x y).2 hGy
    have hlip := hΦ_lip x (hI_sub hx).1 y hy (ω x) (hω_fp x hx).1
    rw [hy_fp, (hω_fp x hx).2] at hlip
    have hzero : ‖y - ω x‖ = 0 := le_antisymm (by linarith [norm_nonneg (y - ω x)]) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 hzero)
  have hω0 : ω x₀ = y₀ := (hω_uniq x₀ hx₀I y₀ (Metric.mem_closedBall_self hr_pos.le) h0).symm
  have hω_cont : ContinuousOn ω I := by
    rw [hI_open.continuousOn_iff]
    intro x₁ hx₁
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hcont_x₁ : ContinuousAt (fun x : E ↦ Φ x (ω x₁)) x₁ := by
      have hp_dist : dist (x₁, ω x₁) (x₀, y₀) < δ₀ := by
        rw [Prod.dist_eq]
        exact max_lt ((Metric.mem_ball.1 (hI_sub hx₁).1).trans (hr_lt_r'.trans hr'_lt_δ₀))
          ((Metric.mem_closedBall.1 (hω_fp x₁ hx₁).1).trans_lt (hr_lt_r'.trans hr'_lt_δ₀))
      have hinj : ContinuousAt (fun x : E ↦ (x, ω x₁)) x₁ :=
        (continuous_id.prodMk continuous_const).continuousAt
      have hp_mem : (x₁, ω x₁) ∈ U := hball_U (Metric.mem_ball.2 hp_dist)
      have hGx₁ : ContinuousAt (fun x : E ↦ G (x, ω x₁)) x₁ :=
        ContinuousAt.comp (hG_cont.continuousAt (hU.mem_nhds hp_mem)) hinj
      exact continuousAt_const.sub (A.symm.continuous.continuousAt.comp hGx₁)
    have hev : ∀ᶠ x in 𝓝 x₁, x ∈ I ∧ ‖Φ x (ω x₁) - ω x₁‖ < ε / 2 := by
      refine Filter.Eventually.and (hI_open.mem_nhds hx₁) ?_
      have hc : ContinuousAt (fun x : E ↦ ‖Φ x (ω x₁) - ω x₁‖) x₁ :=
        continuous_norm.continuousAt.comp (hcont_x₁.sub continuousAt_const)
      have hlt : ‖Φ x₁ (ω x₁) - ω x₁‖ < ε / 2 := by
        rw [(hω_fp x₁ hx₁).2, sub_self, norm_zero]
        exact half_pos hε
      exact hc.eventually (Iio_mem_nhds hlt)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ, hδ_pos, fun x hx_dist ↦ ?_⟩
    obtain ⟨hxI, hshift⟩ := hδ hx_dist
    have hlip := hΦ_lip x (hI_sub hxI).1 (ω x) (hω_fp x hxI).1 (ω x₁) (hω_fp x₁ hx₁).1
    have htri : ‖ω x - ω x₁‖ ≤ ‖Φ x (ω x) - Φ x (ω x₁)‖ + ‖Φ x (ω x₁) - ω x₁‖ :=
      calc ‖ω x - ω x₁‖ = ‖Φ x (ω x) - ω x₁‖ := by rw [(hω_fp x hxI).2]
        _ ≤ ‖Φ x (ω x) - Φ x (ω x₁)‖ + ‖Φ x (ω x₁) - ω x₁‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [dist_eq_norm]
    linarith
  exact ⟨I, r, ω, hI_open, hx₀I, hr_pos, hω0, hω_cont,
    fun x hx ↦ ⟨(hω_fp x hx).1, (hG_iff x (ω x)).1 (hω_fp x hx).2⟩, hω_uniq⟩

/-! ### 2. Horizon Functions and Asymptotic Formula -/

/-- Horizon function `f^∞ : E → EReal` (`defn:horizon-functions`), matching `TauCeti.recessionFun`
when `f ≢ ⊤` and the indicator `δ_{0}` when `f ≡ ⊤`. -/
def horizonFun {E : Type*} [Add E] [SMul ℝ E] [Zero E] (f : E → EReal) (d : E) : EReal :=
  by classical
    exact if (∀ x : E, f x = ⊤) then (if d = 0 then 0 else ⊤) else TauCeti.recessionFun f d

theorem horizonFun_def {E : Type*} [Add E] [SMul ℝ E] [Zero E] (f : E → EReal) (d : E) :
    horizonFun f d =
      @ite EReal (∀ x : E, f x = ⊤) (Classical.propDecidable _)
        (@ite EReal (d = 0) (Classical.propDecidable _) 0 ⊤)
        (TauCeti.recessionFun f d) :=
  rfl

/-- When `f` takes at least one non-`⊤` value, `horizonFun f` equals `TauCeti.recessionFun f`. -/
@[simp] theorem horizonFun_eq_recessionFun {E : Type*} [Add E] [SMul ℝ E] [Zero E]
    {f : E → EReal} (hf : ∃ x₀ : E, f x₀ ≠ ⊤) (d : E) :
    horizonFun f d = TauCeti.recessionFun f d := by
  classical
  have hnot : ¬ ∀ x : E, f x = ⊤ := fun hall ↦ let ⟨x₀, hx₀⟩ := hf; hx₀ (hall x₀)
  simp [horizonFun, hnot]

/-- Epigraph characterization of `horizonFun` for proper functionals. -/
theorem epigraph_horizonFun_eq_recessionCone {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → EReal} (hf : TauCeti.IsProper f) :
    {p : E × ℝ | horizonFun f p.1 ≤ p.2} =
      (Set.recessionCone ℝ {p : E × ℝ | f p.1 ≤ p.2} : Set (E × ℝ)) := by
  have hfun : horizonFun f = TauCeti.recessionFun f :=
    funext fun d ↦ horizonFun_eq_recessionFun hf.exists_ne_top d
  rw [hfun]
  exact TauCeti.epigraph_recessionFun_eq_recessionCone hf

/-- Asymptotic limit and supremum formula (`thm:horizon-functions`) for proper, lower
semicontinuous, convex functionals on a real locally convex topological vector space. -/
theorem horizonFun_tendsto_eq_sSup
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {f : E → EReal} (hf : TauCeti.IsProper f)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    {x₀ : E} (hx₀ : f x₀ ≠ ⊤) (d : E) :
    Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (f (x₀ + t • d) - (f x₀).toReal))
        atTop (𝓝 (horizonFun f d)) ∧
      horizonFun f d =
        sSup ((fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (f (x₀ + t • d) - (f x₀).toReal)) ''
          Set.Ioi 0) := by
  rw [horizonFun_eq_recessionFun hf.exists_ne_top d]
  exact ⟨TauCeti.tendsto_recessionQuotient_atTop_recessionFun hf hconv hlsc hx₀ d,
    TauCeti.recessionFun_eq_sSup_Ioi hf hconv hlsc hx₀ d⟩

/-! ### 3. Parametric Argmin Uniqueness and Continuity (`cor:continuity-of-argmin`) -/

section ContinuityOfArgmin

private lemma seq_bounded_of_horizonFun_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × F → EReal} (hf : TauCeti.IsProper f)
    (hconv : Convex ℝ {p : (E × F) × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (hhor : ∀ d : E, d ≠ 0 → (0 : EReal) < horizonFun f (d, 0))
    {u₀ : F} (hu₀ : ∃ x₀ : E, f (x₀, u₀) ≠ ⊤)
    {u_seq : ℕ → F} (hu_lim : Tendsto u_seq atTop (𝓝 u₀))
    {x_seq : ℕ → E} {α : ℝ} (hlev : ∀ k : ℕ, f (x_seq k, u_seq k) ≤ (α : EReal)) :
    ∃ R : ℝ, ∀ k : ℕ, ‖x_seq k‖ ≤ R := by
  by_contra hnot
  push Not at hnot
  have hex : ∀ m : ℕ, ∃ k : ℕ, (m : ℝ) < ‖x_seq k‖ := fun m ↦ hnot m
  choose idx hidx using hex
  have hnorm_top : Tendsto (fun m : ℕ ↦ ‖x_seq (idx m)‖) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦
      ⟨Nat.ceil (max b 0) + 1, fun m hm ↦ by
        have hm' : (Nat.ceil (max b 0) + 1 : ℝ) ≤ m := by exact_mod_cast hm
        have hceil : max b 0 ≤ Nat.ceil (max b 0) := Nat.le_ceil _
        linarith [hidx m, le_max_left b 0]⟩
  have hunit_mem : ∀ m : ℕ, 0 < ‖x_seq (idx m)‖ →
      (‖x_seq (idx m)‖⁻¹ • x_seq (idx m)) ∈ Metric.sphere (0 : E) 1 := fun m hm ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hm.le,
      inv_mul_cancel₀ hm.ne']
  have hev_pos : ∀ᶠ m in atTop, 0 < ‖x_seq (idx m)‖ :=
    hnorm_top.eventually (eventually_gt_atTop 0)
  have hsphere : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  let dir : ℕ → E :=
    fun m ↦ if ‖x_seq (idx m)‖ = 0 then 0 else ‖x_seq (idx m)‖⁻¹ • x_seq (idx m)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hev_pos
  let dir' : ℕ → E := fun m ↦ dir (m + m₀)
  have hdir'_mem : ∀ m : ℕ, dir' m ∈ Metric.sphere (0 : E) 1 := fun m ↦ by
    have hpos := hm₀ (m + m₀) (Nat.le_add_left m₀ m)
    simp only [dir', dir, ite_eq_right (fun h ↦ absurd h hpos.ne')]
    exact hunit_mem (m + m₀) hpos
  obtain ⟨d, hd_mem, φ, hφ_mono, hφ_lim⟩ :=
    hsphere.tendsto_subseq (fun m ↦ hdir'_mem m)
  have hd_ne : d ≠ 0 := by
    intro hd0
    rw [Metric.mem_sphere, dist_zero_right, hd0, norm_zero] at hd_mem
    linarith
  obtain ⟨x₀, hx₀⟩ := hu₀
  have hx₀_bot : f (x₀, u₀) ≠ ⊥ := hf.ne_bot (x₀, u₀)
  set r₀ : ℝ := (f (x₀, u₀)).toReal
  have hr₀_eq : (r₀ : EReal) = f (x₀, u₀) := EReal.coe_toReal hx₀ hx₀_bot
  have hhor_le : horizonFun f (d, 0) ≤ 0 := by
    rw [horizonFun_eq_recessionFun hf.exists_ne_top (d, 0),
      TauCeti.recessionFun_eq_sSup_Ioi hf hconv hlsc hx₀ (d, 0)]
    refine sSup_le ?_
    rintro q ⟨t, ht_pos, rfl⟩
    have hshift : Tendsto (fun m : ℕ ↦ φ m + m₀) atTop atTop :=
      (tendsto_add_atTop_nat m₀).comp hφ_mono.tendsto_atTop
    have hnorm_sub : Tendsto (fun m ↦ ‖x_seq (idx (φ m + m₀))‖) atTop atTop :=
      hnorm_top.comp hshift
    have hsub_idx : Tendsto (fun m : ℕ ↦ idx (φ m + m₀)) atTop atTop := by
      refine tendsto_atTop_atTop.2 fun N ↦ ?_
      have hM : ∃ M : ℝ, ∀ k ≤ N, ‖x_seq k‖ ≤ M := by
        induction N with
        | zero => exact ⟨‖x_seq 0‖, fun k hk ↦ by rw [Nat.le_zero.1 hk]⟩
        | succ n ih =>
          obtain ⟨M, hM⟩ := ih
          refine ⟨max M ‖x_seq (n + 1)‖, fun k hk ↦ ?_⟩
          rcases Nat.le_succ_iff.1 hk with hkn | rfl
          · exact (hM k hkn).trans (le_max_left _ _)
          · exact le_max_right _ _
      obtain ⟨M, hM⟩ := hM
      obtain ⟨K, hK⟩ := tendsto_atTop_atTop.1 hnorm_sub (M + 1)
      refine ⟨K, fun m hm ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      have h1 := hM _ hlt.le
      have h2 := hK m hm
      change M + 1 ≤ ‖x_seq (idx (φ m + m₀))‖ at h2
      linarith
    have hu_sub : Tendsto (fun m ↦ u_seq (idx (φ m + m₀))) atTop (𝓝 u₀) :=
      hu_lim.comp hsub_idx
    let c : ℕ → ℝ := fun m ↦ t / ‖x_seq (idx (φ m + m₀))‖
    have hc_lim : Tendsto c atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hnorm_sub
    have hev_c : ∀ᶠ m in atTop, 0 < c m ∧ c m ≤ 1 := by
      filter_upwards [hnorm_sub.eventually_ge_atTop (max t 1)] with m hm
      have hpos : 0 < ‖x_seq (idx (φ m + m₀))‖ :=
        lt_of_lt_of_le zero_lt_one ((le_max_right t 1).trans hm)
      exact ⟨div_pos ht_pos hpos, (div_le_one hpos).2 ((le_max_left t 1).trans hm)⟩
    have hpt_lim : Tendsto (fun m ↦
        ((1 - c m) • (x₀, u₀) + c m • (x_seq (idx (φ m + m₀)), u_seq (idx (φ m + m₀)))))
        atTop (𝓝 (x₀ + t • d, u₀)) := by
      have h1 : Tendsto (fun m ↦ (1 - c m) • x₀ + c m • x_seq (idx (φ m + m₀))) atTop
          (𝓝 (x₀ + t • d)) := by
        have hA : Tendsto (fun m ↦ (1 - c m) • x₀) atTop (𝓝 x₀) := by
          have hsub1 : Tendsto (fun m : ℕ ↦ 1 - c m) atTop (𝓝 (1 : ℝ)) := by
            simpa using tendsto_const_nhds.sub hc_lim
          simpa using hsub1.smul (tendsto_const_nhds (x := x₀))
        have hB : Tendsto (fun m ↦ c m • x_seq (idx (φ m + m₀))) atTop (𝓝 (t • d)) := by
          have hdir_sub : Tendsto (fun m ↦ dir' (φ m)) atTop (𝓝 d) := hφ_lim
          have hB_eq : ∀ᶠ m in atTop, c m • x_seq (idx (φ m + m₀)) = t • dir' (φ m) := by
            filter_upwards [hnorm_sub.eventually_gt_atTop 0] with m hm
            have hm0 := hm₀ (φ m + m₀) (Nat.le_add_left m₀ (φ m))
            simp only [c, dir', dir, ite_eq_right (fun h ↦ absurd h hm0.ne'),
              div_eq_mul_inv, smul_smul]
          exact (tendsto_const_nhds.smul hdir_sub).congr' (hB_eq.mono fun m h ↦ h.symm)
        simpa using hA.add hB
      have h2 : Tendsto (fun m ↦ (1 - c m) • u₀ + c m • u_seq (idx (φ m + m₀))) atTop (𝓝 u₀) := by
        have hA : Tendsto (fun m ↦ (1 - c m) • u₀) atTop (𝓝 u₀) := by
          have hsub1 : Tendsto (fun m : ℕ ↦ 1 - c m) atTop (𝓝 (1 : ℝ)) := by
            simpa using tendsto_const_nhds.sub hc_lim
          simpa using hsub1.smul (tendsto_const_nhds (x := u₀))
        have hB : Tendsto (fun m ↦ c m • u_seq (idx (φ m + m₀))) atTop (𝓝 0) := by
          simpa using hc_lim.smul hu_sub
        simpa using hA.add hB
      simpa [Prod.smul_mk, Prod.mk_add_mk] using h1.prodMk_nhds h2
    have hrhs_lim : Tendsto (fun m ↦ (((1 - c m) * r₀ + c m * α : ℝ) : EReal)) atTop
        (𝓝 (r₀ : EReal)) := by
      refine EReal.tendsto_coe.2 ?_
      have hsub1 : Tendsto (fun m : ℕ ↦ 1 - c m) atTop (𝓝 (1 : ℝ)) := by
        simpa using tendsto_const_nhds.sub hc_lim
      simpa using (hsub1.mul (tendsto_const_nhds (x := r₀))).add
        (hc_lim.mul (tendsto_const_nhds (x := α)))
    have hval_le : ∀ᶠ m in atTop,
        f ((1 - c m) • (x₀, u₀) + c m • (x_seq (idx (φ m + m₀)), u_seq (idx (φ m + m₀)))) ≤
          (((1 - c m) * r₀ + c m * α : ℝ) : EReal) := by
      filter_upwards [hev_c] with m ⟨hc0, hc1⟩
      have hep₀ : ((x₀, u₀), r₀) ∈ {p : (E × F) × ℝ | f p.1 ≤ p.2} := by
        simp only [mem_ofPred_eq, hr₀_eq, le_refl]
      have hep₁ : ((x_seq (idx (φ m + m₀)), u_seq (idx (φ m + m₀))), α) ∈
          {p : (E × F) × ℝ | f p.1 ≤ p.2} :=
        hlev (idx (φ m + m₀))
      exact hconv hep₀ hep₁ (sub_nonneg.2 hc1) hc0.le (sub_add_cancel 1 (c m))
    have hlim_le : f (x₀ + t • d, u₀) ≤ (r₀ : EReal) := by
      by_contra hnot_le
      push Not at hnot_le
      have hlsc_at : LowerSemicontinuousAt f (x₀ + t • d, u₀) := hlsc (x₀ + t • d, u₀)
      rcases EReal.lt_iff_exists_real_btwn.1 hnot_le with ⟨β, hrβ, hβf⟩
      have h1 : ∀ᶠ m in atTop, (β : EReal) <
          f ((1 - c m) • (x₀, u₀) + c m • (x_seq (idx (φ m + m₀)), u_seq (idx (φ m + m₀)))) :=
        hpt_lim.eventually (hlsc_at (β : EReal) hβf)
      have h2 : ∀ᶠ m in atTop, (((1 - c m) * r₀ + c m * α : ℝ) : EReal) < (β : EReal) :=
        hrhs_lim.eventually (gt_mem_nhds hrβ)
      obtain ⟨m, hm1, hm2, hm3⟩ := (hval_le.and (h1.and h2)).exists
      exact absurd (hm1.trans_lt hm3) (not_lt_of_gt hm2)
    have hsub_le : f ((x₀, u₀) + t • (d, 0)) - (f (x₀, u₀)).toReal ≤ 0 := by
      simpa [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, hr₀_eq, r₀] using
        EReal.sub_le_of_le_add (by simpa [hr₀_eq] using hlim_le)
    have hmul_le : ((t⁻¹ : ℝ) : EReal) * (f ((x₀, u₀) + t • (d, 0)) - (f (x₀, u₀)).toReal) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (inv_pos.2 ht_pos).le) hsub_le
    exact hmul_le
  exact absurd (hhor d hd_ne) (not_lt_of_ge hhor_le)

/-- Uniqueness and existence of parametric minimizers (`cor:continuity-of-argmin`, Part 1):
under properness, lower semicontinuity, joint convexity, `horizonFun f (x, 0) > 0` for `x ≠ 0`,
and strict convexity in `x`, `argmin_x f(x, u)` is a singleton for every `u ∈ dom P`. -/
theorem existsUnique_isMinOn_of_horizonFun_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × F → EReal} (hf : TauCeti.IsProper f)
    (hconv : Convex ℝ {p : (E × F) × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (hhor : ∀ d : E, d ≠ 0 → (0 : EReal) < horizonFun f (d, 0))
    (hstrict : ∀ u : F, ∀ x₁ x₂ : E, x₁ ≠ x₂ → f (x₁, u) ≠ ⊤ → f (x₂, u) ≠ ⊤ →
      ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
        f (a • x₁ + b • x₂, u) < (a : EReal) * f (x₁, u) + (b : EReal) * f (x₂, u))
    {u : F} (hu : ∃ x₀ : E, f (x₀, u) ≠ ⊤) :
    ∃! xstar : E, IsMinOn (fun x : E ↦ f (x, u)) Set.univ xstar := by
  obtain ⟨x₀, hx₀⟩ := hu
  set α : ℝ := (f (x₀, u)).toReal
  have hα : (α : EReal) = f (x₀, u) := EReal.coe_toReal hx₀ (hf.ne_bot (x₀, u))
  let S : Set E := {x : E | f (x, u) ≤ (α : EReal)}
  have hS_ne : S.Nonempty := ⟨x₀, by simp [S, hα]⟩
  have hS_closed : IsClosed S :=
    (hlsc.comp (continuous_id.prodMk continuous_const)).isClosed_preimage (α : EReal)
  have hS_bdd : Bornology.IsBounded S := by
    rw [isBounded_iff_forall_norm_le]
    by_contra hnot
    push Not at hnot
    have hex : ∀ k : ℕ, ∃ x ∈ S, (k : ℝ) < ‖x‖ := fun k ↦ hnot k
    choose x_seq hx_mem hx_norm using hex
    obtain ⟨R, hR⟩ := seq_bounded_of_horizonFun_pos hf hconv hlsc hhor ⟨x₀, hx₀⟩
      tendsto_const_nhds (u_seq := fun _ ↦ u) (x_seq := x_seq) (α := α) hx_mem
    obtain ⟨k, hk⟩ := exists_nat_gt R
    linarith [hx_norm k, hR k]
  have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hlsc_u : LowerSemicontinuousOn (fun x : E ↦ f (x, u)) S :=
    (hlsc.comp (continuous_id.prodMk continuous_const)).lowerSemicontinuousOn S
  obtain ⟨xstar, hxstar_mem, hxstar_min⟩ := hlsc_u.exists_isMinOn hS_ne hS_comp
  refine ⟨xstar, fun y _ ↦ ?_, fun y hy_min ↦ ?_⟩
  · by_cases hyS : y ∈ S
    · exact hxstar_min hyS
    · have hlt : (α : EReal) < f (y, u) := lt_of_not_ge hyS
      exact ((hxstar_min hxstar_mem).trans (hxstar_mem : f (xstar, u) ≤ (α : EReal))).trans hlt.le
  · by_contra hne
    have hfx_top : f (xstar, u) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top α) hxstar_mem
    have hfy_top : f (y, u) ≠ ⊤ := ne_top_of_le_ne_top hfx_top (hy_min (mem_univ xstar))
    have heq_val : f (y, u) = f (xstar, u) := by
      have hy_le : f (y, u) ≤ f (xstar, u) := hy_min (mem_univ xstar)
      have hyS : y ∈ S := hy_le.trans hxstar_mem
      exact le_antisymm hy_le (hxstar_min hyS)
    have hmid := hstrict u xstar y (Ne.symm hne) hfx_top hfy_top (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    have hsum : ((1 / 2 : ℝ) : EReal) * f (xstar, u) + ((1 / 2 : ℝ) : EReal) * f (y, u) =
        f (xstar, u) := by
      rw [heq_val, ← EReal.coe_toReal hfx_top (hf.ne_bot (xstar, u)), ← EReal.coe_mul,
        ← EReal.coe_add]
      norm_cast
      ring
    have hm : f ((1 / 2 : ℝ) • xstar + (1 / 2 : ℝ) • y, u) < f (xstar, u) := hmid.trans_eq hsum
    have hmin_xstar : f (xstar, u) ≤ f ((1 / 2 : ℝ) • xstar + (1 / 2 : ℝ) • y, u) := by
      by_cases hmS : ((1 / 2 : ℝ) • xstar + (1 / 2 : ℝ) • y) ∈ S
      · exact hxstar_min hmS
      · exact hxstar_mem.trans (lt_of_not_ge hmS).le
    exact (not_le_of_gt hm) hmin_xstar

/-- Continuity of the parametric `argmin` mapping (`cor:continuity-of-argmin`, Part 2) on
`interior {u | ∃ x, f (x, u) ≠ ⊤}`. -/
theorem continuousOn_argmin_interior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E × F → EReal} (hf : TauCeti.IsProper f)
    (hconv : Convex ℝ {p : (E × F) × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (hhor : ∀ d : E, d ≠ 0 → (0 : EReal) < horizonFun f (d, 0))
    (hstrict : ∀ u : F, ∀ x₁ x₂ : E, x₁ ≠ x₂ → f (x₁, u) ≠ ⊤ → f (x₂, u) ≠ ⊤ →
      ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
        f (a • x₁ + b • x₂, u) < (a : EReal) * f (x₁, u) + (b : EReal) * f (x₂, u))
    (P : F → E)
    (hP : ∀ u ∈ {u : F | ∃ x : E, f (x, u) ≠ ⊤}, IsMinOn (fun x : E ↦ f (x, u)) Set.univ (P u)) :
    ContinuousOn P (interior {u : F | ∃ x : E, f (x, u) ≠ ⊤}) := by
  let D : Set F := {u : F | ∃ x : E, f (x, u) ≠ ⊤}
  let pval : F → ℝ := fun u ↦ (f (P u, u)).toReal
  have hP_ne_top : ∀ u ∈ D, f (P u, u) ≠ ⊤ := fun u ⟨x₀, hx₀⟩ ↦
    ne_top_of_le_ne_top hx₀ (hP u ⟨x₀, hx₀⟩ (mem_univ x₀))
  have hP_coe : ∀ u ∈ D, (pval u : EReal) = f (P u, u) := fun u hu ↦
    EReal.coe_toReal (hP_ne_top u hu) (hf.ne_bot (P u, u))
  have hp_conv : ConvexOn ℝ D pval := by
    refine ⟨?_, ?_⟩
    · intro u₁ hu₁ u₂ hu₂ a b ha hb hab
      obtain ⟨x₁, hx₁⟩ := hu₁
      obtain ⟨x₂, hx₂⟩ := hu₂
      refine ⟨a • x₁ + b • x₂, ?_⟩
      have h1 : f (x₁, u₁) ≤ ((f (x₁, u₁)).toReal : EReal) :=
        (EReal.coe_toReal hx₁ (hf.ne_bot (x₁, u₁))).symm.le
      have h2 : f (x₂, u₂) ≤ ((f (x₂, u₂)).toReal : EReal) :=
        (EReal.coe_toReal hx₂ (hf.ne_bot (x₂, u₂))).symm.le
      have hcomb := hconv (x := ((x₁, u₁), (f (x₁, u₁)).toReal))
        (y := ((x₂, u₂), (f (x₂, u₂)).toReal)) h1 h2 ha hb hab
      exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hcomb
    · intro u₁ hu₁ u₂ hu₂ a b ha hb hab
      have hcomb_mem : a • u₁ + b • u₂ ∈ D := by
        obtain ⟨x₁, hx₁⟩ := hu₁
        obtain ⟨x₂, hx₂⟩ := hu₂
        have h1 : f (x₁, u₁) ≤ ((f (x₁, u₁)).toReal : EReal) :=
          (EReal.coe_toReal hx₁ (hf.ne_bot (x₁, u₁))).symm.le
        have h2 : f (x₂, u₂) ≤ ((f (x₂, u₂)).toReal : EReal) :=
          (EReal.coe_toReal hx₂ (hf.ne_bot (x₂, u₂))).symm.le
        have hcomb := hconv (x := ((x₁, u₁), (f (x₁, u₁)).toReal))
          (y := ((x₂, u₂), (f (x₂, u₂)).toReal)) h1 h2 ha hb hab
        exact ⟨a • x₁ + b • x₂, ne_top_of_le_ne_top (EReal.coe_ne_top _) hcomb⟩
      have hep₁ : ((P u₁, u₁), pval u₁) ∈ {p : (E × F) × ℝ | f p.1 ≤ p.2} := by
        simp [hP_coe u₁ hu₁]
      have hep₂ : ((P u₂, u₂), pval u₂) ∈ {p : (E × F) × ℝ | f p.1 ≤ p.2} := by
        simp [hP_coe u₂ hu₂]
      have hcomb := hconv hep₁ hep₂ ha hb hab
      have hmin : f (P (a • u₁ + b • u₂), a • u₁ + b • u₂) ≤
          f (a • P u₁ + b • P u₂, a • u₁ + b • u₂) :=
        hP (a • u₁ + b • u₂) hcomb_mem (mem_univ _)
      have hle : (pval (a • u₁ + b • u₂) : EReal) ≤
          ((a * pval u₁ + b * pval u₂ : ℝ) : EReal) := by
        rw [hP_coe _ hcomb_mem]
        exact hmin.trans (by simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hcomb)
      exact EReal.coe_le_coe_iff.1 hle
  have hp_cont : ContinuousOn pval (interior D) := hp_conv.continuousOn_interior
  rw [Metric.continuousOn_iff]
  intro u₀ hu₀ ε hε
  change u₀ ∈ interior D at hu₀
  by_contra hnot
  push Not at hnot
  have hex : ∀ k : ℕ, ∃ u ∈ interior D, dist u u₀ < ((k + 1 : ℝ)⁻¹) ∧ ε ≤ dist (P u) (P u₀) :=
    fun k ↦ hnot ((k + 1 : ℝ)⁻¹) (inv_pos.2 (by positivity))
  choose u_seq hu_int hu_dist hu_Pdist using hex
  have hu_lim : Tendsto u_seq atTop (𝓝 u₀) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
    refine eventually_atTop.2 ⟨K, fun k hk ↦ ?_⟩
    have hk' : ((k + 1 : ℝ)⁻¹) ≤ ((K + 1 : ℝ)⁻¹) :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
    exact (hu_dist k).trans_le (hk'.trans (by simpa [one_div] using hK.le))
  have hp_lim : Tendsto (fun k ↦ pval (u_seq k)) atTop (𝓝 (pval u₀)) :=
    (hp_cont.continuousAt (isOpen_interior.mem_nhds hu₀)).tendsto.comp hu_lim
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
    (hp_lim.eventually (gt_mem_nhds (by linarith : pval u₀ < pval u₀ + 1)))
  let v_seq : ℕ → F := fun k ↦ u_seq (k + K₀)
  have hv_lim : Tendsto v_seq atTop (𝓝 u₀) := hu_lim.comp (tendsto_add_atTop_nat K₀)
  have hlev : ∀ k : ℕ, f (P (v_seq k), v_seq k) ≤ ((pval u₀ + 1 : ℝ) : EReal) := fun k ↦ by
    have hk : pval (u_seq (k + K₀)) < pval u₀ + 1 := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
    rw [← hP_coe (v_seq k) (interior_subset (hu_int (k + K₀)))]
    exact EReal.coe_le_coe_iff.2 hk.le
  obtain ⟨R, hR⟩ := seq_bounded_of_horizonFun_pos hf hconv hlsc hhor (interior_subset hu₀)
    hv_lim hlev
  have hcomp_ball : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall 0 R
  have hmem_ball : ∀ k : ℕ, P (v_seq k) ∈ Metric.closedBall (0 : E) R := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hR k
  obtain ⟨xbar, _, φ, hφ_mono, hφ_lim⟩ := hcomp_ball.tendsto_subseq hmem_ball
  have hxbar_min : f (xbar, u₀) ≤ (pval u₀ : EReal) := by
    by_contra hnot_le
    push Not at hnot_le
    rcases EReal.lt_iff_exists_real_btwn.1 hnot_le with ⟨β, hpβ, hβf⟩
    have hlsc_at : LowerSemicontinuousAt f (xbar, u₀) := hlsc (xbar, u₀)
    have hprod_lim : Tendsto (fun k ↦ (P (v_seq (φ k)), v_seq (φ k))) atTop (𝓝 (xbar, u₀)) :=
      hφ_lim.prodMk_nhds (hv_lim.comp hφ_mono.tendsto_atTop)
    have h1 : ∀ᶠ k in atTop, (β : EReal) < f (P (v_seq (φ k)), v_seq (φ k)) :=
      hprod_lim.eventually (hlsc_at (β : EReal) hβf)
    have hp_sub : Tendsto (fun k ↦ (pval (v_seq (φ k)) : EReal)) atTop (𝓝 (pval u₀ : EReal)) :=
      EReal.tendsto_coe.2 ((hp_lim.comp (tendsto_add_atTop_nat K₀)).comp hφ_mono.tendsto_atTop)
    have h2 : ∀ᶠ k in atTop, (pval (v_seq (φ k)) : EReal) < (β : EReal) :=
      hp_sub.eventually (gt_mem_nhds hpβ)
    obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
    rw [hP_coe (v_seq (φ k)) (interior_subset (hu_int (φ k + K₀)))] at hk2
    exact absurd hk1 (not_lt_of_gt hk2)
  have hxbar_isMin : IsMinOn (fun x : E ↦ f (x, u₀)) Set.univ xbar := fun y hy ↦ by
    have hmin_u₀ : f (P u₀, u₀) ≤ f (y, u₀) := hP u₀ (interior_subset hu₀) hy
    rw [← hP_coe u₀ (interior_subset hu₀)] at hmin_u₀
    exact hxbar_min.trans hmin_u₀
  obtain ⟨x_uniq, _, huniq⟩ := existsUnique_isMinOn_of_horizonFun_pos hf hconv hlsc hhor
    hstrict (interior_subset hu₀)
  have hxbar_eq : xbar = P u₀ :=
    (huniq xbar hxbar_isMin).trans (huniq (P u₀) (hP u₀ (interior_subset hu₀))).symm
  have hdist_lim : Tendsto (fun k ↦ dist (P (v_seq (φ k))) (P u₀)) atTop (𝓝 0) := by
    rw [← hxbar_eq]
    exact tendsto_iff_dist_tendsto_zero.1 hφ_lim
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hdist_lim.eventually (gt_mem_nhds hε))
  have hk_lt : dist (P (u_seq (φ k + K₀))) (P u₀) < ε := hk k le_rfl
  linarith [hu_Pdist (φ k + K₀)]

end ContinuityOfArgmin

end Papers.arxiv_2406_05033
