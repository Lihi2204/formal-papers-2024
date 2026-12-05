/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Bruna, Julià Cufí, Agustí Reventós,
   "On some relations between the Perimeter, the Area and the Visual Angle of a Convex Set",
   arXiv:2404.08349v1, https://arxiv.org/abs/2404.08349v1, DOI:
   https://doi.org/10.1515/advgeom-2024-0036. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08349.Defs

import Papers.arxiv_2404_08349.VisualAngle
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Asymptotic Behavior of the Visual Angle at Infinity

Asymptotic formulas for the visual angle of a planar compact strictly convex `C²` set as the
observation circle radius `R → ∞` (Section 3 and Introduction equations (aa), (ab), (ac) of
Bruna–Cufí–Reventós), proved under standard Lean axioms.

## Main results

* `Papers.«arxiv-2404.08349».tendsto_supportVisualAngle_zero_uniform` and
  `Papers.«arxiv-2404.08349».tendsto_mul_supportVisualAngle_uniform`: uniform convergence
  `w(R, φ) → 0` and `R · w(R, φ) → width γ φ`.
* `Papers.«arxiv-2404.08349».tendsto_mul_integral_supportVisualAngle`: Theorem 3.1,
  `R ∫₀²π w(R, φ) dφ → 2 L`.
* `Papers.«arxiv-2404.08349».hasDerivAt_supportVisualAngle` and
  `Papers.«arxiv-2404.08349».tendsto_mul_deriv_supportVisualAngle_uniform`: differentiability of
  `φ ↦ w(R, φ)` and uniform convergence `R · w_φ(R, φ) → (width γ)'(φ)`.
* `Papers.«arxiv-2404.08349».tendsto_integral_sq_sub_deriv_sq_supportVisualAngle`: Theorem 3.2.
* `Papers.«arxiv-2404.08349».tendsto_area_of_isCentrallySymmetric`: Corollary 3.3.
* `Papers.«arxiv-2404.08349».tendsto_mul_polarVisualAngle`,
  `Papers.«arxiv-2404.08349».tendsto_mul_integral_polarVisualAngle`,
  `Papers.«arxiv-2404.08349».tendsto_integral_sq_sub_deriv_sq_polarVisualAngle`, and
  `Papers.«arxiv-2404.08349».tendsto_area_polar_of_isCentrallySymmetric`: Remark 1 and
  polar-coordinate asymptotic formulas.
-/

public section

noncomputable section

open Geometry MeasureTheory Metric Set
open scoped Real Topology

namespace Papers.arxiv_2404_08349

/-! ### Elementary Periodic, Mean-Value, and Uniform-Integral Helpers -/

private theorem shift_mem_Icc_two_pi (x : ℝ) :
    ∃ k : ℤ, x - (k : ℝ) * (2 * Real.pi) ∈ Set.Icc 0 (2 * Real.pi) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨⌊x / (2 * Real.pi)⌋, ?_, ?_⟩
  · linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (x / (2 * Real.pi)))]
  · linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))]

private theorem periodic_exists_bound {f : ℝ → ℝ} (hc : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨x₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) hc.abs.continuousOn
  refine ⟨|f x₀|, abs_nonneg _, fun x ↦ ?_⟩
  obtain ⟨k, hk⟩ := shift_mem_Icc_two_pi x
  have heq : f x = f (x - (k : ℝ) * (2 * Real.pi)) := by
    have h := hp.int_mul k (x - (k : ℝ) * (2 * Real.pi))
    rwa [sub_add_cancel] at h
  rw [heq]; exact hmax hk

private theorem periodic_exists_pos_lower_bound {f : ℝ → ℝ} (hc : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) (hpos : ∀ x, 0 < f x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x, m ≤ f x := by
  obtain ⟨x₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) hc.continuousOn
  refine ⟨f x₀, hpos x₀, fun x ↦ ?_⟩
  obtain ⟨k, hk⟩ := shift_mem_Icc_two_pi x
  have heq : f x = f (x - (k : ℝ) * (2 * Real.pi)) := by
    have h := hp.int_mul k (x - (k : ℝ) * (2 * Real.pi))
    rwa [sub_add_cancel] at h
  rw [heq]; exact hmin hk

private theorem periodic_uniformContinuous {f : ℝ → ℝ} (hc : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) :
    ∀ ε > 0, ∃ δ > 0, ∀ x y, |x - y| < δ → |f x - f y| < ε := by
  have huc := (isCompact_Icc (a := -(2 * Real.pi))
    (b := 4 * Real.pi)).uniformContinuousOn_of_continuous hc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := huc ε hε
  refine ⟨min δ Real.pi, lt_min hδ Real.pi_pos, fun x y hxy ↦ ?_⟩
  obtain ⟨k, hk⟩ := shift_mem_Icc_two_pi x
  set x' := x - (k : ℝ) * (2 * Real.pi)
  set y' := y - (k : ℝ) * (2 * Real.pi)
  have hx' : x' ∈ Set.Icc (-(2 * Real.pi)) (4 * Real.pi) :=
    ⟨by linarith [hk.1, Real.pi_pos], by linarith [hk.2, Real.pi_pos]⟩
  have hy' : y' ∈ Set.Icc (-(2 * Real.pi)) (4 * Real.pi) := by
    have hlt : |x' - y'| < Real.pi := by
      rw [show x' - y' = x - y by dsimp [x', y']; ring]
      exact lt_of_lt_of_le hxy (min_le_right _ _)
    have hab := abs_lt.mp hlt
    exact ⟨by linarith [hk.1, Real.pi_pos], by linarith [hk.2, Real.pi_pos]⟩
  have hfx : f x = f x' := by
    have h := hp.int_mul k x'
    rwa [show x' + (k : ℝ) * (2 * Real.pi) = x by dsimp [x']; ring] at h
  have hfy : f y = f y' := by
    have h := hp.int_mul k y'
    rwa [show y' + (k : ℝ) * (2 * Real.pi) = y by dsimp [y']; ring] at h
  rw [hfx, hfy, ← Real.dist_eq]
  exact h x' hx' y' hy' (by
    rw [Real.dist_eq, show x' - y' = x - y by dsimp [x', y']; ring]
    exact lt_of_lt_of_le hxy (min_le_left _ _))

private theorem abs_sub_le_of_deriv_le {f f' : ℝ → ℝ} {M : ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hM : ∀ x, |f' x| ≤ M) (a b : ℝ) :
    |f a - f b| ≤ M * |a - b| := by
  have hM0 : 0 ≤ M := (abs_nonneg (f' 0)).trans (hM 0)
  have hlt : ∀ u v : ℝ, u < v → |f v - f u| ≤ M * (v - u) := fun u v huv ↦ by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f f' huv
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ hd x)
    have hvu : (0 : ℝ) < v - u := sub_pos.mpr huv
    have h1 : |f v - f u| / (v - u) ≤ M := by
      rw [← abs_of_pos hvu, ← abs_div, ← hc]; exact hM c
    exact (div_le_iff₀ hvu).mp h1
  rcases lt_trichotomy a b with h | rfl | h
  · rw [abs_sub_comm (f a), abs_sub_comm a, abs_of_pos (sub_pos.mpr h)]
    exact hlt a b h
  · simp
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact hlt b a h

private theorem lower_lip_of_deriv_ge {f f' : ℝ → ℝ} {m : ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hm : ∀ x, m ≤ f' x) (a b : ℝ) :
    m * |a - b| ≤ |f a - f b| := by
  have hlt : ∀ u v : ℝ, u < v → m * (v - u) ≤ |f v - f u| := fun u v huv ↦ by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f f' huv
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ hd x)
    have hvu : (0 : ℝ) < v - u := sub_pos.mpr huv
    have h1 : m ≤ (f v - f u) / (v - u) := hc ▸ hm c
    have h2 : m * (v - u) ≤ f v - f u := (le_div_iff₀ hvu).mp h1
    exact h2.trans (le_abs_self _)
  rcases lt_trichotomy a b with h | rfl | h
  · rw [abs_sub_comm (f a), abs_sub_comm a, abs_of_pos (sub_pos.mpr h)]
    exact hlt a b h
  · simp
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact hlt b a h

private theorem tendsto_intervalIntegral_of_uniform {F : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hF_cont : ∀ᶠ R in Filter.atTop, Continuous (F R)) (hg_cont : Continuous g)
    (hunif : ∀ ε > 0, ∃ R₁ : ℝ, ∀ R ≥ R₁, ∀ φ : ℝ, |F R φ - g φ| < ε) :
    Filter.Tendsto (fun R ↦ ∫ φ in a..b, F R φ) Filter.atTop (nhds (∫ φ in a..b, g φ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hden : 0 < b - a + 1 := by linarith
  obtain ⟨R₁, hR₁⟩ := hunif (ε / (b - a + 1)) (div_pos hε hden)
  obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp hF_cont
  refine ⟨max R₁ R₂, fun R hR ↦ ?_⟩
  have hFc : Continuous (F R) := hR₂ R (le_of_max_le_right hR)
  have hsub : (∫ φ in a..b, F R φ) - (∫ φ in a..b, g φ) = ∫ φ in a..b, (F R φ - g φ) :=
    (intervalIntegral.integral_sub (hFc.intervalIntegrable a b)
      (hg_cont.intervalIntegrable a b)).symm
  rw [Real.dist_eq, hsub]
  have h1 : |∫ φ in a..b, (F R φ - g φ)| ≤ ∫ φ in a..b, |F R φ - g φ| :=
    intervalIntegral.abs_integral_le_integral_abs hab
  have h2 : ∫ φ in a..b, |F R φ - g φ| ≤ ∫ _ in a..b, (ε / (b - a + 1)) :=
    intervalIntegral.integral_mono_on hab ((hFc.sub hg_cont).abs.intervalIntegrable a b)
      intervalIntegrable_const (fun φ _ ↦ (hR₁ R (le_of_max_le_left hR) φ).le)
  have h3 : (∫ _ in a..b, (ε / (b - a + 1))) = (b - a) * (ε / (b - a + 1)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have h4 : (b - a) * (ε / (b - a + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith
  linarith

private theorem abs_h_le_of_sq_lt_aux {γ : SupportConvexCurve} {R : ℝ} (hRpos : 0 < R)
    (hR : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2) (ψ : ℝ) : |γ.h ψ| ≤ R := by
  nlinarith [hR ψ, sq_nonneg (deriv γ.h ψ), sq_abs (γ.h ψ), abs_nonneg (γ.h ψ), hRpos]

private theorem supportVisualAngle_mem_Ioo_aux (γ : SupportConvexCurve) {R : ℝ} (hRpos : 0 < R)
    (hR : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2) (hsub : γ.body ⊆ Metric.ball 0 R) (φ : ℝ) :
    supportVisualAngle γ R φ ∈ Set.Ioo 0 Real.pi := by
  rw [supportVisualAngle_def]
  exact visualAngle_mem_Ioo_of_notMem_body γ
    (supportParamPoint_notMem_body γ hsub (abs_h_le_of_sq_lt_aux hRpos hR) hRpos.le φ)

private lemma eventually_large_radius (γ : SupportConvexCurve) {P : ℝ → Prop}
    (hP : ∀ R : ℝ, 0 < R → (∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2) →
      γ.body ⊆ Metric.ball 0 R → P R) :
    ∀ᶠ R in Filter.atTop, P R := by
  obtain ⟨R₀, hR₀_pos, hR₀_sq, hR₀_sub⟩ := exists_body_subset_ball γ
  refine Filter.eventually_atTop.mpr ⟨R₀ + 1, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  have hR_sq : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2 := fun ψ ↦ by
    have := hR₀_sq ψ; nlinarith
  have hR_sub : γ.body ⊆ Metric.ball 0 R := hR₀_sub.trans (Metric.ball_subset_ball (by linarith))
  exact hP R hR_pos hR_sq hR_sub

private lemma deriv_width_exists_bound (γ : SupportConvexCurve) :
    ∃ Md : ℝ, 0 ≤ Md ∧ ∀ x, |deriv (width γ) x| ≤ Md :=
  periodic_exists_bound (continuous_deriv_width γ) fun φ ↦ by
    rw [deriv_width, deriv_width, γ.periodic_deriv_h φ,
      show φ + 2 * Real.pi + Real.pi = (φ + Real.pi) + 2 * Real.pi by ring,
      γ.periodic_deriv_h (φ + Real.pi)]

/-! ### Uniform Convergence of `w(R, φ)` and `R · w(R, φ)` -/

/-- The support-parametrized visual angle `φ ↦ supportVisualAngle γ R φ` is `2π`-periodic. -/
theorem supportVisualAngle_periodic (γ : SupportConvexCurve) (R : ℝ) :
    Function.Periodic (supportVisualAngle γ R) (2 * Real.pi) := fun φ ↦ by
  simp only [supportVisualAngle_def, supportParamPoint_def, γ.periodic_h φ,
    unitOuterNormal_add_two_pi, unitTangent_add_two_pi]

/-- Uniform convergence `w(R, φ) → 0` as `R → ∞` (Section 3). -/
theorem tendsto_supportVisualAngle_zero_uniform (γ : SupportConvexCurve) :
    ∀ ε > 0, ∃ R₁ : ℝ, ∀ R ≥ R₁, ∀ φ : ℝ, |supportVisualAngle γ R φ| < ε := by
  obtain ⟨R₀, hR₀_pos, hR₀_sq, hR₀_sub⟩ := exists_body_subset_ball γ
  have htend : Filter.Tendsto (fun R : ℝ ↦ 2 * Real.arcsin (R₀ / R)) Filter.atTop (nhds 0) := by
    have hdiv : Filter.Tendsto (fun R : ℝ ↦ R₀ / R) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have hcomp := (Real.continuous_arcsin.tendsto 0).comp hdiv
    simpa [Real.arcsin_zero] using hcomp.const_mul 2
  intro ε hε
  obtain ⟨R₂, hR₂⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  refine ⟨max (R₀ + 1) R₂, fun R hR φ ↦ ?_⟩
  have hR_gt : R₀ < R := by linarith [le_of_max_le_left hR]
  have hR_pos : 0 < R := by linarith
  have hR_sq : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2 := fun ψ ↦ by
    have := hR₀_sq ψ; nlinarith
  have hR_sub : γ.body ⊆ Metric.ball 0 R := hR₀_sub.trans (Metric.ball_subset_ball hR_gt.le)
  have habs := abs_h_le_of_sq_lt_aux hR_pos hR_sq
  have hpos : 0 < supportVisualAngle γ R φ :=
    (supportVisualAngle_mem_Ioo_aux γ hR_pos hR_sq hR_sub φ).1
  have hle : supportVisualAngle γ R φ ≤ 2 * Real.arcsin (R₀ / R) := by
    rw [supportVisualAngle_def]
    have hnorm : ‖supportParamPoint γ R φ‖ = R := norm_supportParamPoint γ habs hR_pos.le φ
    have h1 := visualAngle_le_two_arcsin γ hR₀_pos hR₀_sub (by rwa [hnorm])
    rwa [hnorm] at h1
  have hbound : |2 * Real.arcsin (R₀ / R)| < ε := by
    simpa [Real.dist_eq] using hR₂ R (le_of_max_le_right hR)
  rw [abs_of_pos hpos]
  exact lt_of_le_of_lt hle (lt_of_le_of_lt (le_abs_self _) hbound)

private theorem sub_sin_le_half_cube {w : ℝ} (hw0 : 0 ≤ w) : w - Real.sin w ≤ w ^ 3 / 2 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun x ↦ x - Real.sin x) (1 - Real.cos t) t := fun t ↦
    (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
  rcases eq_or_lt_of_le hw0 with rfl | hw_pos
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ x - Real.sin x)
      (fun t ↦ 1 - Real.cos t) hw_pos (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hd x)
    simp only [sub_zero, Real.sin_zero] at hslope
    have hbd : 1 - Real.cos c ≤ w ^ 2 / 2 := by
      have hcos : 1 - Real.cos c = 2 * Real.sin (c / 2) ^ 2 := by
        have h2 := Real.cos_two_mul' (c / 2)
        rw [show 2 * (c / 2) = c by ring] at h2
        nlinarith [Real.cos_sq_add_sin_sq (c / 2)]
      have hsin : |Real.sin (c / 2)| ≤ c / 2 := by
        calc |Real.sin (c / 2)| ≤ |c / 2| := Real.abs_sin_le_abs
          _ = c / 2 := abs_of_pos (by linarith [hc.1])
      have hsq : Real.sin (c / 2) ^ 2 ≤ (c / 2) ^ 2 := by
        nlinarith [sq_abs (Real.sin (c / 2)), abs_nonneg (Real.sin (c / 2)), hc.1]
      nlinarith [hc.1, hc.2]
    have hle : (w - Real.sin w) / w ≤ w ^ 2 / 2 := hslope ▸ hbd
    have := (div_le_iff₀ hw_pos).mp hle
    nlinarith

private lemma abs_cos_sub_one_le {w : ℝ} (hw0 : 0 ≤ w) : |Real.cos w - 1| ≤ w ^ 2 / 2 := by
  have hcos : 1 - Real.cos w = 2 * Real.sin (w / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (w / 2)
    rw [show 2 * (w / 2) = w by ring] at h2
    nlinarith [Real.cos_sq_add_sin_sq (w / 2)]
  rw [abs_sub_comm, abs_of_nonneg (by nlinarith [sq_nonneg (Real.sin (w / 2))]), hcos]
  have hsin : |Real.sin (w / 2)| ≤ w / 2 := by
    calc |Real.sin (w / 2)| ≤ |w / 2| := Real.abs_sin_le_abs
      _ = w / 2 := abs_of_nonneg (by linarith)
  nlinarith [sq_abs (Real.sin (w / 2)), abs_nonneg (Real.sin (w / 2))]

private lemma abs_mul_sub_mul_sin_lt {R w Mw ε : ℝ} (hR : 0 < R) (hw0 : 0 < w) (hw1 : w < 1)
    (hMw : 0 ≤ Mw) (hS : R * Real.sin w ≤ Mw + 1) (hw2 : w ^ 2 < ε / (2 * (Mw + 2))) :
    |R * w - R * Real.sin w| < ε / 2 := by
  have hsub := sub_sin_le_half_cube hw0.le
  have hsin_le : Real.sin w ≤ w := Real.sin_le hw0.le
  have hw_cube : w ^ 3 ≤ w := by
    have hw_sq_le : w ^ 2 ≤ 1 := by nlinarith
    calc w ^ 3 = w * w ^ 2 := by ring
      _ ≤ w * 1 := mul_le_mul_of_nonneg_left hw_sq_le hw0.le
      _ = w := mul_one w
  have hsin_ge : w / 2 ≤ Real.sin w := by linarith
  have hRw_le : R * w ≤ 2 * (R * Real.sin w) := by nlinarith
  have hdiff_nn : 0 ≤ R * w - R * Real.sin w := by nlinarith
  have hdiff_le : R * w - R * Real.sin w ≤ (R * Real.sin w) * w ^ 2 := calc
    R * w - R * Real.sin w = R * (w - Real.sin w) := by ring
    _ ≤ R * (w ^ 3 / 2) := mul_le_mul_of_nonneg_left hsub hR.le
    _ = (R * w) * (w ^ 2 / 2) := by ring
    _ ≤ (2 * (R * Real.sin w)) * (w ^ 2 / 2) := mul_le_mul_of_nonneg_right hRw_le (by positivity)
    _ = (R * Real.sin w) * w ^ 2 := by ring
  rw [abs_of_nonneg hdiff_nn]
  have hMw2 : 0 < Mw + 2 := by linarith
  have h1 : (R * Real.sin w) * w ^ 2 < (Mw + 2) * (ε / (2 * (Mw + 2))) := calc
    (R * Real.sin w) * w ^ 2 ≤ (Mw + 2) * w ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg w)
    _ < (Mw + 2) * (ε / (2 * (Mw + 2))) := mul_lt_mul_of_pos_left hw2 hMw2
  have h2 : (Mw + 2) * (ε / (2 * (Mw + 2))) = ε / 2 := by field_simp [hMw2.ne']
  linarith

/-- Uniform convergence `R · w(R, φ) → width γ φ` as `R → ∞` (eq. (2202d)). -/
theorem tendsto_mul_supportVisualAngle_uniform (γ : SupportConvexCurve) :
    ∀ ε > 0, ∃ R₁ : ℝ, ∀ R ≥ R₁, ∀ φ : ℝ, |R * supportVisualAngle γ R φ - width γ φ| < ε := by
  obtain ⟨R₀, hR₀_pos, hR₀_sq, hR₀_sub⟩ := exists_body_subset_ball γ
  obtain ⟨m, hm_pos, hm_le⟩ := periodic_exists_pos_lower_bound
    (continuous_width γ) (width_periodic_two_pi γ) (width_pos γ)
  obtain ⟨Mw, hMw_nn, hMw_le⟩ := periodic_exists_bound
    (continuous_width γ) (width_periodic_two_pi γ)
  intro ε hε
  set η := min (ε / 2) 1
  have hη_pos : 0 < η := lt_min (by linarith) one_pos
  obtain ⟨δ_h, hδ_h_pos, huc_h⟩ := periodic_uniformContinuous γ.continuous_h γ.periodic_h
    (m * η / (8 * R₀)) (by positivity)
  set δ := min (min δ_h 1) (min (Real.sqrt (m * η / (4 * R₀ ^ 2)))
    (Real.sqrt (ε / (2 * (Mw + 2)))))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ_h_pos one_pos)
    (lt_min (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)))
  obtain ⟨R₂, hR₂⟩ := tendsto_supportVisualAngle_zero_uniform γ δ hδ_pos
  refine ⟨max (R₀ + 1) R₂, fun R hR φ ↦ ?_⟩
  have hR_gt : R₀ < R := by linarith only [le_of_max_le_left hR]
  have hR_pos : 0 < R := lt_trans hR₀_pos hR_gt
  have hR_sq : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2 := fun ψ ↦ by
    nlinarith only [hR₀_sq ψ, hR₀_pos, hR_gt]
  have hR_sub : γ.body ⊆ Metric.ball 0 R := hR₀_sub.trans (Metric.ball_subset_ball hR_gt.le)
  set w := supportVisualAngle γ R φ
  have hw_mem : w ∈ Set.Ioo 0 Real.pi := supportVisualAngle_mem_Ioo_aux γ hR_pos hR_sq hR_sub φ
  have hw_lt_δ : w < δ := by
    have := hR₂ R (le_of_max_le_right hR) φ; rwa [abs_of_pos hw_mem.1] at this
  have hw_lt_1 : w < 1 := lt_of_lt_of_le hw_lt_δ ((min_le_left _ _).trans (min_le_right _ _))
  have hw_lt_δh : w < δ_h := lt_of_lt_of_le hw_lt_δ ((min_le_left _ _).trans (min_le_left _ _))
  have hh_lt : ∀ ψ, |γ.h ψ| ≤ R₀ := fun ψ ↦ by
    nlinarith only [hR₀_sq ψ, sq_nonneg (deriv γ.h ψ), sq_abs (γ.h ψ),
      abs_nonneg (γ.h ψ), hR₀_pos]
  have hfund := supportVisualAngle_fundamental_sq γ hR_pos hR_sq hR_sub φ
  set S := R * Real.sin w
  have hS_pos : 0 < S := mul_pos hR_pos (Real.sin_pos_of_pos_of_lt_pi hw_mem.1 hw_mem.2)
  have hdiff_sq : S ^ 2 - width γ φ ^ 2 =
      (γ.h (φ + Real.pi - w) - γ.h (φ + Real.pi)) *
        (γ.h (φ + Real.pi - w) + γ.h (φ + Real.pi) + 2 * γ.h φ * Real.cos w) +
      2 * γ.h φ * γ.h (φ + Real.pi) * (Real.cos w - 1) := by
    rw [width_apply]
    have hS2 : S ^ 2 = R ^ 2 * Real.sin w ^ 2 := by dsimp only [S]; ring
    linarith only [hfund, hS2]
  have hh_diff : |γ.h (φ + Real.pi - w) - γ.h (φ + Real.pi)| < m * η / (8 * R₀) :=
    huc_h _ _ (by rw [show φ + Real.pi - w - (φ + Real.pi) = -w by ring, abs_neg,
      abs_of_pos hw_mem.1]; exact hw_lt_δh)
  have hfac1 : |γ.h (φ + Real.pi - w) + γ.h (φ + Real.pi) + 2 * γ.h φ * Real.cos w| ≤ 4 * R₀ := by
    have h1 := hh_lt (φ + Real.pi - w); have h2 := hh_lt (φ + Real.pi); have h3 := hh_lt φ
    have hc : |Real.cos w| ≤ 1 := Real.abs_cos_le_one w
    calc |γ.h (φ + Real.pi - w) + γ.h (φ + Real.pi) + 2 * γ.h φ * Real.cos w|
        ≤ |γ.h (φ + Real.pi - w)| + |γ.h (φ + Real.pi)| + |2 * γ.h φ * Real.cos w| := by
          linarith only [abs_add_le (γ.h (φ + Real.pi - w) + γ.h (φ + Real.pi))
            (2 * γ.h φ * Real.cos w), abs_add_le (γ.h (φ + Real.pi - w)) (γ.h (φ + Real.pi))]
      _ ≤ R₀ + R₀ + 2 * R₀ := by
          have h2h : |2 * γ.h φ * Real.cos w| = 2 * |γ.h φ| * |Real.cos w| := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos]
          nlinarith only [h1, h2, h3, hc, h2h, abs_nonneg (γ.h φ), abs_nonneg (Real.cos w)]
      _ = 4 * R₀ := by ring
  have hcos_bd : |Real.cos w - 1| ≤ w ^ 2 / 2 := abs_cos_sub_one_le hw_mem.1.le
  have hw_sq1 : w ^ 2 < m * η / (4 * R₀ ^ 2) := by
    have hlt : w < Real.sqrt (m * η / (4 * R₀ ^ 2)) :=
      lt_of_lt_of_le hw_lt_δ ((min_le_right _ _).trans (min_le_left _ _))
    have hsq := mul_self_lt_mul_self hw_mem.1.le hlt
    rwa [← sq, Real.mul_self_sqrt (by positivity)] at hsq
  have hterm1 : |(γ.h (φ + Real.pi - w) - γ.h (φ + Real.pi)) *
      (γ.h (φ + Real.pi - w) + γ.h (φ + Real.pi) + 2 * γ.h φ * Real.cos w)| < m * η / 2 := by
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hfac1
      (abs_nonneg (γ.h (φ + Real.pi - w) - γ.h (φ + Real.pi)))
    have h2 : |γ.h (φ + Real.pi - w) - γ.h (φ + Real.pi)| * (4 * R₀) <
        (m * η / (8 * R₀)) * (4 * R₀) := mul_lt_mul_of_pos_right hh_diff (by positivity)
    have h3 : (m * η / (8 * R₀)) * (4 * R₀) = m * η / 2 := by field_simp [hR₀_pos.ne']; ring
    linarith only [h1, h2, h3]
  have hterm2 : |2 * γ.h φ * γ.h (φ + Real.pi) * (Real.cos w - 1)| < m * η / 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
    have h1 : |γ.h φ| * |γ.h (φ + Real.pi)| ≤ R₀ ^ 2 := by
      nlinarith only [hh_lt φ, hh_lt (φ + Real.pi),
        abs_nonneg (γ.h φ), abs_nonneg (γ.h (φ + Real.pi))]
    have h2 : 2 * |γ.h φ| * |γ.h (φ + Real.pi)| * |Real.cos w - 1| ≤ R₀ ^ 2 * w ^ 2 := by
      nlinarith only [h1, hcos_bd, abs_nonneg (Real.cos w - 1),
        abs_nonneg (γ.h φ), abs_nonneg (γ.h (φ + Real.pi))]
    have h3 : R₀ ^ 2 * w ^ 2 < R₀ ^ 2 * (m * η / (4 * R₀ ^ 2)) :=
      mul_lt_mul_of_pos_left hw_sq1 (by positivity)
    have h4 : R₀ ^ 2 * (m * η / (4 * R₀ ^ 2)) = m * η / 4 := by field_simp [hR₀_pos.ne']
    linarith only [h2, h3, h4, mul_pos hm_pos hη_pos]
  have hS_diff : |S - width γ φ| < η := by
    have hsq_lt : |S ^ 2 - width γ φ ^ 2| < m * η := by
      rw [hdiff_sq]
      linarith only [hterm1, hterm2, abs_add_le ((γ.h (φ + Real.pi - w) - γ.h (φ + Real.pi)) *
        (γ.h (φ + Real.pi - w) + γ.h (φ + Real.pi) + 2 * γ.h φ * Real.cos w))
        (2 * γ.h φ * γ.h (φ + Real.pi) * (Real.cos w - 1))]
    have hsum_pos : 0 < S + width γ φ := by linarith only [hS_pos, hm_pos, hm_le φ]
    have hfac : |S ^ 2 - width γ φ ^ 2| = |S - width γ φ| * (S + width γ φ) := by
      rw [show S ^ 2 - width γ φ ^ 2 = (S - width γ φ) * (S + width γ φ) by ring, abs_mul,
        abs_of_pos hsum_pos]
    have hsum_ge : m ≤ S + width γ φ := by linarith only [hS_pos, hm_le φ]
    have hmul : m * |S - width γ φ| ≤ |S - width γ φ| * (S + width γ φ) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
    have hlt : m * |S - width γ φ| < m * η := by linarith only [hmul, hfac, hsq_lt]
    exact lt_of_mul_lt_mul_left hlt hm_pos.le
  have hS_le : S ≤ Mw + 1 := by
    have h1 : width γ φ ≤ Mw := (le_abs_self _).trans (hMw_le φ)
    linarith only [h1, (abs_lt.mp hS_diff).2, min_le_right (ε / 2) 1]
  have hw_sq2 : w ^ 2 < ε / (2 * (Mw + 2)) := by
    have hlt : w < Real.sqrt (ε / (2 * (Mw + 2))) :=
      lt_of_lt_of_le hw_lt_δ ((min_le_right _ _).trans (min_le_right _ _))
    have hsq := mul_self_lt_mul_self hw_mem.1.le hlt
    rwa [← sq, Real.mul_self_sqrt (by positivity)] at hsq
  have hRw_sub_S : |R * w - S| < ε / 2 :=
    abs_mul_sub_mul_sin_lt hR_pos hw_mem.1 hw_lt_1 hMw_nn hS_le hw_sq2
  have htri : |R * w - width γ φ| ≤ |R * w - S| + |S - width γ φ| := by
    rw [show R * w - width γ φ = (R * w - S) + (S - width γ φ) by ring]
    exact abs_add_le _ _
  linarith only [htri, hRw_sub_S, hS_diff, min_le_left (ε / 2) 1]

/-! ### Differentiability of `w(R, φ)` and Uniform Convergence of `R · w_φ(R, φ)` -/

private theorem hasDerivAt_arccos_h_div (γ : SupportConvexCurve) {R : ℝ} (hRpos : 0 < R)
    (hR : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2) (t : ℝ) :
    HasDerivAt (fun ψ ↦ Real.arccos (γ.h ψ / R))
      (-(deriv γ.h t / Real.sqrt (R ^ 2 - γ.h t ^ 2))) t := by
  have hsq : γ.h t ^ 2 < R ^ 2 := by linarith [hR t, sq_nonneg (deriv γ.h t)]
  have hne1 : γ.h t / R ≠ -1 := fun h ↦ by
    have : γ.h t = -R := by field_simp [hRpos.ne'] at h; linarith
    nlinarith
  have hne2 : γ.h t / R ≠ 1 := fun h ↦ by
    have : γ.h t = R := by field_simp [hRpos.ne'] at h; linarith
    nlinarith
  have hdh : HasDerivAt γ.h (deriv γ.h t) t :=
    ((γ.contDiff_h.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable
      one_ne_zero t).hasDerivAt
  have hcomp := (Real.hasDerivAt_arccos hne1 hne2).comp t (hdh.div_const R)
  refine hcomp.congr_deriv ?_
  have hsqrt : Real.sqrt (1 - (γ.h t / R) ^ 2) = Real.sqrt (R ^ 2 - γ.h t ^ 2) / R := by
    rw [show 1 - (γ.h t / R) ^ 2 = (R ^ 2 - γ.h t ^ 2) / R ^ 2 by field_simp [hRpos.ne'],
      Real.sqrt_div (by linarith), Real.sqrt_sq hRpos.le]
  have hrt_pos : 0 < Real.sqrt (R ^ 2 - γ.h t ^ 2) := Real.sqrt_pos.mpr (by linarith)
  rw [hsqrt]
  field_simp [hRpos.ne', hrt_pos.ne']

private theorem exists_deriv_arccos_bound (γ : SupportConvexCurve) {R : ℝ}
    (hR : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2) :
    ∃ M : ℝ, 0 ≤ M ∧ M < 1 ∧ ∀ t : ℝ, |deriv γ.h t / Real.sqrt (R ^ 2 - γ.h t ^ 2)| ≤ M := by
  let q : ℝ → ℝ := fun t ↦ deriv γ.h t / Real.sqrt (R ^ 2 - γ.h t ^ 2)
  have hq_cont : Continuous q := by
    refine γ.continuous_deriv_h.div
      ((continuous_const.sub (γ.continuous_h.pow 2)).sqrt) (fun t ↦ ?_)
    exact (Real.sqrt_pos.mpr (by linarith [hR t, sq_nonneg (deriv γ.h t)])).ne'
  have hq_per : Function.Periodic q (2 * Real.pi) := fun t ↦ by
    dsimp only [q]; rw [γ.periodic_deriv_h t, γ.periodic_h t]
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) hq_cont.abs.continuousOn
  refine ⟨|q t₀|, abs_nonneg _, ?_, fun t ↦ ?_⟩
  · have hrt_pos : 0 < Real.sqrt (R ^ 2 - γ.h t₀ ^ 2) :=
      Real.sqrt_pos.mpr (by linarith [hR t₀, sq_nonneg (deriv γ.h t₀)])
    rw [show |q t₀| = |deriv γ.h t₀| / Real.sqrt (R ^ 2 - γ.h t₀ ^ 2) by
      dsimp only [q]; rw [abs_div, abs_of_pos hrt_pos], div_lt_one hrt_pos]
    have hsq : |deriv γ.h t₀| ^ 2 < Real.sqrt (R ^ 2 - γ.h t₀ ^ 2) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (by linarith [hR t₀, sq_nonneg (deriv γ.h t₀)])]
      linarith [hR t₀]
    nlinarith [abs_nonneg (deriv γ.h t₀)]
  · obtain ⟨k, hk⟩ := shift_mem_Icc_two_pi t
    have heq : q t = q (t - (k : ℝ) * (2 * Real.pi)) := by
      have h := hq_per.int_mul k (t - (k : ℝ) * (2 * Real.pi))
      rwa [sub_add_cancel] at h
    change |q t| ≤ |q t₀|
    rw [heq]; exact hmax hk

private theorem supportVisualAngle_lipschitz (γ : SupportConvexCurve) {R : ℝ} (hRpos : 0 < R)
    (hR : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2) (hsub : γ.body ⊆ Metric.ball 0 R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ φ φ' : ℝ,
      |supportVisualAngle γ R φ' - supportVisualAngle γ R φ| ≤ L * |φ' - φ| := by
  obtain ⟨M, hM0, hM1, hM⟩ := exists_deriv_arccos_bound γ hR
  let f : ℝ → ℝ := fun t ↦ Real.arccos (γ.h t / R)
  have hf_lip : ∀ a b, |f a - f b| ≤ M * |a - b| :=
    abs_sub_le_of_deriv_le (hasDerivAt_arccos_h_div γ hRpos hR)
      (fun t ↦ by rw [abs_neg]; exact hM t)
  refine ⟨2 * M / (1 - M), div_nonneg (by linarith) (by linarith), fun φ φ' ↦ ?_⟩
  set w := supportVisualAngle γ R φ
  set w' := supportVisualAngle γ R φ'
  have h1 := arccos_add_arccos_eq_pi_sub_supportVisualAngle γ hRpos hR hsub φ
  have h2 := arccos_add_arccos_eq_pi_sub_supportVisualAngle γ hRpos hR hsub φ'
  have hsub_eq : w' - w = -(f φ' - f φ) - (f (φ' + Real.pi - w') - f (φ + Real.pi - w)) := by
    dsimp only [f, w, w'] at *; linarith
  have hle1 : |w' - w| ≤ |f φ' - f φ| + |f (φ' + Real.pi - w') - f (φ + Real.pi - w)| := by
    rw [hsub_eq, show -(f φ' - f φ) - (f (φ' + Real.pi - w') - f (φ + Real.pi - w)) =
      -(f φ' - f φ) + -(f (φ' + Real.pi - w') - f (φ + Real.pi - w)) by ring]
    have h := abs_add_le (-(f φ' - f φ)) (-(f (φ' + Real.pi - w') - f (φ + Real.pi - w)))
    rwa [abs_neg, abs_neg] at h
  have hle2 : |f (φ' + Real.pi - w') - f (φ + Real.pi - w)| ≤ M * (|φ' - φ| + |w' - w|) := by
    have htri : |(φ' + Real.pi - w') - (φ + Real.pi - w)| ≤ |φ' - φ| + |w' - w| := by
      rw [show (φ' + Real.pi - w') - (φ + Real.pi - w) = (φ' - φ) + -(w' - w) by ring]
      have h := abs_add_le (φ' - φ) (-(w' - w))
      rwa [abs_neg] at h
    exact (hf_lip _ _).trans (mul_le_mul_of_nonneg_left htri hM0)
  have hle3 : (1 - M) * |w' - w| ≤ 2 * M * |φ' - φ| := by
    have := hf_lip φ' φ; linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 - M)]
  linarith

/-- For `R > 0` with `h² + h'² < R²` and `γ.body ⊆ ball 0 R`, `φ ↦ supportVisualAngle γ R φ`
is continuous. -/
theorem continuous_supportVisualAngle (γ : SupportConvexCurve) {R : ℝ} (hRpos : 0 < R)
    (hR : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2) (hsub : γ.body ⊆ Metric.ball 0 R) :
    Continuous (supportVisualAngle γ R) := by
  obtain ⟨L, hL0, hLip⟩ := supportVisualAngle_lipschitz γ hRpos hR hsub
  rw [Metric.continuous_iff]
  intro φ ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun φ' hφ' ↦ ?_⟩
  rw [Real.dist_eq] at hφ' ⊢
  calc |supportVisualAngle γ R φ' - supportVisualAngle γ R φ|
      ≤ L * |φ' - φ| := hLip φ φ'
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hφ'.le hL0
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith : 0 < L + 1)]; nlinarith

/-- **Theorem 3.1**: `R ∫₀²π w(R, φ) dφ → 2 · γ.perimeter` as `R → ∞`. -/
theorem tendsto_mul_integral_supportVisualAngle (γ : SupportConvexCurve) :
    Filter.Tendsto (fun R ↦ R * ∫ φ in (0 : ℝ)..(2 * Real.pi), supportVisualAngle γ R φ)
      Filter.atTop (nhds (2 * γ.perimeter)) := by
  have hcont : ∀ᶠ R in Filter.atTop, Continuous (fun φ ↦ R * supportVisualAngle γ R φ) :=
    eventually_large_radius γ fun _ hR_pos hR_sq hR_sub ↦
      continuous_const.mul (continuous_supportVisualAngle γ hR_pos hR_sq hR_sub)
  have ht := tendsto_intervalIntegral_of_uniform (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    hcont (continuous_width γ) (tendsto_mul_supportVisualAngle_uniform γ)
  rw [integral_width γ] at ht
  refine ht.congr fun R ↦ ?_
  rw [intervalIntegral.integral_const_mul]

/-- Explicit derivative of `φ ↦ supportVisualAngle γ R φ` under `h² + h'² < R²` and
`γ.body ⊆ ball 0 R`. -/
theorem hasDerivAt_supportVisualAngle (γ : SupportConvexCurve) {R : ℝ} (hRpos : 0 < R)
    (hR : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2) (hsub : γ.body ⊆ Metric.ball 0 R) (φ : ℝ) :
    HasDerivAt (supportVisualAngle γ R)
      ((deriv γ.h φ / Real.sqrt (R ^ 2 - γ.h φ ^ 2) +
          deriv γ.h (φ + Real.pi - supportVisualAngle γ R φ) /
            Real.sqrt (R ^ 2 - γ.h (φ + Real.pi - supportVisualAngle γ R φ) ^ 2)) /
        (1 + deriv γ.h (φ + Real.pi - supportVisualAngle γ R φ) /
          Real.sqrt (R ^ 2 - γ.h (φ + Real.pi - supportVisualAngle γ R φ) ^ 2))) φ := by
  obtain ⟨M, _, hM1, hM⟩ := exists_deriv_arccos_bound γ hR
  obtain ⟨L, hL0, hLip⟩ := supportVisualAngle_lipschitz γ hRpos hR hsub
  let f : ℝ → ℝ := fun t ↦ Real.arccos (γ.h t / R)
  let q : ℝ → ℝ := fun t ↦ deriv γ.h t / Real.sqrt (R ^ 2 - γ.h t ^ 2)
  set w := supportVisualAngle γ R φ
  set u₀ := φ + Real.pi - w
  set D := (q φ + q u₀) / (1 + q u₀)
  have hden_pos : 0 < 1 + q u₀ := by linarith [(abs_le.mp (hM u₀)).1]
  have hf1 := hasDerivAt_iff_tendsto.mp (hasDerivAt_arccos_h_div γ hRpos hR φ)
  have hf2 := hasDerivAt_iff_tendsto.mp (hasDerivAt_arccos_h_div γ hRpos hR u₀)
  rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
  intro ε hε
  have hε1 : 0 < ε * (1 + q u₀) / 4 := by positivity
  have hε2 : 0 < ε * (1 + q u₀) / (4 * (L + 1)) := by positivity
  obtain ⟨δ₁, hδ₁, hd₁⟩ := (Metric.tendsto_nhds_nhds.mp hf1) _ hε1
  obtain ⟨δ₂, hδ₂, hd₂⟩ := (Metric.tendsto_nhds_nhds.mp hf2) _ hε2
  refine ⟨min δ₁ (δ₂ / (L + 1)), lt_min hδ₁ (div_pos hδ₂ (by linarith)), fun φ' hφ' ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  by_cases hEq : φ' = φ
  · subst hEq; simp [hε]
  · set w' := supportVisualAngle γ R φ'
    set u' := φ' + Real.pi - w'
    have hφ_pos : 0 < |φ' - φ| := abs_pos.mpr (sub_ne_zero.mpr hEq)
    have h1 := arccos_add_arccos_eq_pi_sub_supportVisualAngle γ hRpos hR hsub φ
    have h2 := arccos_add_arccos_eq_pi_sub_supportVisualAngle γ hRpos hR hsub φ'
    set r₁ := f φ' - f φ - (φ' - φ) * (-q φ)
    set r₂ := f u' - f u₀ - (u' - u₀) * (-q u₀)
    have hident : w' - w - (φ' - φ) * D = -(r₁ + r₂) / (1 + q u₀) := by
      have hu : u' - u₀ = (φ' - φ) - (w' - w) := by dsimp [u', u₀]; ring
      have hsum : (f φ' - f φ) + (f u' - f u₀) + (w' - w) = 0 := by
        dsimp only [f, w, w', u', u₀] at *; linarith
      dsimp only [D, r₁, r₂]
      field_simp [hden_pos.ne']
      linarith
    have hr₁ : |r₁| < (ε * (1 + q u₀) / 4) * |φ' - φ| := by
      have hlt := hd₁ (lt_of_lt_of_le hφ' (min_le_left _ _))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), Real.norm_eq_abs,
        Real.norm_eq_abs, smul_eq_mul] at hlt
      have hinv := (inv_mul_lt_iff₀ hφ_pos).mp hlt
      rw [mul_comm |φ' - φ|] at hinv
      exact hinv
    have hu_le : |u' - u₀| ≤ (L + 1) * |φ' - φ| := by
      have hu : u' - u₀ = (φ' - φ) + -(w' - w) := by dsimp [u', u₀]; ring
      calc |u' - u₀| ≤ |φ' - φ| + |w' - w| := by
            rw [hu]
            have h := abs_add_le (φ' - φ) (-(w' - w))
            rwa [abs_neg] at h
        _ ≤ |φ' - φ| + L * |φ' - φ| := by linarith [hLip φ φ']
        _ = (L + 1) * |φ' - φ| := by ring
    have hr₂ : |r₂| ≤ (ε * (1 + q u₀) / 4) * |φ' - φ| := by
      by_cases huEq : u' = u₀
      · have : r₂ = 0 := by dsimp [r₂]; rw [huEq]; ring
        rw [this, abs_zero]; positivity
      · have hu_pos : 0 < |u' - u₀| := abs_pos.mpr (sub_ne_zero.mpr huEq)
        have hdist_u : dist u' u₀ < δ₂ := by
          rw [Real.dist_eq]
          have hφ_lt : |φ' - φ| < δ₂ / (L + 1) := by
            rw [Real.dist_eq] at hφ'; exact lt_of_lt_of_le hφ' (min_le_right _ _)
          calc |u' - u₀| ≤ (L + 1) * |φ' - φ| := hu_le
            _ < (L + 1) * (δ₂ / (L + 1)) := mul_lt_mul_of_pos_left hφ_lt (by linarith)
            _ = δ₂ := mul_div_cancel₀ _ (by linarith)
        have hlt := hd₂ hdist_u
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), Real.norm_eq_abs,
          Real.norm_eq_abs, smul_eq_mul] at hlt
        have hinv : |r₂| < (ε * (1 + q u₀) / (4 * (L + 1))) * |u' - u₀| := by
          have h := (inv_mul_lt_iff₀ hu_pos).mp hlt
          rw [mul_comm |u' - u₀|] at h
          exact h
        have hmul := mul_le_mul_of_nonneg_left hu_le hε2.le
        have hsimp : (ε * (1 + q u₀) / (4 * (L + 1))) * ((L + 1) * |φ' - φ|) =
            (ε * (1 + q u₀) / 4) * |φ' - φ| := by field_simp [(by linarith : (0 : ℝ) < L + 1).ne']
        linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, hident, abs_div, abs_neg,
      abs_of_pos hden_pos]
    have hnum : |r₁ + r₂| < (ε * (1 + q u₀) / 2) * |φ' - φ| := by
      linarith [abs_add_le r₁ r₂]
    have hdiv : |r₁ + r₂| / (1 + q u₀) < (ε / 2) * |φ' - φ| := by
      rw [div_lt_iff₀ hden_pos]; linarith
    calc |φ' - φ|⁻¹ * (|r₁ + r₂| / (1 + q u₀))
        < |φ' - φ|⁻¹ * ((ε / 2) * |φ' - φ|) := mul_lt_mul_of_pos_left hdiv (inv_pos.mpr hφ_pos)
      _ = ε / 2 := by field_simp [hφ_pos.ne']
      _ < ε := by linarith

/-- Explicit formula for `deriv (supportVisualAngle γ R) φ`. -/
theorem deriv_supportVisualAngle (γ : SupportConvexCurve) {R : ℝ} (hRpos : 0 < R)
    (hR : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2) (hsub : γ.body ⊆ Metric.ball 0 R) (φ : ℝ) :
    deriv (supportVisualAngle γ R) φ =
      (deriv γ.h φ / Real.sqrt (R ^ 2 - γ.h φ ^ 2) +
          deriv γ.h (φ + Real.pi - supportVisualAngle γ R φ) /
            Real.sqrt (R ^ 2 - γ.h (φ + Real.pi - supportVisualAngle γ R φ) ^ 2)) /
        (1 + deriv γ.h (φ + Real.pi - supportVisualAngle γ R φ) /
          Real.sqrt (R ^ 2 - γ.h (φ + Real.pi - supportVisualAngle γ R φ) ^ 2)) :=
  (hasDerivAt_supportVisualAngle γ hRpos hR hsub φ).deriv

/-- Continuity of `φ ↦ deriv (supportVisualAngle γ R) φ`. -/
theorem continuous_deriv_supportVisualAngle (γ : SupportConvexCurve) {R : ℝ} (hRpos : 0 < R)
    (hR : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2) (hsub : γ.body ⊆ Metric.ball 0 R) :
    Continuous (deriv (supportVisualAngle γ R)) := by
  obtain ⟨M, _, hM1, hM⟩ := exists_deriv_arccos_bound γ hR
  let q : ℝ → ℝ := fun t ↦ deriv γ.h t / Real.sqrt (R ^ 2 - γ.h t ^ 2)
  have hq_cont : Continuous q := γ.continuous_deriv_h.div
    ((continuous_const.sub (γ.continuous_h.pow 2)).sqrt) (fun t ↦
      (Real.sqrt_pos.mpr (by linarith [hR t, sq_nonneg (deriv γ.h t)])).ne')
  have hw_cont : Continuous (supportVisualAngle γ R) :=
    continuous_supportVisualAngle γ hRpos hR hsub
  have hu_cont : Continuous fun φ ↦ φ + Real.pi - supportVisualAngle γ R φ :=
    (continuous_id.add continuous_const).sub hw_cont
  have heq : deriv (supportVisualAngle γ R) = fun φ ↦
      (q φ + q (φ + Real.pi - supportVisualAngle γ R φ)) /
      (1 + q (φ + Real.pi - supportVisualAngle γ R φ)) :=
    funext (deriv_supportVisualAngle γ hRpos hR hsub)
  rw [heq]
  exact (hq_cont.add (hq_cont.comp hu_cont)).div (continuous_const.add (hq_cont.comp hu_cont))
    (fun φ ↦ by linarith [(abs_le.mp (hM (φ + Real.pi - supportVisualAngle γ R φ))).1])

private theorem inv_sqrt_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    1 / Real.sqrt (1 - x) - 1 ≤ 2 * x := by
  have h1x : 0 < 1 - x := by linarith
  have hrt : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr h1x
  rw [sub_le_iff_le_add, div_le_iff₀ hrt]
  have hsq : 1 ≤ (1 + 2 * x) ^ 2 * (1 - x) := by
    have hfac : (1 + 2 * x) ^ 2 * (1 - x) - 1 = x * (3 - 4 * x ^ 2) := by ring
    have h3 : 0 ≤ 3 - 4 * x ^ 2 := by nlinarith
    linarith [mul_nonneg hx0 h3]
  have hsq2 : 1 ^ 2 ≤ ((1 + 2 * x) * Real.sqrt (1 - x)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1x.le]; linarith
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * x) hrt.le]

/-- Uniform convergence `R · w_φ(R, φ) → (width γ)'(φ)` as `R → ∞` (eq. (2202h)). -/
theorem tendsto_mul_deriv_supportVisualAngle_uniform (γ : SupportConvexCurve) :
    ∀ ε > 0, ∃ R₁ : ℝ, ∀ R ≥ R₁, ∀ φ : ℝ,
      |R * deriv (supportVisualAngle γ R) φ - deriv (width γ) φ| < ε := by
  obtain ⟨R₀, hR₀_pos, hR₀_sq, hR₀_sub⟩ := exists_body_subset_ball γ
  obtain ⟨Md, hMd_nn, hMd_le⟩ := deriv_width_exists_bound γ
  intro ε hε
  obtain ⟨δ, hδ_pos, huc_dh⟩ := periodic_uniformContinuous
    γ.continuous_deriv_h γ.periodic_deriv_h (ε / 6) (by positivity)
  obtain ⟨R₂, hR₂⟩ := tendsto_supportVisualAngle_zero_uniform γ δ hδ_pos
  set R₃ := max (max (4 * R₀ + 1) R₂)
    (max (Real.sqrt (24 * R₀ ^ 3 / ε) + 1) (2 * R₀ * (Md + 1) / (ε / 6) + 2 * R₀))
  refine ⟨R₃, fun R hR φ ↦ ?_⟩
  have hR_ge1 : 4 * R₀ + 1 ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hR_ge2 : R₂ ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have hR_ge3 : Real.sqrt (24 * R₀ ^ 3 / ε) + 1 ≤ R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hR_ge4 : 2 * R₀ * (Md + 1) / (ε / 6) + 2 * R₀ ≤ R :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hR_pos : 0 < R := by linarith
  have hR_sq : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2 := fun ψ ↦ by
    have := hR₀_sq ψ; nlinarith
  have hR_sub : γ.body ⊆ Metric.ball 0 R := hR₀_sub.trans (Metric.ball_subset_ball (by linarith))
  have hh_bd : ∀ ψ, |γ.h ψ| ≤ R₀ := fun ψ ↦ by
    nlinarith [hR₀_sq ψ, sq_nonneg (deriv γ.h ψ), sq_abs (γ.h ψ), abs_nonneg (γ.h ψ), hR₀_pos]
  have hdh_bd : ∀ ψ, |deriv γ.h ψ| ≤ R₀ := fun ψ ↦ by
    nlinarith [hR₀_sq ψ, sq_nonneg (γ.h ψ), sq_abs (deriv γ.h ψ), abs_nonneg (deriv γ.h ψ), hR₀_pos]
  let q : ℝ → ℝ := fun t ↦ deriv γ.h t / Real.sqrt (R ^ 2 - γ.h t ^ 2)
  have hq_small : ∀ t, |q t| < ε / (6 * (Md + 1)) ∧ |q t| ≤ 1 / 2 := fun t ↦ by
    have hrt_ge : R / 2 ≤ Real.sqrt (R ^ 2 - γ.h t ^ 2) := by
      have hsq : (R / 2) ^ 2 ≤ R ^ 2 - γ.h t ^ 2 := by
        nlinarith [hh_bd t, sq_abs (γ.h t), abs_nonneg (γ.h t)]
      calc R / 2 = Real.sqrt ((R / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (R ^ 2 - γ.h t ^ 2) := Real.sqrt_le_sqrt hsq
    have hrt_pos : 0 < Real.sqrt (R ^ 2 - γ.h t ^ 2) := by linarith
    have habs_q : |q t| ≤ 2 * R₀ / R := by
      dsimp only [q]
      rw [abs_div, abs_of_pos hrt_pos, div_le_iff₀ hrt_pos]
      have := hdh_bd t
      have h1 : 2 * R₀ / R * (R / 2) = R₀ := by field_simp [hR_pos.ne']
      nlinarith [div_nonneg (by positivity : (0 : ℝ) ≤ 2 * R₀) hR_pos.le]
    refine ⟨?_, ?_⟩
    · have h1 : 2 * R₀ / R < ε / (6 * (Md + 1)) := by
        rw [div_lt_div_iff₀ hR_pos (by positivity)]
        have h4 : 2 * R₀ * (Md + 1) / (ε / 6) < R := by linarith
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 6)).mp h4
        nlinarith
      linarith
    · have : 2 * R₀ / R ≤ 1 / 2 := by rw [div_le_div_iff₀ hR_pos two_pos]; linarith
      linarith
  have hRq_diff : ∀ t, |R * q t - deriv γ.h t| < ε / 12 := fun t ↦ by
    have hx0 : 0 ≤ (γ.h t / R) ^ 2 := sq_nonneg _
    have hx1 : (γ.h t / R) ^ 2 ≤ 1 / 2 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      nlinarith [hh_bd t, sq_abs (γ.h t), abs_nonneg (γ.h t)]
    have hrt : Real.sqrt (R ^ 2 - γ.h t ^ 2) = R * Real.sqrt (1 - (γ.h t / R) ^ 2) := by
      rw [show R ^ 2 - γ.h t ^ 2 = R ^ 2 * (1 - (γ.h t / R) ^ 2) by field_simp [hR_pos.ne'],
        Real.sqrt_mul (by positivity), Real.sqrt_sq hR_pos.le]
    have hrt1 : 0 < Real.sqrt (1 - (γ.h t / R) ^ 2) := Real.sqrt_pos.mpr (by linarith)
    have hident : R * q t - deriv γ.h t =
        deriv γ.h t * (1 / Real.sqrt (1 - (γ.h t / R) ^ 2) - 1) := by
      dsimp only [q]; rw [hrt]; field_simp [hR_pos.ne', hrt1.ne']
    have hge0 : 0 ≤ 1 / Real.sqrt (1 - (γ.h t / R) ^ 2) - 1 := by
      rw [sub_nonneg, one_le_div hrt1]
      exact Real.sqrt_le_one.mpr (by linarith)
    have hle := inv_sqrt_one_sub_le hx0 hx1
    rw [hident, abs_mul, abs_of_nonneg hge0]
    have hbound : |deriv γ.h t| * (1 / Real.sqrt (1 - (γ.h t / R) ^ 2) - 1) ≤
        2 * R₀ ^ 3 / R ^ 2 := by
      have hsq : (γ.h t / R) ^ 2 ≤ R₀ ^ 2 / R ^ 2 := by
        rw [div_pow]; exact div_le_div_of_nonneg_right
          (by nlinarith [hh_bd t, sq_abs (γ.h t), abs_nonneg (γ.h t)]) (by positivity)
      calc |deriv γ.h t| * (1 / Real.sqrt (1 - (γ.h t / R) ^ 2) - 1)
          ≤ R₀ * (2 * (R₀ ^ 2 / R ^ 2)) :=
            mul_le_mul (hdh_bd t) (hle.trans (by linarith)) hge0 hR₀_pos.le
        _ = 2 * R₀ ^ 3 / R ^ 2 := by ring
    have hR2_gt : 24 * R₀ ^ 3 / ε < R ^ 2 := by
      have h1 : Real.sqrt (24 * R₀ ^ 3 / ε) < R := by linarith
      have h2 := mul_self_lt_mul_self (Real.sqrt_nonneg _) h1
      rwa [Real.mul_self_sqrt (by positivity), ← sq] at h2
    have hdiv_lt : 2 * R₀ ^ 3 / R ^ 2 < ε / 12 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 12)]
      have := (div_lt_iff₀ hε).mp hR2_gt
      linarith
    linarith
  set w := supportVisualAngle γ R φ
  set u := φ + Real.pi - w
  have hw_lt : |w| < δ := hR₂ R hR_ge2 φ
  have hdh_u : |deriv γ.h u - deriv γ.h (φ + Real.pi)| < ε / 6 :=
    huc_dh u (φ + Real.pi)
      (by rw [show u - (φ + Real.pi) = -w by dsimp [u]; ring, abs_neg]; exact hw_lt)
  have hden_ge : 1 / 2 ≤ 1 + q u := by linarith [(abs_le.mp (hq_small u).2).1]
  have hden_pos : 0 < 1 + q u := by linarith
  have hderiv : deriv (supportVisualAngle γ R) φ = (q φ + q u) / (1 + q u) :=
    deriv_supportVisualAngle γ hR_pos hR_sq hR_sub φ
  have hrew : R * deriv (supportVisualAngle γ R) φ - deriv (width γ) φ =
      ((R * q φ - deriv γ.h φ) + (R * q u - deriv γ.h u) +
        (deriv γ.h u - deriv γ.h (φ + Real.pi)) - deriv (width γ) φ * q u) / (1 + q u) := by
    rw [hderiv, deriv_width]; field_simp [hden_pos.ne']; ring
  rw [hrew, abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
  have hlast : |deriv (width γ) φ * q u| < ε / 6 := by
    rw [abs_mul]
    have h1 := hMd_le φ
    have h2 := (hq_small u).1
    calc |deriv (width γ) φ| * |q u|
        ≤ (Md + 1) * |q u| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (Md + 1) * (ε / (6 * (Md + 1))) := mul_lt_mul_of_pos_left h2 (by linarith)
      _ = ε / 6 := by field_simp [(by linarith : (0 : ℝ) < Md + 1).ne']
  have hnum : |(R * q φ - deriv γ.h φ) + (R * q u - deriv γ.h u) +
      (deriv γ.h u - deriv γ.h (φ + Real.pi)) - deriv (width γ) φ * q u| < ε / 2 := by
    have htri := abs_sub_le ((R * q φ - deriv γ.h φ) + (R * q u - deriv γ.h u) +
        (deriv γ.h u - deriv γ.h (φ + Real.pi))) (0) (deriv (width γ) φ * q u)
    have htri1 := abs_add_le ((R * q φ - deriv γ.h φ) + (R * q u - deriv γ.h u))
      (deriv γ.h u - deriv γ.h (φ + Real.pi))
    have htri2 := abs_add_le (R * q φ - deriv γ.h φ) (R * q u - deriv γ.h u)
    have htri3 := abs_sub ((R * q φ - deriv γ.h φ) + (R * q u - deriv γ.h u) +
      (deriv γ.h u - deriv γ.h (φ + Real.pi))) (deriv (width γ) φ * q u)
    linarith [hRq_diff φ, hRq_diff u]
  nlinarith

/-! ### Theorem 3.2 and Corollary 3.3 -/

private theorem uniform_sq_of_uniform {F : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ φ, |g φ| ≤ M)
    (hF : ∀ ε > 0, ∃ R₁ : ℝ, ∀ R ≥ R₁, ∀ φ : ℝ, |F R φ - g φ| < ε) :
    ∀ ε > 0, ∃ R₁ : ℝ, ∀ R ≥ R₁, ∀ φ : ℝ, |F R φ ^ 2 - g φ ^ 2| < ε := by
  intro ε hε
  obtain ⟨R₁, hR₁⟩ := hF (min 1 (ε / (2 * M + 2))) (lt_min one_pos (by positivity))
  refine ⟨R₁, fun R hR φ ↦ ?_⟩
  have hd := hR₁ R hR φ
  have hd1 : |F R φ - g φ| < 1 := lt_of_lt_of_le hd (min_le_left _ _)
  have hd2 : |F R φ - g φ| < ε / (2 * M + 2) := lt_of_lt_of_le hd (min_le_right _ _)
  have hsum : |F R φ + g φ| ≤ 2 * M + 1 := by
    have h1 : |F R φ| ≤ M + 1 := by
      have := abs_sub_abs_le_abs_sub (F R φ) (g φ); linarith [hg φ]
    linarith [abs_add_le (F R φ) (g φ), hg φ]
  rw [show F R φ ^ 2 - g φ ^ 2 = (F R φ - g φ) * (F R φ + g φ) by ring, abs_mul]
  calc |F R φ - g φ| * |F R φ + g φ|
      ≤ |F R φ - g φ| * (2 * M + 1) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ < (ε / (2 * M + 2)) * (2 * M + 2) := by
        nlinarith [abs_nonneg (F R φ - g φ), div_pos hε (by linarith : (0 : ℝ) < 2 * M + 2)]
    _ = ε := div_mul_cancel₀ _ (by linarith)

/-- **Theorem 3.2**: `∫₀²π R² (w(R, φ)² - w_φ(R, φ)²) dφ → ∫₀²π (a(φ)² - a'(φ)²) dφ` as `R → ∞`. -/
theorem tendsto_integral_sq_sub_deriv_sq_supportVisualAngle (γ : SupportConvexCurve) :
    Filter.Tendsto
      (fun R ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
        R ^ 2 * (supportVisualAngle γ R φ ^ 2 - deriv (supportVisualAngle γ R) φ ^ 2))
      Filter.atTop
      (nhds (∫ φ in (0 : ℝ)..(2 * Real.pi), (width γ φ ^ 2 - deriv (width γ) φ ^ 2))) := by
  obtain ⟨Mw, hMw_nn, hMw_le⟩ := periodic_exists_bound
    (continuous_width γ) (width_periodic_two_pi γ)
  obtain ⟨Md, hMd_nn, hMd_le⟩ := deriv_width_exists_bound γ
  have hunif1 := uniform_sq_of_uniform hMw_nn hMw_le (tendsto_mul_supportVisualAngle_uniform γ)
  have hunif2 := uniform_sq_of_uniform hMd_nn hMd_le
    (tendsto_mul_deriv_supportVisualAngle_uniform γ)
  have hcont : ∀ᶠ R in Filter.atTop,
      Continuous (fun φ ↦
        R ^ 2 * (supportVisualAngle γ R φ ^ 2 - deriv (supportVisualAngle γ R) φ ^ 2)) :=
    eventually_large_radius γ fun _ hR_pos hR_sq hR_sub ↦
      continuous_const.mul
        (((continuous_supportVisualAngle γ hR_pos hR_sq hR_sub).pow 2).sub
          ((continuous_deriv_supportVisualAngle γ hR_pos hR_sq hR_sub).pow 2))
  refine tendsto_intervalIntegral_of_uniform (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hcont
    (((continuous_width γ).pow 2).sub ((continuous_deriv_width γ).pow 2)) fun ε hε ↦ ?_
  obtain ⟨R₁, hR₁⟩ := hunif1 (ε / 2) (by linarith)
  obtain ⟨R₂, hR₂⟩ := hunif2 (ε / 2) (by linarith)
  refine ⟨max R₁ R₂, fun R hR φ ↦ ?_⟩
  have hrew : R ^ 2 * (supportVisualAngle γ R φ ^ 2 - deriv (supportVisualAngle γ R) φ ^ 2) -
      (width γ φ ^ 2 - deriv (width γ) φ ^ 2) =
      ((R * supportVisualAngle γ R φ) ^ 2 - width γ φ ^ 2) -
      ((R * deriv (supportVisualAngle γ R) φ) ^ 2 - deriv (width γ) φ ^ 2) := by ring
  rw [hrew]
  linarith [abs_sub ((R * supportVisualAngle γ R φ) ^ 2 - width γ φ ^ 2)
      ((R * deriv (supportVisualAngle γ R) φ) ^ 2 - deriv (width γ) φ ^ 2),
    hR₁ R (le_of_max_le_left hR) φ, hR₂ R (le_of_max_le_right hR) φ]

private theorem integral_width_sq_sub_deriv_sq_of_isCentrallySymmetric
    (γ : SupportConvexCurve) (hcs : γ.IsCentrallySymmetric) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), (width γ φ ^ 2 - deriv (width γ) φ ^ 2) = 8 * γ.area := by
  have hper : Function.Periodic γ.h Real.pi := SupportConvexCurve.isCentrallySymmetric_iff.mp hcs
  have hper_d : Function.Periodic (deriv γ.h) Real.pi := fun φ ↦ by
    have hdh : HasDerivAt γ.h (deriv γ.h (φ + Real.pi)) (φ + Real.pi) :=
      ((γ.contDiff_h.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable
        one_ne_zero _).hasDerivAt
    have hcomp := hdh.comp φ ((hasDerivAt_id φ).add_const Real.pi)
    rw [mul_one] at hcomp
    have heq : (γ.h ∘ fun x ↦ id x + Real.pi) = γ.h := funext hper
    rw [heq] at hcomp
    exact hcomp.deriv.symm
  have hfun : (fun φ ↦ width γ φ ^ 2 - deriv (width γ) φ ^ 2) =
      fun φ ↦ 4 * (γ.h φ ^ 2 - deriv γ.h φ ^ 2) := by
    ext φ
    rw [width_apply, deriv_width, hper φ, hper_d φ]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, γ.area_def]
  ring

/-- **Corollary 3.3**: For a centrally symmetric convex curve `γ`,
`(1/8) ∫₀²π R² (w(R, φ)² - w_φ(R, φ)²) dφ → γ.area` as `R → ∞`. -/
theorem tendsto_area_of_isCentrallySymmetric (γ : SupportConvexCurve)
    (hcs : γ.IsCentrallySymmetric) :
    Filter.Tendsto
      (fun R ↦ (1 / 8 : ℝ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        R ^ 2 * (supportVisualAngle γ R φ ^ 2 - deriv (supportVisualAngle γ R) φ ^ 2))
      Filter.atTop (nhds γ.area) := by
  have h := (tendsto_integral_sq_sub_deriv_sq_supportVisualAngle γ).const_mul (1 / 8 : ℝ)
  rw [integral_width_sq_sub_deriv_sq_of_isCentrallySymmetric γ hcs] at h
  simpa using h

/-! ### Polar Coordinate Change `thetaOfPhi`, Remark 1, and Eqs. (aa), (ab), (ac) -/

/-- Polar angle `θ(R, φ) = φ + arccos (h(φ) / R)` corresponding to `supportParamPoint γ R φ`. -/
def thetaOfPhi (γ : SupportConvexCurve) (R φ : ℝ) : ℝ :=
  φ + Real.arccos (γ.h φ / R)

/-- Definitional unfolding of `thetaOfPhi`. -/
theorem thetaOfPhi_def (γ : SupportConvexCurve) (R : ℝ) :
    thetaOfPhi γ R = fun φ ↦ φ + Real.arccos (γ.h φ / R) := by rfl

/-- Evaluation formula for `thetaOfPhi`. -/
@[simp]
theorem thetaOfPhi_apply (γ : SupportConvexCurve) (R φ : ℝ) :
    thetaOfPhi γ R φ = φ + Real.arccos (γ.h φ / R) := by rfl

/-- Advancing `φ` by `2π` advances `thetaOfPhi γ R φ` by `2π`. -/
theorem thetaOfPhi_add_two_pi (γ : SupportConvexCurve) (R φ : ℝ) :
    thetaOfPhi γ R (φ + 2 * Real.pi) = thetaOfPhi γ R φ + 2 * Real.pi := by
  simp only [thetaOfPhi_apply, γ.periodic_h φ]; ring

/-- Derivative of `φ ↦ thetaOfPhi γ R φ` is `1 - h'(φ) / √(R² - h(φ)²)`. -/
theorem hasDerivAt_thetaOfPhi (γ : SupportConvexCurve) {R : ℝ} (hRpos : 0 < R)
    (hR : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2) (φ : ℝ) :
    HasDerivAt (thetaOfPhi γ R) (1 - deriv γ.h φ / Real.sqrt (R ^ 2 - γ.h φ ^ 2)) φ := by
  rw [thetaOfPhi_def]
  exact ((hasDerivAt_id φ).add (hasDerivAt_arccos_h_div γ hRpos hR φ)).congr_deriv (by ring)

/-- Explicit derivative formula for `thetaOfPhi γ R`. -/
theorem deriv_thetaOfPhi (γ : SupportConvexCurve) {R : ℝ} (hRpos : 0 < R)
    (hR : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2) (φ : ℝ) :
    deriv (thetaOfPhi γ R) φ = 1 - deriv γ.h φ / Real.sqrt (R ^ 2 - γ.h φ ^ 2) :=
  (hasDerivAt_thetaOfPhi γ hRpos hR φ).deriv

private lemma continuous_deriv_thetaOfPhi (γ : SupportConvexCurve) {R : ℝ} (hRpos : 0 < R)
    (hR : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2) :
    Continuous (deriv (thetaOfPhi γ R)) := by
  rw [show deriv (thetaOfPhi γ R) = fun φ ↦ 1 - deriv γ.h φ / Real.sqrt (R ^ 2 - γ.h φ ^ 2) by
    exact funext (deriv_thetaOfPhi γ hRpos hR)]
  exact continuous_const.sub (γ.continuous_deriv_h.div
    ((continuous_const.sub (γ.continuous_h.pow 2)).sqrt) fun t ↦
      (Real.sqrt_pos.mpr (by linarith [hR t, sq_nonneg (deriv γ.h t)])).ne')

/-- Compatibility of `polarVisualAngle` and `supportVisualAngle` under `thetaOfPhi`. -/
theorem polarVisualAngle_thetaOfPhi (γ : SupportConvexCurve) {R : ℝ} (hRpos : 0 < R)
    (hR : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2) (φ : ℝ) :
    polarVisualAngle γ R (thetaOfPhi γ R φ) = supportVisualAngle γ R φ := by
  rw [polarVisualAngle_def, supportVisualAngle_def, thetaOfPhi_apply,
    ← supportParamPoint_eq_polarPoint γ (abs_h_le_of_sq_lt_aux hRpos hR) hRpos φ]

/-- The polar visual angle `θ ↦ polarVisualAngle γ R θ` is `2π`-periodic. -/
theorem polarVisualAngle_periodic (γ : SupportConvexCurve) (R : ℝ) :
    Function.Periodic (polarVisualAngle γ R) (2 * Real.pi) := fun θ ↦ by
  simp only [polarVisualAngle_def, polarPoint_def, unitOuterNormal_add_two_pi]

private theorem exists_thetaOfPhi_eq (γ : SupportConvexCurve) (R : ℝ) (θ : ℝ) :
    ∃ φ ∈ Set.Icc (θ - Real.pi) θ, thetaOfPhi γ R φ = θ := by
  have hcont : Continuous (thetaOfPhi γ R) :=
    continuous_id.add (Real.continuous_arccos.comp (γ.continuous_h.div_const R))
  have hle : θ - Real.pi ≤ θ := by linarith [Real.pi_pos]
  have hleft : thetaOfPhi γ R (θ - Real.pi) ≤ θ := by
    rw [thetaOfPhi_apply]; linarith [Real.arccos_le_pi (γ.h (θ - Real.pi) / R)]
  have hright : θ ≤ thetaOfPhi γ R θ := by
    rw [thetaOfPhi_apply]; linarith [Real.arccos_nonneg (γ.h θ / R)]
  exact intermediate_value_Icc hle hcont.continuousOn ⟨hleft, hright⟩

private theorem thetaOfPhi_inv_properties (γ : SupportConvexCurve) {R : ℝ} (hRpos : 0 < R)
    (hR : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ θ, thetaOfPhi γ R (ψ θ) = θ) ∧
      (∀ φ, ψ (thetaOfPhi γ R φ) = φ) := by
  obtain ⟨M, _, hM1, hM⟩ := exists_deriv_arccos_bound γ hR
  have hlower : ∀ a b, (1 - M) * |a - b| ≤ |thetaOfPhi γ R a - thetaOfPhi γ R b| :=
    lower_lip_of_deriv_ge (hasDerivAt_thetaOfPhi γ hRpos hR)
      (fun t ↦ by linarith [(abs_le.mp (hM t)).2])
  have hinj : Function.Injective (thetaOfPhi γ R) := fun a b hab ↦ by
    have h0 := hlower a b
    rw [hab, sub_self, abs_zero] at h0
    have : |a - b| ≤ 0 := nonpos_of_mul_nonpos_right h0 (by linarith)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  have hsurj : Function.Surjective (thetaOfPhi γ R) := fun θ ↦ by
    obtain ⟨φ, _, hφ⟩ := exists_thetaOfPhi_eq γ R θ
    exact ⟨φ, hφ⟩
  refine ⟨Function.invFun (thetaOfPhi γ R), ?_, Function.rightInverse_invFun hsurj,
    Function.leftInverse_invFun hinj⟩
  rw [Metric.continuous_iff]
  intro θ ε hε
  refine ⟨(1 - M) * ε, mul_pos (by linarith) hε, fun θ' hθ' ↦ ?_⟩
  rw [Real.dist_eq] at hθ' ⊢
  have h1 := hlower (Function.invFun (thetaOfPhi γ R) θ') (Function.invFun (thetaOfPhi γ R) θ)
  rw [Function.rightInverse_invFun hsurj θ', Function.rightInverse_invFun hsurj θ] at h1
  nlinarith

/-- Chain-rule derivative of `polarVisualAngle γ R` at `thetaOfPhi γ R φ`. -/
theorem hasDerivAt_polarVisualAngle_thetaOfPhi (γ : SupportConvexCurve) {R : ℝ} (hRpos : 0 < R)
    (hR : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2) (hsub : γ.body ⊆ Metric.ball 0 R) (φ : ℝ) :
    HasDerivAt (polarVisualAngle γ R)
      (deriv (supportVisualAngle γ R) φ / deriv (thetaOfPhi γ R) φ) (thetaOfPhi γ R φ) := by
  obtain ⟨M, _, hM1, hM⟩ := exists_deriv_arccos_bound γ hR
  obtain ⟨ψ, hψ_cont, hψ_right, hψ_left⟩ := thetaOfPhi_inv_properties γ hRpos hR
  have hθ_d := hasDerivAt_thetaOfPhi γ hRpos hR φ
  have hθ_d_pos : 0 < deriv (thetaOfPhi γ R) φ := by
    rw [deriv_thetaOfPhi γ hRpos hR φ]; linarith [(abs_le.mp (hM φ)).2]
  have hψ_d : HasDerivAt ψ (deriv (thetaOfPhi γ R) φ)⁻¹ (thetaOfPhi γ R φ) := by
    refine HasDerivAt.of_local_left_inverse (f := thetaOfPhi γ R)
      (hψ_cont.continuousAt) ?_ hθ_d_pos.ne' (Filter.Eventually.of_forall hψ_right)
    rw [hψ_left φ, deriv_thetaOfPhi γ hRpos hR φ]
    exact hθ_d
  have hsw : HasDerivAt (supportVisualAngle γ R) (deriv (supportVisualAngle γ R) φ)
      (ψ (thetaOfPhi γ R φ)) := by
    rw [hψ_left φ, deriv_supportVisualAngle γ hRpos hR hsub φ]
    exact hasDerivAt_supportVisualAngle γ hRpos hR hsub φ
  have hcomp := hsw.comp (thetaOfPhi γ R φ) hψ_d
  have heq : (supportVisualAngle γ R ∘ ψ) = polarVisualAngle γ R := by
    ext θ; simp only [Function.comp_apply]
    rw [← polarVisualAngle_thetaOfPhi γ hRpos hR (ψ θ), hψ_right θ]
  rw [heq, ← div_eq_mul_inv] at hcomp
  exact hcomp

/-- Chain-rule derivative identity relating `deriv (polarVisualAngle γ R)` at `thetaOfPhi γ R φ`
to `deriv (supportVisualAngle γ R) φ / deriv (thetaOfPhi γ R) φ`. -/
theorem deriv_polarVisualAngle_thetaOfPhi (γ : SupportConvexCurve) {R : ℝ} (hRpos : 0 < R)
    (hR : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2) (hsub : γ.body ⊆ Metric.ball 0 R) (φ : ℝ) :
    deriv (polarVisualAngle γ R) (thetaOfPhi γ R φ) =
      deriv (supportVisualAngle γ R) φ / deriv (thetaOfPhi γ R) φ :=
  (hasDerivAt_polarVisualAngle_thetaOfPhi γ hRpos hR hsub φ).deriv

/-- **Introduction eq. (aa)**: `R · w(R, θ) → width γ (θ - π/2)` as `R → ∞`, where
`width γ (θ - π/2)` is the width of `γ.body` perpendicular to the viewing direction `θ`. -/
theorem tendsto_mul_polarVisualAngle (γ : SupportConvexCurve) (θ : ℝ) :
    Filter.Tendsto (fun R ↦ R * polarVisualAngle γ R θ) Filter.atTop
      (nhds (width γ (θ - Real.pi / 2))) := by
  obtain ⟨R₀, hR₀_pos, hR₀_sq, _⟩ := exists_body_subset_ball γ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ_w, hδ_w_pos, hcw⟩ :=
    Metric.continuousAt_iff.mp ((continuous_width γ).continuousAt (x := θ - Real.pi / 2))
      (ε / 2) (by linarith)
  obtain ⟨δ_a, hδ_a_pos, hca⟩ :=
    Metric.continuousAt_iff.mp (Real.continuous_arccos.continuousAt (x := 0)) δ_w hδ_w_pos
  obtain ⟨R₁, hR₁⟩ := tendsto_mul_supportVisualAngle_uniform γ (ε / 2) (by linarith)
  refine ⟨max (max (R₀ + 1) R₁) (R₀ / δ_a + 1), fun R hR ↦ ?_⟩
  have hR_gt : R₀ < R := by linarith [(le_max_left _ _).trans ((le_max_left _ _).trans hR)]
  have hR_pos : 0 < R := by linarith
  have hR_sq : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2 := fun ψ ↦ by
    have := hR₀_sq ψ; nlinarith
  obtain ⟨φ, _, hφ⟩ := exists_thetaOfPhi_eq γ R θ
  have hh_bd : |γ.h φ| ≤ R₀ := by
    nlinarith [hR₀_sq φ, sq_nonneg (deriv γ.h φ), sq_abs (γ.h φ), abs_nonneg (γ.h φ), hR₀_pos]
  have hdiv_lt : |γ.h φ / R| < δ_a := by
    rw [abs_div, abs_of_pos hR_pos, div_lt_iff₀ hR_pos]
    have hge : R₀ / δ_a + 1 ≤ R := (le_max_right _ _).trans hR
    have : R₀ / δ_a < R := by linarith
    have := (div_lt_iff₀ hδ_a_pos).mp this
    linarith
  have harc_lt : |Real.arccos (γ.h φ / R) - Real.pi / 2| < δ_w := by
    have := hca (by simpa [Real.dist_eq] using hdiv_lt)
    simpa [Real.dist_eq, Real.arccos_zero] using this
  have hφ_dist : dist φ (θ - Real.pi / 2) < δ_w := by
    rw [Real.dist_eq, show φ - (θ - Real.pi / 2) = -(Real.arccos (γ.h φ / R) - Real.pi / 2) by
      have := hφ; rw [thetaOfPhi_apply] at this; linarith, abs_neg]
    exact harc_lt
  have hw_lt : |width γ φ - width γ (θ - Real.pi / 2)| < ε / 2 := by
    simpa [Real.dist_eq] using hcw hφ_dist
  have hpol : polarVisualAngle γ R θ = supportVisualAngle γ R φ := by
    rw [← hφ, polarVisualAngle_thetaOfPhi γ hR_pos hR_sq φ]
  rw [Real.dist_eq, hpol]
  have htri : |R * supportVisualAngle γ R φ - width γ (θ - Real.pi / 2)| ≤
      |R * supportVisualAngle γ R φ - width γ φ| + |width γ φ - width γ (θ - Real.pi / 2)| := by
    rw [show R * supportVisualAngle γ R φ - width γ (θ - Real.pi / 2) =
      (R * supportVisualAngle γ R φ - width γ φ) + (width γ φ - width γ (θ - Real.pi / 2)) by ring]
    exact abs_add_le _ _
  linarith [hR₁ R ((le_max_right _ _).trans ((le_max_left _ _).trans hR)) φ]

private theorem integral_polar_eq_comp_thetaOfPhi (γ : SupportConvexCurve) {R : ℝ} (hRpos : 0 < R)
    (hR : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2) {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_per : Function.Periodic g (2 * Real.pi)) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), g (thetaOfPhi γ R φ) * deriv (thetaOfPhi γ R) φ := by
  have hshift := hg_per.intervalIntegral_add_eq (thetaOfPhi γ R 0) 0
  rw [zero_add, ← thetaOfPhi_add_two_pi γ R 0, zero_add] at hshift
  rw [← hshift]
  have hd_cont : Continuous (deriv (thetaOfPhi γ R)) := continuous_deriv_thetaOfPhi γ hRpos hR
  exact (intervalIntegral.integral_comp_mul_deriv
    (fun φ _ ↦ (hasDerivAt_thetaOfPhi γ hRpos hR φ).congr_deriv
      (deriv_thetaOfPhi γ hRpos hR φ).symm) hd_cont.continuousOn hg_cont).symm

/-- **Introduction eq. (ab) and Remark 1**:
`R ∫₀²π polarVisualAngle γ R θ dθ → 2 · γ.perimeter` as `R → ∞`. -/
theorem tendsto_mul_integral_polarVisualAngle (γ : SupportConvexCurve) :
    Filter.Tendsto (fun R ↦ R * ∫ θ in (0 : ℝ)..(2 * Real.pi), polarVisualAngle γ R θ)
      Filter.atTop (nhds (2 * γ.perimeter)) := by
  obtain ⟨R₀, hR₀_pos, hR₀_sq, _⟩ := exists_body_subset_ball γ
  obtain ⟨Mw, hMw_nn, hMw_le⟩ := periodic_exists_bound
    (continuous_width γ) (width_periodic_two_pi γ)
  have heq : ∀ᶠ R in Filter.atTop,
      R * (∫ θ in (0 : ℝ)..(2 * Real.pi), polarVisualAngle γ R θ) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (R * supportVisualAngle γ R φ) * deriv (thetaOfPhi γ R) φ :=
    eventually_large_radius γ fun R hR_pos hR_sq hR_sub ↦ by
      obtain ⟨ψ, hψ_cont, hψ_right, _⟩ := thetaOfPhi_inv_properties γ hR_pos hR_sq
      have hpol_cont : Continuous (polarVisualAngle γ R) := by
        have : polarVisualAngle γ R = supportVisualAngle γ R ∘ ψ := by
          ext θ; simp only [Function.comp_apply]
          rw [← polarVisualAngle_thetaOfPhi γ hR_pos hR_sq (ψ θ), hψ_right θ]
        rw [this]
        exact (continuous_supportVisualAngle γ hR_pos hR_sq hR_sub).comp hψ_cont
      rw [← intervalIntegral.integral_const_mul]
      rw [integral_polar_eq_comp_thetaOfPhi γ hR_pos hR_sq
        (g := fun θ ↦ R * polarVisualAngle γ R θ) (continuous_const.mul hpol_cont)
        (fun θ ↦ by dsimp only; rw [polarVisualAngle_periodic γ R θ])]
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      rw [polarVisualAngle_thetaOfPhi γ hR_pos hR_sq φ]
  refine Filter.Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have hcont : ∀ᶠ R in Filter.atTop,
      Continuous (fun φ ↦ (R * supportVisualAngle γ R φ) * deriv (thetaOfPhi γ R) φ) :=
    eventually_large_radius γ fun _ hR_pos hR_sq hR_sub ↦
      (continuous_const.mul (continuous_supportVisualAngle γ hR_pos hR_sq hR_sub)).mul
        (continuous_deriv_thetaOfPhi γ hR_pos hR_sq)
  rw [← integral_width γ]
  refine tendsto_intervalIntegral_of_uniform (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    hcont (continuous_width γ) fun ε hε ↦ ?_
  obtain ⟨R₁, hR₁⟩ := tendsto_mul_supportVisualAngle_uniform γ (min 1 (ε / 2))
    (lt_min one_pos (by linarith))
  refine ⟨max (max (2 * R₀ + 1) R₁) (4 * R₀ * (Mw + 2) / ε + 1), fun R hR φ ↦ ?_⟩
  have hR_ge1 : 2 * R₀ + 1 ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hR_ge2 : R₁ ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have hR_ge3 : 4 * R₀ * (Mw + 2) / ε + 1 ≤ R := (le_max_right _ _).trans hR
  have hR_pos : 0 < R := by linarith
  have hR_sq : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2 := fun ψ ↦ by
    have := hR₀_sq ψ; nlinarith
  have hh_bd : |γ.h φ| ≤ R₀ := by
    nlinarith [hR₀_sq φ, sq_nonneg (deriv γ.h φ), sq_abs (γ.h φ), abs_nonneg (γ.h φ), hR₀_pos]
  have hdh_bd : |deriv γ.h φ| ≤ R₀ := by
    nlinarith [hR₀_sq φ, sq_nonneg (γ.h φ), sq_abs (deriv γ.h φ), abs_nonneg (deriv γ.h φ), hR₀_pos]
  have hq_le : |deriv γ.h φ / Real.sqrt (R ^ 2 - γ.h φ ^ 2)| ≤ 2 * R₀ / R := by
    have hrt_ge : R / 2 ≤ Real.sqrt (R ^ 2 - γ.h φ ^ 2) := by
      calc R / 2 = Real.sqrt ((R / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (R ^ 2 - γ.h φ ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_abs (γ.h φ), abs_nonneg (γ.h φ)])
    rw [abs_div, abs_of_pos (by linarith : 0 < Real.sqrt (R ^ 2 - γ.h φ ^ 2)),
      div_le_iff₀ (by linarith)]
    have h1 : 2 * R₀ / R * (R / 2) = R₀ := by field_simp [hR_pos.ne']
    nlinarith [div_nonneg (by positivity : (0 : ℝ) ≤ 2 * R₀) hR_pos.le]
  have hRw_lt := hR₁ R hR_ge2 φ
  have hRw_bd : |R * supportVisualAngle γ R φ| ≤ Mw + 1 := by
    have := abs_sub_abs_le_abs_sub (R * supportVisualAngle γ R φ) (width γ φ)
    linarith [hMw_le φ, lt_of_lt_of_le hRw_lt (min_le_left _ _)]
  rw [deriv_thetaOfPhi γ hR_pos hR_sq φ,
    show (R * supportVisualAngle γ R φ) *
      (1 - deriv γ.h φ / Real.sqrt (R ^ 2 - γ.h φ ^ 2)) - width γ φ =
      (R * supportVisualAngle γ R φ - width γ φ) -
      (R * supportVisualAngle γ R φ) * (deriv γ.h φ / Real.sqrt (R ^ 2 - γ.h φ ^ 2)) by ring]
  have hterm2 : |(R * supportVisualAngle γ R φ) *
      (deriv γ.h φ / Real.sqrt (R ^ 2 - γ.h φ ^ 2))| < ε / 2 := by
    rw [abs_mul]
    have h1 : (Mw + 1) * (2 * R₀ / R) < ε / 2 := by
      have hgt : 4 * R₀ * (Mw + 2) / ε < R := by linarith
      have := (div_lt_iff₀ hε).mp hgt
      rw [mul_div_assoc', div_lt_div_iff₀ hR_pos two_pos]
      nlinarith
    have h2 := mul_le_mul hRw_bd hq_le (abs_nonneg _) (by linarith)
    linarith
  linarith [abs_sub (R * supportVisualAngle γ R φ - width γ φ)
      ((R * supportVisualAngle γ R φ) * (deriv γ.h φ / Real.sqrt (R ^ 2 - γ.h φ ^ 2))),
    lt_of_lt_of_le hRw_lt (min_le_right _ _)]

/-- **Remark 1 (quadratic integral in polar coordinates)**:
`∫₀²π R² (w(R, θ)² - w_θ(R, θ)²) dθ → ∫₀²π (a(φ)² - a'(φ)²) dφ` as `R → ∞`. -/
theorem tendsto_integral_sq_sub_deriv_sq_polarVisualAngle (γ : SupportConvexCurve) :
    Filter.Tendsto
      (fun R ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        R ^ 2 * (polarVisualAngle γ R θ ^ 2 - deriv (polarVisualAngle γ R) θ ^ 2))
      Filter.atTop
      (nhds (∫ φ in (0 : ℝ)..(2 * Real.pi), (width γ φ ^ 2 - deriv (width γ) φ ^ 2))) := by
  obtain ⟨R₀, hR₀_pos, hR₀_sq, _⟩ := exists_body_subset_ball γ
  obtain ⟨Mw, hMw_nn, hMw_le⟩ := periodic_exists_bound
    (continuous_width γ) (width_periodic_two_pi γ)
  obtain ⟨Md, hMd_nn, hMd_le⟩ := deriv_width_exists_bound γ
  have hunif1 := uniform_sq_of_uniform hMw_nn hMw_le (tendsto_mul_supportVisualAngle_uniform γ)
  have hunif2 := uniform_sq_of_uniform hMd_nn hMd_le
    (tendsto_mul_deriv_supportVisualAngle_uniform γ)
  have heq : ∀ᶠ R in Filter.atTop,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        R ^ 2 * (polarVisualAngle γ R θ ^ 2 - deriv (polarVisualAngle γ R) θ ^ 2)) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ((R * supportVisualAngle γ R φ) ^ 2 * deriv (thetaOfPhi γ R) φ -
          (R * deriv (supportVisualAngle γ R) φ) ^ 2 / deriv (thetaOfPhi γ R) φ) :=
    eventually_large_radius γ fun R hR_pos hR_sq hR_sub ↦ by
      obtain ⟨M, _, hM1, hM⟩ := exists_deriv_arccos_bound γ hR_sq
      obtain ⟨ψ, hψ_cont, hψ_right, _⟩ := thetaOfPhi_inv_properties γ hR_pos hR_sq
      have hd_cont : Continuous (deriv (thetaOfPhi γ R)) :=
        continuous_deriv_thetaOfPhi γ hR_pos hR_sq
      have hd_pos : ∀ φ, 0 < deriv (thetaOfPhi γ R) φ := fun φ ↦ by
        rw [deriv_thetaOfPhi γ hR_pos hR_sq φ]; linarith [(abs_le.mp (hM φ)).2]
      have hpol_cont : Continuous (polarVisualAngle γ R) := by
        have : polarVisualAngle γ R = supportVisualAngle γ R ∘ ψ := by
          ext θ; simp only [Function.comp_apply]
          rw [← polarVisualAngle_thetaOfPhi γ hR_pos hR_sq (ψ θ), hψ_right θ]
        rw [this]
        exact (continuous_supportVisualAngle γ hR_pos hR_sq hR_sub).comp hψ_cont
      have hdpol_cont : Continuous (deriv (polarVisualAngle γ R)) := by
        have : deriv (polarVisualAngle γ R) =
            fun θ ↦ deriv (supportVisualAngle γ R) (ψ θ) / deriv (thetaOfPhi γ R) (ψ θ) := by
          ext θ
          have := deriv_polarVisualAngle_thetaOfPhi γ hR_pos hR_sq hR_sub (ψ θ)
          rwa [hψ_right θ] at this
        rw [this]
        exact ((continuous_deriv_supportVisualAngle γ hR_pos hR_sq hR_sub).comp hψ_cont).div
          (hd_cont.comp hψ_cont) (fun θ ↦ (hd_pos (ψ θ)).ne')
      have hdpol_per : Function.Periodic (deriv (polarVisualAngle γ R)) (2 * Real.pi) := fun θ ↦ by
        have hdiff : DifferentiableAt ℝ (polarVisualAngle γ R) (θ + 2 * Real.pi) := by
          have := hasDerivAt_polarVisualAngle_thetaOfPhi γ hR_pos hR_sq hR_sub
            (ψ (θ + 2 * Real.pi))
          rw [hψ_right] at this; exact this.differentiableAt
        have hcomp := hdiff.hasDerivAt.comp θ ((hasDerivAt_id θ).add_const (2 * Real.pi))
        rw [mul_one] at hcomp
        have hfun : (polarVisualAngle γ R ∘ fun x ↦ id x + 2 * Real.pi) = polarVisualAngle γ R :=
          funext (polarVisualAngle_periodic γ R)
        rw [hfun] at hcomp
        exact hcomp.deriv.symm
      rw [integral_polar_eq_comp_thetaOfPhi γ hR_pos hR_sq
        (g := fun θ ↦ R ^ 2 * (polarVisualAngle γ R θ ^ 2 - deriv (polarVisualAngle γ R) θ ^ 2))
        (continuous_const.mul ((hpol_cont.pow 2).sub (hdpol_cont.pow 2)))
        (fun θ ↦ by dsimp only; rw [polarVisualAngle_periodic γ R θ, hdpol_per θ])]
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      rw [polarVisualAngle_thetaOfPhi γ hR_pos hR_sq φ,
        deriv_polarVisualAngle_thetaOfPhi γ hR_pos hR_sq hR_sub φ]
      have hne := (hd_pos φ).ne'
      field_simp [hne]
  refine Filter.Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have hcont : ∀ᶠ R in Filter.atTop,
      Continuous (fun φ ↦
        (R * supportVisualAngle γ R φ) ^ 2 * deriv (thetaOfPhi γ R) φ -
          (R * deriv (supportVisualAngle γ R) φ) ^ 2 / deriv (thetaOfPhi γ R) φ) :=
    eventually_large_radius γ fun R hR_pos hR_sq hR_sub ↦ by
      obtain ⟨M, _, hM1, hM⟩ := exists_deriv_arccos_bound γ hR_sq
      have hd_cont : Continuous (deriv (thetaOfPhi γ R)) :=
        continuous_deriv_thetaOfPhi γ hR_pos hR_sq
      exact (((continuous_const.mul
        (continuous_supportVisualAngle γ hR_pos hR_sq hR_sub)).pow 2).mul hd_cont).sub
        (((continuous_const.mul
          (continuous_deriv_supportVisualAngle γ hR_pos hR_sq hR_sub)).pow 2).div
          hd_cont fun φ ↦ by
            rw [deriv_thetaOfPhi γ hR_pos hR_sq φ]; linarith [(abs_le.mp (hM φ)).2])
  refine tendsto_intervalIntegral_of_uniform (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hcont
    (((continuous_width γ).pow 2).sub ((continuous_deriv_width γ).pow 2)) fun ε hε ↦ ?_
  obtain ⟨R₁, hR₁⟩ := hunif1 (min 1 (ε / 4)) (lt_min one_pos (by linarith))
  obtain ⟨R₂, hR₂⟩ := hunif2 (min 1 (ε / 8)) (lt_min one_pos (by linarith))
  set B := max (Mw ^ 2 + 2) (Md ^ 2 + 2)
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨max (max (4 * R₀ + 1) (max R₁ R₂)) (16 * R₀ * B / ε + 1), fun R hR φ ↦ ?_⟩
  have hR_ge0 : 4 * R₀ + 1 ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hR_ge1 : R₁ ≤ R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hR))
  have hR_ge2 : R₂ ≤ R :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hR))
  have hR_ge3 : 16 * R₀ * B / ε + 1 ≤ R := (le_max_right _ _).trans hR
  have hR_pos : 0 < R := by linarith
  have hR_sq : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2 := fun ψ ↦ by
    have := hR₀_sq ψ; nlinarith
  have hh_bd : |γ.h φ| ≤ R₀ := by
    nlinarith [hR₀_sq φ, sq_nonneg (deriv γ.h φ), sq_abs (γ.h φ), abs_nonneg (γ.h φ), hR₀_pos]
  have hdh_bd : |deriv γ.h φ| ≤ R₀ := by
    nlinarith [hR₀_sq φ, sq_nonneg (γ.h φ), sq_abs (deriv γ.h φ), abs_nonneg (deriv γ.h φ), hR₀_pos]
  set q := deriv γ.h φ / Real.sqrt (R ^ 2 - γ.h φ ^ 2)
  have hq_le : |q| ≤ 2 * R₀ / R := by
    have hrt_ge : R / 2 ≤ Real.sqrt (R ^ 2 - γ.h φ ^ 2) := by
      calc R / 2 = Real.sqrt ((R / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (R ^ 2 - γ.h φ ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_abs (γ.h φ), abs_nonneg (γ.h φ)])
    dsimp only [q]
    rw [abs_div, abs_of_pos (by linarith : 0 < Real.sqrt (R ^ 2 - γ.h φ ^ 2)),
      div_le_iff₀ (by linarith)]
    have h1 : 2 * R₀ / R * (R / 2) = R₀ := by field_simp [hR_pos.ne']
    nlinarith [div_nonneg (by positivity : (0 : ℝ) ≤ 2 * R₀) hR_pos.le]
  have hq_half : |q| ≤ 1 / 2 := by
    have : 2 * R₀ / R ≤ 1 / 2 := by rw [div_le_div_iff₀ hR_pos two_pos]; linarith
    linarith
  have hden_ge : 1 / 2 ≤ 1 - q := by linarith [(abs_le.mp hq_half).2]
  have hden_pos : 0 < 1 - q := by linarith
  have h1 := hR₁ R hR_ge1 φ
  have h2 := hR₂ R hR_ge2 φ
  have hA_bd : |(R * supportVisualAngle γ R φ) ^ 2| ≤ B := by
    have hsq : width γ φ ^ 2 ≤ Mw ^ 2 := by
      nlinarith [hMw_le φ, sq_abs (width γ φ), abs_nonneg (width γ φ)]
    have htri := abs_sub_abs_le_abs_sub ((R * supportVisualAngle γ R φ) ^ 2) (width γ φ ^ 2)
    rw [abs_of_nonneg (sq_nonneg (width γ φ))] at htri
    have hlt1 : |(R * supportVisualAngle γ R φ) ^ 2 - width γ φ ^ 2| < 1 :=
      lt_of_lt_of_le h1 (min_le_left _ _)
    exact (by linarith : |(R * supportVisualAngle γ R φ) ^ 2| ≤ Mw ^ 2 + 2).trans (le_max_left _ _)
  have hd_sq_bd : |deriv (width γ) φ ^ 2| ≤ B := by
    have hsq : deriv (width γ) φ ^ 2 ≤ Md ^ 2 := by
      nlinarith [hMd_le φ, sq_abs (deriv (width γ) φ), abs_nonneg (deriv (width γ) φ)]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (by linarith : deriv (width γ) φ ^ 2 ≤ Md ^ 2 + 2).trans (le_max_right _ _)
  have hBq : B * |q| < ε / 8 := by
    have hgt : 16 * R₀ * B / ε < R := by linarith
    have := (div_lt_iff₀ hε).mp hgt
    have hlt : B * (2 * R₀ / R) < ε / 8 := by
      rw [mul_div_assoc', div_lt_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 8)]; nlinarith
    have := mul_le_mul_of_nonneg_left hq_le hB_pos.le
    linarith
  rw [deriv_thetaOfPhi γ hR_pos hR_sq φ]
  set A := (R * supportVisualAngle γ R φ) ^ 2
  set D := (R * deriv (supportVisualAngle γ R) φ) ^ 2
  have hrew : (A * (1 - q) - D / (1 - q)) - (width γ φ ^ 2 - deriv (width γ) φ ^ 2) =
      (A - width γ φ ^ 2) - A * q -
      ((D - deriv (width γ) φ ^ 2) + deriv (width γ) φ ^ 2 * q) / (1 - q) := by
    field_simp [hden_pos.ne']; ring
  rw [hrew]
  have hpart1 : |A - width γ φ ^ 2| < ε / 4 := lt_of_lt_of_le h1 (min_le_right _ _)
  have hpart2 : |A * q| < ε / 8 := by
    rw [abs_mul]; linarith [mul_le_mul_of_nonneg_right hA_bd (abs_nonneg q)]
  have hpart3 : |((D - deriv (width γ) φ ^ 2) + deriv (width γ) φ ^ 2 * q) / (1 - q)| < ε / 2 := by
    rw [abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
    have hD2 : |D - deriv (width γ) φ ^ 2| < ε / 8 := lt_of_lt_of_le h2 (min_le_right _ _)
    have hdq : |deriv (width γ) φ ^ 2 * q| < ε / 8 := by
      rw [abs_mul]; linarith [mul_le_mul_of_nonneg_right hd_sq_bd (abs_nonneg q)]
    have hsum : |(D - deriv (width γ) φ ^ 2) + deriv (width γ) φ ^ 2 * q| < ε / 4 := by
      linarith [abs_add_le (D - deriv (width γ) φ ^ 2) (deriv (width γ) φ ^ 2 * q)]
    nlinarith
  have htri1 := abs_sub ((A - width γ φ ^ 2) - A * q)
    (((D - deriv (width γ) φ ^ 2) + deriv (width γ) φ ^ 2 * q) / (1 - q))
  have htri2 := abs_sub (A - width γ φ ^ 2) (A * q)
  linarith

/-- **Introduction eq. (ac) and Remark 1**: For a centrally symmetric convex curve `γ`,
`∫₀²π R² (w(R, θ)² - w_θ(R, θ)²) dθ → 8 · γ.area` as `R → ∞`. -/
theorem tendsto_area_polar_of_isCentrallySymmetric (γ : SupportConvexCurve)
    (hcs : γ.IsCentrallySymmetric) :
    Filter.Tendsto
      (fun R ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        R ^ 2 * (polarVisualAngle γ R θ ^ 2 - deriv (polarVisualAngle γ R) θ ^ 2))
      Filter.atTop (nhds (8 * γ.area)) := by
  rw [← integral_width_sq_sub_deriv_sq_of_isCentrallySymmetric γ hcs]
  exact tendsto_integral_sq_sub_deriv_sq_polarVisualAngle γ

end Papers.arxiv_2404_08349

end
