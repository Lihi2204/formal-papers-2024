module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy M. Chan, Qizheng He, Jie Xue,
   "Enclosing Points with Geometric Objects", arXiv:2402.17322,
   https://arxiv.org/abs/2402.17322. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17322.OuterFaceDiskCrosscut

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.DiskCrosscut
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Side

/-!
# Self-Curve Exclusion for Disk-Crosscut Right Pockets

Proves `CrosscutData.self_curve_disjoint_rightPocket`: for a crosscut bounded by `α[t₁, t₂]` and
two smooth right-normal feelers `π₁, π₂`, the remaining prefix `[0, t₁)` and suffix `(t₂, 1]` of
`α` stay strictly outside `TauCeti.filledHull D.rightTrace`, so the entire curve `α` is disjoint
from `D.rightPocket`.
-/

public section

namespace Papers.arxiv_2402_17322

open Complex ComplexConjugate Filter MeasureTheory Metric Set Topology
open TauCeti TauCeti.Contour

section DiskCrosscutPocket

namespace CrosscutData

/-- Helper: convex cone `Re(conj u * (z - p)) < -(1/2) * ‖u‖ * ‖z - p‖` inside `ball p ρ`. -/
private theorem isPreconnected_westCone (p u : ℂ) (ρ : ℝ) :
    IsPreconnected {z ∈ Metric.ball p ρ |
      (conj u * (z - p)).re < -(1 / 2 : ℝ) * ‖u‖ * ‖z - p‖} := by
  refine Convex.isPreconnected ?_
  intro x hx y hy a b ha hb hab
  refine ⟨(convex_ball p ρ) hx.1 hy.1 ha hb hab, ?_⟩
  have hlin : a • x + b • y - p = a • (x - p) + b • (y - p) := by
    simp only [Complex.real_smul]
    calc (a : ℂ) * x + (b : ℂ) * y - p
        = (a : ℂ) * x + (b : ℂ) * y - ((a + b : ℝ) : ℂ) * p := by rw [hab]; simp
      _ = (a : ℂ) * (x - p) + (b : ℂ) * (y - p) := by push_cast; ring
  rw [hlin, mul_add, Complex.add_re, mul_smul_comm, mul_smul_comm, Complex.real_smul,
    Complex.real_smul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have htri : ‖a • (x - p) + b • (y - p)‖ ≤ a * ‖x - p‖ + b * ‖y - p‖ := by
    calc ‖a • (x - p) + b • (y - p)‖
        ≤ ‖a • (x - p)‖ + ‖b • (y - p)‖ := norm_add_le _ _
      _ = a * ‖x - p‖ + b * ‖y - p‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hmul : -(1 / 2 : ℝ) * ‖u‖ * (a * ‖x - p‖ + b * ‖y - p‖) ≤
      -(1 / 2 : ℝ) * ‖u‖ * ‖a • (x - p) + b • (y - p)‖ := by
    nlinarith only [htri, norm_nonneg u]
  rcases eq_or_lt_of_le ha with rfl | hap
  · have hb1 : b = 1 := by linarith
    subst hb1; linarith [hy.2]
  · rcases eq_or_lt_of_le hb with rfl | hbp
    · have ha1 : a = 1 := by linarith
      subst ha1; linarith [hx.2]
    · have h1 : a * (conj u * (x - p)).re < a * (-(1 / 2 : ℝ) * ‖u‖ * ‖x - p‖) :=
        mul_lt_mul_of_pos_left hx.2 hap
      have h2 : b * (conj u * (y - p)).re < b * (-(1 / 2 : ℝ) * ‖u‖ * ‖y - p‖) :=
        mul_lt_mul_of_pos_left hy.2 hbp
      linarith

/-- Shared Step 1 helper: if `π` leaves `p₀` with smooth right-normal derivative
`f' 0 = -(c • (I * v))`, then on `[0, η]` (`0 < η ≤ 1/4`), `Im(conj v * (π s - p₀))` is strictly
decreasing and `π` stays inside the downward sector around `-I * v`. -/
private theorem exists_feeler_normal_cone {π : PlanarCurve} {p₀ v : ℂ} (hv : v ≠ 0)
    (hπ0 : π.gamma 0 = p₀) {f' : ℝ → ℂ} {c : ℝ} (hc : 0 < c)
    (hf'_cont : ContinuousWithinAt f' (Set.Icc (0 : ℝ) (1 / 2)) 0)
    (hπ_d : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt π.gamma (f' s) s)
    (hf'0 : f' 0 = -(c • (Complex.I * v))) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) η, (conj v * f' s).im < -(c / 2) * ‖v‖ ^ 2 ∧
        |(conj v * f' s).re| < (c / 8) * ‖v‖ ^ 2) ∧
      StrictAntiOn (fun s ↦ (conj v * (π.gamma s - p₀)).im) (Set.Icc (0 : ℝ) η) ∧
      (∀ s ∈ Set.Ioc (0 : ℝ) η,
        (conj v * (π.gamma s - p₀)).im < -(c / 2) * ‖v‖ ^ 2 * s ∧
        |(conj v * (π.gamma s - p₀)).re| < (c / 8) * ‖v‖ ^ 2 * s) := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnorm_sq : (conj v * v).re = ‖v‖ ^ 2 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have him_zero : (conj v * v).im = 0 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
  have hf'0_im : (conj v * f' 0).im = -c * ‖v‖ ^ 2 := by
    rw [hf'0, mul_neg, mul_smul_comm, Complex.neg_im, Complex.real_smul, Complex.im_ofReal_mul,
      ← mul_assoc, show conj v * Complex.I * v = Complex.I * (conj v * v) by ring,
      Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, hnorm_sq]
    ring
  have hf'0_re : (conj v * f' 0).re = 0 := by
    rw [hf'0, mul_neg, mul_smul_comm, Complex.neg_re, Complex.real_smul, Complex.re_ofReal_mul,
      ← mul_assoc, show conj v * Complex.I * v = Complex.I * (conj v * v) by ring,
      Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, him_zero]
    ring
  let U_f : Set ℂ := {w | (conj v * w).im < -(c / 2) * ‖v‖ ^ 2 ∧
      |(conj v * w).re| < (c / 8) * ‖v‖ ^ 2}
  have hUf_open : IsOpen U_f :=
    (isOpen_lt (Complex.continuous_im.comp (continuous_const.mul continuous_id))
      continuous_const).inter
      (isOpen_lt (continuous_abs.comp (Complex.continuous_re.comp
        (continuous_const.mul continuous_id))) continuous_const)
  have hf'0_mem : f' 0 ∈ U_f :=
    ⟨by rw [hf'0_im]; nlinarith only [sq_pos_of_pos hv_pos, hc],
     by rw [hf'0_re, abs_zero]; positivity⟩
  obtain ⟨η₀, hη₀_pos, hη₀_sub⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hf'_cont (hUf_open.mem_nhds hf'0_mem))
  let η : ℝ := min (η₀ / 2) (1 / 4)
  have hη_pos : 0 < η := lt_min (half_pos hη₀_pos) (by norm_num)
  have hη_le : η ≤ 1 / 4 := min_le_right _ _
  have hf'_on_η : ∀ s ∈ Set.Icc (0 : ℝ) η, f' s ∈ U_f := fun s hs ↦ by
    refine hη₀_sub ⟨?_, ⟨hs.1, by linarith [hs.2, hη_le]⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [hs.2, min_le_left (η₀ / 2) (1 / 4 : ℝ)]
  let gIm : ℝ → ℝ := fun s ↦ (conj v * (π.gamma s - p₀)).im
  let gRe : ℝ → ℝ := fun s ↦ (conj v * (π.gamma s - p₀)).re
  have hπ_cont : ContinuousOn π.gamma (Set.Icc (0 : ℝ) η) := by
    have h := π.ac.continuousOn; rw [Set.uIcc_of_le (zero_le_one' ℝ)] at h
    exact h.mono (Set.Icc_subset_Icc le_rfl (by linarith [hη_le]))
  have hgIm_cont : ContinuousOn gIm (Set.Icc (0 : ℝ) η) :=
    Complex.continuous_im.comp_continuousOn
      (continuousOn_const.mul (hπ_cont.sub continuousOn_const))
  have hgRe_cont : ContinuousOn gRe (Set.Icc (0 : ℝ) η) :=
    Complex.continuous_re.comp_continuousOn
      (continuousOn_const.mul (hπ_cont.sub continuousOn_const))
  have hgIm_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) η, HasDerivAt gIm (conj v * f' s).im s := fun s hs ↦ by
    have h1 : HasDerivAt (fun u ↦ conj v * (π.gamma u - p₀)) (conj v * f' s) s :=
      ((hπ_d s ⟨hs.1, by linarith [hs.2, hη_le]⟩).sub_const _).const_mul (conj v)
    simpa [gIm, Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h1
  have hgRe_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) η, HasDerivAt gRe (conj v * f' s).re s := fun s hs ↦ by
    have h1 : HasDerivAt (fun u ↦ conj v * (π.gamma u - p₀)) (conj v * f' s) s :=
      ((hπ_d s ⟨hs.1, by linarith [hs.2, hη_le]⟩).sub_const _).const_mul (conj v)
    simpa [gRe, Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h1
  have hgIm_anti : StrictAntiOn gIm (Set.Icc (0 : ℝ) η) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 η) hgIm_cont fun s hs ↦ ?_
    rw [interior_Icc] at hs; rw [(hgIm_deriv s hs).deriv]
    have h1 := (hf'_on_η s ⟨hs.1.le, hs.2.le⟩).1
    have hpos : 0 < (c / 2) * ‖v‖ ^ 2 := by positivity
    linarith
  have hg_cone : ∀ s ∈ Set.Ioc (0 : ℝ) η,
      gIm s < -(c / 2) * ‖v‖ ^ 2 * s ∧ |gRe s| < (c / 8) * ‖v‖ ^ 2 * s := by
    intro s hs
    have hg0_im : gIm 0 = 0 := by simp [gIm, hπ0]
    have hg0_re : gRe 0 = 0 := by simp [gRe, hπ0]
    obtain ⟨ξ₁, hξ₁, hmv₁⟩ := exists_hasDerivAt_eq_slope gIm (fun u ↦ (conj v * f' u).im) hs.1
      (hgIm_cont.mono (Set.Icc_subset_Icc le_rfl hs.2))
      (fun u hu ↦ hgIm_deriv u ⟨hu.1, hu.2.trans_le hs.2⟩)
    obtain ⟨ξ₂, hξ₂, hmv₂⟩ := exists_hasDerivAt_eq_slope gRe (fun u ↦ (conj v * f' u).re) hs.1
      (hgRe_cont.mono (Set.Icc_subset_Icc le_rfl hs.2))
      (fun u hu ↦ hgRe_deriv u ⟨hu.1, hu.2.trans_le hs.2⟩)
    rw [hg0_im, sub_zero, sub_zero] at hmv₁
    rw [hg0_re, sub_zero, sub_zero] at hmv₂
    have h1 := (hf'_on_η ξ₁ ⟨hξ₁.1.le, hξ₁.2.le.trans hs.2⟩).1
    have h2 := (hf'_on_η ξ₂ ⟨hξ₂.1.le, hξ₂.2.le.trans hs.2⟩).2
    have hgi : gIm s = (conj v * f' ξ₁).im * s := by
      have := (div_eq_iff hs.1.ne').mp hmv₁.symm; linarith
    have hgr : gRe s = (conj v * f' ξ₂).re * s := by
      have := (div_eq_iff hs.1.ne').mp hmv₂.symm; linarith
    refine ⟨by rw [hgi]; nlinarith only [h1, hs.1], ?_⟩
    rw [hgr, abs_mul, abs_of_pos hs.1]
    exact mul_lt_mul_of_pos_right h2 hs.1
  exact ⟨η, hη_pos, hη_le, hf'_on_η, hgIm_anti, hg_cone⟩

/-- Shared Step 2 helper: near a regular point `t₀` of `α` with nonzero velocity `v`, `α` stays in
the forward tangent cone on `(t₀, t₀ + ε]` and in the backward tangent cone on `[t₀ - ε, t₀)`. -/
private theorem exists_curve_tangent_cones {α : PlanarCurve} {t₀ ε_max : ℝ} {v : ℂ}
    (hv : v ≠ 0) (hε_max : 0 < ε_max) (hd : HasDerivAt α.gamma v t₀) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε_max ∧
      (∀ t ∈ Set.Ioc t₀ (t₀ + ε),
        (1 / 2 : ℝ) * ‖v‖ * ‖α.gamma t - α.gamma t₀‖ < (conj v * (α.gamma t - α.gamma t₀)).re ∧
        |(conj v * (α.gamma t - α.gamma t₀)).im| < (1 / 4 : ℝ) * ‖v‖ * ‖α.gamma t - α.gamma t₀‖) ∧
      (∀ t ∈ Set.Ico (t₀ - ε) t₀,
        (conj v * (α.gamma t - α.gamma t₀)).re < -(1 / 2 : ℝ) * ‖v‖ * ‖α.gamma t - α.gamma t₀‖ ∧
        |(conj v * (α.gamma t - α.gamma t₀)).im| <
          (1 / 4 : ℝ) * ‖v‖ * ‖α.gamma t - α.gamma t₀‖) := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnorm_sq : (conj v * v).re = ‖v‖ ^ 2 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have him_zero : (conj v * v).im = 0 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hslope (Metric.ball_mem_nhds v (by positivity : (0 : ℝ) < ‖v‖ / 8)))
  let ε : ℝ := min (ε₀ / 2) ε_max
  have hε_pos : 0 < ε := lt_min (half_pos hε₀_pos) hε_max
  have hq_est : ∀ q : ℂ, ‖q - v‖ < ‖v‖ / 8 →
      ‖q‖ ≤ 9 / 8 * ‖v‖ ∧ 7 / 8 * ‖v‖ ≤ ‖q‖ ∧
      7 / 8 * ‖v‖ ^ 2 < (conj v * q).re ∧ |(conj v * q).im| < ‖v‖ ^ 2 / 8 := by
    intro q hq_norm
    have hq_le : ‖q‖ ≤ 9 / 8 * ‖v‖ := by
      have := norm_sub_le (q - v) (-v)
      simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at this; linarith
    have hq_ge : 7 / 8 * ‖v‖ ≤ ‖q‖ := by
      have := norm_add_le q (v - q)
      simp only [add_sub_cancel] at this; rw [norm_sub_rev] at this; linarith
    have hdiff_norm : ‖conj v * (q - v)‖ < ‖v‖ ^ 2 / 8 := by
      rw [norm_mul, Complex.norm_conj]; nlinarith only [hq_norm, hv_pos]
    have hre_ge : 7 / 8 * ‖v‖ ^ 2 < (conj v * q).re := by
      have h1 : |(conj v * (q - v)).re| ≤ ‖conj v * (q - v)‖ := Complex.abs_re_le_norm _
      have h2 : (conj v * (q - v)).re = (conj v * q).re - ‖v‖ ^ 2 := by
        rw [mul_sub, Complex.sub_re, hnorm_sq]
      linarith [(abs_lt.mp (h1.trans_lt hdiff_norm)).1]
    have him_lt : |(conj v * q).im| < ‖v‖ ^ 2 / 8 := by
      have h1 : |(conj v * (q - v)).im| ≤ ‖conj v * (q - v)‖ := Complex.abs_im_le_norm _
      have h2 : (conj v * (q - v)).im = (conj v * q).im := by
        rw [mul_sub, Complex.sub_im, him_zero, sub_zero]
      rw [h2] at h1; linarith [h1.trans_lt hdiff_norm]
    exact ⟨hq_le, hq_ge, hre_ge, him_lt⟩
  refine ⟨ε, hε_pos, min_le_right _ _, ?_, ?_⟩
  · intro t ht
    have hdt : 0 < t - t₀ := sub_pos.mpr ht.1
    have hmem : slope α.gamma t₀ t ∈ Metric.ball v (‖v‖ / 8) := by
      refine hε₀_sub ⟨?_, ht.1.ne'⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos hdt]
      linarith [ht.2, min_le_left (ε₀ / 2) ε_max]
    rw [Metric.mem_ball, dist_eq_norm, slope_def_module] at hmem
    set q := (t - t₀)⁻¹ • (α.gamma t - α.gamma t₀)
    obtain ⟨hq_le, hq_ge, hre_ge, him_lt⟩ := hq_est q hmem
    have hscale_eq : α.gamma t - α.gamma t₀ = (t - t₀) • q := by
      simp only [q, smul_smul, mul_inv_cancel₀ hdt.ne', one_smul]
    rw [hscale_eq, norm_smul, Real.norm_of_nonneg hdt.le, mul_smul_comm, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_pos hdt]
    have h1 : ‖v‖ * ‖q‖ ≤ 9 / 8 * ‖v‖ ^ 2 := by nlinarith only [hq_le, hv_pos]
    have h2 : 7 / 8 * ‖v‖ ^ 2 ≤ ‖v‖ * ‖q‖ := by nlinarith only [hq_ge, hv_pos]
    have h3 : ‖v‖ * ((t - t₀) * ‖q‖) ≤ 9 / 8 * (t - t₀) * ‖v‖ ^ 2 := by nlinarith only [h1, hdt]
    have h4 : 7 / 8 * (t - t₀) * ‖v‖ ^ 2 ≤ ‖v‖ * ((t - t₀) * ‖q‖) := by nlinarith only [h2, hdt]
    exact ⟨by nlinarith only [h3, hre_ge, hdt, sq_pos_of_pos hv_pos],
      by nlinarith only [h4, him_lt, hdt, sq_pos_of_pos hv_pos]⟩
  · intro t ht
    have hdt : 0 < t₀ - t := sub_pos.mpr ht.2
    have hmem : slope α.gamma t₀ t ∈ Metric.ball v (‖v‖ / 8) := by
      refine hε₀_sub ⟨?_, ht.2.ne⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [ht.2])]
      linarith [ht.1, min_le_left (ε₀ / 2) ε_max]
    rw [Metric.mem_ball, dist_eq_norm, slope_def_module] at hmem
    set q := (t - t₀)⁻¹ • (α.gamma t - α.gamma t₀)
    obtain ⟨hq_le, hq_ge, hre_ge, him_lt⟩ := hq_est q hmem
    have hscale_eq : α.gamma t - α.gamma t₀ = -(t₀ - t) • q := by
      have hne : t - t₀ ≠ 0 := by linarith
      have : -(t₀ - t) = t - t₀ := by ring
      rw [this]; simp only [q, smul_smul, mul_inv_cancel₀ hne, one_smul]
    rw [hscale_eq, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith), neg_neg, mul_smul_comm,
      Complex.real_smul, Complex.ofReal_neg, neg_mul, Complex.neg_re, Complex.neg_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_neg, abs_mul, abs_of_pos hdt]
    have h1 : ‖v‖ * ‖q‖ ≤ 9 / 8 * ‖v‖ ^ 2 := by nlinarith only [hq_le, hv_pos]
    have h2 : 7 / 8 * ‖v‖ ^ 2 ≤ ‖v‖ * ‖q‖ := by nlinarith only [hq_ge, hv_pos]
    have h3 : ‖v‖ * ((t₀ - t) * ‖q‖) ≤ 9 / 8 * (t₀ - t) * ‖v‖ ^ 2 := by nlinarith only [h1, hdt]
    have h4 : 7 / 8 * (t₀ - t) * ‖v‖ ^ 2 ≤ ‖v‖ * ((t₀ - t) * ‖q‖) := by nlinarith only [h2, hdt]
    exact ⟨by nlinarith only [h3, hre_ge, hdt, sq_pos_of_pos hv_pos],
      by nlinarith only [h4, him_lt, hdt, sq_pos_of_pos hv_pos]⟩

/-- Helper: local corner analysis at `t₁` showing that the prefix `[0, t₁)` of `α` stays strictly
outside `TauCeti.filledHull D.rightTrace`. -/
private theorem self_curve_prefix_notMem_filledHull (D : CrosscutData) {v₁ : ℂ} (hv₁ : v₁ ≠ 0)
    (hd₁ : HasDerivAt D.α.gamma v₁ D.t₁)
    {f' : ℝ → ℂ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hf'_cont : ContinuousWithinAt f' (Set.Icc (0 : ℝ) (1 / 2)) 0)
    (hπ₁_d : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt D.π₁.gamma (f' s) s)
    (hf'0 : f' 0 = -(c₁ • (Complex.I * v₁))) :
    ∀ t ∈ Set.Ico (0 : ℝ) D.t₁, D.α.gamma t ∉ TauCeti.filledHull D.rightTrace := by
  have hv1_pos : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁
  have hnorm_sq : (conj v₁ * v₁).re = ‖v₁‖ ^ 2 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have him_zero : (conj v₁ * v₁).im = 0 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
  obtain ⟨η, hη_pos, hη_le, hf'_on_η, hgIm_anti, hg_cone⟩ :=
    exists_feeler_normal_cone hv₁ D.hπ₁_0 hc₁ hf'_cont hπ₁_d hf'0
  let gIm : ℝ → ℝ := fun s ↦ (conj v₁ * (D.π₁.gamma s - D.α.gamma D.t₁)).im
  let gRe : ℝ → ℝ := fun s ↦ (conj v₁ * (D.π₁.gamma s - D.α.gamma D.t₁)).re
  obtain ⟨ε, hε_pos, hε_le, hα_cone_right, hα_cone_left⟩ :=
    exists_curve_tangent_cones hv₁
      (lt_min (half_pos D.ht₁_pos) (half_pos (sub_pos.mpr D.ht₁₂))) hd₁
  let Rest : Set ℂ :=
    (D.π₁.gamma '' Set.Icc η 1) ∪ (D.α.gamma '' Set.Icc (D.t₁ + ε) D.t₂) ∪
    D.π₂.toSet ∪ (circleMap 0 D.R '' uIcc D.φ₂ D.φ₁)
  have hRest_closed : IsClosed Rest := by
    have hc1 : ContinuousOn D.π₁.gamma (Set.Icc η 1) := by
      have h := D.π₁.ac.continuousOn; rw [Set.uIcc_of_le (zero_le_one' ℝ)] at h
      exact h.mono (Set.Icc_subset_Icc hη_pos.le le_rfl)
    have hc2 : ContinuousOn D.α.gamma (Set.Icc (D.t₁ + ε) D.t₂) := by
      have h := D.α.ac.continuousOn; rw [Set.uIcc_of_le (zero_le_one' ℝ)] at h
      exact h.mono (Set.Icc_subset_Icc (by linarith [D.ht₁_pos, hε_pos]) D.ht₂_lt.le)
    exact (((isCompact_Icc.image_of_continuousOn hc1).isClosed.union
      (isCompact_Icc.image_of_continuousOn hc2).isClosed).union
      D.π₂.isCompact_toSet.isClosed).union
      (isCompact_uIcc.image (continuous_circleMap 0 D.R)).isClosed
  have hαt1_not_Rest : D.α.gamma D.t₁ ∉ Rest := by
    rintro (((⟨s, hs, hse⟩ | ⟨t, ht, hte⟩) | hπ₂) | ⟨θ, -, hθ⟩)
    · have := D.π₁.inj ⟨hη_pos.le.trans hs.1, hs.2⟩ ⟨le_rfl, zero_le_one⟩ (hse.trans D.hπ₁_0.symm)
      linarith [hs.1, hη_pos]
    · have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [D.ht₁_pos, hε_pos, ht.1], ht.2.trans D.ht₂_lt.le⟩
      have := D.α.inj ht_icc ⟨D.ht₁_pos.le, (D.ht₁₂.trans D.ht₂_lt).le⟩ hte
      linarith [ht.1, hε_pos]
    · exact Set.disjoint_left.mp D.hπ_disj (D.hπ₁_0 ▸ PlanarCurve.start_mem_toSet D.π₁) hπ₂
    · exact circleMap_notMem_ball 0 D.R θ (hθ ▸ D.hα_ball
        (D.α.toSet_eq ▸ ⟨D.t₁, ⟨D.ht₁_pos.le, (D.ht₁₂.trans D.ht₂_lt).le⟩, rfl⟩))
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hRest_closed.isOpen_compl _ hαt1_not_Rest
  have hπ₁_cont : ContinuousOn D.π₁.gamma (Set.Icc (0 : ℝ) η) := by
    have h := D.π₁.ac.continuousOn; rw [Set.uIcc_of_le (zero_le_one' ℝ)] at h
    exact h.mono (Set.Icc_subset_Icc le_rfl (by linarith [hη_le]))
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hπ₁_cont 0 ⟨le_rfl, hη_pos.le⟩ (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < ρ / 10)))
  let s₀ : ℝ := min (r₀ / 2) (η / 2)
  have hs₀_pos : 0 < s₀ := lt_min (half_pos hr₀_pos) (half_pos hη_pos)
  have hs₀_lt_η : s₀ < η := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη_pos)
  have hs₀_ball : ‖D.π₁.gamma s₀ - D.α.gamma D.t₁‖ < ρ / 10 := by
    have h1 := hr₀_sub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs₀_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos), ⟨hs₀_pos.le, hs₀_lt_η.le⟩⟩
    simpa [D.hπ₁_0, dist_eq_norm] using h1
  let d : ℝ := -gIm s₀ / ‖v₁‖ ^ 2
  have hgIm_s₀_neg : gIm s₀ < 0 := by
    have h1 := (hg_cone s₀ ⟨hs₀_pos, hs₀_lt_η.le⟩).1
    have h2 : 0 < (c₁ / 2) * ‖v₁‖ ^ 2 * s₀ := by positivity
    linarith
  have hd_pos : 0 < d := div_pos (neg_pos.mpr hgIm_s₀_neg) (sq_pos_of_pos hv1_pos)
  have hd_le : d * ‖v₁‖ ≤ ‖D.π₁.gamma s₀ - D.α.gamma D.t₁‖ := by
    have h1 : |gIm s₀| ≤ ‖conj v₁ * (D.π₁.gamma s₀ - D.α.gamma D.t₁)‖ := Complex.abs_im_le_norm _
    rw [abs_of_neg hgIm_s₀_neg, norm_mul, Complex.norm_conj] at h1
    dsimp only [d]
    have heq : -gIm s₀ / ‖v₁‖ ^ 2 * ‖v₁‖ = -gIm s₀ / ‖v₁‖ := by field_simp [hv1_pos.ne']
    rw [heq, div_le_iff₀ hv1_pos]; linarith
  let q : ℝ → ℂ := fun r ↦ D.π₁.gamma s₀ - r • v₁
  have hq_disj : ∀ r ∈ Set.Ioc (0 : ℝ) (3 * d), q r ∉ D.rightTrace := by
    intro r hr hmem
    have hq_ball : q r ∈ Metric.ball (D.α.gamma D.t₁) ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : q r - D.α.gamma D.t₁ = (D.π₁.gamma s₀ - D.α.gamma D.t₁) - r • v₁ := by
        simp only [q]; ring
      rw [hdiff]
      calc ‖(D.π₁.gamma s₀ - D.α.gamma D.t₁) - r • v₁‖
          ≤ ‖D.π₁.gamma s₀ - D.α.gamma D.t₁‖ + ‖r • v₁‖ := norm_sub_le _ _
        _ = ‖D.π₁.gamma s₀ - D.α.gamma D.t₁‖ + r * ‖v₁‖ := by
            rw [norm_smul, Real.norm_of_nonneg hr.1.le]
        _ ≤ ‖D.π₁.gamma s₀ - D.α.gamma D.t₁‖ + 3 * d * ‖v₁‖ := by nlinarith only [hr.2, hv1_pos]
        _ < ρ := by linarith
    have hq_not_Rest : q r ∉ Rest := hρ_sub hq_ball
    rw [D.rightTrace_eq, D.image_crosscut] at hmem
    have hq_im : (conj v₁ * (q r - D.α.gamma D.t₁)).im = gIm s₀ := by
      have hdiff : q r - D.α.gamma D.t₁ = (D.π₁.gamma s₀ - D.α.gamma D.t₁) - r • v₁ := by
        simp only [q]; ring
      rw [hdiff, mul_sub, Complex.sub_im, mul_smul_comm, Complex.real_smul,
        Complex.im_ofReal_mul, him_zero, mul_zero, sub_zero]
    have hq_re : (conj v₁ * (q r - D.α.gamma D.t₁)).re = gRe s₀ - r * ‖v₁‖ ^ 2 := by
      have hdiff : q r - D.α.gamma D.t₁ = (D.π₁.gamma s₀ - D.α.gamma D.t₁) - r • v₁ := by
        simp only [q]; ring
      rw [hdiff, mul_sub, Complex.sub_re, mul_smul_comm, Complex.real_smul,
        Complex.re_ofReal_mul, hnorm_sq]
    rcases hmem with ((hπ₁ | hα) | hπ₂) | hcirc
    · rw [PlanarCurve.toSet_eq] at hπ₁
      obtain ⟨s, hs, hse⟩ := hπ₁
      by_cases hsη : s ≤ η
      · have hgIm_eq : gIm s = gIm s₀ := by dsimp only [gIm]; rw [hse]; exact hq_im
        have hs_eq : s = s₀ := hgIm_anti.injOn ⟨hs.1, hsη⟩ ⟨hs₀_pos.le, hs₀_lt_η.le⟩ hgIm_eq
        rw [hs_eq] at hse
        have hzero : r • v₁ = 0 := by
          have := congrArg (D.π₁.gamma s₀ - ·) hse; simpa [q] using this.symm
        exact (smul_ne_zero hr.1.ne' hv₁) hzero
      · exact hq_not_Rest (Or.inl (Or.inl (Or.inl ⟨s, ⟨le_of_not_ge hsη, hs.2⟩, hse⟩)))
    · obtain ⟨t, ht, hte⟩ := hα
      by_cases htε : t ≤ D.t₁ + ε
      · rcases eq_or_lt_of_le ht.1 with rfl | htgt
        · rw [← hte] at hq_im; simp only [sub_self, mul_zero, Complex.zero_im] at hq_im
          linarith
        · have ⟨hc_re, hc_im⟩ := hα_cone_right t ⟨htgt, htε⟩
          rw [hte] at hc_re hc_im
          have h1 := (hg_cone s₀ ⟨hs₀_pos, hs₀_lt_η.le⟩).1
          have h2 := (abs_lt.mp (hg_cone s₀ ⟨hs₀_pos, hs₀_lt_η.le⟩).2).2
          have hre_lt : gRe s₀ < -(1 / 4 : ℝ) * gIm s₀ := by linarith only [h1, h2]
          rw [hq_re] at hc_re
          rw [hq_im, abs_of_neg hgIm_s₀_neg] at hc_im
          have hpos : 0 < r * ‖v₁‖ ^ 2 := mul_pos hr.1 (sq_pos_of_pos hv1_pos)
          linarith only [hc_re, hc_im, hre_lt, hgIm_s₀_neg, hpos]
      · exact hq_not_Rest (Or.inl (Or.inl (Or.inr ⟨t, ⟨le_of_not_ge htε, ht.2⟩, hte⟩)))
    · exact hq_not_Rest (Or.inl (Or.inr hπ₂))
    · exact hq_not_Rest (Or.inr hcirc)
  have hq_start_out : ∀ᶠ r : ℝ in 𝓝[>] 0, q r ∉ TauCeti.filledHull D.rightTrace := by
    have h1ms₀ : 1 - s₀ ∈ Set.Ioo (0 : ℝ) 4 :=
      ⟨by linarith [hs₀_lt_η, hη_le], by linarith [hs₀_pos]⟩
    have hval : D.rightLoop (1 - s₀) = D.π₁.gamma s₀ := by
      rw [D.rightLoop_eq, arcLoop_of_le (by linarith [hs₀_pos]),
        D.crosscut_apply_first ⟨by linarith [hs₀_lt_η, hη_le], by linarith [hs₀_pos]⟩]
      ring_nf
    have hder : HasDerivAt D.rightLoop (-f' s₀) (1 - s₀) := by
      have hev : D.rightLoop =ᶠ[𝓝 (1 - s₀)] fun u ↦ D.π₁.gamma (1 - u) := by
        filter_upwards [Ioo_mem_nhds (by linarith [hs₀_lt_η, hη_le] : (0 : ℝ) < 1 - s₀)
          (by linarith [hs₀_pos] : 1 - s₀ < 1)] with u hu
        rw [D.rightLoop_eq, arcLoop_of_le (by linarith [hu.2]), D.crosscut_apply_first ⟨hu.1.le,
          hu.2.le⟩]
      have hlin : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) - u) (-1 : ℝ) (1 - s₀) := by
        have h := (hasDerivAt_const (1 - s₀) (1 : ℝ)).sub (hasDerivAt_id (1 - s₀))
        norm_num at h; exact h
      have hπd : HasDerivAt D.π₁.gamma (f' s₀) (1 - (1 - s₀)) := by
        simpa using hπ₁_d s₀ ⟨hs₀_pos, by linarith [hs₀_lt_η, hη_le]⟩
      simpa [Function.comp_def, neg_one_smul] using
        (hπd.scomp (1 - s₀) hlin).congr_of_eventuallyEq hev
    have hqd : HasDerivWithinAt q (-v₁) (Set.Ici 0) 0 := by
      have h2 : HasDerivAt (fun r : ℝ ↦ r • v₁) v₁ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v₁
      have h3 := (hasDerivAt_const (0 : ℝ) (D.π₁.gamma s₀)).sub h2
      rw [zero_sub] at h3; exact h3.hasDerivWithinAt
    have hsign : (jordanSign D.rightLoop 0 4 : ℝ) * (conj (-f' s₀) * (-v₁)).im < 0 := by
      rw [D.jordanSign_rightLoop]
      have him_eq : (conj (-f' s₀) * (-v₁)).im = -(conj v₁ * f' s₀).im := by
        rw [map_neg, neg_mul_neg, ← Complex.conj_im (conj v₁ * f' s₀), map_mul,
          Complex.conj_conj, mul_comm]
      rw [him_eq]
      have h1 := (hf'_on_η s₀ ⟨hs₀_pos.le, hs₀_lt_η.le⟩).1
      have hpos : 0 < (c₁ / 2) * ‖v₁‖ ^ 2 := by positivity
      push_cast; linarith only [h1, hpos]
    exact D.ac_rightLoop.eventually_notMem_filledHull_of_hasDerivAt D.rightLoop_closed
      D.injOn_rightLoop h1ms₀ hder (by simp [q, hval]) hqd hsign
  have hev_r₁ : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Set.Ioo (0 : ℝ) (3 * d) ∧
      q r ∉ TauCeti.filledHull D.rightTrace :=
    Filter.inter_mem (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 3 * d)) hq_start_out
  obtain ⟨r₁, ⟨hr₁_p, hr₁_lt⟩, hr₁_out⟩ := hev_r₁.exists
  have hq3d_out : q (3 * d) ∉ TauCeti.filledHull D.rightTrace := by
    have hcont_q : ContinuousOn q (Set.Ioc 0 (3 * d)) := by
      change ContinuousOn (fun r : ℝ ↦ D.π₁.gamma s₀ - r • v₁) _; fun_prop
    have hq_sub : q '' Set.Ioc 0 (3 * d) ⊆ D.rightTraceᶜ :=
      fun _ ⟨r, hr, heq⟩ ↦ heq ▸ hq_disj r hr
    have hconn := (isPreconnected_Ioc.image q hcont_q).subset_connectedComponentIn
      ⟨r₁, ⟨hr₁_p, hr₁_lt.le⟩, rfl⟩ hq_sub ⟨3 * d, ⟨by positivity, le_rfl⟩, rfl⟩
    exact mt (mem_filledHull_iff_of_mem_connectedComponentIn hconn).mp hr₁_out
  let W : Set ℂ := {z ∈ Metric.ball (D.α.gamma D.t₁) ρ |
    (conj v₁ * (z - D.α.gamma D.t₁)).re < -(1 / 2 : ℝ) * ‖v₁‖ * ‖z - D.α.gamma D.t₁‖}
  have hW_disj : W ⊆ D.rightTraceᶜ := by
    intro z hz hmem
    have hz_not_Rest : z ∉ Rest := hρ_sub hz.1
    rw [D.rightTrace_eq, D.image_crosscut] at hmem
    rcases hmem with ((hπ₁ | hα) | hπ₂) | hcirc
    · rw [PlanarCurve.toSet_eq] at hπ₁
      obtain ⟨s, hs, rfl⟩ := hπ₁
      by_cases hsη : s ≤ η
      · rcases eq_or_lt_of_le hs.1 with rfl | hspos
        · have := hz.2; simp [D.hπ₁_0] at this
        · have ⟨hgi, hgr⟩ := hg_cone s ⟨hspos, hsη⟩
          have hgi_neg : gIm s < 0 := by
            have : 0 < (c₁ / 2) * ‖v₁‖ ^ 2 * s := by positivity
            linarith
          have hnorm_ge : -gIm s ≤ ‖v₁‖ * ‖D.π₁.gamma s - D.α.gamma D.t₁‖ := by
            have := Complex.abs_im_le_norm (conj v₁ * (D.π₁.gamma s - D.α.gamma D.t₁))
            rw [norm_mul, Complex.norm_conj, abs_of_neg hgi_neg] at this; exact this
          have hre_gt : (1 / 4 : ℝ) * gIm s < gRe s := by
            have := (abs_lt.mp hgr).1; linarith only [this, hgi]
          have hz2 : gRe s < -(1 / 2 : ℝ) * ‖v₁‖ * ‖D.π₁.gamma s - D.α.gamma D.t₁‖ := hz.2
          linarith only [hnorm_ge, hre_gt, hz2, hgi_neg]
      · exact hz_not_Rest (Or.inl (Or.inl (Or.inl ⟨s, ⟨le_of_not_ge hsη, hs.2⟩, rfl⟩)))
    · obtain ⟨t, ht, rfl⟩ := hα
      by_cases htε : t ≤ D.t₁ + ε
      · rcases eq_or_lt_of_le ht.1 with rfl | htgt
        · have := hz.2; simp at this
        · have hpos_re := (hα_cone_right t ⟨htgt, htε⟩).1
          linarith [hz.2, mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 * ‖v₁‖)
            (norm_nonneg (D.α.gamma t - D.α.gamma D.t₁))]
      · exact hz_not_Rest (Or.inl (Or.inl (Or.inr ⟨t, ⟨le_of_not_ge htε, ht.2⟩, rfl⟩)))
    · exact hz_not_Rest (Or.inl (Or.inr hπ₂))
    · exact hz_not_Rest (Or.inr hcirc)
  have hq3d_W : q (3 * d) ∈ W := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : q (3 * d) - D.α.gamma D.t₁ =
          (D.π₁.gamma s₀ - D.α.gamma D.t₁) - (3 * d) • v₁ := by simp only [q]; ring
      rw [hdiff]
      calc ‖(D.π₁.gamma s₀ - D.α.gamma D.t₁) - (3 * d) • v₁‖
          ≤ ‖D.π₁.gamma s₀ - D.α.gamma D.t₁‖ + ‖(3 * d) • v₁‖ := norm_sub_le _ _
        _ = ‖D.π₁.gamma s₀ - D.α.gamma D.t₁‖ + 3 * d * ‖v₁‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ < ρ := by linarith
    · have hdiff : q (3 * d) - D.α.gamma D.t₁ =
          (D.π₁.gamma s₀ - D.α.gamma D.t₁) - (3 * d) • v₁ := by simp only [q]; ring
      have hre : (conj v₁ * (q (3 * d) - D.α.gamma D.t₁)).re = gRe s₀ - 3 * d * ‖v₁‖ ^ 2 := by
        rw [hdiff, mul_sub, Complex.sub_re, mul_smul_comm, Complex.real_smul,
          Complex.re_ofReal_mul, hnorm_sq]
      have him : (conj v₁ * (q (3 * d) - D.α.gamma D.t₁)).im = gIm s₀ := by
        rw [hdiff, mul_sub, Complex.sub_im, mul_smul_comm, Complex.real_smul,
          Complex.im_ofReal_mul, him_zero, mul_zero, sub_zero]
      have hd_eq : d * ‖v₁‖ ^ 2 = -gIm s₀ := div_mul_cancel₀ _ (sq_pos_of_pos hv1_pos).ne'
      have hre_ub : gRe s₀ < (1 / 4 : ℝ) * d * ‖v₁‖ ^ 2 := by
        have h1 := (hg_cone s₀ ⟨hs₀_pos, hs₀_lt_η.le⟩).1
        have h2 := (abs_lt.mp (hg_cone s₀ ⟨hs₀_pos, hs₀_lt_η.le⟩).2).2
        linarith only [h1, h2, hd_eq]
      have hre_neg : (conj v₁ * (q (3 * d) -
        D.α.gamma D.t₁)).re < -(11 / 4 : ℝ) * d * ‖v₁‖ ^ 2 := by
        linarith only [hre, hre_ub]
      have hnorm_sq_eq : (‖v₁‖ * ‖q (3 * d) - D.α.gamma D.t₁‖) ^ 2 =
          (conj v₁ * (q (3 * d) - D.α.gamma D.t₁)).re ^ 2 +
          (conj v₁ * (q (3 * d) - D.α.gamma D.t₁)).im ^ 2 := by
        rw [← Complex.norm_conj v₁, ← norm_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      rw [him] at hnorm_sq_eq
      have hdv_pos : 0 < d * ‖v₁‖ ^ 2 := by positivity
      have hre_sq : ((1 / 2 : ℝ) * (‖v₁‖ * ‖q (3 * d) - D.α.gamma D.t₁‖)) ^ 2 <
          (-(conj v₁ * (q (3 * d) - D.α.gamma D.t₁)).re) ^ 2 := by
        nlinarith only [hnorm_sq_eq, hd_eq, hre_neg, hdv_pos]
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * (‖v₁‖ * ‖q (3 * d) - D.α.gamma D.t₁‖) := by positivity
      have hpos_r : 0 < -(conj v₁ * (q (3 * d) - D.α.gamma D.t₁)).re := by
        linarith only [hre_neg, hdv_pos]
      have hlt := (sq_lt_sq₀ hnonneg hpos_r.le).mp hre_sq
      linarith only [hlt]
  have hα_cont : ContinuousOn D.α.gamma (Set.Icc (0 : ℝ) 1) := by
    have h := D.α.ac.continuousOn; rwa [Set.uIcc_of_le (zero_le_one' ℝ)] at h
  obtain ⟨r₁', hr₁'_pos, hr₁'_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hα_cont D.t₁ ⟨D.ht₁_pos.le, (D.ht₁₂.trans D.ht₂_lt).le⟩ (Metric.ball_mem_nhds _ hρ_pos))
  let δ' : ℝ := min (r₁' / 2) (ε / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hr₁'_pos) (half_pos hε_pos)
  let t_near : ℝ := D.t₁ - δ'
  have ht_near_mem : t_near ∈ Set.Ico (D.t₁ - ε) D.t₁ :=
    ⟨by linarith [min_le_right (r₁' / 2) (ε / 2)], by linarith⟩
  have ht_near_ico : t_near ∈ Set.Ico (0 : ℝ) D.t₁ :=
    ⟨by linarith [ht_near_mem.1, hε_le, min_le_left (D.t₁ / 2) ((D.t₂ - D.t₁) / 2)], ht_near_mem.2⟩
  have ht_near_W : D.α.gamma t_near ∈ W := by
    refine ⟨hr₁'_sub ⟨?_, ⟨ht_near_ico.1, (ht_near_ico.2.trans (D.ht₁₂.trans D.ht₂_lt)).le⟩⟩,
      (hα_cone_left t_near ht_near_mem).1⟩
    rw [Metric.mem_ball, Real.dist_eq, show t_near - D.t₁ =
      -δ' by ring, abs_neg, abs_of_pos hδ'_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁'_pos)
  have ht_near_out : D.α.gamma t_near ∉ TauCeti.filledHull D.rightTrace := by
    have hconn := (isPreconnected_westCone (D.α.gamma D.t₁) v₁ ρ).subset_connectedComponentIn
      hq3d_W hW_disj ht_near_W
    exact mt (mem_filledHull_iff_of_mem_connectedComponentIn hconn).mp hq3d_out
  have hpref_disj : D.α.gamma '' Set.Ico (0 : ℝ) D.t₁ ⊆ D.rightTraceᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hmem
    rw [D.rightTrace_eq, D.image_crosscut] at hmem
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, (ht.2.trans (D.ht₁₂.trans D.ht₂_lt)).le⟩
    rcases hmem with ((hπ₁ | hα) | hπ₂) | hcirc
    · have hzeq := D.hπ₁_inter ⟨hπ₁, D.α.toSet_eq ▸ ⟨t, ht_icc, rfl⟩⟩
      have := D.α.inj ht_icc ⟨D.ht₁_pos.le, (D.ht₁₂.trans D.ht₂_lt).le⟩ hzeq
      linarith [ht.2]
    · obtain ⟨t', ht', heq⟩ := hα
      have := D.α.inj ⟨D.ht₁_pos.le.trans ht'.1, ht'.2.trans D.ht₂_lt.le⟩ ht_icc heq
      linarith [ht.2, ht'.1]
    · have hzeq := D.hπ₂_inter ⟨hπ₂, D.α.toSet_eq ▸ ⟨t, ht_icc, rfl⟩⟩
      have := D.α.inj ht_icc ⟨(D.ht₁_pos.trans D.ht₁₂).le, D.ht₂_lt.le⟩ hzeq
      linarith [ht.2, D.ht₁₂]
    · obtain ⟨θ, -, heq⟩ := hcirc
      exact circleMap_notMem_ball 0 D.R θ (heq ▸ D.hα_ball (D.α.toSet_eq ▸ ⟨t, ht_icc, rfl⟩))
  have hpref_conn : IsPreconnected (D.α.gamma '' Set.Ico (0 : ℝ) D.t₁) :=
    isPreconnected_Ico.image D.α.gamma
      (hα_cont.mono (Set.Ico_subset_Icc_self.trans
        (Set.Icc_subset_Icc le_rfl (D.ht₁₂.trans D.ht₂_lt).le)))
  intro t ht
  have hconn := hpref_conn.subset_connectedComponentIn ⟨t_near, ht_near_ico, rfl⟩ hpref_disj
    ⟨t, ht, rfl⟩
  exact mt (mem_filledHull_iff_of_mem_connectedComponentIn hconn).mp ht_near_out

/-- Mirror of `self_curve_prefix_notMem_filledHull` for the suffix `(t₂, 1]` of `α`. -/
private theorem self_curve_suffix_notMem_filledHull (D : CrosscutData) {v₂ : ℂ} (hv₂ : v₂ ≠ 0)
    (hd₂ : HasDerivAt D.α.gamma v₂ D.t₂)
    {f' : ℝ → ℂ} {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hf'_cont : ContinuousWithinAt f' (Set.Icc (0 : ℝ) (1 / 2)) 0)
    (hπ₂_d : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt D.π₂.gamma (f' s) s)
    (hf'0 : f' 0 = -(c₂ • (Complex.I * v₂))) :
    ∀ t ∈ Set.Ioc D.t₂ (1 : ℝ), D.α.gamma t ∉ TauCeti.filledHull D.rightTrace := by
  have hv2_pos : 0 < ‖v₂‖ := norm_pos_iff.mpr hv₂
  have hnorm_sq : (conj v₂ * v₂).re = ‖v₂‖ ^ 2 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have him_zero : (conj v₂ * v₂).im = 0 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
  obtain ⟨η, hη_pos, hη_le, hf'_on_η, hgIm_anti, hg_cone⟩ :=
    exists_feeler_normal_cone hv₂ D.hπ₂_0 hc₂ hf'_cont hπ₂_d hf'0
  let gIm : ℝ → ℝ := fun s ↦ (conj v₂ * (D.π₂.gamma s - D.α.gamma D.t₂)).im
  let gRe : ℝ → ℝ := fun s ↦ (conj v₂ * (D.π₂.gamma s - D.α.gamma D.t₂)).re
  obtain ⟨ε, hε_pos, hε_le, hα_cone_right_raw, hα_cone_left⟩ :=
    exists_curve_tangent_cones hv₂
      (lt_min (half_pos (sub_pos.mpr D.ht₂_lt)) (half_pos (sub_pos.mpr D.ht₁₂))) hd₂
  have hα_cone_right : ∀ t ∈ Set.Ioc D.t₂ (D.t₂ + ε),
      (conj (-v₂) * (D.α.gamma t - D.α.gamma D.t₂)).re <
        -(1 / 2 : ℝ) * ‖-v₂‖ * ‖D.α.gamma t - D.α.gamma D.t₂‖ := by
    intro t ht
    have h1 := (hα_cone_right_raw t ht).1
    rw [map_neg, neg_mul, Complex.neg_re, norm_neg]; linarith
  let Rest : Set ℂ :=
    (D.π₂.gamma '' Set.Icc η 1) ∪ (D.α.gamma '' Set.Icc D.t₁ (D.t₂ - ε)) ∪
    D.π₁.toSet ∪ (circleMap 0 D.R '' uIcc D.φ₂ D.φ₁)
  have hRest_closed : IsClosed Rest := by
    have hc1 : ContinuousOn D.π₂.gamma (Set.Icc η 1) := by
      have h := D.π₂.ac.continuousOn; rw [Set.uIcc_of_le (zero_le_one' ℝ)] at h
      exact h.mono (Set.Icc_subset_Icc hη_pos.le le_rfl)
    have hc2 : ContinuousOn D.α.gamma (Set.Icc D.t₁ (D.t₂ - ε)) := by
      have h := D.α.ac.continuousOn; rw [Set.uIcc_of_le (zero_le_one' ℝ)] at h
      exact h.mono (Set.Icc_subset_Icc D.ht₁_pos.le (by linarith [D.ht₂_lt, hε_pos]))
    exact (((isCompact_Icc.image_of_continuousOn hc1).isClosed.union
      (isCompact_Icc.image_of_continuousOn hc2).isClosed).union
      D.π₁.isCompact_toSet.isClosed).union
      (isCompact_uIcc.image (continuous_circleMap 0 D.R)).isClosed
  have hαt2_not_Rest : D.α.gamma D.t₂ ∉ Rest := by
    rintro (((⟨s, hs, hse⟩ | ⟨t, ht, hte⟩) | hπ₁) | ⟨θ, -, hθ⟩)
    · have := D.π₂.inj ⟨hη_pos.le.trans hs.1, hs.2⟩ ⟨le_rfl, zero_le_one⟩ (hse.trans D.hπ₂_0.symm)
      linarith [hs.1, hη_pos]
    · have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨D.ht₁_pos.le.trans ht.1, by linarith [ht.2, D.ht₂_lt, hε_pos]⟩
      have := D.α.inj ht_icc ⟨(D.ht₁_pos.trans D.ht₁₂).le, D.ht₂_lt.le⟩ hte
      linarith [ht.2, hε_pos]
    · exact Set.disjoint_left.mp D.hπ_disj hπ₁ (D.hπ₂_0 ▸ PlanarCurve.start_mem_toSet D.π₂)
    · exact circleMap_notMem_ball 0 D.R θ (hθ ▸ D.hα_ball
        (D.α.toSet_eq ▸ ⟨D.t₂, ⟨(D.ht₁_pos.trans D.ht₁₂).le, D.ht₂_lt.le⟩, rfl⟩))
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hRest_closed.isOpen_compl _ hαt2_not_Rest
  have hπ₂_cont : ContinuousOn D.π₂.gamma (Set.Icc (0 : ℝ) η) := by
    have h := D.π₂.ac.continuousOn; rw [Set.uIcc_of_le (zero_le_one' ℝ)] at h
    exact h.mono (Set.Icc_subset_Icc le_rfl (by linarith [hη_le]))
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hπ₂_cont 0 ⟨le_rfl, hη_pos.le⟩ (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < ρ / 10)))
  let s₀ : ℝ := min (r₀ / 2) (η / 2)
  have hs₀_pos : 0 < s₀ := lt_min (half_pos hr₀_pos) (half_pos hη_pos)
  have hs₀_lt_η : s₀ < η := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη_pos)
  have hs₀_ball : ‖D.π₂.gamma s₀ - D.α.gamma D.t₂‖ < ρ / 10 := by
    have h1 := hr₀_sub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs₀_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos), ⟨hs₀_pos.le, hs₀_lt_η.le⟩⟩
    simpa [D.hπ₂_0, dist_eq_norm] using h1
  let d : ℝ := -gIm s₀ / ‖v₂‖ ^ 2
  have hgIm_s₀_neg : gIm s₀ < 0 := by
    have h1 := (hg_cone s₀ ⟨hs₀_pos, hs₀_lt_η.le⟩).1
    have h2 : 0 < (c₂ / 2) * ‖v₂‖ ^ 2 * s₀ := by positivity
    linarith
  have hd_pos : 0 < d := div_pos (neg_pos.mpr hgIm_s₀_neg) (sq_pos_of_pos hv2_pos)
  have hd_le : d * ‖v₂‖ ≤ ‖D.π₂.gamma s₀ - D.α.gamma D.t₂‖ := by
    have h1 : |gIm s₀| ≤ ‖conj v₂ * (D.π₂.gamma s₀ - D.α.gamma D.t₂)‖ := Complex.abs_im_le_norm _
    rw [abs_of_neg hgIm_s₀_neg, norm_mul, Complex.norm_conj] at h1
    dsimp only [d]
    have heq : -gIm s₀ / ‖v₂‖ ^ 2 * ‖v₂‖ = -gIm s₀ / ‖v₂‖ := by field_simp [hv2_pos.ne']
    rw [heq, div_le_iff₀ hv2_pos]; linarith
  let q : ℝ → ℂ := fun r ↦ D.π₂.gamma s₀ + r • v₂
  have hq_disj : ∀ r ∈ Set.Ioc (0 : ℝ) (3 * d), q r ∉ D.rightTrace := by
    intro r hr hmem
    have hq_ball : q r ∈ Metric.ball (D.α.gamma D.t₂) ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : q r - D.α.gamma D.t₂ = (D.π₂.gamma s₀ - D.α.gamma D.t₂) + r • v₂ := by
        simp only [q]; ring
      rw [hdiff]
      calc ‖(D.π₂.gamma s₀ - D.α.gamma D.t₂) + r • v₂‖
          ≤ ‖D.π₂.gamma s₀ - D.α.gamma D.t₂‖ + ‖r • v₂‖ := norm_add_le _ _
        _ = ‖D.π₂.gamma s₀ - D.α.gamma D.t₂‖ + r * ‖v₂‖ := by
            rw [norm_smul, Real.norm_of_nonneg hr.1.le]
        _ ≤ ‖D.π₂.gamma s₀ - D.α.gamma D.t₂‖ + 3 * d * ‖v₂‖ := by nlinarith only [hr.2, hv2_pos]
        _ < ρ := by linarith
    have hq_not_Rest : q r ∉ Rest := hρ_sub hq_ball
    rw [D.rightTrace_eq, D.image_crosscut] at hmem
    have hq_im : (conj v₂ * (q r - D.α.gamma D.t₂)).im = gIm s₀ := by
      have hdiff : q r - D.α.gamma D.t₂ = (D.π₂.gamma s₀ - D.α.gamma D.t₂) + r • v₂ := by
        simp only [q]; ring
      rw [hdiff, mul_add, Complex.add_im, mul_smul_comm, Complex.real_smul,
        Complex.im_ofReal_mul, him_zero, mul_zero, add_zero]
    have hq_re : (conj v₂ * (q r - D.α.gamma D.t₂)).re = gRe s₀ + r * ‖v₂‖ ^ 2 := by
      have hdiff : q r - D.α.gamma D.t₂ = (D.π₂.gamma s₀ - D.α.gamma D.t₂) + r • v₂ := by
        simp only [q]; ring
      rw [hdiff, mul_add, Complex.add_re, mul_smul_comm, Complex.real_smul,
        Complex.re_ofReal_mul, hnorm_sq]
    rcases hmem with ((hπ₁ | hα) | hπ₂) | hcirc
    · exact hq_not_Rest (Or.inl (Or.inr hπ₁))
    · obtain ⟨t, ht, hte⟩ := hα
      by_cases htε : D.t₂ - ε ≤ t
      · rcases eq_or_lt_of_le ht.2 with rfl | htlt
        · rw [← hte] at hq_im; simp only [sub_self, mul_zero, Complex.zero_im] at hq_im
          linarith
        · have ⟨hc_re, hc_im⟩ := hα_cone_left t ⟨htε, htlt⟩
          rw [hte] at hc_re hc_im
          have h1 := (hg_cone s₀ ⟨hs₀_pos, hs₀_lt_η.le⟩).1
          have h2 := (abs_lt.mp (hg_cone s₀ ⟨hs₀_pos, hs₀_lt_η.le⟩).2).1
          have hre_gt : (1 / 4 : ℝ) * gIm s₀ < gRe s₀ := by linarith only [h1, h2]
          rw [hq_re] at hc_re
          rw [hq_im, abs_of_neg hgIm_s₀_neg] at hc_im
          have hpos : 0 < r * ‖v₂‖ ^ 2 := mul_pos hr.1 (sq_pos_of_pos hv2_pos)
          linarith only [hc_re, hc_im, hre_gt, hgIm_s₀_neg, hpos]
      · exact hq_not_Rest (Or.inl (Or.inl (Or.inr ⟨t, ⟨ht.1, le_of_not_ge htε⟩, hte⟩)))
    · rw [PlanarCurve.toSet_eq] at hπ₂
      obtain ⟨s, hs, hse⟩ := hπ₂
      by_cases hsη : s ≤ η
      · have hgIm_eq : gIm s = gIm s₀ := by dsimp only [gIm]; rw [hse]; exact hq_im
        have hs_eq : s = s₀ := hgIm_anti.injOn ⟨hs.1, hsη⟩ ⟨hs₀_pos.le, hs₀_lt_η.le⟩ hgIm_eq
        rw [hs_eq] at hse
        have hzero : r • v₂ = 0 := by
          have := congrArg (· - D.π₂.gamma s₀) hse; simpa [q] using this.symm
        exact (smul_ne_zero hr.1.ne' hv₂) hzero
      · exact hq_not_Rest (Or.inl (Or.inl (Or.inl ⟨s, ⟨le_of_not_ge hsη, hs.2⟩, hse⟩)))
    · exact hq_not_Rest (Or.inr hcirc)
  have hq_start_out : ∀ᶠ r : ℝ in 𝓝[>] 0, q r ∉ TauCeti.filledHull D.rightTrace := by
    have h2s₀ : 2 + s₀ ∈ Set.Ioo (0 : ℝ) 4 := ⟨by linarith [hs₀_pos], by linarith [hs₀_lt_η, hη_le]⟩
    have hval : D.rightLoop (2 + s₀) = D.π₂.gamma s₀ := by
      rw [D.rightLoop_eq, arcLoop_of_le (by linarith [hs₀_lt_η, hη_le]),
        D.crosscut_apply_last ⟨by linarith [hs₀_pos], by linarith [hs₀_lt_η, hη_le]⟩]
      ring_nf
    have hder : HasDerivAt D.rightLoop (f' s₀) (2 + s₀) := by
      have hev : D.rightLoop =ᶠ[𝓝 (2 + s₀)] fun u ↦ D.π₂.gamma (u - 2) := by
        filter_upwards [Ioo_mem_nhds (by linarith [hs₀_pos] : (2 : ℝ) < 2 + s₀)
          (by linarith [hs₀_lt_η, hη_le] : 2 + s₀ < 3)] with u hu
        rw [D.rightLoop_eq, arcLoop_of_le (by linarith [hu.2]), D.crosscut_apply_last ⟨hu.1.le,
          hu.2.le⟩]
      have hlin : HasDerivAt (fun u : ℝ ↦ u - 2) (1 : ℝ) (2 + s₀) :=
        (hasDerivAt_id (2 + s₀)).sub_const 2
      have hπd : HasDerivAt D.π₂.gamma (f' s₀) (2 + s₀ - 2) := by
        simpa using hπ₂_d s₀ ⟨hs₀_pos, by linarith [hs₀_lt_η, hη_le]⟩
      simpa [Function.comp_def, one_smul] using (hπd.scomp (2 + s₀) hlin).congr_of_eventuallyEq hev
    have hqd : HasDerivWithinAt q v₂ (Set.Ici 0) 0 := by
      have h2 : HasDerivAt (fun r : ℝ ↦ r • v₂) v₂ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v₂
      have h3 := (hasDerivAt_const (0 : ℝ) (D.π₂.gamma s₀)).add h2
      rw [zero_add] at h3; exact h3.hasDerivWithinAt
    have hsign : (jordanSign D.rightLoop 0 4 : ℝ) * (conj (f' s₀) * v₂).im < 0 := by
      rw [D.jordanSign_rightLoop]
      have him_eq : (conj (f' s₀) * v₂).im = -(conj v₂ * f' s₀).im := by
        rw [← Complex.conj_im (conj v₂ * f' s₀), map_mul, Complex.conj_conj, mul_comm]
      rw [him_eq]
      have h1 := (hf'_on_η s₀ ⟨hs₀_pos.le, hs₀_lt_η.le⟩).1
      have hpos : 0 < (c₂ / 2) * ‖v₂‖ ^ 2 := by positivity
      push_cast; linarith only [h1, hpos]
    exact D.ac_rightLoop.eventually_notMem_filledHull_of_hasDerivAt D.rightLoop_closed
      D.injOn_rightLoop h2s₀ hder (by simp [q, hval]) hqd hsign
  have hev_r₁ : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Set.Ioo (0 : ℝ) (3 * d) ∧
      q r ∉ TauCeti.filledHull D.rightTrace :=
    Filter.inter_mem (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 3 * d)) hq_start_out
  obtain ⟨r₁, ⟨hr₁_p, hr₁_lt⟩, hr₁_out⟩ := hev_r₁.exists
  have hq3d_out : q (3 * d) ∉ TauCeti.filledHull D.rightTrace := by
    have hcont_q : ContinuousOn q (Set.Ioc 0 (3 * d)) := by
      change ContinuousOn (fun r : ℝ ↦ D.π₂.gamma s₀ + r • v₂) _; fun_prop
    have hq_sub : q '' Set.Ioc 0 (3 * d) ⊆ D.rightTraceᶜ :=
      fun _ ⟨r, hr, heq⟩ ↦ heq ▸ hq_disj r hr
    have hconn := (isPreconnected_Ioc.image q hcont_q).subset_connectedComponentIn
      ⟨r₁, ⟨hr₁_p, hr₁_lt.le⟩, rfl⟩ hq_sub ⟨3 * d, ⟨by positivity, le_rfl⟩, rfl⟩
    exact mt (mem_filledHull_iff_of_mem_connectedComponentIn hconn).mp hr₁_out
  let W : Set ℂ := {z ∈ Metric.ball (D.α.gamma D.t₂) ρ |
    (conj (-v₂) * (z - D.α.gamma D.t₂)).re < -(1 / 2 : ℝ) * ‖-v₂‖ * ‖z - D.α.gamma D.t₂‖}
  have hW_disj : W ⊆ D.rightTraceᶜ := by
    intro z hz hmem
    have hz_not_Rest : z ∉ Rest := hρ_sub hz.1
    rw [D.rightTrace_eq, D.image_crosscut] at hmem
    have hz_pos_re : (1 / 2 : ℝ) * ‖v₂‖ * ‖z - D.α.gamma D.t₂‖ <
        (conj v₂ * (z - D.α.gamma D.t₂)).re := by
      have h2 := hz.2; rw [map_neg, neg_mul, Complex.neg_re, norm_neg] at h2; linarith
    rcases hmem with ((hπ₁ | hα) | hπ₂) | hcirc
    · exact hz_not_Rest (Or.inl (Or.inr hπ₁))
    · obtain ⟨t, ht, rfl⟩ := hα
      by_cases htε : D.t₂ - ε ≤ t
      · rcases eq_or_lt_of_le ht.2 with rfl | htlt
        · simp at hz_pos_re
        · have hneg_re := (hα_cone_left t ⟨htε, htlt⟩).1
          linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 * ‖v₂‖)
            (norm_nonneg (D.α.gamma t - D.α.gamma D.t₂))]
      · exact hz_not_Rest (Or.inl (Or.inl (Or.inr ⟨t, ⟨ht.1, le_of_not_ge htε⟩, rfl⟩)))
    · rw [PlanarCurve.toSet_eq] at hπ₂
      obtain ⟨s, hs, rfl⟩ := hπ₂
      by_cases hsη : s ≤ η
      · rcases eq_or_lt_of_le hs.1 with rfl | hspos
        · simp [D.hπ₂_0] at hz_pos_re
        · have ⟨hgi, hgr⟩ := hg_cone s ⟨hspos, hsη⟩
          have hgi_neg : gIm s < 0 := by
            have : 0 < (c₂ / 2) * ‖v₂‖ ^ 2 * s := by positivity
            linarith
          have hnorm_ge : -gIm s ≤ ‖v₂‖ * ‖D.π₂.gamma s - D.α.gamma D.t₂‖ := by
            have := Complex.abs_im_le_norm (conj v₂ * (D.π₂.gamma s - D.α.gamma D.t₂))
            rw [norm_mul, Complex.norm_conj, abs_of_neg hgi_neg] at this; exact this
          have hre_lt : gRe s < -(1 / 4 : ℝ) * gIm s := by
            have := (abs_lt.mp hgr).2; linarith only [this, hgi]
          have hz2 : (1 / 2 : ℝ) * ‖v₂‖ * ‖D.π₂.gamma s - D.α.gamma D.t₂‖ < gRe s := hz_pos_re
          linarith only [hnorm_ge, hre_lt, hz2, hgi_neg]
      · exact hz_not_Rest (Or.inl (Or.inl (Or.inl ⟨s, ⟨le_of_not_ge hsη, hs.2⟩, rfl⟩)))
    · exact hz_not_Rest (Or.inr hcirc)
  have hq3d_W : q (3 * d) ∈ W := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : q (3 * d) - D.α.gamma D.t₂ =
          (D.π₂.gamma s₀ - D.α.gamma D.t₂) + (3 * d) • v₂ := by simp only [q]; ring
      rw [hdiff]
      calc ‖(D.π₂.gamma s₀ - D.α.gamma D.t₂) + (3 * d) • v₂‖
          ≤ ‖D.π₂.gamma s₀ - D.α.gamma D.t₂‖ + ‖(3 * d) • v₂‖ := norm_add_le _ _
        _ = ‖D.π₂.gamma s₀ - D.α.gamma D.t₂‖ + 3 * d * ‖v₂‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ < ρ := by linarith
    · have hdiff : q (3 * d) - D.α.gamma D.t₂ =
          (D.π₂.gamma s₀ - D.α.gamma D.t₂) + (3 * d) • v₂ := by simp only [q]; ring
      have hre : (conj v₂ * (q (3 * d) - D.α.gamma D.t₂)).re = gRe s₀ + 3 * d * ‖v₂‖ ^ 2 := by
        rw [hdiff, mul_add, Complex.add_re, mul_smul_comm, Complex.real_smul,
          Complex.re_ofReal_mul, hnorm_sq]
      have him : (conj v₂ * (q (3 * d) - D.α.gamma D.t₂)).im = gIm s₀ := by
        rw [hdiff, mul_add, Complex.add_im, mul_smul_comm, Complex.real_smul,
          Complex.im_ofReal_mul, him_zero, mul_zero, add_zero]
      have hd_eq : d * ‖v₂‖ ^ 2 = -gIm s₀ := div_mul_cancel₀ _ (sq_pos_of_pos hv2_pos).ne'
      have hre_lb : -(1 / 4 : ℝ) * d * ‖v₂‖ ^ 2 < gRe s₀ := by
        have h1 := (hg_cone s₀ ⟨hs₀_pos, hs₀_lt_η.le⟩).1
        have h2 := (abs_lt.mp (hg_cone s₀ ⟨hs₀_pos, hs₀_lt_η.le⟩).2).1
        linarith only [h1, h2, hd_eq]
      have hre_pos : (11 / 4 : ℝ) * d * ‖v₂‖ ^ 2 < (conj v₂ * (q (3 * d) - D.α.gamma D.t₂)).re := by
        linarith only [hre, hre_lb]
      have hnorm_sq_eq : (‖v₂‖ * ‖q (3 * d) - D.α.gamma D.t₂‖) ^ 2 =
          (conj v₂ * (q (3 * d) - D.α.gamma D.t₂)).re ^ 2 +
          (conj v₂ * (q (3 * d) - D.α.gamma D.t₂)).im ^ 2 := by
        rw [← Complex.norm_conj v₂, ← norm_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      rw [him] at hnorm_sq_eq
      have hdv_pos : 0 < d * ‖v₂‖ ^ 2 := by positivity
      have hre_sq : ((1 / 2 : ℝ) * (‖v₂‖ * ‖q (3 * d) - D.α.gamma D.t₂‖)) ^ 2 <
          (conj v₂ * (q (3 * d) - D.α.gamma D.t₂)).re ^ 2 := by
        nlinarith only [hnorm_sq_eq, hd_eq, hre_pos, hdv_pos]
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * (‖v₂‖ * ‖q (3 * d) - D.α.gamma D.t₂‖) := by positivity
      have hpos_r : 0 < (conj v₂ * (q (3 * d) - D.α.gamma D.t₂)).re := by
        linarith only [hre_pos, hdv_pos]
      rw [map_neg, neg_mul, Complex.neg_re, norm_neg]
      have hlt := (sq_lt_sq₀ hnonneg hpos_r.le).mp hre_sq
      linarith only [hlt]
  have hα_cont : ContinuousOn D.α.gamma (Set.Icc (0 : ℝ) 1) := by
    have h := D.α.ac.continuousOn; rwa [Set.uIcc_of_le (zero_le_one' ℝ)] at h
  obtain ⟨r₁', hr₁'_pos, hr₁'_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hα_cont D.t₂ ⟨(D.ht₁_pos.trans D.ht₁₂).le, D.ht₂_lt.le⟩ (Metric.ball_mem_nhds _ hρ_pos))
  let δ' : ℝ := min (r₁' / 2) (ε / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hr₁'_pos) (half_pos hε_pos)
  let t_near : ℝ := D.t₂ + δ'
  have ht_near_mem : t_near ∈ Set.Ioc D.t₂ (D.t₂ + ε) :=
    ⟨by linarith, by linarith [min_le_right (r₁' / 2) (ε / 2)]⟩
  have ht_near_ioc : t_near ∈ Set.Ioc D.t₂ (1 : ℝ) :=
    ⟨ht_near_mem.1, by
      linarith [ht_near_mem.2, hε_le, min_le_left ((1 - D.t₂) / 2) ((D.t₂ - D.t₁) / 2)]⟩
  have ht_near_W : D.α.gamma t_near ∈ W := by
    refine ⟨hr₁'_sub ⟨?_, ⟨(D.ht₁_pos.trans D.ht₁₂).le.trans ht_near_ioc.1.le, ht_near_ioc.2⟩⟩,
      hα_cone_right t_near ht_near_mem⟩
    rw [Metric.mem_ball, Real.dist_eq, show t_near - D.t₂ = δ' by ring, abs_of_pos hδ'_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁'_pos)
  have ht_near_out : D.α.gamma t_near ∉ TauCeti.filledHull D.rightTrace := by
    have hconn := (isPreconnected_westCone (D.α.gamma D.t₂) (-v₂) ρ).subset_connectedComponentIn
      hq3d_W hW_disj ht_near_W
    exact mt (mem_filledHull_iff_of_mem_connectedComponentIn hconn).mp hq3d_out
  have hsuff_disj : D.α.gamma '' Set.Ioc D.t₂ (1 : ℝ) ⊆ D.rightTraceᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hmem
    rw [D.rightTrace_eq, D.image_crosscut] at hmem
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨(D.ht₁_pos.trans D.ht₁₂).le.trans ht.1.le, ht.2⟩
    rcases hmem with ((hπ₁ | hα) | hπ₂) | hcirc
    · have hzeq := D.hπ₁_inter ⟨hπ₁, D.α.toSet_eq ▸ ⟨t, ht_icc, rfl⟩⟩
      have := D.α.inj ht_icc ⟨D.ht₁_pos.le, (D.ht₁₂.trans D.ht₂_lt).le⟩ hzeq
      linarith [ht.1, D.ht₁₂]
    · obtain ⟨t', ht', heq⟩ := hα
      have := D.α.inj ⟨D.ht₁_pos.le.trans ht'.1, ht'.2.trans D.ht₂_lt.le⟩ ht_icc heq
      linarith [ht.1, ht'.2]
    · have hzeq := D.hπ₂_inter ⟨hπ₂, D.α.toSet_eq ▸ ⟨t, ht_icc, rfl⟩⟩
      have := D.α.inj ht_icc ⟨(D.ht₁_pos.trans D.ht₁₂).le, D.ht₂_lt.le⟩ hzeq
      linarith [ht.1]
    · obtain ⟨θ, -, heq⟩ := hcirc
      exact circleMap_notMem_ball 0 D.R θ (heq ▸ D.hα_ball (D.α.toSet_eq ▸ ⟨t, ht_icc, rfl⟩))
  have hsuff_conn : IsPreconnected (D.α.gamma '' Set.Ioc D.t₂ (1 : ℝ)) :=
    isPreconnected_Ioc.image D.α.gamma
      (hα_cont.mono (Set.Ioc_subset_Icc_self.trans
        (Set.Icc_subset_Icc (D.ht₁_pos.trans D.ht₁₂).le le_rfl)))
  intro t ht
  have hconn := hsuff_conn.subset_connectedComponentIn ⟨t_near, ht_near_ioc, rfl⟩ hsuff_disj
    ⟨t, ht, rfl⟩
  exact mt (mem_filledHull_iff_of_mem_connectedComponentIn hconn).mp ht_near_out

/-- **Self-curve exclusion**: under smooth right-normal initial tips for `π₁` and `π₂`, the entire
curve `α` is disjoint from `D.rightPocket`, and both `[0, t₁)` and `(t₂, 1]` stay strictly outside
`TauCeti.filledHull D.rightTrace`. -/
theorem self_curve_disjoint_rightPocket (D : CrosscutData)
    {v₁ v₂ : ℂ} (hv₁ : v₁ ≠ 0) (hd₁ : HasDerivAt D.α.gamma v₁ D.t₁)
    (hv₂ : v₂ ≠ 0) (hd₂ : HasDerivAt D.α.gamma v₂ D.t₂)
    {f₁' f₂' : ℝ → ℂ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hf₁_cont : ContinuousWithinAt f₁' (Set.Icc (0 : ℝ) (1 / 2)) 0)
    (hπ₁_d : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt D.π₁.gamma (f₁' s) s)
    (hf₁0 : f₁' 0 = -(c₁ • (Complex.I * v₁)))
    (hf₂_cont : ContinuousWithinAt f₂' (Set.Icc (0 : ℝ) (1 / 2)) 0)
    (hπ₂_d : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt D.π₂.gamma (f₂' s) s)
    (hf₂0 : f₂' 0 = -(c₂ • (Complex.I * v₂))) :
    (∀ t ∈ Set.Ico (0 : ℝ) D.t₁, D.α.gamma t ∉ TauCeti.filledHull D.rightTrace) ∧
    (∀ t ∈ Set.Ioc D.t₂ (1 : ℝ), D.α.gamma t ∉ TauCeti.filledHull D.rightTrace) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, D.α.gamma t ∉ D.rightPocket) := by
  have h1 := D.self_curve_prefix_notMem_filledHull hv₁ hd₁ hc₁ hf₁_cont hπ₁_d hf₁0
  have h2 := D.self_curve_suffix_notMem_filledHull hv₂ hd₂ hc₂ hf₂_cont hπ₂_d hf₂0
  refine ⟨h1, h2, fun t ht hmem ↦ ?_⟩
  by_cases hlt : t < D.t₁
  · exact h1 t ⟨ht.1, hlt⟩ hmem.1
  · by_cases hgt : D.t₂ < t
    · exact h2 t ⟨hgt, ht.2⟩ hmem.1
    · push Not at hlt hgt
      apply hmem.2
      rw [D.rightTrace_eq, D.image_crosscut]
      exact Or.inl (Or.inl (Or.inr ⟨t, ⟨hlt, hgt⟩, rfl⟩))

end CrosscutData

end DiskCrosscutPocket

end Papers.arxiv_2402_17322
