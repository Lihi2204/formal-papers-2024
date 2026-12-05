module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergő Nemes, "Asymptotic expansions for the
   generalised trigonometric integral and its zeros", arXiv:2412.19174,
   https://arxiv.org/abs/2412.19174, DOI: https://doi.org/10.1016/j.jmaa.2025.129463. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Papers.arxiv_2412_19174.PhaseBasic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Compact
import Papers.arxiv_2412_19174.PhaseAsymptotics
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.Analysis.Complex.Conformal.ArgumentPrinciple
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Winding.LocallyConstant
import TauCeti.Analysis.Contour.Winding.Number.Basic
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.Contour.Winding.StarConvex
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Injectivity of `Φ(a, z)` (Lemma 4.1), Analytic Inverse `X(a, w)`, and Lemma 4.2(iii)

This module formalizes Section 4 (`paper.tex:219, 474-538, 548`) of Gergő Nemes, *Asymptotic
expansions for the generalised trigonometric integral and its zeros*, `arXiv:2412.19174`, under
standard Lean axioms.

## Main declarations

- `imagAxisIm`, `imagAxisRe`, `imagAxisImEquiv`, `boundaryCurveRe`: graph parametrization of the
  boundary curve `𝒢_a = {Φ(a, i * t) | t ∈ ℝ}` in the open left half-plane (`paper.tex:477-495`).
- `injOn_shiftedPhase_re_pos`, `existsUnique_shiftedPhase_eq_of_mem`,
  `image_shiftedPhase_re_pos_eq`, `re_nonneg_subset_image_shiftedPhase`,
  `isOpen_image_shiftedPhase_re_pos`, `isSimplyConnected_image_shiftedPhase_re_pos`: Lemma 4.1
  (`\label{lemma3}`, `paper.tex:474-520`), proved via Rouché's theorem, the argument principle on
  exhausting rectangles, winding numbers, and the open mapping theorem.
- `inversePhase`, `differentiableOn_inversePhase_image`,
  `differentiableOn_inversePhase_re_nonneg`, `analyticOnNhd_inversePhase_re_nonneg`,
  `continuousOn_inversePhase_re_nonneg`, `hasDerivAt_inversePhase`, `shiftedPhase_inversePhase`,
  `inversePhase_shiftedPhase`, `re_inversePhase_pos`, `re_inversePhase_imaginary_axis_pos`
  (Lemma 4.2(iii)), `inversePhase_conj`, `inversePhase_im_eq_zero`,
  `strictMonoOn_inversePhase_Ioi`, `tendsto_inversePhase_Ioi`: the holomorphic inverse `X(a, w)`
  on the image domain containing `{w | 0 ≤ w.re}` (`paper.tex:219, 529-538, 548`).
-/

public section

namespace Papers.arxiv_2412_19174

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval Real

/-! ### 1. Boundary curve `𝒢_a` graph parametrization -/

section BoundaryCurve

/-- Imaginary part `t ↦ Im Φ(a, t * i)` along the imaginary axis (`paper.tex:477-491`). -/
noncomputable def imagAxisIm (a t : ℝ) : ℝ :=
  (shiftedPhase a ((t : ℂ) * Complex.I)).im

/-- Unfolding lemma for `imagAxisIm`. -/
theorem imagAxisIm_def (a t : ℝ) :
    imagAxisIm a t = (shiftedPhase a ((t : ℂ) * Complex.I)).im := by
  with_unfolding_all rfl

/-- Real part `t ↦ Re Φ(a, t * i)` along the imaginary axis (`paper.tex:487-494`). -/
noncomputable def imagAxisRe (a t : ℝ) : ℝ :=
  (shiftedPhase a ((t : ℂ) * Complex.I)).re

/-- Unfolding lemma for `imagAxisRe`. -/
theorem imagAxisRe_def (a t : ℝ) :
    imagAxisRe a t = (shiftedPhase a ((t : ℂ) * Complex.I)).re := by
  with_unfolding_all rfl

/-- At `t = 0`, `imagAxisIm a 0 = 0`. -/
@[simp] theorem imagAxisIm_zero (a : ℝ) : imagAxisIm a 0 = 0 := by
  rw [imagAxisIm_def, Complex.ofReal_zero, zero_mul, shiftedPhase_zero_right]
  simp

/-- At `t = 0`, `imagAxisRe a 0 = π / 4 * (a + |a| - 2)`. -/
@[simp] theorem imagAxisRe_zero (a : ℝ) :
    imagAxisRe a 0 = Real.pi / 4 * (a + |a| - 2) := by
  rw [imagAxisRe_def, Complex.ofReal_zero, zero_mul, shiftedPhase_zero_right]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.div_ofNat_re]
  ring

private lemma arg_ofReal_mul_I_ne_pi (t : ℝ) : ((t : ℂ) * Complex.I).arg ≠ Real.pi := fun h ↦ by
  have hlt := (Complex.arg_eq_pi_iff.mp h).1
  simp at hlt

/-- Oddness of `imagAxisIm a` for `a < 1` (`paper.tex:489`). -/
theorem imagAxisIm_neg {a : ℝ} (ha : a < 1) (t : ℝ) : imagAxisIm a (-t) = -imagAxisIm a t := by
  rw [imagAxisIm_def, imagAxisIm_def]
  have hconj : starRingEnd ℂ ((t : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I := by simp
  rw [← hconj, shiftedPhase_conj ha (arg_ofReal_mul_I_ne_pi t), Complex.conj_im]

/-- Evenness of `imagAxisRe a` for `a < 1` (`paper.tex:489`). -/
theorem imagAxisRe_neg {a : ℝ} (ha : a < 1) (t : ℝ) : imagAxisRe a (-t) = imagAxisRe a t := by
  rw [imagAxisRe_def, imagAxisRe_def]
  have hconj : starRingEnd ℂ ((t : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I := by simp
  rw [← hconj, shiftedPhase_conj ha (arg_ofReal_mul_I_ne_pi t), Complex.conj_re]

/-- Continuity of `imagAxisIm a` for `a < 1`. -/
theorem continuous_imagAxisIm {a : ℝ} (ha : a < 1) : Continuous (imagAxisIm a) := by
  rw [show imagAxisIm a = fun t : ℝ ↦ (shiftedPhase a ((t : ℂ) * Complex.I)).im from
    funext (imagAxisIm_def a)]
  exact Complex.continuous_im.comp ((continuousOn_shiftedPhase_re_nonneg ha).comp_continuous
    (Complex.continuous_ofReal.mul continuous_const) fun t ↦ by simp)

/-- Continuity of `imagAxisRe a` for `a < 1`. -/
theorem continuous_imagAxisRe {a : ℝ} (ha : a < 1) : Continuous (imagAxisRe a) := by
  rw [show imagAxisRe a = fun t : ℝ ↦ (shiftedPhase a ((t : ℂ) * Complex.I)).re from
    funext (imagAxisRe_def a)]
  exact Complex.continuous_re.comp ((continuousOn_shiftedPhase_re_nonneg ha).comp_continuous
    (Complex.continuous_ofReal.mul continuous_const) fun t ↦ by simp)

/-- Strict monotonicity of `imagAxisIm a` on all of `ℝ` for `a < 1` (`paper.tex:487-491`). -/
theorem strictMono_imagAxisIm {a : ℝ} (ha : a < 1) : StrictMono (imagAxisIm a) := by
  have hIci : StrictMonoOn (imagAxisIm a) (Ici 0) := by
    intro x hx y hy hxy
    simpa only [imagAxisIm_def, mul_comm _ Complex.I] using
      strictMonoOn_im_shiftedPhase_imaginary_axis ha hx hy hxy
  intro s t hst
  rcases le_total 0 s with hs | hs
  · exact hIci hs (hs.trans hst.le) hst
  · rcases le_total t 0 with ht | ht
    · have h1 := hIci (neg_nonneg.mpr ht) (neg_nonneg.mpr hs) (neg_lt_neg hst)
      rw [imagAxisIm_neg ha, imagAxisIm_neg ha] at h1
      linarith
    · rcases eq_or_lt_of_le hs with rfl | hs_lt
      · exact hIci le_rfl ht hst
      · have hneg : imagAxisIm a s < 0 := by
          have h1 := hIci le_rfl (neg_nonneg.mpr hs_lt.le) (neg_pos.mpr hs_lt)
          rw [imagAxisIm_zero, imagAxisIm_neg ha] at h1
          linarith
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · simpa [imagAxisIm_zero] using hneg
        · have hpos : 0 < imagAxisIm a t := by
            simpa [imagAxisIm_zero] using hIci le_rfl ht_pos.le ht_pos
          exact hneg.trans hpos

/-- Uniform boundedness `‖Φ(a, z) - z‖ ≤ B` on the closed right half-plane `0 ≤ z.re` for
`a < 1`. -/
theorem exists_bound_shiftedPhase_sub_id {a : ℝ} (ha : a < 1) :
    ∃ B > 0, ∀ z : ℂ, 0 ≤ z.re → ‖shiftedPhase a z - z‖ ≤ B := by
  obtain ⟨C, hC_pos, R₀, hR₀_pos, hbd⟩ := shiftedPhase_sub_id_bound ha
  let K : Set ℂ := Metric.closedBall 0 R₀ ∩ {z : ℂ | 0 ≤ z.re}
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R₀).inter_right
      (isClosed_le continuous_const Complex.continuous_re)
  have hcont : ContinuousOn (fun z : ℂ ↦ ‖shiftedPhase a z - z‖) K :=
    ((continuousOn_shiftedPhase_re_nonneg ha).sub continuousOn_id).mono Set.inter_subset_right
      |>.norm
  obtain ⟨B₁, hB₁⟩ := hK_compact.bddAbove_image hcont
  refine ⟨max 1 (max B₁ (C / R₀)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz_re ↦ ?_⟩
  rcases le_or_gt R₀ ‖z‖ with hge | hlt
  · exact ((hbd z hz_re hge).trans (div_le_div_of_nonneg_left hC_pos.le hR₀_pos hge)).trans
      ((le_max_right B₁ _).trans (le_max_right 1 _))
  · have hzK : z ∈ K := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hlt.le, hz_re⟩
    exact (hB₁ ⟨z, hzK, rfl⟩).trans ((le_max_left B₁ _).trans (le_max_right 1 _))

/-- `imagAxisIm a t → +∞` as `t → +∞` for `a < 1`. -/
theorem tendsto_imagAxisIm_atTop {a : ℝ} (ha : a < 1) :
    Tendsto (imagAxisIm a) atTop atTop := by
  obtain ⟨B, _, hB⟩ := exists_bound_shiftedPhase_sub_id ha
  refine tendsto_atTop_mono (fun t : ℝ ↦ ?_) (tendsto_atTop_add_const_right atTop (-B) tendsto_id)
  have h1 := hB ((t : ℂ) * Complex.I) (by simp)
  have h2 : |imagAxisIm a t - t| ≤ B := by
    rw [imagAxisIm_def]
    have him : (shiftedPhase a ((t : ℂ) * Complex.I) - (t : ℂ) * Complex.I).im =
        (shiftedPhase a ((t : ℂ) * Complex.I)).im - t := by simp
    rw [← him]
    exact (Complex.abs_im_le_norm _).trans h1
  dsimp only [id_eq]
  linarith [(abs_le.mp h2).1]

/-- `imagAxisIm a t → -∞` as `t → -∞` for `a < 1`. -/
theorem tendsto_imagAxisIm_atBot {a : ℝ} (ha : a < 1) :
    Tendsto (imagAxisIm a) atBot atBot := by
  have h :=
    tendsto_neg_atTop_atBot.comp ((tendsto_imagAxisIm_atTop ha).comp tendsto_neg_atBot_atTop)
  exact h.congr fun t ↦ by simp [Function.comp_def, imagAxisIm_neg ha]

/-- Surjectivity of `imagAxisIm a` for `a < 1`. -/
theorem surjective_imagAxisIm {a : ℝ} (ha : a < 1) : Function.Surjective (imagAxisIm a) :=
  (continuous_imagAxisIm ha).surjective (tendsto_imagAxisIm_atTop ha) (tendsto_imagAxisIm_atBot ha)

/-- Order-preserving homeomorphism `t ↦ Im Φ(a, t * i)` of `ℝ` onto `ℝ` for `a < 1`. -/
noncomputable def imagAxisImEquiv (a : ℝ) (ha : a < 1) : ℝ ≃ₜ ℝ :=
  ((strictMono_imagAxisIm ha).orderIsoOfSurjective (imagAxisIm a)
    (surjective_imagAxisIm ha)).toHomeomorph

/-- Forward evaluation of `imagAxisImEquiv`. -/
@[simp] theorem imagAxisImEquiv_apply (a : ℝ) (ha : a < 1) (t : ℝ) :
    imagAxisImEquiv a ha t = imagAxisIm a t := by
  with_unfolding_all rfl

/-- Graph coordinate `v ↦ Re Φ(a, i * t(v))` of the boundary curve `𝒢_a` (`paper.tex:491-495`). -/
noncomputable def boundaryCurveRe (a : ℝ) (ha : a < 1) (v : ℝ) : ℝ :=
  imagAxisRe a ((imagAxisImEquiv a ha).symm v)

/-- Unfolding lemma for `boundaryCurveRe`. -/
theorem boundaryCurveRe_def (a : ℝ) (ha : a < 1) (v : ℝ) :
    boundaryCurveRe a ha v = imagAxisRe a ((imagAxisImEquiv a ha).symm v) := by
  with_unfolding_all rfl

/-- Continuity of `boundaryCurveRe a ha`. -/
theorem continuous_boundaryCurveRe {a : ℝ} (ha : a < 1) : Continuous (boundaryCurveRe a ha) := by
  rw [show boundaryCurveRe a ha = fun v ↦ imagAxisRe a ((imagAxisImEquiv a ha).symm v) from
    funext (boundaryCurveRe_def a ha)]
  exact (continuous_imagAxisRe ha).comp (imagAxisImEquiv a ha).symm.continuous

/-- Evaluation of `boundaryCurveRe a ha` at `imagAxisIm a t`. -/
@[simp] theorem boundaryCurveRe_imagAxisIm {a : ℝ} (ha : a < 1) (t : ℝ) :
    boundaryCurveRe a ha (imagAxisIm a t) = imagAxisRe a t := by
  rw [boundaryCurveRe_def, ← imagAxisImEquiv_apply a ha t, Homeomorph.symm_apply_apply]

/-- Value of `boundaryCurveRe a ha` at `v = 0` (`paper.tex:493`). -/
@[simp] theorem boundaryCurveRe_zero {a : ℝ} (ha : a < 1) :
    boundaryCurveRe a ha 0 = Real.pi / 4 * (a + |a| - 2) := by
  rw [← imagAxisIm_zero a, boundaryCurveRe_imagAxisIm ha, imagAxisRe_zero]

/-- Evenness of `boundaryCurveRe a ha` (`paper.tex:491`). -/
theorem boundaryCurveRe_neg {a : ℝ} (ha : a < 1) (v : ℝ) :
    boundaryCurveRe a ha (-v) = boundaryCurveRe a ha v := by
  obtain ⟨t, rfl⟩ := surjective_imagAxisIm ha v
  rw [← imagAxisIm_neg ha, boundaryCurveRe_imagAxisIm ha, boundaryCurveRe_imagAxisIm ha,
    imagAxisRe_neg ha]

/-- The entire boundary curve `𝒢_a` lies strictly in the open left half-plane (`paper.tex:491`). -/
theorem boundaryCurveRe_lt_zero {a : ℝ} (ha : a < 1) (v : ℝ) : boundaryCurveRe a ha v < 0 := by
  obtain ⟨t, rfl⟩ := surjective_imagAxisIm ha v
  rw [boundaryCurveRe_imagAxisIm ha]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [← neg_neg t, imagAxisRe_neg ha, imagAxisRe_def, mul_comm _ Complex.I]
    exact (re_shiftedPhase_imaginary_axis_mem_Ioo ha (neg_pos.mpr ht)).2
  · rw [imagAxisRe_zero]
    have h2 : a + |a| < 2 := by
      rcases le_or_gt a 0 with ha0 | ha0
      · rw [abs_of_nonpos ha0, add_neg_cancel]; exact two_pos
      · rw [abs_of_pos ha0]; linarith
    nlinarith [Real.pi_pos]
  · rw [imagAxisRe_def, mul_comm _ Complex.I]
    exact (re_shiftedPhase_imaginary_axis_mem_Ioo ha ht).2

end BoundaryCurve

/-! ### 2. Lemma 4.1 via Rouché's theorem, argument principle, and open mapping -/

section Lemma41

private lemma isOpen_re_pos : IsOpen {z : ℂ | 0 < z.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma convex_re_pos : Convex ℝ {z : ℂ | 0 < z.re} := by
  intro x hx y hy a b ha hb hab
  have hx' : 0 < x.re := hx
  have hy' : 0 < y.re := hy
  change 0 < (a • x + b • y).re
  have h1 : (0 : ℝ) < a * x.re + b * y.re := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, zero_add, one_mul]; exact hy'
    · nlinarith
  simpa [Complex.add_re, Complex.real_smul] using h1

private lemma analyticOnNhd_shiftedPhase_re_pos {a : ℝ} (ha : a < 1) :
    AnalyticOnNhd ℂ (shiftedPhase a) {z : ℂ | 0 < z.re} :=
  (differentiableOn_shiftedPhase_re_pos ha).analyticOnNhd isOpen_re_pos

private lemma contDiffOn_real_shiftedPhase_re_pos {a : ℝ} (ha : a < 1) :
    ContDiffOn ℝ 1 (shiftedPhase a) {z : ℂ | 0 < z.re} :=
  ((analyticOnNhd_shiftedPhase_re_pos ha).contDiffOn (n := 1)
    isOpen_re_pos.uniqueDiffOn).restrict_scalars ℝ

private lemma not_eventuallyEq_shiftedPhase_const {a : ℝ} (ha : a < 1) {z₀ : ℂ} (hz₀ : 0 < z₀.re)
    (w₀ : ℂ) : ¬ ∀ᶠ z in 𝓝 z₀, shiftedPhase a z = w₀ := by
  intro hev
  obtain ⟨B, _, hB⟩ := exists_bound_shiftedPhase_sub_id ha
  have heq : EqOn (shiftedPhase a) (fun _ ↦ w₀) {z : ℂ | 0 < z.re} :=
    (analyticOnNhd_shiftedPhase_re_pos ha).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const convex_re_pos.isPreconnected hz₀ hev
  set x : ℝ := max 1 (w₀.re + B + 1)
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hval : shiftedPhase a (x : ℂ) = w₀ := heq (by simpa using hx_pos)
  have hbd := hB (x : ℂ) (by simp [hx_pos.le])
  rw [hval] at hbd
  have hre : |(w₀ - (x : ℂ)).re| ≤ B := (Complex.abs_re_le_norm _).trans hbd
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  linarith [(abs_le.mp hre).1, le_max_right (1 : ℝ) (w₀.re + B + 1)]

private lemma exists_finset_zeros_in_box {a : ℝ} (ha : a < 1) {ε M : ℝ} (hε : 0 < ε) (w₀ : ℂ) :
    ∃ S : Finset ℂ, ∀ u ∈ (Ioo (ε / 2) (M + 1) ×ℂ Ioo (-(M + 1)) (M + 1)),
      shiftedPhase a u - w₀ = 0 → u ∈ S := by
  let K : Set ℂ := Icc (ε / 2) (M + 1) ×ℂ Icc (-(M + 1)) (M + 1)
  have hK_compact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : K ⊆ {z : ℂ | 0 < z.re} := fun z hz ↦ by
    change 0 < z.re
    have : ε / 2 ≤ z.re := hz.1.1
    linarith
  have hloc : ∀ z : K, ∃ V : Set ℂ, IsOpen V ∧ z.1 ∈ V ∧
      ∀ u ∈ V, shiftedPhase a u - w₀ = 0 → u = z.1 := by
    intro z
    have hana : AnalyticAt ℂ (fun u ↦ shiftedPhase a u - w₀) z.1 :=
      (analyticOnNhd_shiftedPhase_re_pos ha z.1 (hK_sub z.2)).sub analyticAt_const
    rcases hana.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · exfalso
      exact not_eventuallyEq_shiftedPhase_const ha (hK_sub z.2) w₀
        (hzero.mono fun u hu ↦ sub_eq_zero.mp hu)
    · rw [eventually_nhdsWithin_iff] at hne
      obtain ⟨V, hVU, hV_open, hzV⟩ := _root_.mem_nhds_iff.mp hne
      exact ⟨V, hV_open, hzV, fun u hu h0 ↦ by_contra fun hne' ↦ hVU hu hne' h0⟩
  choose V hV_open hzV hV_uniq using hloc
  obtain ⟨t, ht⟩ := hK_compact.elim_finite_subcover V hV_open
    (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hzV ⟨z, hz⟩⟩)
  refine ⟨t.image Subtype.val, fun u hu h0 ↦ ?_⟩
  have huK : u ∈ K := ⟨⟨hu.1.1.le, hu.1.2.le⟩, ⟨hu.2.1.le, hu.2.2.le⟩⟩
  obtain ⟨z, hzt, huVz⟩ := mem_iUnion₂.mp (ht huK)
  have huz : u = z.1 := hV_uniq z u huVz h0
  exact huz ▸ Finset.mem_image_of_mem Subtype.val hzt

private lemma analyticOrderNatAt_pos_of_shiftedPhase_eq {a : ℝ} (ha : a < 1) {z w₀ : ℂ}
    (hz : 0 < z.re) (heq : shiftedPhase a z = w₀) :
    1 ≤ analyticOrderNatAt (fun u ↦ shiftedPhase a u - w₀) z := by
  have hana : AnalyticAt ℂ (fun u ↦ shiftedPhase a u - w₀) z :=
    (analyticOnNhd_shiftedPhase_re_pos ha z hz).sub analyticAt_const
  have hne_top : analyticOrderAt (fun u ↦ shiftedPhase a u - w₀) z ≠ ⊤ := by
    rw [ne_eq, analyticOrderAt_eq_top]
    intro hzero
    exact not_eventuallyEq_shiftedPhase_const ha hz w₀ (hzero.mono fun u hu ↦ sub_eq_zero.mp hu)
  have hne_zero : analyticOrderAt (fun u ↦ shiftedPhase a u - w₀) z ≠ 0 := by
    rw [ne_eq, hana.analyticOrderAt_eq_zero]
    simp [heq]
  have hnat_ne : analyticOrderNatAt (fun u ↦ shiftedPhase a u - w₀) z ≠ 0 := by
    intro h0
    apply hne_zero
    rw [← Nat.cast_analyticOrderNatAt hne_top, h0, Nat.cast_zero]
  omega

private lemma windingNumber_sub_const {γ : ℝ → ℂ} {w₀ : ℂ} (hγ : TauCeti.IsPiecewiseC1On γ 0 4)
    (havoid : ∀ t ∈ uIcc (0 : ℝ) 4, γ t ≠ w₀) :
    TauCeti.Contour.windingNumber (fun t ↦ γ t - w₀) 0 4 0 =
      TauCeti.Contour.windingNumber γ 0 4 w₀ := by
  have hcont_sub : ContinuousOn (fun t ↦ γ t - w₀) (uIcc 0 4) :=
    hγ.continuousOn.sub continuousOn_const
  have hne_sub : ∀ t ∈ uIcc (0 : ℝ) 4, (fun t ↦ γ t - w₀) t ≠ 0 :=
    fun t ht ↦ sub_ne_zero.mpr (havoid t ht)
  have hderiv_eq : (fun t ↦ deriv (fun s ↦ γ s - w₀) t) = fun t ↦ deriv γ t := by
    ext t; exact deriv_sub_const w₀
  have h1 := TauCeti.Contour.windingNumber_eq_integral_of_avoidance hcont_sub hne_sub
    (TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hcont_sub hne_sub
      (by rw [hderiv_eq]; exact hγ.intervalIntegrable_deriv))
  have h2 := TauCeti.Contour.windingNumber_eq_integral_of_avoidance hγ.continuousOn havoid
    (TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hγ.continuousOn havoid
      hγ.intervalIntegrable_deriv)
  rw [h1, h2]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [sub_zero, deriv_sub_const]

private lemma rect_re_im (ε M : ℝ) :
    ((ε : ℂ) - (M : ℂ) * Complex.I).re = ε ∧
    ((ε : ℂ) - (M : ℂ) * Complex.I).im = -M ∧
    ((M : ℂ) + (M : ℂ) * Complex.I).re = M ∧
    ((M : ℂ) + (M : ℂ) * Complex.I).im = M := by
  simp

private lemma isPiecewiseC1On_shiftedPhase_rectBoundary {a : ℝ} (ha : a < 1) {ε M : ℝ}
    (hε : 0 < ε) (hM : ε < M) :
    let z₁ : ℂ := (ε : ℂ) - (M : ℂ) * Complex.I
    let z₂ : ℂ := (M : ℂ) + (M : ℂ) * Complex.I
    TauCeti.IsPiecewiseC1On (shiftedPhase a ∘ Complex.rectBoundary z₁ z₂) 0 4 := by
  intro z₁ z₂
  obtain ⟨hz1_re, _, hz2_re, _⟩ := rect_re_im ε M
  refine (contDiffOn_real_shiftedPhase_re_pos ha).comp_isPiecewiseC1On
    (Complex.isPiecewiseC1On_rectBoundary z₁ z₂) fun t _ ↦ ?_
  change 0 < (Complex.rectBoundary z₁ z₂ t).re
  have h1 := (Complex.rectBoundary_mem_rectangle (z := z₁) (w := z₂) t).1
  rw [hz1_re, hz2_re, uIcc_of_le hM.le] at h1
  exact hε.trans_le h1.1

private lemma sum_analyticOrderNatAt_eq_windingNumber {a : ℝ} (ha : a < 1) {ε M : ℝ}
    (hε : 0 < ε) (hM : ε < M) {w₀ : ℂ}
    (hfr : ∀ z ∈ frontier (Rectangle ((ε : ℂ) - (M : ℂ) * Complex.I)
      ((M : ℂ) + (M : ℂ) * Complex.I)), shiftedPhase a z ≠ w₀) :
    let z₁ : ℂ := (ε : ℂ) - (M : ℂ) * Complex.I
    let z₂ : ℂ := (M : ℂ) + (M : ℂ) * Complex.I
    ∃ T : Finset ℂ,
      (∀ z ∈ Ioo ε M ×ℂ Ioo (-M) M, shiftedPhase a z = w₀ → z ∈ T) ∧
      (∀ z ∈ T, z ∈ Ioo ε M ×ℂ Ioo (-M) M) ∧
      (∑ z ∈ T, (analyticOrderNatAt (fun u ↦ shiftedPhase a u - w₀) z : ℂ)) =
        TauCeti.Contour.windingNumber (shiftedPhase a ∘ Complex.rectBoundary z₁ z₂) 0 4 w₀ := by
  classical
  intro z₁ z₂
  obtain ⟨hz1_re, hz1_im, hz2_re, hz2_im⟩ := rect_re_im ε M
  have hre_le : z₁.re ≤ z₂.re := by rw [hz1_re, hz2_re]; exact hM.le
  have him_le : z₁.im ≤ z₂.im := by rw [hz1_im, hz2_im]; linarith
  let U : Set ℂ := Ioo (ε / 2) (M + 1) ×ℂ Ioo (-(M + 1)) (M + 1)
  have hU : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hRU : Rectangle z₁ z₂ ⊆ U := fun z hz ↦ by
    have h1 := hz.1; have h2 := hz.2
    rw [hz1_re, hz2_re, uIcc_of_le hM.le] at h1
    rw [hz1_im, hz2_im, uIcc_of_le (by linarith)] at h2
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  have hU_sub : U ⊆ {z : ℂ | 0 < z.re} := fun z hz ↦ by
    change 0 < z.re
    have : ε / 2 < z.re := hz.1.1; linarith
  obtain ⟨S, hS⟩ := exists_finset_zeros_in_box ha hε (M := M) w₀
  let f : ℂ → ℂ := fun u ↦ shiftedPhase a u - w₀
  have hf : AnalyticOnNhd ℂ f U :=
    ((analyticOnNhd_shiftedPhase_re_pos ha).mono hU_sub).sub analyticOnNhd_const
  have hclosed : Complex.rectBoundary z₁ z₂ 0 = Complex.rectBoundary z₁ z₂ 4 := by
    rw [Complex.rectBoundary_zero, Complex.rectBoundary_four]
  have hγoff : ∀ t ∈ [[(0 : ℝ), 4]], f (Complex.rectBoundary z₁ z₂ t) ≠ 0 := fun t _ ↦
    sub_ne_zero.mpr (hfr _ (Complex.rectBoundary_mem_frontier t))
  have hap := TauCeti.argumentPrinciple_windingNumber_of_analyticOnNhd hU hf hS
    (Complex.isPiecewiseC1On_rectBoundary z₁ z₂)
    (fun t _ ↦ hRU (Complex.rectBoundary_mem_rectangle t))
    hclosed hγoff (TauCeti.Contour.isNullHomologous_rectBoundary hRU)
  have hwn_shift : TauCeti.Contour.windingNumber (f ∘ Complex.rectBoundary z₁ z₂) 0 4 0 =
      TauCeti.Contour.windingNumber (shiftedPhase a ∘ Complex.rectBoundary z₁ z₂) 0 4 w₀ :=
    windingNumber_sub_const (isPiecewiseC1On_shiftedPhase_rectBoundary ha hε hM)
      fun t _ ↦ hfr _ (Complex.rectBoundary_mem_frontier t)
  rw [hwn_shift] at hap
  let T : Finset ℂ := S.filter (· ∈ Ioo ε M ×ℂ Ioo (-M) M)
  refine ⟨T, fun z hz heq ↦ Finset.mem_filter.mpr ⟨hS z ⟨⟨by linarith [hz.1.1],
    by linarith [hz.1.2]⟩, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
    (sub_eq_zero.mpr heq), hz⟩, fun _ hz ↦ (Finset.mem_filter.mp hz).2, ?_⟩
  rw [hap, show T = S.filter (· ∈ Ioo ε M ×ℂ Ioo (-M) M) from rfl, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hbox_eq : Ioo z₁.re z₂.re ×ℂ Ioo z₁.im z₂.im = Ioo ε M ×ℂ Ioo (-M) M := by
    rw [hz1_re, hz2_re, hz1_im, hz2_im]
  by_cases hz_in : z ∈ Ioo ε M ×ℂ Ioo (-M) M
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hz_in h,
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (hbox_eq.symm ▸ hz_in), one_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz_in]
    by_cases hzR : z ∈ Rectangle z₁ z₂
    · have hzfr : z ∈ frontier (Rectangle z₁ z₂) := by
        by_contra hnotfr
        exact hz_in (hbox_eq ▸ Complex.mem_Ioo_reProdIm_of_mem_rectangle hre_le him_le hzR hnotfr)
      have h0 : analyticOrderNatAt f z = 0 := by
        rw [analyticOrderNatAt, (hf z (hRU hzR)).analyticOrderAt_eq_zero.mpr
          (sub_ne_zero.mpr (hfr z hzfr)), ENat.toNat_zero]
      simp [h0]
    · rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hzR, zero_mul]

private lemma windingNumber_rect_at_mid {a : ℝ} (ha : a < 1) {B ε M : ℝ}
    (hB : ∀ z : ℂ, 0 ≤ z.re → ‖shiftedPhase a z - z‖ ≤ B)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 2 * B + 4 < M) :
    let z₁ : ℂ := (ε : ℂ) - (M : ℂ) * Complex.I
    let z₂ : ℂ := (M : ℂ) + (M : ℂ) * Complex.I
    TauCeti.Contour.windingNumber (shiftedPhase a ∘ Complex.rectBoundary z₁ z₂) 0 4
      (((M / 2 : ℝ) : ℂ)) = 1 := by
  intro z₁ z₂
  obtain ⟨hz1_re, hz1_im, hz2_re, hz2_im⟩ := rect_re_im ε M
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 (by simp))
  have hεM : ε < M := by linarith
  let w₁ : ℂ := ((M / 2 : ℝ) : ℂ)
  have hdist : ∀ z ∈ frontier (Rectangle z₁ z₂), B < ‖z - w₁‖ := fun z hz ↦ by
    rw [Complex.frontier_rectangle, hz1_re, hz2_re, hz1_im, hz2_im, uIcc_of_le hεM.le,
      uIcc_of_le (by linarith)] at hz
    rcases hz with ⟨_, him⟩ | ⟨hre, _⟩
    · have habs : |z.im| = M := by
        rcases him with h | h
        · rw [show z.im = -M from h, abs_neg, abs_of_pos (by linarith)]
        · rw [show z.im = M from h, abs_of_pos (by linarith)]
      have him_eq : (z - w₁).im = z.im := by simp [w₁]
      have h1 : M ≤ ‖z - w₁‖ := by rw [← habs, ← him_eq]; exact Complex.abs_im_le_norm _
      linarith
    · have hre_eq : (z - w₁).re = z.re - M / 2 := by simp [w₁]
      have h1 : |(z - w₁).re| ≤ ‖z - w₁‖ := Complex.abs_re_le_norm _
      rw [hre_eq] at h1
      rcases hre with h | h
      · rw [show z.re = ε from h] at h1
        have h2 : M / 2 - ε = |ε - M / 2| := by
          rw [abs_sub_comm, abs_of_pos (by linarith)]
        linarith
      · rw [show z.re = M from h] at h1
        have h2 : M / 2 = |M - M / 2| := by
          rw [show M - M / 2 = M / 2 by ring, abs_of_pos (by linarith)]
        linarith
  have hmem_pos : ∀ t : ℝ, 0 < (Complex.rectBoundary z₁ z₂ t).re := fun t ↦ by
    have h1 := (Complex.rectBoundary_mem_rectangle (z := z₁) (w := z₂) t).1
    rw [hz1_re, hz2_re, uIcc_of_le hεM.le] at h1
    exact hε.trans_le h1.1
  have hrouche := TauCeti.rouche_windingNumber_comp (f := fun u : ℂ ↦ u - w₁)
    (g := fun u : ℂ ↦ shiftedPhase a u - w₁) (Complex.isPiecewiseC1On_rectBoundary z₁ z₂)
    (by rw [Complex.rectBoundary_zero, Complex.rectBoundary_four])
    (fun t _ ↦ analyticAt_id.sub analyticAt_const)
    (fun t _ ↦ (analyticOnNhd_shiftedPhase_re_pos ha _ (hmem_pos t)).sub analyticAt_const)
    (fun t _ ↦ by
      have hfr := Complex.rectBoundary_mem_frontier (z := z₁) (w := z₂) t
      have hle := hB _ (hmem_pos t).le
      have hlt := hdist _ hfr
      have hsub : (Complex.rectBoundary z₁ z₂ t - w₁) -
          (shiftedPhase a (Complex.rectBoundary z₁ z₂ t) - w₁) =
          -(shiftedPhase a (Complex.rectBoundary z₁ z₂ t) - Complex.rectBoundary z₁ z₂ t) := by
        ring
      rw [hsub, norm_neg]
      exact hle.trans_lt hlt)
  have hne_id : ∀ t ∈ uIcc (0 : ℝ) 4, Complex.rectBoundary z₁ z₂ t ≠ w₁ := fun t _ h ↦ by
    have hlt := hdist _ (Complex.rectBoundary_mem_frontier (z := z₁) (w := z₂) t)
    rw [h, sub_self, norm_zero] at hlt; linarith
  have hne_sh : ∀ t ∈ uIcc (0 : ℝ) 4, shiftedPhase a (Complex.rectBoundary z₁ z₂ t) ≠ w₁ :=
    fun t _ h ↦ by
      have hfr := Complex.rectBoundary_mem_frontier (z := z₁) (w := z₂) t
      have hle := hB _ (hmem_pos t).le
      have hlt := hdist _ hfr
      rw [h, ← norm_neg, neg_sub] at hle
      linarith
  have hL : TauCeti.Contour.windingNumber ((fun u ↦ u - w₁) ∘ Complex.rectBoundary z₁ z₂) 0 4 0 =
      TauCeti.Contour.windingNumber (Complex.rectBoundary z₁ z₂) 0 4 w₁ :=
    windingNumber_sub_const (Complex.isPiecewiseC1On_rectBoundary z₁ z₂) hne_id
  have hR : TauCeti.Contour.windingNumber
      ((fun u ↦ shiftedPhase a u - w₁) ∘ Complex.rectBoundary z₁ z₂) 0 4 0 =
      TauCeti.Contour.windingNumber (shiftedPhase a ∘ Complex.rectBoundary z₁ z₂) 0 4 w₁ :=
    windingNumber_sub_const (isPiecewiseC1On_shiftedPhase_rectBoundary ha hε hεM) hne_sh
  rw [hL, hR] at hrouche
  rw [← hrouche]
  refine TauCeti.Contour.windingNumber_rectBoundary_eq_one ?_
  rw [hz1_re, hz2_re, hz1_im, hz2_im]
  have hw1_re : w₁.re = M / 2 := by simp [w₁]
  have hw1_im : w₁.im = 0 := by simp [w₁]
  exact ⟨⟨by rw [hw1_re]; linarith, by rw [hw1_re]; linarith⟩,
    ⟨by rw [hw1_im]; linarith, by rw [hw1_im]; linarith⟩⟩

private lemma exists_eps_left_edge_close {a : ℝ} (ha : a < 1) {M δ ε₀ : ℝ}
    (hδ : 0 < δ) (hε₀ : 0 < ε₀) :
    ∃ ε : ℝ, 0 < ε ∧ ε < min 1 ε₀ ∧ ∀ y ∈ Icc (-M) M,
      ‖shiftedPhase a ((ε : ℂ) + (y : ℂ) * Complex.I) -
        shiftedPhase a ((y : ℂ) * Complex.I)‖ < δ := by
  let K : Set ℂ := Icc 0 1 ×ℂ Icc (-M) M
  have hK_compact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : K ⊆ {z : ℂ | 0 ≤ z.re} := fun z hz ↦ hz.1.1
  have huc := hK_compact.uniformContinuousOn_of_continuous
    ((continuousOn_shiftedPhase_re_nonneg ha).mono hK_sub)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨r, hr_pos, hr⟩ := huc δ hδ
  refine ⟨min (r / 2) (min 1 ε₀ / 2), lt_min (half_pos hr_pos) (half_pos (lt_min zero_lt_one hε₀)),
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self (lt_min zero_lt_one hε₀)), fun y hy ↦ ?_⟩
  set ε : ℝ := min (r / 2) (min 1 ε₀ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hr_pos) (half_pos (lt_min zero_lt_one hε₀))
  have hε_le1 : ε ≤ 1 := by
    have : ε ≤ min 1 ε₀ / 2 := min_le_right _ _
    linarith [min_le_left (1 : ℝ) ε₀]
  have hε_lt_r : ε < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
  have hz1 : ((ε : ℂ) + (y : ℂ) * Complex.I) ∈ K := by
    refine ⟨?_, by simpa using hy⟩
    simp only [mem_preimage, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, mem_Icc]
    exact ⟨hε_pos.le, hε_le1⟩
  have hz2 : ((y : ℂ) * Complex.I) ∈ K := by
    exact ⟨by simp, by simpa using hy⟩
  have hdist : dist ((ε : ℂ) + (y : ℂ) * Complex.I) ((y : ℂ) * Complex.I) < r := by
    rw [dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
    exact hε_lt_r
  simpa only [dist_eq_norm] using hr _ hz1 _ hz2 hdist

private lemma mem_connectedComponentIn_of_segment {S : Set ℂ} {p q : ℂ}
    (hseg : segment ℝ p q ⊆ S) : q ∈ connectedComponentIn S p :=
  (convex_segment p q).isPreconnected.subset_connectedComponentIn (left_mem_segment ℝ p q) hseg
    (right_mem_segment ℝ p q)

private lemma exists_box_windingNumber_eq_one {a : ℝ} (ha : a < 1) {w₀ : ℂ}
    (hw₀ : boundaryCurveRe a ha w₀.im < w₀.re) (M₀ : ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ε M : ℝ, 0 < ε ∧ ε < min 1 ε₀ ∧ max 2 M₀ < M ∧
      (∀ z ∈ frontier (Rectangle ((ε : ℂ) - (M : ℂ) * Complex.I)
        ((M : ℂ) + (M : ℂ) * Complex.I)), shiftedPhase a z ≠ w₀) ∧
      TauCeti.Contour.windingNumber
        (shiftedPhase a ∘ Complex.rectBoundary ((ε : ℂ) - (M : ℂ) * Complex.I)
          ((M : ℂ) + (M : ℂ) * Complex.I)) 0 4 w₀ = 1 := by
  obtain ⟨B, hB_pos, hB⟩ := exists_bound_shiftedPhase_sub_id ha
  set η : ℝ := (w₀.re - boundaryCurveRe a ha w₀.im) / 2
  have hη_def : η = (w₀.re - boundaryCurveRe a ha w₀.im) / 2 := rfl
  have hη_pos : 0 < η := half_pos (sub_pos.mpr hw₀)
  have hcont := (continuous_boundaryCurveRe ha).continuousAt (x := w₀.im)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨ρ, hρ_pos, hρ⟩ := hcont η hη_pos
  set δ : ℝ := min ρ (η / 2)
  have hδ_pos : 0 < δ := lt_min hρ_pos (half_pos hη_pos)
  set M : ℝ := max (max 2 M₀) (2 * |w₀.re| + 2 * |w₀.im| + 2 * B + 4) + 1
  have hM_def : M = max (max 2 M₀) (2 * |w₀.re| + 2 * |w₀.im| + 2 * B + 4) + 1 := rfl
  have hM_gt : max 2 M₀ < M := by
    have := le_max_left (max 2 M₀) (2 * |w₀.re| + 2 * |w₀.im| + 2 * B + 4)
    linarith
  have hM_big : 2 * |w₀.re| + 2 * |w₀.im| + 2 * B + 4 < M := by
    have := le_max_right (max 2 M₀) (2 * |w₀.re| + 2 * |w₀.im| + 2 * B + 4)
    linarith
  obtain ⟨ε, hε_pos, hε_lt, hε_close⟩ := exists_eps_left_edge_close ha (M := M) hδ_pos hε₀
  have hε1 : ε ≤ 1 := (hε_lt.trans_le (min_le_left 1 ε₀)).le
  have hεM : ε < M := by linarith [abs_nonneg w₀.re, abs_nonneg w₀.im]
  let z₁ : ℂ := (ε : ℂ) - (M : ℂ) * Complex.I
  let z₂ : ℂ := (M : ℂ) + (M : ℂ) * Complex.I
  obtain ⟨hz1_re, hz1_im, hz2_re, hz2_im⟩ := rect_re_im ε M
  let w_mid : ℂ := ((M / 2 : ℝ) : ℂ) + (w₀.im : ℂ) * Complex.I
  let w₁ : ℂ := ((M / 2 : ℝ) : ℂ)
  have havoid_outer : ∀ z ∈ frontier (Rectangle z₁ z₂), ∀ w : ℂ,
      w.re ≤ M / 2 → |w.im| ≤ |w₀.im| →
      (z.re = ε → M / 2 ≤ w.re ∨ (w.im = w₀.im ∧ w₀.re ≤ w.re)) →
      shiftedPhase a z ≠ w := by
    intro z hz w hw_re hw_im hleft hEq
    have hz_pos : 0 ≤ z.re := by
      have h1 := ((Complex.isClosed_rectangle z₁ z₂).frontier_subset hz).1
      rw [hz1_re, hz2_re, uIcc_of_le hεM.le] at h1
      have h1' : ε ≤ z.re := h1.1
      linarith
    have hbd := hB z hz_pos
    rw [hEq] at hbd
    have hre_bd : |w.re - z.re| ≤ B := by
      have := (Complex.abs_re_le_norm (w - z)).trans hbd; simpa using this
    have him_bd : |w.im - z.im| ≤ B := by
      have := (Complex.abs_im_le_norm (w - z)).trans hbd; simpa using this
    rw [Complex.frontier_rectangle, hz1_re, hz2_re, hz1_im, hz2_im, uIcc_of_le hεM.le,
      uIcc_of_le (by linarith)] at hz
    rcases hz with ⟨_, him⟩ | ⟨hre, him⟩
    · rcases him with hz_im | hz_im
      · rw [show z.im = -M from hz_im] at him_bd
        linarith [(abs_le.mp him_bd).2, (abs_le.mp hw_im).1, abs_nonneg w₀.re, abs_nonneg w₀.im]
      · rw [show z.im = M from hz_im] at him_bd
        linarith [(abs_le.mp him_bd).1, (abs_le.mp hw_im).2, abs_nonneg w₀.re, abs_nonneg w₀.im]
    · rcases hre with hz_re | hz_re
      · have hz_re' : z.re = ε := hz_re
        rcases hleft hz_re' with hbig | ⟨hw_im_eq, hw_re_ge⟩
        · rw [hz_re'] at hre_bd
          linarith [(abs_le.mp hre_bd).2, abs_nonneg w₀.re, abs_nonneg w₀.im]
        · have hz_eq : z = (ε : ℂ) + (z.im : ℂ) * Complex.I := by
            apply Complex.ext <;> simp [hz_re']
          have hcl := hε_close z.im him
          rw [← hz_eq, hEq] at hcl
          set v : ℝ := imagAxisIm a z.im
          have hv_dist : dist v w₀.im < ρ := by
            rw [Real.dist_eq, abs_sub_comm]
            have him_diff : (w - shiftedPhase a ((z.im : ℂ) * Complex.I)).im = w₀.im - v := by
              simp [v, imagAxisIm_def, hw_im_eq]
            calc |w₀.im - v|
                = |(w - shiftedPhase a ((z.im : ℂ) * Complex.I)).im| := by rw [him_diff]
              _ ≤ ‖w - shiftedPhase a ((z.im : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
              _ < δ := hcl
              _ ≤ ρ := min_le_left _ _
          have hbc_lt : boundaryCurveRe a ha v < w₀.re - η := by
            have h1 := hρ hv_dist
            rw [Real.dist_eq] at h1
            linarith [(abs_lt.mp h1).2, hη_def]
          have hre_diff : |w.re - boundaryCurveRe a ha v| < δ := by
            have h1 : (w - shiftedPhase a ((z.im : ℂ) * Complex.I)).re =
                w.re - boundaryCurveRe a ha v := by
              rw [Complex.sub_re, show (shiftedPhase a ((z.im : ℂ) * Complex.I)).re =
                imagAxisRe a z.im from (imagAxisRe_def a z.im).symm,
                ← boundaryCurveRe_imagAxisIm ha z.im]
            rw [← h1]
            exact (Complex.abs_re_le_norm _).trans_lt hcl
          have hδ_le : δ ≤ η / 2 := min_le_right _ _
          linarith [(abs_lt.mp hre_diff).2]
      · rw [show z.re = M from hz_re] at hre_bd
        linarith [(abs_le.mp hre_bd).1, abs_nonneg w₀.re, abs_nonneg w₀.im]
  let γ : ℝ → ℂ := shiftedPhase a ∘ Complex.rectBoundary z₁ z₂
  have himg_eq : γ '' uIcc 0 4 = shiftedPhase a '' frontier (Rectangle z₁ z₂) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4), Set.image_comp, Complex.image_rectBoundary]
  have hseg1 : segment ℝ w₀ w_mid ⊆ (γ '' uIcc 0 4)ᶜ := by
    rw [himg_eq]
    rintro w ⟨p, q, hp, hq, hpq, rfl⟩ ⟨z, hz, hEq⟩
    have hw_re_eq : (p • w₀ + q • w_mid).re = p * w₀.re + q * (M / 2) := by
      simp [w_mid, Complex.real_smul]
    have hw_im_eq : (p • w₀ + q • w_mid).im = w₀.im := by
      simp [w_mid, Complex.real_smul]; linear_combination w₀.im * hpq
    have hw0_le : w₀.re ≤ M / 2 := by linarith [le_abs_self w₀.re, abs_nonneg w₀.im]
    exact havoid_outer z hz _ (by rw [hw_re_eq]; nlinarith)
      (by rw [hw_im_eq]) (fun _ ↦ Or.inr ⟨hw_im_eq, by rw [hw_re_eq]; nlinarith⟩) hEq
  have hseg2 : segment ℝ w_mid w₁ ⊆ (γ '' uIcc 0 4)ᶜ := by
    rw [himg_eq]
    rintro w ⟨p, q, hp, hq, hpq, rfl⟩ ⟨z, hz, hEq⟩
    have hw_re_eq : (p • w_mid + q • w₁).re = M / 2 := by
      simp [w_mid, w₁, Complex.real_smul]; linear_combination (M / 2) * hpq
    have hw_im_eq : (p • w_mid + q • w₁).im = p * w₀.im := by
      simp [w_mid, w₁, Complex.real_smul]
    have hp_le1 : p ≤ 1 := by linarith
    have hw_im_le : |p * w₀.im| ≤ |w₀.im| := by
      rw [abs_mul, abs_of_nonneg hp]
      nlinarith [abs_nonneg w₀.im]
    exact havoid_outer z hz _ (by rw [hw_re_eq]) (by rw [hw_im_eq]; exact hw_im_le)
      (fun _ ↦ Or.inl (by rw [hw_re_eq])) hEq
  have hcomp1 : w_mid ∈ connectedComponentIn ((γ '' uIcc 0 4)ᶜ) w₀ :=
    mem_connectedComponentIn_of_segment hseg1
  have hcomp2 : w₁ ∈ connectedComponentIn ((γ '' uIcc 0 4)ᶜ) w_mid :=
    mem_connectedComponentIn_of_segment hseg2
  have hcomp : w₁ ∈ connectedComponentIn ((γ '' uIcc 0 4)ᶜ) w₀ := by
    rwa [← connectedComponentIn_eq hcomp1] at hcomp2
  have hγ_pw : TauCeti.IsPiecewiseC1On γ 0 4 :=
    isPiecewiseC1On_shiftedPhase_rectBoundary ha hε_pos hεM
  have hγ_closed : γ 0 = γ 4 := by
    simp [γ, Function.comp_def, Complex.rectBoundary_zero, Complex.rectBoundary_four]
  have hwn_eq := hγ_pw.windingNumber_eq_of_mem_connectedComponentIn hγ_closed hcomp
  have hwn_w1 : TauCeti.Contour.windingNumber γ 0 4 w₁ = 1 :=
    windingNumber_rect_at_mid ha hB hε_pos hε1 (by linarith [abs_nonneg w₀.re, abs_nonneg w₀.im])
  refine ⟨ε, M, hε_pos, hε_lt, hM_gt, fun z hz ↦ ?_, by rw [← hwn_eq, hwn_w1]⟩
  exact havoid_outer z hz w₀ (by linarith [le_abs_self w₀.re, abs_nonneg w₀.im]) le_rfl
    (fun _ ↦ Or.inr ⟨rfl, le_rfl⟩)

private lemma exists_box_windingNumber_eq_zero {a : ℝ} (ha : a < 1) {w₀ : ℂ}
    (hw₀ : w₀.re < boundaryCurveRe a ha w₀.im) (M₀ : ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ε M : ℝ, 0 < ε ∧ ε < min 1 ε₀ ∧ max 2 M₀ < M ∧
      (∀ z ∈ frontier (Rectangle ((ε : ℂ) - (M : ℂ) * Complex.I)
        ((M : ℂ) + (M : ℂ) * Complex.I)), shiftedPhase a z ≠ w₀) ∧
      TauCeti.Contour.windingNumber
        (shiftedPhase a ∘ Complex.rectBoundary ((ε : ℂ) - (M : ℂ) * Complex.I)
          ((M : ℂ) + (M : ℂ) * Complex.I)) 0 4 w₀ = 0 := by
  obtain ⟨B, hB_pos, hB⟩ := exists_bound_shiftedPhase_sub_id ha
  set η : ℝ := (boundaryCurveRe a ha w₀.im - w₀.re) / 2
  have hη_def : η = (boundaryCurveRe a ha w₀.im - w₀.re) / 2 := rfl
  have hη_pos : 0 < η := half_pos (sub_pos.mpr hw₀)
  have hcont := (continuous_boundaryCurveRe ha).continuousAt (x := w₀.im)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨ρ, hρ_pos, hρ⟩ := hcont η hη_pos
  set δ : ℝ := min ρ (η / 2)
  have hδ_pos : 0 < δ := lt_min hρ_pos (half_pos hη_pos)
  set M : ℝ := max (max 2 M₀) (|w₀.re| + |w₀.im| + B + 4) + 1
  have hM_def : M = max (max 2 M₀) (|w₀.re| + |w₀.im| + B + 4) + 1 := rfl
  have hM_gt : max 2 M₀ < M := by
    have := le_max_left (max 2 M₀) (|w₀.re| + |w₀.im| + B + 4)
    linarith
  have hM_big : |w₀.re| + |w₀.im| + B + 4 < M := by
    have := le_max_right (max 2 M₀) (|w₀.re| + |w₀.im| + B + 4)
    linarith
  obtain ⟨ε, hε_pos, hε_lt, hε_close⟩ := exists_eps_left_edge_close ha (M := M) hδ_pos hε₀
  have hε1 : ε ≤ 1 := (hε_lt.trans_le (min_le_left 1 ε₀)).le
  have hεM : ε < M := by linarith [abs_nonneg w₀.re, abs_nonneg w₀.im]
  let z₁ : ℂ := (ε : ℂ) - (M : ℂ) * Complex.I
  let z₂ : ℂ := (M : ℂ) + (M : ℂ) * Complex.I
  obtain ⟨hz1_re, hz1_im, hz2_re, hz2_im⟩ := rect_re_im ε M
  set R_big : ℝ := 2 * M + B + |w₀.re| + |w₀.im| + 2
  have hR_def : R_big = 2 * M + B + |w₀.re| + |w₀.im| + 2 := rfl
  let w_far : ℂ := ((-R_big - 1 : ℝ) : ℂ) + (w₀.im : ℂ) * Complex.I
  have havoid : ∀ z ∈ frontier (Rectangle z₁ z₂), ∀ w : ℂ,
      w.im = w₀.im → w.re ≤ w₀.re → shiftedPhase a z ≠ w := by
    intro z hz w hw_im hw_re hEq
    have hz_pos : 0 ≤ z.re := by
      have h1 := ((Complex.isClosed_rectangle z₁ z₂).frontier_subset hz).1
      rw [hz1_re, hz2_re, uIcc_of_le hεM.le] at h1
      have h1' : ε ≤ z.re := h1.1
      linarith
    have hbd := hB z hz_pos
    rw [hEq] at hbd
    have hre_bd : |w.re - z.re| ≤ B := by
      have := (Complex.abs_re_le_norm (w - z)).trans hbd; simpa using this
    have him_bd : |w.im - z.im| ≤ B := by
      have := (Complex.abs_im_le_norm (w - z)).trans hbd; simpa using this
    rw [Complex.frontier_rectangle, hz1_re, hz2_re, hz1_im, hz2_im, uIcc_of_le hεM.le,
      uIcc_of_le (by linarith)] at hz
    rcases hz with ⟨_, him⟩ | ⟨hre, him⟩
    · rcases him with hz_im | hz_im
      · rw [show z.im = -M from hz_im, hw_im] at him_bd
        linarith [(abs_le.mp him_bd).2, neg_le_abs w₀.im, abs_nonneg w₀.re]
      · rw [show z.im = M from hz_im, hw_im] at him_bd
        linarith [(abs_le.mp him_bd).1, le_abs_self w₀.im, abs_nonneg w₀.re]
    · rcases hre with hz_re | hz_re
      · have hz_re' : z.re = ε := hz_re
        have hz_eq : z = (ε : ℂ) + (z.im : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [hz_re']
        have hcl := hε_close z.im him
        rw [← hz_eq, hEq] at hcl
        set v : ℝ := imagAxisIm a z.im
        have hv_dist : dist v w₀.im < ρ := by
          rw [Real.dist_eq, abs_sub_comm]
          have him_diff : (w - shiftedPhase a ((z.im : ℂ) * Complex.I)).im = w₀.im - v := by
            simp [v, imagAxisIm_def, hw_im]
          calc |w₀.im - v| = |(w - shiftedPhase a ((z.im : ℂ) * Complex.I)).im| := by rw [him_diff]
            _ ≤ ‖w - shiftedPhase a ((z.im : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
            _ < δ := hcl
            _ ≤ ρ := min_le_left _ _
        have hbc_gt : w₀.re + η < boundaryCurveRe a ha v := by
          have h1 := hρ hv_dist
          rw [Real.dist_eq] at h1
          linarith [(abs_lt.mp h1).1, hη_def]
        have hre_diff : |w.re - boundaryCurveRe a ha v| < δ := by
          have h1 : (w - shiftedPhase a ((z.im : ℂ) * Complex.I)).re =
              w.re - boundaryCurveRe a ha v := by
            rw [Complex.sub_re, show (shiftedPhase a ((z.im : ℂ) * Complex.I)).re =
              imagAxisRe a z.im from (imagAxisRe_def a z.im).symm,
              ← boundaryCurveRe_imagAxisIm ha z.im]
          rw [← h1]
          exact (Complex.abs_re_le_norm _).trans_lt hcl
        have hδ_le : δ ≤ η / 2 := min_le_right _ _
        linarith [(abs_lt.mp hre_diff).1]
      · rw [show z.re = M from hz_re] at hre_bd
        linarith [(abs_le.mp hre_bd).1, le_abs_self w₀.re, abs_nonneg w₀.im]
  let γ : ℝ → ℂ := shiftedPhase a ∘ Complex.rectBoundary z₁ z₂
  have himg_eq : γ '' uIcc 0 4 = shiftedPhase a '' frontier (Rectangle z₁ z₂) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4), Set.image_comp, Complex.image_rectBoundary]
  have hseg : segment ℝ w₀ w_far ⊆ (γ '' uIcc 0 4)ᶜ := by
    rw [himg_eq]
    rintro w ⟨p, q, hp, hq, hpq, rfl⟩ ⟨z, hz, hEq⟩
    have hw_re_eq : (p • w₀ + q • w_far).re = p * w₀.re + q * (-R_big - 1) := by
      simp [w_far, Complex.real_smul]
    have hw_im_eq : (p • w₀ + q • w_far).im = w₀.im := by
      simp [w_far, Complex.real_smul]; linear_combination w₀.im * hpq
    have hfar_le : -R_big - 1 ≤ w₀.re := by
      have := neg_le_abs w₀.re
      linarith [abs_nonneg w₀.im, hR_def]
    exact havoid z hz _ hw_im_eq (by rw [hw_re_eq]; nlinarith) hEq
  have hγ_pw : TauCeti.IsPiecewiseC1On γ 0 4 :=
    isPiecewiseC1On_shiftedPhase_rectBoundary ha hε_pos hεM
  have hγ_closed : γ 0 = γ 4 := by
    simp [γ, Function.comp_def, Complex.rectBoundary_zero, Complex.rectBoundary_four]
  have hwn_eq := hγ_pw.windingNumber_eq_of_mem_connectedComponentIn hγ_closed
    (mem_connectedComponentIn_of_segment hseg)
  have hγ_in_ball : ∀ t ∈ uIcc (0 : ℝ) 4, γ t ∈ Metric.ball (0 : ℂ) R_big := fun t _ ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    set z := Complex.rectBoundary z₁ z₂ t
    have hzR := Complex.rectBoundary_mem_rectangle (z := z₁) (w := z₂) t
    have h1 := hzR.1; have h2 := hzR.2
    rw [hz1_re, hz2_re, uIcc_of_le hεM.le] at h1
    rw [hz1_im, hz2_im, uIcc_of_le (by linarith)] at h2
    have hz_norm : ‖z‖ ≤ 2 * M := by
      have hre_abs : |z.re| ≤ M := abs_le.mpr ⟨by linarith [h1.1], h1.2⟩
      have him_abs : |z.im| ≤ M := abs_le.mpr ⟨h2.1, h2.2⟩
      calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        _ ≤ M + M := add_le_add hre_abs him_abs
        _ = 2 * M := by ring
    have hbd := hB z (by have : ε ≤ z.re := h1.1; linarith)
    have htri : ‖shiftedPhase a z‖ ≤ ‖shiftedPhase a z - z‖ + ‖z‖ := by
      simpa [sub_add_cancel] using norm_add_le (shiftedPhase a z - z) z
    change ‖shiftedPhase a z‖ < R_big
    linarith [abs_nonneg w₀.re, abs_nonneg w₀.im, hR_def]
  have hw_far_out : w_far ∉ Metric.ball (0 : ℂ) R_big := by
    rw [Metric.mem_ball, dist_zero_right, not_lt]
    have hR_pos : 0 < R_big := by linarith [abs_nonneg w₀.re, abs_nonneg w₀.im, hR_def]
    have hre : |w_far.re| = R_big + 1 := by
      have : w_far.re = -R_big - 1 := by simp [w_far]
      rw [this, show -R_big - 1 = -(R_big + 1) by ring, abs_neg, abs_of_pos (by linarith)]
    calc R_big ≤ R_big + 1 := by linarith
      _ = |w_far.re| := hre.symm
      _ ≤ ‖w_far‖ := Complex.abs_re_le_norm _
  have hwn_far : TauCeti.Contour.windingNumber γ 0 4 w_far = 0 :=
    TauCeti.Contour.windingNumber_eq_zero_of_starConvex
      ((convex_ball (0 : ℂ) R_big).starConvex (Metric.mem_ball_self
        (by linarith [abs_nonneg w₀.re, abs_nonneg w₀.im, hR_def])))
      hγ_pw hγ_closed hγ_in_ball hw_far_out
  refine ⟨ε, M, hε_pos, hε_lt, hM_gt, fun z hz ↦ havoid z hz w₀ rfl le_rfl,
    by rw [← hwn_eq, hwn_far]⟩

/-- For every `w` strictly to the right of `𝒢_a`, there is a unique `z` with `0 < z.re` and
`Φ(a, z) = w` (`\label{lemma3}`, `paper.tex:474-520`). -/
theorem existsUnique_shiftedPhase_eq_of_mem {a : ℝ} (ha : a < 1) {w : ℂ}
    (hw : boundaryCurveRe a ha w.im < w.re) :
    ∃! z : ℂ, 0 < z.re ∧ shiftedPhase a z = w := by
  classical
  obtain ⟨ε, M, hε_pos, hε_lt, hM_gt, hfr, hwn⟩ :=
    exists_box_windingNumber_eq_one ha hw 1 zero_lt_one
  have hεM : ε < M := by
    have : ε < 1 := lt_of_lt_of_le hε_lt (min_le_left _ _)
    linarith [le_max_left (2 : ℝ) 1]
  obtain ⟨T0, _, hT0_box, hsum⟩ := sum_analyticOrderNatAt_eq_windingNumber ha hε_pos hεM hfr
  rw [hwn] at hsum
  have hsum_nat :
      ∑ z ∈ T0, analyticOrderNatAt (fun u ↦ shiftedPhase a u - w) z = 1 := by
    exact_mod_cast (by simpa only [Nat.cast_sum, Nat.cast_one] using hsum :
      ((∑ z ∈ T0, analyticOrderNatAt (fun u ↦ shiftedPhase a u - w) z : ℕ) : ℂ) = ((1 : ℕ) : ℂ))
  have hex : ∃ z ∈ T0, analyticOrderNatAt (fun u ↦ shiftedPhase a u - w) z ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ z ∈ T0, analyticOrderNatAt (fun u ↦ shiftedPhase a u - w) z = 0 :=
      Finset.sum_eq_zero hall
    omega
  obtain ⟨z₀, hz₀_mem, hz₀_ord⟩ := hex
  have hz₀_re : 0 < z₀.re := hε_pos.trans (hT0_box z₀ hz₀_mem).1.1
  have hz₀_eq : shiftedPhase a z₀ = w :=
    sub_eq_zero.mp (apply_eq_zero_of_analyticOrderNatAt_ne_zero
      (f := fun u ↦ shiftedPhase a u - w) hz₀_ord)
  refine ⟨z₀, ⟨hz₀_re, hz₀_eq⟩, fun z ⟨hz_re, hz_eq⟩ ↦ ?_⟩
  by_contra hne
  set M₀ : ℝ := max (max z.re z₀.re) (max |z.im| |z₀.im|) + 1
  have hM₀_def : M₀ = max (max z.re z₀.re) (max |z.im| |z₀.im|) + 1 := rfl
  set ε₀ : ℝ := min z.re z₀.re
  have hε₀_pos : 0 < ε₀ := lt_min hz_re hz₀_re
  obtain ⟨ε', M', hε'_pos, hε'_lt, hM'_gt, hfr', hwn'⟩ :=
    exists_box_windingNumber_eq_one ha hw M₀ hε₀_pos
  have hε'M' : ε' < M' := by
    have : ε' < 1 := lt_of_lt_of_le hε'_lt (min_le_left _ _)
    linarith [le_max_left (2 : ℝ) M₀]
  obtain ⟨T, hT_mem, _, hsum'⟩ := sum_analyticOrderNatAt_eq_windingNumber ha hε'_pos hε'M' hfr'
  rw [hwn'] at hsum'
  have hsum'_nat :
      ∑ u ∈ T, analyticOrderNatAt (fun x ↦ shiftedPhase a x - w) u = 1 := by
    exact_mod_cast (by simpa only [Nat.cast_sum, Nat.cast_one] using hsum' :
      ((∑ u ∈ T, analyticOrderNatAt (fun x ↦ shiftedPhase a x - w) u : ℕ) : ℂ) = ((1 : ℕ) : ℂ))
  have hz_box : z ∈ Ioo ε' M' ×ℂ Ioo (-M') M' := by
    have hε'_z : ε' < z.re := lt_of_lt_of_le hε'_lt ((min_le_right _ _).trans (min_le_left _ _))
    have hM'_z : z.re < M' := by
      have h1 := le_max_left (max z.re z₀.re) (max |z.im| |z₀.im|)
      have h2 := le_max_left z.re z₀.re
      have h3 := le_max_right (2 : ℝ) M₀
      linarith
    have hM'_im : |z.im| < M' := by
      have h1 := le_max_right (max z.re z₀.re) (max |z.im| |z₀.im|)
      have h2 := le_max_left |z.im| |z₀.im|
      have h3 := le_max_right (2 : ℝ) M₀
      linarith
    exact ⟨⟨hε'_z, hM'_z⟩, abs_lt.mp hM'_im⟩
  have hz₀_box' : z₀ ∈ Ioo ε' M' ×ℂ Ioo (-M') M' := by
    have hε'_z : ε' < z₀.re := lt_of_lt_of_le hε'_lt ((min_le_right _ _).trans (min_le_right _ _))
    have hM'_z : z₀.re < M' := by
      have h1 := le_max_left (max z.re z₀.re) (max |z.im| |z₀.im|)
      have h2 := le_max_right z.re z₀.re
      have h3 := le_max_right (2 : ℝ) M₀
      linarith
    have hM'_im : |z₀.im| < M' := by
      have h1 := le_max_right (max z.re z₀.re) (max |z.im| |z₀.im|)
      have h2 := le_max_right |z.im| |z₀.im|
      have h3 := le_max_right (2 : ℝ) M₀
      linarith
    exact ⟨⟨hε'_z, hM'_z⟩, abs_lt.mp hM'_im⟩
  have hpair : ({z, z₀} : Finset ℂ) ⊆ T := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu | hu
    · rw [hu]; exact hT_mem z hz_box hz_eq
    · rw [hu]; exact hT_mem z₀ hz₀_box' hz₀_eq
  have hge2 : 2 ≤ ∑ u ∈ T, analyticOrderNatAt (fun x ↦ shiftedPhase a x - w) u := by
    calc 2 = 1 + 1 := rfl
      _ ≤ analyticOrderNatAt (fun x ↦ shiftedPhase a x - w) z +
            analyticOrderNatAt (fun x ↦ shiftedPhase a x - w) z₀ :=
          add_le_add (analyticOrderNatAt_pos_of_shiftedPhase_eq ha hz_re hz_eq)
            (analyticOrderNatAt_pos_of_shiftedPhase_eq ha hz₀_re hz₀_eq)
      _ = ∑ u ∈ ({z, z₀} : Finset ℂ), analyticOrderNatAt (fun x ↦ shiftedPhase a x - w) u := by
          rw [Finset.sum_pair hne]
      _ ≤ ∑ u ∈ T, analyticOrderNatAt (fun x ↦ shiftedPhase a x - w) u :=
          Finset.sum_le_sum_of_subset hpair
  omega

private lemma not_mem_image_shiftedPhase_of_lt_boundaryCurveRe {a : ℝ} (ha : a < 1) {w : ℂ}
    (hw : w.re < boundaryCurveRe a ha w.im) :
    w ∉ shiftedPhase a '' {z : ℂ | 0 < z.re} := by
  classical
  rintro ⟨z, hz_re, hz_eq⟩
  set M₀ : ℝ := max z.re |z.im| + 1
  have hM₀_def : M₀ = max z.re |z.im| + 1 := rfl
  obtain ⟨ε, M, hε_pos, hε_lt, hM_gt, hfr, hwn⟩ :=
    exists_box_windingNumber_eq_zero ha hw M₀ hz_re
  have hεM : ε < M := by
    have : ε < 1 := lt_of_lt_of_le hε_lt (min_le_left _ _)
    linarith [le_max_left (2 : ℝ) M₀]
  obtain ⟨T, hT_mem, _, hsum⟩ := sum_analyticOrderNatAt_eq_windingNumber ha hε_pos hεM hfr
  rw [hwn] at hsum
  have hsum_nat :
      ∑ u ∈ T, analyticOrderNatAt (fun x ↦ shiftedPhase a x - w) u = 0 := by
    exact_mod_cast (by simpa only [Nat.cast_sum, Nat.cast_zero] using hsum :
      ((∑ u ∈ T, analyticOrderNatAt (fun x ↦ shiftedPhase a x - w) u : ℕ) : ℂ) = ((0 : ℕ) : ℂ))
  have hz_box : z ∈ Ioo ε M ×ℂ Ioo (-M) M := by
    have hε_z : ε < z.re := lt_of_lt_of_le hε_lt (min_le_right _ _)
    have hM_z : z.re < M := by
      have h1 := le_max_right (2 : ℝ) M₀
      have h2 := le_max_left z.re |z.im|
      linarith
    have hM_im : |z.im| < M := by
      have h1 := le_max_right (2 : ℝ) M₀
      have h2 := le_max_right z.re |z.im|
      linarith
    exact ⟨⟨hε_z, hM_z⟩, abs_lt.mp hM_im⟩
  have hmem : z ∈ T := hT_mem z hz_box hz_eq
  have hpos := analyticOrderNatAt_pos_of_shiftedPhase_eq ha hz_re hz_eq
  have hle : analyticOrderNatAt (fun x ↦ shiftedPhase a x - w) z ≤
      ∑ u ∈ T, analyticOrderNatAt (fun x ↦ shiftedPhase a x - w) u :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
  omega

/-- Exact image characterization for Lemma 4.1 (`\label{lemma3}`, `paper.tex:474-520`):
`Φ(a, ·)` maps `{z | 0 < z.re}` onto `{w | boundaryCurveRe a ha w.im < w.re}`. -/
theorem image_shiftedPhase_re_pos_eq {a : ℝ} (ha : a < 1) :
    shiftedPhase a '' {z : ℂ | 0 < z.re} = {w : ℂ | boundaryCurveRe a ha w.im < w.re} := by
  ext w
  constructor
  · intro hw
    change boundaryCurveRe a ha w.im < w.re
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact not_mem_image_shiftedPhase_of_lt_boundaryCurveRe ha hlt hw
    · obtain ⟨z₀, hz₀_re, hz₀_eq⟩ := hw
      have hana := analyticOnNhd_shiftedPhase_re_pos ha z₀ hz₀_re
      rcases hana.eventually_constant_or_nhds_le_map_nhds with hconst | hopen
      · exact not_eventuallyEq_shiftedPhase_const ha hz₀_re (shiftedPhase a z₀) hconst
      · rw [hz₀_eq] at hopen
        have himg_nhds : shiftedPhase a '' {z : ℂ | 0 < z.re} ∈ 𝓝 w :=
          hopen (Filter.image_mem_map (isOpen_re_pos.mem_nhds hz₀_re))
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp himg_nhds
        let w' : ℂ := w - ((r / 2 : ℝ) : ℂ)
        have hw'_ball : w' ∈ Metric.ball w r := by
          rw [Metric.mem_ball, dist_eq_norm, show w' - w = -((r / 2 : ℝ) : ℂ) by simp [w'],
            norm_neg, Complex.norm_real, Real.norm_of_nonneg (half_pos hr_pos).le]
          exact half_lt_self hr_pos
        have hw'_im : w'.im = w.im := by simp [w']
        have hw'_lt : w'.re < boundaryCurveRe a ha w'.im := by
          rw [hw'_im, ← heq]
          simp only [w', Complex.sub_re, Complex.ofReal_re]
          linarith
        exact not_mem_image_shiftedPhase_of_lt_boundaryCurveRe ha hw'_lt (hr_sub hw'_ball)
  · intro hw
    obtain ⟨z, ⟨hz_re, hz_eq⟩, _⟩ := existsUnique_shiftedPhase_eq_of_mem ha hw
    exact ⟨z, hz_re, hz_eq⟩

/-- Lemma 4.1 (`\label{lemma3}`, `paper.tex:474`): `shiftedPhase a` is injective on
`{z : ℂ | 0 < z.re}` for every `a < 1`. -/
theorem injOn_shiftedPhase_re_pos {a : ℝ} (ha : a < 1) :
    InjOn (shiftedPhase a) {z : ℂ | 0 < z.re} := by
  intro z₁ hz₁ z₂ hz₂ hEq
  have hw : boundaryCurveRe a ha (shiftedPhase a z₁).im < (shiftedPhase a z₁).re := by
    have hmem : shiftedPhase a z₁ ∈ shiftedPhase a '' {z : ℂ | 0 < z.re} := ⟨z₁, hz₁, rfl⟩
    rwa [image_shiftedPhase_re_pos_eq ha] at hmem
  obtain ⟨z₀, _, huniq⟩ := existsUnique_shiftedPhase_eq_of_mem ha hw
  exact (huniq z₁ ⟨hz₁, rfl⟩).trans (huniq z₂ ⟨hz₂, hEq.symm⟩).symm

/-- Lemma 4.1 (`\label{lemma3}`, `paper.tex:474`): the range of `shiftedPhase a` on
`{z : ℂ | 0 < z.re}` includes the closed right half-plane `{w : ℂ | 0 ≤ w.re}`. -/
theorem re_nonneg_subset_image_shiftedPhase {a : ℝ} (ha : a < 1) :
    {w : ℂ | 0 ≤ w.re} ⊆ shiftedPhase a '' {z : ℂ | 0 < z.re} := by
  rw [image_shiftedPhase_re_pos_eq ha]
  intro w hw
  exact (boundaryCurveRe_lt_zero ha w.im).trans_le hw

/-- The image `shiftedPhase a '' {z | 0 < z.re}` is open for `a < 1`. -/
theorem isOpen_image_shiftedPhase_re_pos {a : ℝ} (ha : a < 1) :
    IsOpen (shiftedPhase a '' {z : ℂ | 0 < z.re}) :=
  TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_re_pos
    (differentiableOn_shiftedPhase_re_pos ha) (injOn_shiftedPhase_re_pos ha)

/-- The image `shiftedPhase a '' {z | 0 < z.re}` is simply connected for `a < 1`. -/
theorem isSimplyConnected_image_shiftedPhase_re_pos {a : ℝ} (ha : a < 1) :
    IsSimplyConnected (shiftedPhase a '' {z : ℂ | 0 < z.re}) :=
  TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn isOpen_re_pos
    (convex_re_pos.isSimplyConnected ⟨1, by simp⟩)
    (differentiableOn_shiftedPhase_re_pos ha) (injOn_shiftedPhase_re_pos ha)

end Lemma41

/-! ### 3. Analytic inverse `X(a, w)` (`inversePhase`) and Lemma 4.2(iii) -/

section InversePhase

/-- Analytic inverse `X(a, w)` of `w = Φ(a, z)` on `{z : ℂ | 0 < z.re}` (`paper.tex:219, 529`). -/
noncomputable def inversePhase (a : ℝ) : ℂ → ℂ :=
  Function.invFunOn (shiftedPhase a) {z : ℂ | 0 < z.re}

/-- Unfolding lemma for `inversePhase`. -/
theorem inversePhase_def (a : ℝ) :
    inversePhase a = Function.invFunOn (shiftedPhase a) {z : ℂ | 0 < z.re} := by
  with_unfolding_all rfl

/-- Right-inverse identity `Φ(a, X(a, w)) = w` on `Φ(a, {Re z > 0})`. -/
theorem shiftedPhase_inversePhase {a : ℝ} {w : ℂ}
    (hw : w ∈ shiftedPhase a '' {z : ℂ | 0 < z.re}) :
    shiftedPhase a (inversePhase a w) = w := by
  rw [inversePhase_def]
  exact Function.invFunOn_eq hw

/-- For every `w ∈ Φ(a, {Re z > 0})`, `0 < (inversePhase a w).re` (`paper.tex:529`). -/
theorem re_inversePhase_pos {a : ℝ} {w : ℂ}
    (hw : w ∈ shiftedPhase a '' {z : ℂ | 0 < z.re}) :
    0 < (inversePhase a w).re := by
  rw [inversePhase_def]
  exact Function.invFunOn_mem hw

/-- Left-inverse identity `X(a, Φ(a, z)) = z` for `a < 1` and `0 < z.re`. -/
theorem inversePhase_shiftedPhase {a : ℝ} (ha : a < 1) {z : ℂ} (hz : 0 < z.re) :
    inversePhase a (shiftedPhase a z) = z := by
  have hw : shiftedPhase a z ∈ shiftedPhase a '' {u : ℂ | 0 < u.re} := ⟨z, hz, rfl⟩
  exact injOn_shiftedPhase_re_pos ha (re_inversePhase_pos hw) hz (shiftedPhase_inversePhase hw)

/-- `inversePhase a` is holomorphic on `Φ(a, {Re z > 0})` (`paper.tex:529`). -/
theorem differentiableOn_inversePhase_image {a : ℝ} (ha : a < 1) :
    DifferentiableOn ℂ (inversePhase a) (shiftedPhase a '' {z : ℂ | 0 < z.re}) := by
  rw [inversePhase_def]
  exact (differentiableOn_shiftedPhase_re_pos ha).invFunOn isOpen_re_pos
    (injOn_shiftedPhase_re_pos ha)

/-- `inversePhase a` is holomorphic on the closed right half-plane `{w | 0 ≤ w.re}`
(`paper.tex:529`). -/
theorem differentiableOn_inversePhase_re_nonneg {a : ℝ} (ha : a < 1) :
    DifferentiableOn ℂ (inversePhase a) {w : ℂ | 0 ≤ w.re} :=
  (differentiableOn_inversePhase_image ha).mono (re_nonneg_subset_image_shiftedPhase ha)

/-- `inversePhase a` is complex-analytic on a neighborhood of every point of `{w | 0 ≤ w.re}`
(`paper.tex:529`). -/
theorem analyticOnNhd_inversePhase_re_nonneg {a : ℝ} (ha : a < 1) :
    AnalyticOnNhd ℂ (inversePhase a) {w : ℂ | 0 ≤ w.re} :=
  ((differentiableOn_inversePhase_image ha).analyticOnNhd
    (isOpen_image_shiftedPhase_re_pos ha)).mono (re_nonneg_subset_image_shiftedPhase ha)

/-- `inversePhase a` is continuous on `{w | 0 ≤ w.re}` (`paper.tex:529`). -/
theorem continuousOn_inversePhase_re_nonneg {a : ℝ} (ha : a < 1) :
    ContinuousOn (inversePhase a) {w : ℂ | 0 ≤ w.re} :=
  (differentiableOn_inversePhase_re_nonneg ha).continuousOn

/-- Derivative formula for `inversePhase a` at every `w ∈ Φ(a, {Re z > 0})`. -/
theorem hasDerivAt_inversePhase {a : ℝ} (ha : a < 1) {w : ℂ}
    (hw : w ∈ shiftedPhase a '' {z : ℂ | 0 < z.re}) :
    HasDerivAt (inversePhase a) (deriv (shiftedPhase a) (inversePhase a w))⁻¹ w := by
  have h := TauCeti.hasDerivAt_invFunOn (differentiableOn_shiftedPhase_re_pos ha) isOpen_re_pos
    (injOn_shiftedPhase_re_pos ha) (re_inversePhase_pos hw)
  rw [shiftedPhase_inversePhase hw, ← inversePhase_def] at h
  exact h

/-- For `a < 1` and `0 ≤ w.re`, `0 < (inversePhase a w).re` (`paper.tex:529`). -/
theorem re_inversePhase_pos_of_re_nonneg {a : ℝ} (ha : a < 1) {w : ℂ} (hw : 0 ≤ w.re) :
    0 < (inversePhase a w).re :=
  re_inversePhase_pos (re_nonneg_subset_image_shiftedPhase ha hw)

/-- Lemma 4.2(iii) (`\label{lemma4}`, `paper.tex:536, 548`): `Re X(a, i * s) > 0` for all `a < 1`
and `s : ℝ` (in particular all `s > 0`). -/
theorem re_inversePhase_imaginary_axis_pos {a : ℝ} (ha : a < 1) (s : ℝ) :
    0 < (inversePhase a (Complex.I * (s : ℂ))).re :=
  re_inversePhase_pos_of_re_nonneg ha (by simp)

/-- Schwarz conjugation symmetry of `inversePhase a` on `Φ(a, {Re z > 0})`. -/
theorem inversePhase_conj {a : ℝ} (ha : a < 1) {w : ℂ}
    (hw : w ∈ shiftedPhase a '' {z : ℂ | 0 < z.re}) :
    inversePhase a (starRingEnd ℂ w) = starRingEnd ℂ (inversePhase a w) := by
  set z := inversePhase a w
  have hz_re : 0 < z.re := re_inversePhase_pos hw
  have hzc_re : 0 < (starRingEnd ℂ z).re := by simpa using hz_re
  have harg : z.arg ≠ Real.pi := fun hpi ↦ by
    have hlt := (Complex.arg_eq_pi_iff.mp hpi).1; linarith
  have hsh : shiftedPhase a (starRingEnd ℂ z) = starRingEnd ℂ w := by
    rw [shiftedPhase_conj ha harg, shiftedPhase_inversePhase hw]
  rw [← hsh, inversePhase_shiftedPhase ha hzc_re]

/-- For `a < 1` and real `x > π / 4 * (a + |a| - 2)`, `inversePhase a (x : ℂ)` is real-valued
(`paper.tex:219`). -/
theorem inversePhase_im_eq_zero {a x : ℝ} (ha : a < 1)
    (hx : Real.pi / 4 * (a + |a| - 2) < x) :
    (inversePhase a (x : ℂ)).im = 0 := by
  have hx_mem : (x : ℂ) ∈ shiftedPhase a '' {z : ℂ | 0 < z.re} := by
    rw [image_shiftedPhase_re_pos_eq ha]
    simpa [boundaryCurveRe_zero ha] using hx
  exact Complex.conj_eq_iff_im.mp (by simpa using (inversePhase_conj ha hx_mem).symm)

/-- For `a < 1`, `w ↦ (inversePhase a w).re` is strictly increasing on
`(π / 4 * (a + |a| - 2), ∞)` (`paper.tex:219`). -/
theorem strictMonoOn_inversePhase_Ioi {a : ℝ} (ha : a < 1) :
    StrictMonoOn (fun w : ℝ ↦ (inversePhase a (w : ℂ)).re)
      (Ioi (Real.pi / 4 * (a + |a| - 2))) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  have hmem : ∀ {w : ℝ}, Real.pi / 4 * (a + |a| - 2) < w →
      (w : ℂ) ∈ shiftedPhase a '' {z : ℂ | 0 < z.re} := fun {w} hw ↦ by
    rw [image_shiftedPhase_re_pos_eq ha]
    simpa [boundaryCurveRe_zero ha] using hw
  set x₁ : ℝ := (inversePhase a (w₁ : ℂ)).re
  set x₂ : ℝ := (inversePhase a (w₂ : ℂ)).re
  have hx₁_pos : 0 < x₁ := re_inversePhase_pos (hmem hw₁)
  have hx₂_pos : 0 < x₂ := re_inversePhase_pos (hmem hw₂)
  have hinv₁ : inversePhase a (w₁ : ℂ) = (x₁ : ℂ) :=
    Complex.ext rfl (by simp [inversePhase_im_eq_zero ha hw₁])
  have hinv₂ : inversePhase a (w₂ : ℂ) = (x₂ : ℂ) :=
    Complex.ext rfl (by simp [inversePhase_im_eq_zero ha hw₂])
  have hsh₁ : (shiftedPhase a (x₁ : ℂ)).re = w₁ := by
    rw [← hinv₁, shiftedPhase_inversePhase (hmem hw₁)]; simp
  have hsh₂ : (shiftedPhase a (x₂ : ℂ)).re = w₂ := by
    rw [← hinv₂, shiftedPhase_inversePhase (hmem hw₂)]; simp
  change x₁ < x₂
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with hEq | hgt
  · rw [hEq] at hsh₂; linarith
  · have := strictMonoOn_shiftedPhase_Ioi ha hx₂_pos hx₁_pos hgt
    linarith

/-- For `a < 1`, `(inversePhase a w).re → +∞` as `w → +∞` (`paper.tex:219`). -/
theorem tendsto_inversePhase_Ioi {a : ℝ} (ha : a < 1) :
    Tendsto (fun w : ℝ ↦ (inversePhase a (w : ℂ)).re) atTop atTop := by
  obtain ⟨B, _, hB⟩ := exists_bound_shiftedPhase_sub_id ha
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-B) tendsto_id)
  filter_upwards [eventually_gt_atTop (max 0 (Real.pi / 4 * (a + |a| - 2)))] with w hw
  have hw_pos : 0 < w := lt_of_le_of_lt (le_max_left _ _) hw
  have hw_mem : (w : ℂ) ∈ shiftedPhase a '' {z : ℂ | 0 < z.re} :=
    re_nonneg_subset_image_shiftedPhase ha (by simpa using hw_pos.le)
  have hz_pos : 0 < (inversePhase a (w : ℂ)).re := re_inversePhase_pos hw_mem
  have hbd := hB (inversePhase a (w : ℂ)) hz_pos.le
  rw [shiftedPhase_inversePhase hw_mem] at hbd
  have hre : |((w : ℂ) - inversePhase a (w : ℂ)).re| ≤ B := (Complex.abs_re_le_norm _).trans hbd
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  dsimp only [id_eq]
  linarith [(abs_le.mp hre).2]

end InversePhase

end Papers.arxiv_2412_19174
