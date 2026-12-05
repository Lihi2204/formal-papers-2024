/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import PaperLib.Analysis.ODE.Caratheodory

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Segment
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Regular Perturbation Base Utilities and Free-Endpoint Pontryagin Maximum Principle

Self-contained Taylor remainder bounds, radial cutoff control fields, measurable control wrappers
(`Dynamics.EkelandControl`), and the free-endpoint Pontryagin Maximum Principle for bounded
controlled Carathéodory trajectories.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Dynamics

section TaylorBounds

private lemma norm_sub_fderiv_le_of_segment_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : Differentiable ℝ f) {x y : E} {C : ℝ}
    (hC : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ C) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ C * ‖y - x‖ := by
  let L := fderiv ℝ f x
  let g : E → F := fun z ↦ f z - L z
  have hg_diff : ∀ z, HasFDerivAt g (fderiv ℝ f z - L) z :=
    fun z ↦ (hf z).hasFDerivAt.sub L.hasFDerivAt
  have hmv := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
    (f := g) (C := C) (fun z _ ↦ (hg_diff z).differentiableAt)
    (fun z hz ↦ by rw [(hg_diff z).fderiv]; exact hC z hz)
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  refine hmv.trans_eq' ?_
  congr 1; simp only [g, map_sub]; abel

/-- Second-order Taylor remainder bound for a `C²` map whose Fréchet derivative is `L`-Lipschitz on
a convex set `s`. -/
theorem norm_sub_fderiv_le_of_lipschitzOn_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : Convex ℝ s) {f : E → F} (hf : ContDiff ℝ 2 f) {L : ℝ}
    (hL : ∀ x ∈ s, ∀ y ∈ s, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖)
    (x : E) (hx : x ∈ s) (y : E) (hy : y ∈ s) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ L * ‖y - x‖ ^ 2 := by
  have hL0 : 0 ≤ L * ‖y - x‖ := by
    have h0 := hL y hy x hx; exact (norm_nonneg _).trans h0
  have hseg : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ L * ‖y - x‖ := by
    intro z hz
    have hz_s : z ∈ s := hs.segment_subset hx hy hz
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have hsub : a • x + b • y - x = b • (y - x) := by
      have h1 : a = 1 - b := by linarith
      rw [h1, sub_smul, one_smul, smul_sub]; abel
    have hle : ‖a • x + b • y - x‖ ≤ ‖y - x‖ := by
      rw [hsub, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    rcases eq_or_ne (‖y - x‖) 0 with h0 | hne
    · have hzx : a • x + b • y = x := by
        rw [h0] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
      rw [hzx, sub_self, norm_zero]; exact hL0
    · have hL_nn : 0 ≤ L := nonneg_of_mul_nonneg_left hL0 (lt_of_le_of_ne (norm_nonneg _) hne.symm)
      exact (hL _ hz_s x hx).trans (mul_le_mul_of_nonneg_left hle hL_nn)
  have h := norm_sub_fderiv_le_of_segment_bound (hf.differentiable (by norm_num)) hseg
  exact h.trans_eq (by ring)

/-- Second-order Taylor remainder bound for a `C²` real-valued function on a real Hilbert space
whose gradient is `L`-Lipschitz on a convex set `s`. -/
theorem abs_sub_inner_gradient_le_of_lipschitzOn_gradient {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {s : Set E} (hs : Convex ℝ s) {Φ : E → ℝ} (hΦ : ContDiff ℝ 2 Φ) {L : ℝ}
    (hL : ∀ x ∈ s, ∀ y ∈ s, ‖gradient Φ x - gradient Φ y‖ ≤ L * ‖x - y‖)
    (x : E) (hx : x ∈ s) (y : E) (hy : y ∈ s) :
    |Φ y - Φ x - inner ℝ (gradient Φ x) (y - x)| ≤ L * ‖y - x‖ ^ 2 := by
  have hfderiv_eq : ∀ z, fderiv ℝ Φ z = InnerProductSpace.toDual ℝ E (gradient Φ z) := fun z ↦ by
    have hd := (hΦ.differentiable (by norm_num) z).hasGradientAt.hasFDerivAt
    exact hd.fderiv
  have hLip : ∀ u ∈ s, ∀ v ∈ s, ‖fderiv ℝ Φ u - fderiv ℝ Φ v‖ ≤ L * ‖u - v‖ := fun u hu v hv ↦ by
    rw [hfderiv_eq u, hfderiv_eq v, ← map_sub, LinearIsometryEquiv.norm_map]
    exact hL u hu v hv
  have h := norm_sub_fderiv_le_of_lipschitzOn_fderiv hs hΦ hLip x hx y hy
  rw [hfderiv_eq x, InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs] at h
  exact h

end TaylorBounds

section CutoffField

/-- Regularity predicate for a globally bounded, state-Lipschitz control vector field. -/
def IsRegularControlField {E U : Type*} [NormedAddCommGroup E]
    (F : E × U → E) (M L : ℝ) : Prop :=
  0 ≤ M ∧ 0 ≤ L ∧ (∀ x u, ‖F (x, u)‖ ≤ M) ∧
    (∀ x y u, ‖F (x, u) - F (y, u)‖ ≤ L * ‖x - y‖)

theorem IsRegularControlField.nonneg_bound {E U : Type*} [NormedAddCommGroup E]
    {F : E × U → E} {M L : ℝ} (h : IsRegularControlField F M L) : 0 ≤ M := h.1

theorem IsRegularControlField.nonneg_lip {E U : Type*} [NormedAddCommGroup E]
    {F : E × U → E} {M L : ℝ} (h : IsRegularControlField F M L) : 0 ≤ L := h.2.1

theorem IsRegularControlField.norm_le {E U : Type*} [NormedAddCommGroup E]
    {F : E × U → E} {M L : ℝ} (h : IsRegularControlField F M L) (x : E) (u : U) :
    ‖F (x, u)‖ ≤ M := h.2.2.1 x u

theorem IsRegularControlField.lipschitz_state {E U : Type*} [NormedAddCommGroup E]
    {F : E × U → E} {M L : ℝ} (h : IsRegularControlField F M L) (x y : E) (u : U) :
    ‖F (x, u) - F (y, u)‖ ≤ L * ‖x - y‖ := h.2.2.2 x y u

/-- Radial retraction onto the closed ball of radius `R` around `0`. -/
noncomputable def radialRetract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (x : E) : E :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

private lemma radialRetract_mem_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (x : E) : radialRetract R x ∈ Metric.closedBall (0 : E) R := by
  rw [Metric.mem_closedBall, dist_zero_right]
  unfold radialRetract
  split_ifs with h
  · exact h
  · have hxpos : 0 < ‖x‖ := hR.trans (not_le.mp h)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hxpos.le), div_mul_cancel₀ _ hxpos.ne']

private lemma radialRetract_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {x : E} (hx : x ∈ Metric.closedBall (0 : E) R) : radialRetract R x = x := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  simp only [radialRetract, hx, ↓reduceIte]

private lemma norm_radialRetract_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (x y : E) :
    ‖radialRetract R x - radialRetract R y‖ ≤ 2 * ‖x - y‖ := by
  unfold radialRetract
  split_ifs with hx hy hy
  · linarith [norm_nonneg (x - y)]
  · have hypos : 0 < ‖y‖ := hR.trans (not_le.mp hy)
    have hid : x - (R / ‖y‖) • y = (x - y) + (1 - R / ‖y‖) • y := by
      rw [sub_smul, one_smul]; abel
    rw [hid]
    have h1 : ‖(1 - R / ‖y‖) • y‖ = ‖y‖ - R := by
      have hnn : 0 ≤ 1 - R / ‖y‖ := sub_nonneg.mpr ((div_le_one hypos).mpr (not_le.mp hy).le)
      rw [norm_smul, Real.norm_of_nonneg hnn, sub_mul, one_mul, div_mul_cancel₀ _ hypos.ne']
    have h2 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le y x
    calc ‖(x - y) + (1 - R / ‖y‖) • y‖
      _ ≤ ‖x - y‖ + ‖(1 - R / ‖y‖) • y‖ := norm_add_le _ _
      _ = ‖x - y‖ + (‖y‖ - R) := by rw [h1]
      _ ≤ ‖x - y‖ + (‖y‖ - ‖x‖) := by linarith
      _ ≤ 2 * ‖x - y‖ := by linarith
  · have hxpos : 0 < ‖x‖ := hR.trans (not_le.mp hx)
    have hid : (R / ‖x‖) • x - y = (x - y) - (1 - R / ‖x‖) • x := by
      rw [sub_smul, one_smul]; abel
    rw [hid]
    have h1 : ‖(1 - R / ‖x‖) • x‖ = ‖x‖ - R := by
      have hnn : 0 ≤ 1 - R / ‖x‖ := sub_nonneg.mpr ((div_le_one hxpos).mpr (not_le.mp hx).le)
      rw [norm_smul, Real.norm_of_nonneg hnn, sub_mul, one_mul, div_mul_cancel₀ _ hxpos.ne']
    have h2 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
    calc ‖(x - y) - (1 - R / ‖x‖) • x‖
      _ ≤ ‖x - y‖ + ‖(1 - R / ‖x‖) • x‖ := norm_sub_le _ _
      _ = ‖x - y‖ + (‖x‖ - R) := by rw [h1]
      _ ≤ ‖x - y‖ + (‖x‖ - ‖y‖) := by linarith
      _ ≤ 2 * ‖x - y‖ := by linarith
  · have hxpos : 0 < ‖x‖ := hR.trans (not_le.mp hx)
    have hypos : 0 < ‖y‖ := hR.trans (not_le.mp hy)
    have hid : (R / ‖x‖) • x - (R / ‖y‖) • y =
        (R / ‖x‖) • (x - y) + (R / ‖x‖ - R / ‖y‖) • y := by
      rw [smul_sub, sub_smul]; abel
    rw [hid]
    have h1 : ‖(R / ‖x‖) • (x - y)‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hxpos.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hxpos).mpr (not_le.mp hx).le)
    have h2 : ‖(R / ‖x‖ - R / ‖y‖) • y‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hfrac : R / ‖x‖ - R / ‖y‖ = R * (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by
        field_simp [hxpos.ne', hypos.ne']
      rw [hfrac, abs_div, abs_mul, abs_of_pos hR, abs_of_pos (mul_pos hxpos hypos)]
      have hmul : R * |‖y‖ - ‖x‖| / (‖x‖ * ‖y‖) * ‖y‖ = (R / ‖x‖) * |‖y‖ - ‖x‖| := by
        field_simp [hxpos.ne', hypos.ne']
      rw [hmul]
      calc (R / ‖x‖) * |‖y‖ - ‖x‖|
        _ ≤ 1 * |‖y‖ - ‖x‖| := mul_le_mul_of_nonneg_right
            ((div_le_one hxpos).mpr (not_le.mp hx).le) (abs_nonneg _)
        _ = |‖y‖ - ‖x‖| := one_mul _
        _ ≤ ‖y - x‖ := abs_norm_sub_norm_le y x
        _ = ‖x - y‖ := norm_sub_rev y x
    exact (norm_add_le _ _).trans (by linarith)

/-- Radial cutoff of a control vector field `F : E × U → E` to the closed ball of radius `R`. -/
noncomputable def cutoffControlField {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E × U → E) (R : ℝ) (_hR : 0 < R) (q : E × U) : E :=
  F (radialRetract R q.1, q.2)

/-- `cutoffControlField` agrees with `F` on `Metric.closedBall 0 R`. -/
theorem cutoffControlField_eq_of_mem_closedBall {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E × U → E) {R : ℝ} (hR : 0 < R) {q : E × U}
    (hq : q.1 ∈ Metric.closedBall (0 : E) R) :
    cutoffControlField F R hR q = F q := by
  simp only [cutoffControlField, radialRetract_eq_self hq]

/-- A continuous control field `F` with continuous state Fréchet derivative yields a globally
bounded, globally state-Lipschitz cutoff field on any positive radius `R`. -/
theorem exists_isRegularControlField_cutoffControlField {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [TopologicalSpace U] [CompactSpace U]
    {F : E × U → E} (hF_cont : Continuous F)
    (hF_c1 : ∀ u : U, ContDiff ℝ 1 (fun x ↦ F (x, u)))
    (hF_df : Continuous (fun q : E × U ↦ fderiv ℝ (fun x ↦ F (x, q.2)) q.1))
    {R : ℝ} (hR : 0 < R) :
    ∃ M L : ℝ, IsRegularControlField (cutoffControlField F R hR) M L := by
  have hK : IsCompact (Metric.closedBall (0 : E) R ×ˢ (Set.univ : Set U)) :=
    (isCompact_closedBall (0 : E) R).prod isCompact_univ
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hF_cont.continuousOn
  obtain ⟨L₀, hL₀⟩ := hK.exists_bound_of_continuousOn hF_df.continuousOn
  refine ⟨max M₀ 0, 2 * max L₀ 0, le_max_right _ _, by positivity, fun x u ↦ ?_, fun x y u ↦ ?_⟩
  · exact (hM₀ (radialRetract R x, u) ⟨radialRetract_mem_closedBall hR x, trivial⟩).trans
      (le_max_left _ _)
  · have hmv := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
      (f := fun z ↦ F (z, u)) (C := max L₀ 0)
      (fun z _ ↦ (hF_c1 u).differentiable one_ne_zero z)
      (fun z hz ↦ (hL₀ (z, u) ⟨hz, trivial⟩).trans (le_max_left _ _))
      (radialRetract_mem_closedBall hR y) (radialRetract_mem_closedBall hR x)
    calc ‖cutoffControlField F R hR (x, u) - cutoffControlField F R hR (y, u)‖
      _ ≤ max L₀ 0 * ‖radialRetract R x - radialRetract R y‖ := hmv
      _ ≤ max L₀ 0 * (2 * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (norm_radialRetract_sub_le hR x y) (le_max_right _ _)
      _ = 2 * max L₀ 0 * ‖x - y‖ := by ring

end CutoffField

section Pontryagin

/-- Wrapper for a.e.-strongly-measurable controls on `[a, b]` valued in `U`. -/
def EkelandControl (a b : ℝ) (U : Type*) [TopologicalSpace U] : Type _ :=
  { u : ℝ → U // AEStronglyMeasurable u (volume.restrict (Icc a b)) }

/-- Construct an `EkelandControl` from an a.e.-strongly-measurable control. -/
def EkelandControl.mk {a b : ℝ} {U : Type*} [TopologicalSpace U]
    (u : ℝ → U) (hu : AEStronglyMeasurable u (volume.restrict (Icc a b))) :
    EkelandControl a b U := ⟨u, hu⟩

/-- Representative measurable function of an `EkelandControl`. -/
def EkelandControl.rep {a b : ℝ} {U : Type*} [TopologicalSpace U]
    (w : EkelandControl a b U) : ℝ → U := w.1

/-- Measurability of `w.rep` on `[a, b]`. -/
theorem EkelandControl.aestronglyMeasurable_rep {a b : ℝ} {U : Type*} [TopologicalSpace U]
    (w : EkelandControl a b U) :
    AEStronglyMeasurable w.rep (volume.restrict (Icc a b)) := w.2

/-- `EkelandControl.mk` preserves the control a.e. on `[a, b]`. -/
theorem EkelandControl.rep_mk_ae {a b : ℝ} {U : Type*} [TopologicalSpace U]
    (u : ℝ → U) (hu : AEStronglyMeasurable u (volume.restrict (Icc a b))) :
    (EkelandControl.mk u hu).rep =ᵐ[volume.restrict (Icc a b)] u := EventuallyEq.rfl

private lemma exists_uniform_fderiv_modulus {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [TopologicalSpace U] [CompactSpace U]
    {D : E × U → E →L[ℝ] E} (hD : Continuous D) {R : ℝ}
    {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
      ∀ u : U, ‖x - y‖ < ρ → ‖D (x, u) - D (y, u)‖ < η := by
  have hloc : ∀ q : E × U, ∃ r > 0, ∃ V : Set U, IsOpen V ∧ q.2 ∈ V ∧
      ∀ x ∈ Metric.ball q.1 (2 * r), ∀ u ∈ V, ‖D (x, u) - D q‖ < η / 2 := by
    intro q
    have hmem : (D ⁻¹' Metric.ball (D q) (η / 2)) ∈ 𝓝 q :=
      hD.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hη))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨S, hS, V, hV, hSV⟩ := hmem
    obtain ⟨δ, hδ, hδS⟩ := Metric.mem_nhds_iff.mp hS
    obtain ⟨W, hWV, hWopen, hqW⟩ := mem_nhds_iff.mp hV
    refine ⟨δ / 2, half_pos hδ, W, hWopen, hqW, fun x hx u hu ↦ ?_⟩
    have hx' : x ∈ S := hδS (by simpa [two_mul, add_halves] using hx)
    have hball : D (x, u) ∈ Metric.ball (D q) (η / 2) := hSV ⟨hx', hWV hu⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hball
  choose r hr V hV_open hqV hDV using hloc
  let K : Set (E × U) := Metric.closedBall (0 : E) R ×ˢ (Set.univ : Set U)
  have hK : IsCompact K := (isCompact_closedBall (0 : E) R).prod isCompact_univ
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun q : E × U ↦ Metric.ball q.1 (r q) ×ˢ V q)
    (fun q ↦ Metric.isOpen_ball.prod (hV_open q))
    (fun q _ ↦ Set.mem_iUnion.mpr ⟨q, Metric.mem_ball_self (hr q), hqV q⟩)
  by_cases hne : s.Nonempty
  · let ρ : ℝ := s.inf' hne r
    have hρ : 0 < ρ := (Finset.lt_inf'_iff hne).mpr fun q _ ↦ hr q
    refine ⟨ρ, hρ, fun x hx y hy u hxy ↦ ?_⟩
    have hxu : (x, u) ∈ ⋃ q ∈ s, Metric.ball q.1 (r q) ×ˢ V q := hs ⟨hx, trivial⟩
    simp only [Set.mem_iUnion, Set.mem_prod] at hxu
    obtain ⟨q, hqs, hxq, huq⟩ := hxu
    have hρq : ρ ≤ r q := Finset.inf'_le r hqs
    have hx2 : x ∈ Metric.ball q.1 (2 * r q) := by
      rw [Metric.mem_ball] at hxq ⊢; linarith [hr q]
    have hy2 : y ∈ Metric.ball q.1 (2 * r q) := by
      rw [Metric.mem_ball, dist_eq_norm] at hxq ⊢
      calc ‖y - q.1‖ = ‖(y - x) + (x - q.1)‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x - q.1‖ := norm_add_le _ _
        _ = ‖x - y‖ + ‖x - q.1‖ := by rw [norm_sub_rev]
        _ < ρ + r q := add_lt_add hxy hxq
        _ ≤ 2 * r q := by linarith
    calc ‖D (x, u) - D (y, u)‖
      _ = ‖(D (x, u) - D q) - (D (y, u) - D q)‖ := by abel_nf
      _ ≤ ‖D (x, u) - D q‖ + ‖D (y, u) - D q‖ := norm_sub_le _ _
      _ < η / 2 + η / 2 := add_lt_add (hDV q x hx2 u huq) (hDV q y hy2 u huq)
      _ = η := add_halves η
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun x hx _ _ u _ ↦ ?_⟩
    have hxu : (x, u) ∈ ⋃ q ∈ s, Metric.ball q.1 (r q) ×ˢ V q := hs ⟨hx, trivial⟩
    simp [hne] at hxu

private lemma needle_variation_control {T : ℝ} {U : Type*} [TopologicalSpace U]
    (w_opt : EkelandControl 0 T U) (v : U) (τ δ : ℝ) :
    AEStronglyMeasurable (fun s ↦ if s ∈ Icc (τ - δ) τ then v else w_opt.rep s)
      (volume.restrict (Icc 0 T)) := by
  obtain ⟨g, hg, hge⟩ := w_opt.aestronglyMeasurable_rep
  have hsm : StronglyMeasurable (fun s ↦ if s ∈ Icc (τ - δ) τ then v else g s) :=
    StronglyMeasurable.ite measurableSet_Icc stronglyMeasurable_const hg
  refine hsm.aestronglyMeasurable.congr ?_
  filter_upwards [hge] with s hs
  simp only [hs]

/-- **Free-Endpoint Pontryagin Maximum Principle for Bounded Controlled Trajectories.**
Given an optimal control `w_opt` whose trajectory family `traj` solves `x(t) = x₀ + ∫ f(x, w)`
and stays strictly inside `Metric.ball 0 R`, there exists an absolutely continuous costate solving
the backward adjoint equation with `costate T = -gradient Φ (traj w_opt T)` that maximizes the
Pontryagin Hamiltonian `⟪costate t, f (traj w_opt t, v)⟫` over `v : U` almost everywhere on
`[0, T]`. -/
theorem pontryagin_maximum_principle_freeEndpoint_bounded
    {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [ProperSpace E] [TopologicalSpace U] [CompactSpace U] [SecondCountableTopology U]
    {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    {f : E × U → E} (hf_cont : Continuous f)
    (hf_c1 : ∀ u : U, ContDiff ℝ 1 (fun x ↦ f (x, u)))
    (hf_df : Continuous (fun q : E × U ↦ fderiv ℝ (fun x ↦ f (x, q.2)) q.1))
    {Φ : E → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (x₀ : E) (w_opt : EkelandControl 0 T U)
    (traj : EkelandControl 0 T U → ℝ → E)
    (htraj_cont : ∀ w, ContinuousOn (traj w) (Icc 0 T))
    (htraj_sol : ∀ w, ∀ t ∈ Icc 0 T,
      traj w t = x₀ + ∫ s in (0 : ℝ)..t, f (traj w s, w.rep s))
    (htraj_bd : ∀ w, ∀ t ∈ Icc 0 T, ‖traj w t‖ < R)
    (h_opt : ∀ w, Φ (traj w_opt T) ≤ Φ (traj w T)) :
    ∃ costate : ℝ → E,
      AbsolutelyContinuousOnInterval costate 0 T ∧
      costate T = -gradient Φ (traj w_opt T) ∧
      (∀ t ∈ Icc 0 T,
        costate t = costate T +
          ∫ s in t..T, (fderiv ℝ (fun y ↦ f (y, w_opt.rep s)) (traj w_opt s)).adjoint
            (costate s)) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v : U,
        inner ℝ (costate t) (f (traj w_opt t, v)) ≤
          inner ℝ (costate t) (f (traj w_opt t, w_opt.rep t)) := by
  classical
  let xstar : ℝ → E := traj w_opt
  let D : E × U → E →L[ℝ] E := fun q ↦ fderiv ℝ (fun y ↦ f (y, q.2)) q.1
  let A : ℝ → E →L[ℝ] E := fun s ↦ D (xstar s, w_opt.rep s)
  obtain ⟨M, L, hreg⟩ := exists_isRegularControlField_cutoffControlField hf_cont hf_c1 hf_df hR
  have hK : IsCompact (Metric.closedBall (0 : E) R ×ˢ (Set.univ : Set U)) :=
    (isCompact_closedBall (0 : E) R).prod isCompact_univ
  obtain ⟨L_df, hL_df⟩ := hK.exists_bound_of_continuousOn hf_df.continuousOn
  let L_A : ℝ := max L_df 0
  have hA_meas : AEStronglyMeasurable A (volume.restrict (Icc 0 T)) :=
    hf_df.comp_aestronglyMeasurable
      (((htraj_cont w_opt).aestronglyMeasurable measurableSet_Icc).prodMk
        w_opt.aestronglyMeasurable_rep)
  have hA_bd : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ L_A := fun s hs ↦
    (hL_df (xstar s, w_opt.rep s)
      ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (htraj_bd w_opt s hs).le,
        trivial⟩).trans (le_max_left _ _)
  have hA_norm_int : IntegrableOn (fun s ↦ ‖A s‖) (Icc 0 T) :=
    (integrableOn_const (C := L_A) (hs := measure_Icc_lt_top.ne)).mono'
      hA_meas.norm (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hA_bd s hs)
  obtain ⟨costate, hp_ac, hp_T, hp_int, -, -⟩ :=
    ODE.existsUnique_backwardAdjointSol (g := fun _ ↦ (0 : E)) hT.le hA_meas hA_norm_int
      (integrableOn_zero (μ := volume)) (-gradient Φ (xstar T))
  have hp_int' : ∀ t ∈ Icc 0 T, costate t = costate T + ∫ s in t..T, (A s).adjoint (costate s) :=
    fun t ht ↦ by simpa only [add_zero, hp_T] using hp_int t ht
  have hp_cont : ContinuousOn costate (Icc 0 T) :=
    hp_ac.continuousOn.mono (by rw [uIcc_of_le hT.le])
  obtain ⟨Mp₀, hMp₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
  let Mp : ℝ := max Mp₀ 0
  have hp_bd : ∀ s ∈ Icc 0 T, ‖costate s‖ ≤ Mp := fun s hs ↦
    (hMp₀ s hs).trans (le_max_left _ _)
  have hF_car : ∀ w : EkelandControl 0 T U,
      ODE.IsCaratheodoryLipschitzOn (fun s y ↦ cutoffControlField f R hR (y, w.rep s)) 0 T
        (fun _ ↦ L) := fun w ↦ by
    have hmeas_y : ∀ y : E, AEStronglyMeasurable (fun s ↦ cutoffControlField f R hR (y, w.rep s))
        (volume.restrict (Icc 0 T)) := fun y ↦
      (hf_cont.comp (continuous_const.prodMk continuous_id :
        Continuous (fun u : U ↦ (radialRetract R y, u)))).comp_aestronglyMeasurable
        w.aestronglyMeasurable_rep
    refine ⟨hT.le, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ hreg.nonneg_lip, hmeas_y,
      (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono' (hmeas_y 0)
        (Eventually.of_forall fun s ↦ hreg.norm_le 0 (w.rep s)),
      Eventually.of_forall fun s y₁ y₂ ↦ hreg.lipschitz_state y₁ y₂ (w.rep s)⟩
  have htraj_cut : ∀ w : EkelandControl 0 T U, ∀ t ∈ Icc 0 T,
      traj w t = x₀ + ∫ s in (0 : ℝ)..t, cutoffControlField f R hR (traj w s, w.rep s) := by
    intro w t ht
    rw [htraj_sol w t ht]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hs_mem : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hcb : traj w s ∈ Metric.closedBall (0 : E) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (htraj_bd w s hs_mem).le
    exact (cutoffControlField_eq_of_mem_closedBall f hR (q := (traj w s, w.rep s)) hcb).symm
  have h_ptwise : ∀ v : U, ∀ᵐ τ ∂volume.restrict (Icc 0 T),
      inner ℝ (costate τ) (f (xstar τ, v)) ≤ inner ℝ (costate τ) (f (xstar τ, w_opt.rep τ)) := by
    intro v
    let h_sw : ℝ → ℝ := fun s ↦ inner ℝ (costate s) (f (xstar s, v) - f (xstar s, w_opt.rep s))
    have hh_meas : AEStronglyMeasurable h_sw (volume.restrict (Icc 0 T)) :=
      continuous_inner.comp_aestronglyMeasurable
        ((hp_cont.aestronglyMeasurable measurableSet_Icc).prodMk
          ((hf_cont.comp_aestronglyMeasurable
            (((htraj_cont w_opt).aestronglyMeasurable measurableSet_Icc).prodMk
              aestronglyMeasurable_const)).sub
            (hf_cont.comp_aestronglyMeasurable
              (((htraj_cont w_opt).aestronglyMeasurable measurableSet_Icc).prodMk
                w_opt.aestronglyMeasurable_rep))))
    have hh_int : IntegrableOn h_sw (Icc 0 T) := by
      refine (integrableOn_const (C := Mp * (2 * M)) (hs := measure_Icc_lt_top.ne)).mono' hh_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hcb : xstar s ∈ Metric.closedBall (0 : E) R := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact (htraj_bd w_opt s hs).le
      have hf1 : ‖f (xstar s, v)‖ ≤ M := by
        rw [← cutoffControlField_eq_of_mem_closedBall f hR (q := (xstar s, v)) hcb]
        exact hreg.norm_le (xstar s) v
      have hf2 : ‖f (xstar s, w_opt.rep s)‖ ≤ M := by
        rw [← cutoffControlField_eq_of_mem_closedBall f hR (q := (xstar s, w_opt.rep s)) hcb]
        exact hreg.norm_le (xstar s) (w_opt.rep s)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hp_bd s hs)
        ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) (le_max_right _ _))
    have hh_iv : IntervalIntegrable h_sw volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hh_int
    have hne0 : ∀ᵐ τ : ℝ, τ ≠ 0 := by simp [ae_iff, measure_singleton]
    have hneT : ∀ᵐ τ : ℝ, τ ≠ T := by simp [ae_iff, measure_singleton]
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hh_iv.ae_hasDerivAt_integral, hne0, hneT] with τ hτ hτ0 hτT hτ_mem
    have hτ_oo : τ ∈ Ioo 0 T := ⟨hτ_mem.1.lt_of_ne' hτ0, hτ_mem.2.lt_of_ne hτT⟩
    have hderiv_τ : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, h_sw s) (h_sw τ) τ :=
      hτ (uIcc_of_le hT.le ▸ hτ_mem) 0 left_mem_uIcc
    have h_sw_nonpos : h_sw τ ≤ 0 := by
      by_contra hnot
      have hpos : 0 < h_sw τ := lt_of_not_ge hnot
      let C_tr : ℝ := 2 * M * Real.exp (L * T)
      have hC_nn : 0 ≤ C_tr := by positivity [hreg.nonneg_bound]
      let ε_tgt : ℝ := h_sw τ / 5
      have hε_pos : 0 < ε_tgt := div_pos hpos (by norm_num)
      have hΦ_diff : HasFDerivAt Φ (InnerProductSpace.toDual ℝ E (gradient Φ (xstar T)))
          (xstar T) :=
        (hΦ.differentiable one_ne_zero (xstar T)).hasGradientAt.hasFDerivAt
      have hΦ_o := hΦ_diff.isLittleO
      rw [Asymptotics.isLittleO_iff] at hΦ_o
      have hΦ_ev := Metric.eventually_nhds_iff.mp (hΦ_o (c := ε_tgt / (C_tr + 1)) (by positivity))
      obtain ⟨ρ₁, hρ₁, hρ₁_le⟩ := hΦ_ev
      obtain ⟨ρ₂, hρ₂, hρ₂_mod⟩ := exists_uniform_fderiv_modulus hf_df (R := R)
        (η := ε_tgt / ((Mp + 1) * (C_tr + 1) * (T + 1))) (by positivity)
      have h_lebesgue : Tendsto (fun δ : ℝ ↦ δ⁻¹ * ∫ s in (τ - δ)..τ, h_sw s)
          (𝓝[>] (0 : ℝ)) (𝓝 (h_sw τ)) := by
        have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv_τ
        have h1 : Tendsto (fun δ : ℝ ↦ τ - δ) (𝓝[>] (0 : ℝ)) (𝓝 τ) := by
          simpa using (tendsto_const_nhds (x := τ)).sub
            (tendsto_nhdsWithin_of_tendsto_nhds (f := id)
              (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))))
        have hcomp : Tendsto (fun δ : ℝ ↦ τ - δ) (𝓝[>] (0 : ℝ)) (𝓝[≠] τ) :=
          tendsto_nhdsWithin_iff.mpr
            ⟨h1, eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ by
              change τ - δ ≠ τ; linarith⟩
        have hlim := hslope.comp hcomp
        refine hlim.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hτ_oo.1] with δ hδ
        simp only [Function.comp_apply, slope_def_field, sub_sub_cancel_left]
        have hi1 : IntervalIntegrable h_sw volume 0 (τ - δ) :=
          hh_iv.mono_set (uIcc_subset_uIcc left_mem_uIcc
            (uIcc_of_le hT.le ▸ ⟨by linarith [hδ.2], by linarith [hδ.1, hτ_oo.2]⟩))
        have hi2 : IntervalIntegrable h_sw volume (τ - δ) τ :=
          hh_iv.mono_set (uIcc_subset_uIcc
            (uIcc_of_le hT.le ▸ ⟨by linarith [hδ.2], by linarith [hδ.1, hτ_oo.2]⟩)
            (uIcc_of_le hT.le ▸ hτ_mem))
        have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        have hsub : (∫ s in (0 : ℝ)..(τ - δ), h_sw s) - ∫ s in (0 : ℝ)..τ, h_sw s =
            -(∫ s in (τ - δ)..τ, h_sw s) := by linarith
        rw [hsub, neg_div_neg_eq, div_eq_inv_mul]
      have hleb_ev := (Metric.tendsto_nhds.mp h_lebesgue ε_tgt hε_pos)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hleb_ev
      obtain ⟨ρ₃, hρ₃, hρ₃_le⟩ := hleb_ev
      obtain ⟨δ, hδ_pos, hδ_lt_τ, hδ_lt_ρ₃, hδ_C_ρ₁, hδ_C_ρ₂, hδ_small⟩ :
          ∃ δ : ℝ, 0 < δ ∧ δ < τ ∧ δ < ρ₃ ∧ C_tr * δ < ρ₁ ∧ C_tr * δ < ρ₂ ∧
            δ ≤ ε_tgt / (2 * (Mp + 1) * (L + L_A + 1) * (C_tr + 1)) := by
        let δ₀ : ℝ := min (min (τ / 2) (ρ₃ / 2))
          (min (min (ρ₁ / (2 * (C_tr + 1))) (ρ₂ / (2 * (C_tr + 1))))
            (ε_tgt / (2 * (Mp + 1) * (L + L_A + 1) * (C_tr + 1))))
        have hMp_nn : 0 ≤ Mp := le_max_right _ _
        have hLA_nn : 0 ≤ L_A := le_max_right _ _
        have hL_nn : 0 ≤ L := hreg.nonneg_lip
        have hτ_pos : 0 < τ := hτ_oo.1
        refine ⟨δ₀, by positivity,
          (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hτ_oo.1)),
          (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hρ₃)), ?_, ?_,
          (min_le_right _ _).trans (min_le_right _ _)⟩
        · have h1 : δ₀ ≤ ρ₁ / (2 * (C_tr + 1)) :=
            (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
          have h2 : C_tr * δ₀ ≤ C_tr * (ρ₁ / (2 * (C_tr + 1))) :=
            mul_le_mul_of_nonneg_left h1 hC_nn
          have h3 : C_tr * (ρ₁ / (2 * (C_tr + 1))) < ρ₁ := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (C_tr + 1))]
            nlinarith
          exact h2.trans_lt h3
        · have h1 : δ₀ ≤ ρ₂ / (2 * (C_tr + 1)) :=
            (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
          have h2 : C_tr * δ₀ ≤ C_tr * (ρ₂ / (2 * (C_tr + 1))) :=
            mul_le_mul_of_nonneg_left h1 hC_nn
          have h3 : C_tr * (ρ₂ / (2 * (C_tr + 1))) < ρ₂ := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (C_tr + 1))]
            nlinarith
          exact h2.trans_lt h3
      let w_δ : EkelandControl 0 T U :=
        EkelandControl.mk (fun s ↦ if s ∈ Icc (τ - δ) τ then v else w_opt.rep s)
          (needle_variation_control w_opt v τ δ)
      let x_δ : ℝ → E := traj w_δ
      let z_δ : ℝ → E := fun t ↦ x_δ t - xstar t
      have hxδ0 : traj w_δ 0 = x₀ := by
        simpa only [intervalIntegral.integral_same, add_zero] using
          htraj_cut w_δ 0 (left_mem_Icc.mpr hT.le)
      have hxstar0 : traj w_opt 0 = x₀ := by
        simpa only [intervalIntegral.integral_same, add_zero] using
          htraj_cut w_opt 0 (left_mem_Icc.mpr hT.le)
      have hz_bd : ∀ t ∈ Icc 0 T, ‖z_δ t‖ ≤ C_tr * δ := by
        intro t ht
        have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral
          (f₂ := fun s y ↦ cutoffControlField f R hR (y, w_opt.rep s))
          (hF_car w_δ) (htraj_cont w_δ) (htraj_cont w_opt)
          ((hF_car w_opt).integrableOn_comp (htraj_cont w_opt))
          (fun r hr ↦ by rw [hxδ0]; exact htraj_cut w_δ r hr)
          (fun r hr ↦ by rw [hxstar0]; exact htraj_cut w_opt r hr)
          t ht
        rw [hxδ0, hxstar0, sub_self, norm_zero, zero_add] at hgr
        have hint_le : (∫ s in (0 : ℝ)..t,
            ‖cutoffControlField f R hR (xstar s, w_δ.rep s) -
              cutoffControlField f R hR (xstar s, w_opt.rep s)‖) ≤ 2 * M * δ := by
          have hpt : ∀ s ∈ Icc 0 T,
              ‖cutoffControlField f R hR (xstar s, w_δ.rep s) -
                cutoffControlField f R hR (xstar s, w_opt.rep s)‖ ≤
                (Icc (τ - δ) τ).indicator (fun _ ↦ 2 * M) s := fun s _ ↦ by
            by_cases hs : s ∈ Icc (τ - δ) τ
            · rw [Set.indicator_of_mem hs]
              have h1 := hreg.norm_le (xstar s) (w_δ.rep s)
              have h2 := hreg.norm_le (xstar s) (w_opt.rep s)
              exact (norm_sub_le _ _).trans (by linarith)
            · rw [Set.indicator_of_notMem hs]
              have hweq : w_δ.rep s = w_opt.rep s := by
                change (if s ∈ Icc (τ - δ) τ then v else w_opt.rep s) = w_opt.rep s
                simp [hs]
              rw [hweq, sub_self, norm_zero]
          have hind_int : IntervalIntegrable ((Icc (τ - δ) τ).indicator (fun _ ↦ 2 * M))
              volume 0 t :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
              ((integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Icc)
          have hlhs_int : IntervalIntegrable (fun s ↦
              ‖cutoffControlField f R hR (xstar s, w_δ.rep s) -
                cutoffControlField f R hR (xstar s, w_opt.rep s)‖) volume 0 t :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
              (((((hF_car w_δ).integrableOn_comp (htraj_cont w_opt)).sub
                ((hF_car w_opt).integrableOn_comp (htraj_cont w_opt))).mono_set
                (Icc_subset_Icc_right ht.2)).norm)
          have hle1 : (∫ s in (0 : ℝ)..t,
              ‖cutoffControlField f R hR (xstar s, w_δ.rep s) -
                cutoffControlField f R hR (xstar s, w_opt.rep s)‖) ≤
              ∫ s in (0 : ℝ)..t, (Icc (τ - δ) τ).indicator (fun _ ↦ 2 * M) s :=
            intervalIntegral.integral_mono_on ht.1 hlhs_int hind_int
              fun s hs ↦ hpt s ⟨hs.1, hs.2.trans ht.2⟩
          have hle2 : (∫ s in (0 : ℝ)..t, (Icc (τ - δ) τ).indicator (fun _ ↦ 2 * M) s) ≤
              ∫ s in (0 : ℝ)..T, (Icc (τ - δ) τ).indicator (fun _ ↦ 2 * M) s :=
            intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
              (Eventually.of_forall fun s ↦ Set.indicator_nonneg
                (fun _ _ ↦ by linarith [hreg.nonneg_bound]) s)
              ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
                ((integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Icc))
          have heq_ind : (∫ s in (0 : ℝ)..T, (Icc (τ - δ) τ).indicator (fun _ ↦ 2 * M) s) =
              2 * M * δ := by
            have hsub_ind : Icc (τ - δ) τ ⊆ Ioc 0 T :=
              fun s hs ↦ ⟨by linarith [hs.1, hδ_lt_τ], hs.2.trans hτ_oo.2.le⟩
            rw [intervalIntegral.integral_of_le hT.le,
              MeasureTheory.integral_indicator measurableSet_Icc,
              Measure.restrict_restrict measurableSet_Icc,
              Set.inter_eq_left.mpr hsub_ind,
              MeasureTheory.setIntegral_const, smul_eq_mul,
              Real.volume_real_Icc_of_le (by linarith)]
            ring
          exact hle1.trans (hle2.trans_eq heq_ind)
        have hexp_le : Real.exp (∫ s in (0 : ℝ)..t, L) ≤ Real.exp (L * T) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
          exact Real.exp_le_exp.mpr (by nlinarith [ht.2, hreg.nonneg_lip])
        exact hgr.trans (by
          calc (∫ s in (0 : ℝ)..t,
                ‖cutoffControlField f R hR (xstar s, w_δ.rep s) -
                  cutoffControlField f R hR (xstar s, w_opt.rep s)‖) *
                Real.exp (∫ s in (0 : ℝ)..t, L)
            _ ≤ (2 * M * δ) * Real.exp (L * T) :=
                mul_le_mul hint_le hexp_le (Real.exp_nonneg _) (by positivity [hreg.nonneg_bound])
            _ = C_tr * δ := by dsimp only [C_tr]; ring)
      have hz_zero_left : ∀ s ∈ Icc 0 (τ - δ), z_δ s = 0 := by
        intro s hs
        have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral
          (f₂ := fun s y ↦ cutoffControlField f R hR (y, w_opt.rep s))
          (hF_car w_δ) (htraj_cont w_δ) (htraj_cont w_opt)
          ((hF_car w_opt).integrableOn_comp (htraj_cont w_opt))
          (fun r hr ↦ by rw [hxδ0]; exact htraj_cut w_δ r hr)
          (fun r hr ↦ by rw [hxstar0]; exact htraj_cut w_opt r hr)
          s ⟨hs.1, hs.2.trans (by linarith [hτ_oo.2])⟩
        have hint0 : (∫ r in (0 : ℝ)..s,
            ‖cutoffControlField f R hR (xstar r, w_δ.rep r) -
              cutoffControlField f R hR (xstar r, w_opt.rep r)‖) = 0 := by
          trans (∫ _ in (0 : ℝ)..s, (0 : ℝ))
          · refine intervalIntegral.integral_congr_ae ?_
            have hne : ∀ᵐ r : ℝ, r ≠ τ - δ := by simp [ae_iff, measure_singleton]
            filter_upwards [hne] with r hr hmem
            rw [uIoc_of_le hs.1] at hmem
            have hnot : r ∉ Icc (τ - δ) τ := fun h ↦ hr (le_antisymm (hmem.2.trans hs.2) h.1)
            have hweq : w_δ.rep r = w_opt.rep r := by
              change (if r ∈ Icc (τ - δ) τ then v else w_opt.rep r) = w_opt.rep r
              simp [hnot]
            rw [hweq, sub_self, norm_zero]
          · exact intervalIntegral.integral_zero
        rw [hxδ0, hxstar0, sub_self, norm_zero, hint0, add_zero, zero_mul] at hgr
        exact norm_le_zero_iff.mp hgr
      let r_δ : ℝ → E := fun s ↦
        cutoffControlField f R hR (x_δ s, w_δ.rep s) -
          cutoffControlField f R hR (xstar s, w_opt.rep s) - A s (z_δ s)
      have hr_int : IntegrableOn r_δ (Icc 0 T) := by
        have h1 := (hF_car w_δ).integrableOn_comp (htraj_cont w_δ)
        have h2 := (hF_car w_opt).integrableOn_comp (htraj_cont w_opt)
        have h3 : IntegrableOn (fun s ↦ A s (z_δ s)) (Icc 0 T) := by
          simpa only [add_zero, Pi.sub_apply] using
            (ODE.isCaratheodoryLipschitzOn_linear hT.le hA_meas hA_norm_int
              (integrableOn_zero (μ := volume))).integrableOn_comp
              ((htraj_cont w_δ).sub (htraj_cont w_opt))
        exact (h1.sub h2).sub h3
      have hz_eq : ∀ t ∈ Icc 0 T, z_δ t = z_δ 0 + ∫ s in (0 : ℝ)..t, (A s (z_δ s) + r_δ s) := by
        intro t ht
        have h0 : z_δ 0 = 0 := hz_zero_left 0 ⟨le_rfl, by linarith⟩
        rw [h0, zero_add]
        have hi1 : IntervalIntegrable (fun s ↦ cutoffControlField f R hR (x_δ s, w_δ.rep s))
            volume 0 t :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            (((hF_car w_δ).integrableOn_comp (htraj_cont w_δ)).mono_set (Icc_subset_Icc_right ht.2))
        have hi2 : IntervalIntegrable (fun s ↦ cutoffControlField f R hR (xstar s, w_opt.rep s))
            volume 0 t :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            (((hF_car w_opt).integrableOn_comp (htraj_cont w_opt)).mono_set
              (Icc_subset_Icc_right ht.2))
        change traj w_δ t - traj w_opt t = _
        rw [htraj_cut w_δ t ht, htraj_cut w_opt t ht, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub hi1 hi2]
        exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [r_δ]; abel
      have hdual := ODE.inner_adjoint_sub_eq_integral (g := fun _ ↦ (0 : E)) hT.le hA_meas
        hA_norm_int hr_int (integrableOn_zero (μ := volume))
        ((htraj_cont w_δ).sub (htraj_cont w_opt)) hp_cont hz_eq
        (fun t ht ↦ by simpa only [add_zero] using hp_int' t ht)
      have h0 : z_δ 0 = 0 := hz_zero_left 0 ⟨le_rfl, by linarith⟩
      change inner ℝ (costate T) (z_δ T) - inner ℝ (costate 0) (z_δ 0) =
        ∫ s in (0 : ℝ)..T, (inner ℝ (costate s) (r_δ s) - inner ℝ (0 : E) (z_δ s)) at hdual
      simp only [h0, inner_zero_right, inner_zero_left, sub_zero] at hdual
      have hpr_int : IntervalIntegrable (fun s ↦ inner ℝ (costate s) (r_δ s)) volume 0 T := by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr ?_
        refine (hr_int.norm.const_mul Mp).mono'
          (continuous_inner.comp_aestronglyMeasurable
            ((hp_cont.aestronglyMeasurable measurableSet_Icc).prodMk
              hr_int.aestronglyMeasurable)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hp_bd s hs) (norm_nonneg _))
      have hτδ_mem : τ - δ ∈ Icc 0 T := ⟨by linarith, by linarith [hτ_oo.2]⟩
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hpr_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT.le ▸ hτδ_mem)))
        (hpr_int.mono_set (uIcc_subset_uIcc (uIcc_of_le hT.le ▸ hτδ_mem)
          (uIcc_of_le hT.le ▸ hτ_mem)))
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hpr_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT.le ▸ hτ_mem)))
        (hpr_int.mono_set (uIcc_subset_uIcc (uIcc_of_le hT.le ▸ hτ_mem) right_mem_uIcc))
      have hint_left : (∫ s in (0 : ℝ)..(τ - δ), inner ℝ (costate s) (r_δ s)) = 0 := by
        trans (∫ _ in (0 : ℝ)..(τ - δ), (0 : ℝ))
        · refine intervalIntegral.integral_congr_ae ?_
          have hne : ∀ᵐ s : ℝ, s ≠ τ - δ := by simp [ae_iff, measure_singleton]
          filter_upwards [hne] with s hs hmem
          rw [uIoc_of_le (by linarith : (0 : ℝ) ≤ τ - δ)] at hmem
          have hz0 : z_δ s = 0 := hz_zero_left s ⟨hmem.1.le, hmem.2⟩
          have hxeq : x_δ s = xstar s := sub_eq_zero.mp hz0
          have hnot : s ∉ Icc (τ - δ) τ := fun h ↦ hs (le_antisymm hmem.2 h.1)
          have hweq : w_δ.rep s = w_opt.rep s := by
            change (if s ∈ Icc (τ - δ) τ then v else w_opt.rep s) = w_opt.rep s
            simp [hnot]
          simp only [r_δ, hxeq, hweq, hz0, map_zero, sub_self, inner_zero_right]
        · exact intervalIntegral.integral_zero
      have h_mid : (∫ s in (τ - δ)..τ, inner ℝ (costate s) (r_δ s)) ≥
          (h_sw τ - 2 * ε_tgt) * δ := by
        have h_leb_bd : |δ⁻¹ * (∫ s in (τ - δ)..τ, h_sw s) - h_sw τ| < ε_tgt := by
          have h := hρ₃_le (y := δ) (by simpa [Real.dist_eq, abs_of_pos hδ_pos] using hδ_lt_ρ₃)
            hδ_pos
          simpa [Real.dist_eq] using h
        have h_sw_int : (h_sw τ - ε_tgt) * δ ≤ ∫ s in (τ - δ)..τ, h_sw s := by
          have h1 : h_sw τ - ε_tgt ≤ δ⁻¹ * ∫ s in (τ - δ)..τ, h_sw s :=
            by linarith [(abs_lt.mp h_leb_bd).1]
          have h2 := mul_le_mul_of_nonneg_right h1 hδ_pos.le
          rwa [mul_comm (δ⁻¹), mul_assoc, inv_mul_cancel₀ hδ_pos.ne', mul_one] at h2
        have h_err : |(∫ s in (τ - δ)..τ, inner ℝ (costate s) (r_δ s)) -
            ∫ s in (τ - δ)..τ, h_sw s| ≤ ε_tgt * δ := by
          have h1 : IntervalIntegrable (fun s ↦ inner ℝ (costate s) (r_δ s)) volume (τ - δ) τ :=
            hpr_int.mono_set (uIcc_subset_uIcc (uIcc_of_le hT.le ▸ hτδ_mem)
              (uIcc_of_le hT.le ▸ hτ_mem))
          have h2 : IntervalIntegrable h_sw volume (τ - δ) τ :=
            hh_iv.mono_set (uIcc_subset_uIcc (uIcc_of_le hT.le ▸ hτδ_mem)
              (uIcc_of_le hT.le ▸ hτ_mem))
          rw [← intervalIntegral.integral_sub h1 h2, ← Real.norm_eq_abs]
          have hpt : ∀ s ∈ Ioc (τ - δ) τ,
              ‖inner ℝ (costate s) (r_δ s) - h_sw s‖ ≤ Mp * ((L + L_A) * (C_tr * δ)) := by
            intro s hs
            have hs_Icc : s ∈ Icc (τ - δ) τ := ⟨hs.1.le, hs.2⟩
            have hs_T : s ∈ Icc 0 T := ⟨by linarith [hs.1], hs.2.trans hτ_oo.2.le⟩
            have hweq : w_δ.rep s = v := by
              change (if s ∈ Icc (τ - δ) τ then v else w_opt.rep s) = v; simp [hs_Icc]
            have hcb1 : x_δ s ∈ Metric.closedBall (0 : E) R := by
              rw [Metric.mem_closedBall, dist_zero_right]; exact (htraj_bd w_δ s hs_T).le
            have hcb2 : xstar s ∈ Metric.closedBall (0 : E) R := by
              rw [Metric.mem_closedBall, dist_zero_right]; exact (htraj_bd w_opt s hs_T).le
            have hdiff : inner ℝ (costate s) (r_δ s) - h_sw s =
                inner ℝ (costate s) (f (x_δ s, v) - f (xstar s, v) - A s (z_δ s)) := by
              dsimp only [r_δ, h_sw]
              rw [hweq, cutoffControlField_eq_of_mem_closedBall f hR (q := (x_δ s, v)) hcb1,
                cutoffControlField_eq_of_mem_closedBall f hR (q := (xstar s, w_opt.rep s)) hcb2,
                ← inner_sub_right]
              congr 1; abel
            rw [hdiff, Real.norm_eq_abs]
            have hlip : ‖f (x_δ s, v) - f (xstar s, v)‖ ≤ L * ‖z_δ s‖ := by
              rw [← cutoffControlField_eq_of_mem_closedBall f hR (q := (x_δ s, v)) hcb1,
                ← cutoffControlField_eq_of_mem_closedBall f hR (q := (xstar s, v)) hcb2]
              exact hreg.lipschitz_state (x_δ s) (xstar s) v
            have hAn : ‖A s (z_δ s)‖ ≤ L_A * ‖z_δ s‖ :=
              ((A s).le_opNorm (z_δ s)).trans
                (mul_le_mul_of_nonneg_right (hA_bd s hs_T) (norm_nonneg _))
            have hvec : ‖f (x_δ s, v) - f (xstar s, v) - A s (z_δ s)‖ ≤
                (L + L_A) * (C_tr * δ) := by
              calc ‖f (x_δ s, v) - f (xstar s, v) - A s (z_δ s)‖
                _ ≤ ‖f (x_δ s, v) - f (xstar s, v)‖ + ‖A s (z_δ s)‖ := norm_sub_le _ _
                _ ≤ L * ‖z_δ s‖ + L_A * ‖z_δ s‖ := add_le_add hlip hAn
                _ = (L + L_A) * ‖z_δ s‖ := by ring
                _ ≤ (L + L_A) * (C_tr * δ) :=
                    mul_le_mul_of_nonneg_left (hz_bd s hs_T)
                      (add_nonneg hreg.nonneg_lip (le_max_right _ _))
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul (hp_bd s hs_T) hvec (norm_nonneg _) (le_max_right _ _))
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := τ - δ) (b := τ)
            (C := Mp * ((L + L_A) * (C_tr * δ))) fun s hs ↦ by
              rw [uIoc_of_le (by linarith)] at hs; exact hpt s hs
          rw [show |τ - (τ - δ)| = δ by rw [sub_sub_cancel, abs_of_pos hδ_pos]] at hnorm
          refine hnorm.trans ?_
          have hprod : Mp * ((L + L_A) * C_tr) ≤ (Mp + 1) * (L + L_A + 1) * (C_tr + 1) := by
            have hMp_nn : 0 ≤ Mp := le_max_right _ _
            have hL_nn : 0 ≤ L + L_A := add_nonneg hreg.nonneg_lip (le_max_right _ _)
            nlinarith [mul_nonneg hMp_nn hL_nn, mul_nonneg hL_nn hC_nn, mul_nonneg hMp_nn hC_nn]
          have h1 : (Mp + 1) * (L + L_A + 1) * (C_tr + 1) * δ ≤ ε_tgt / 2 := by
            have := mul_le_mul_of_nonneg_left hδ_small
              (show 0 ≤ (Mp + 1) * (L + L_A + 1) * (C_tr + 1) by
                have : 0 ≤ Mp := le_max_right _ _
                have : 0 ≤ L + L_A := add_nonneg hreg.nonneg_lip (le_max_right _ _)
                positivity)
            refine this.trans_eq ?_
            have hpos : (Mp + 1) * (L + L_A + 1) * (C_tr + 1) ≠ 0 := by
              have : 0 ≤ Mp := le_max_right _ _
              have : 0 ≤ L + L_A := add_nonneg hreg.nonneg_lip (le_max_right _ _)
              positivity
            have hmul : 2 * (Mp + 1) * (L + L_A + 1) * (C_tr + 1) =
                2 * ((Mp + 1) * (L + L_A + 1) * (C_tr + 1)) := by ring
            rw [hmul, ← mul_div_assoc, mul_comm _ ε_tgt, mul_div_mul_right _ _ hpos]
          nlinarith [mul_le_mul_of_nonneg_right hprod (sq_nonneg δ)]
        linarith [(abs_le.mp h_err).1]
      have h_right : |∫ s in τ..T, inner ℝ (costate s) (r_δ s)| ≤ ε_tgt * δ := by
        rw [← Real.norm_eq_abs]
        have hpt : ∀ s ∈ Ioc τ T,
            ‖inner ℝ (costate s) (r_δ s)‖ ≤
              Mp * (ε_tgt / ((Mp + 1) * (C_tr + 1) * (T + 1)) * (C_tr * δ)) := by
          intro s hs
          have hs_T : s ∈ Icc 0 T := ⟨hτ_oo.1.le.trans hs.1.le, hs.2⟩
          have hnot : s ∉ Icc (τ - δ) τ := fun h ↦ not_lt.mpr h.2 hs.1
          have hweq : w_δ.rep s = w_opt.rep s := by
            change (if s ∈ Icc (τ - δ) τ then v else w_opt.rep s) = w_opt.rep s
            simp [hnot]
          have hcb1 : x_δ s ∈ Metric.closedBall (0 : E) R := by
            rw [Metric.mem_closedBall, dist_zero_right]; exact (htraj_bd w_δ s hs_T).le
          have hcb2 : xstar s ∈ Metric.closedBall (0 : E) R := by
            rw [Metric.mem_closedBall, dist_zero_right]; exact (htraj_bd w_opt s hs_T).le
          have hr_eq : r_δ s = f (x_δ s, w_opt.rep s) - f (xstar s, w_opt.rep s) -
              fderiv ℝ (fun y ↦ f (y, w_opt.rep s)) (xstar s) (x_δ s - xstar s) := by
            dsimp only [r_δ, A, D, z_δ]
            rw [hweq, cutoffControlField_eq_of_mem_closedBall f hR (q := (x_δ s, w_opt.rep s)) hcb1,
              cutoffControlField_eq_of_mem_closedBall f hR (q := (xstar s, w_opt.rep s)) hcb2]
          have hseg : ∀ z ∈ segment ℝ (xstar s) (x_δ s),
              ‖fderiv ℝ (fun y ↦ f (y, w_opt.rep s)) z -
                fderiv ℝ (fun y ↦ f (y, w_opt.rep s)) (xstar s)‖ ≤
                ε_tgt / ((Mp + 1) * (C_tr + 1) * (T + 1)) := by
            intro z hz
            have hz_cb : z ∈ Metric.closedBall (0 : E) R :=
              (convex_closedBall (0 : E) R).segment_subset hcb2 hcb1 hz
            obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
            have hsub : a • xstar s + b • x_δ s - xstar s = b • z_δ s := by
              have h1 : a = 1 - b := by linarith
              rw [h1, sub_smul, one_smul, smul_sub]; abel
            have hdist : ‖a • xstar s + b • x_δ s - xstar s‖ < ρ₂ := by
              rw [hsub, norm_smul, Real.norm_of_nonneg hb]
              exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans_lt
                ((hz_bd s hs_T).trans_lt hδ_C_ρ₂)
            exact (hρ₂_mod _ hz_cb _ hcb2 (w_opt.rep s) hdist).le
          have hrem := norm_sub_fderiv_le_of_segment_bound
            ((hf_c1 (w_opt.rep s)).differentiable one_ne_zero) hseg
          rw [← hr_eq] at hrem
          have hrem' : ‖r_δ s‖ ≤ ε_tgt / ((Mp + 1) * (C_tr + 1) * (T + 1)) * (C_tr * δ) :=
            hrem.trans (mul_le_mul_of_nonneg_left (hz_bd s hs_T) (by
              have : 0 ≤ Mp := le_max_right _ _
              positivity))
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hp_bd s hs_T) hrem' (norm_nonneg _) (le_max_right _ _))
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := τ) (b := T)
          (C := Mp * (ε_tgt / ((Mp + 1) * (C_tr + 1) * (T + 1)) * (C_tr * δ))) fun s hs ↦ by
            rw [uIoc_of_le hτ_oo.2.le] at hs; exact hpt s hs
        rw [abs_of_nonneg (sub_nonneg.mpr hτ_oo.2.le)] at hnorm
        refine hnorm.trans ?_
        have hMp_nn : 0 ≤ Mp := le_max_right _ _
        have h1 : Mp * C_tr * (T - τ) ≤ (Mp + 1) * (C_tr + 1) * (T + 1) := by
          nlinarith [mul_nonneg hMp_nn hC_nn, hτ_oo.1, hτ_oo.2]
        have hden : 0 < (Mp + 1) * (C_tr + 1) * (T + 1) := by positivity
        calc Mp * (ε_tgt / ((Mp + 1) * (C_tr + 1) * (T + 1)) * (C_tr * δ)) * (T - τ)
          _ = (Mp * C_tr * (T - τ)) / ((Mp + 1) * (C_tr + 1) * (T + 1)) * (ε_tgt * δ) := by ring
          _ ≤ 1 * (ε_tgt * δ) :=
            mul_le_mul_of_nonneg_right ((div_le_one hden).mpr h1) (by positivity)
          _ = ε_tgt * δ := one_mul _
      have h_lhs_le : inner ℝ (costate T) (z_δ T) ≤ ε_tgt * δ := by
        have hopt_diff : 0 ≤ Φ (x_δ T) - Φ (xstar T) := sub_nonneg.mpr (h_opt w_δ)
        have hT_mem : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
        have hdist : dist (x_δ T) (xstar T) < ρ₁ := by
          rw [dist_eq_norm]; exact (hz_bd T hT_mem).trans_lt hδ_C_ρ₁
        have hlit := hρ₁_le hdist
        simp only [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs] at hlit
        have hlit' : |Φ (x_δ T) - Φ (xstar T) - inner ℝ (gradient Φ (xstar T)) (z_δ T)| ≤
            ε_tgt * δ := by
          have h1 : ε_tgt / (C_tr + 1) * ‖z_δ T‖ ≤ ε_tgt / (C_tr + 1) * (C_tr * δ) :=
            mul_le_mul_of_nonneg_left (hz_bd T hT_mem) (by positivity)
          have h2 : ε_tgt / (C_tr + 1) * (C_tr * δ) ≤ ε_tgt * δ := by
            have : C_tr / (C_tr + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
            calc ε_tgt / (C_tr + 1) * (C_tr * δ)
              _ = C_tr / (C_tr + 1) * (ε_tgt * δ) := by ring
              _ ≤ 1 * (ε_tgt * δ) := mul_le_mul_of_nonneg_right this (by positivity)
              _ = ε_tgt * δ := one_mul _
          exact hlit.trans (h1.trans h2)
        have hpT_inner : inner ℝ (costate T) (z_δ T) = -inner ℝ (gradient Φ (xstar T)) (z_δ T) := by
          rw [hp_T, inner_neg_left]
        linarith [(abs_le.mp hlit').2]
      have htotal : inner ℝ (costate T) (z_δ T) =
          (∫ s in (τ - δ)..τ, inner ℝ (costate s) (r_δ s)) +
            ∫ s in τ..T, inner ℝ (costate s) (r_δ s) := by
        rw [hdual, ← hsplit2, ← hsplit1, hint_left, zero_add]
      have hcontra : (h_sw τ - 3 * ε_tgt) * δ ≤ ε_tgt * δ := by
        linarith [(abs_le.mp h_right).1]
      have : h_sw τ - 3 * ε_tgt ≤ ε_tgt := le_of_mul_le_mul_right hcontra hδ_pos
      dsimp only [ε_tgt] at this
      linarith
    have h_sw_eq : h_sw τ =
        inner ℝ (costate τ) (f (xstar τ, v)) - inner ℝ (costate τ) (f (xstar τ, w_opt.rep τ)) :=
      inner_sub_right _ _ _
    linarith
  obtain ⟨D_set, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense U
  have h_ae_dense : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v ∈ D_set,
      inner ℝ (costate t) (f (xstar t, v)) ≤ inner ℝ (costate t) (f (xstar t, w_opt.rep t)) :=
    (ae_ball_iff hD_cnt).mpr fun v _ ↦ h_ptwise v
  refine ⟨costate, hp_ac, hp_T, hp_int', ?_⟩
  filter_upwards [h_ae_dense] with t ht v
  have hcont_v : Continuous (fun u : U ↦ inner ℝ (costate t) (f (xstar t, u))) :=
    continuous_const.inner (hf_cont.comp (Continuous.prodMk continuous_const continuous_id))
  have hclosed : IsClosed {u : U |
      inner ℝ (costate t) (f (xstar t, u)) ≤ inner ℝ (costate t) (f (xstar t, w_opt.rep t))} :=
    isClosed_le hcont_v continuous_const
  have hmem : v ∈ closure D_set := by rw [hD_dense.closure_eq]; exact Set.mem_univ v
  exact hclosed.closure_subset_iff.mpr (fun u hu ↦ ht u hu) hmem

end Pontryagin

end Dynamics
