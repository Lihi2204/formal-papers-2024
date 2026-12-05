module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. B. Mitchell, Linh Nguyen,
   "Multirobot Watchman Routes in a Simple Polygon", arXiv:2405.21034,
   https://arxiv.org/abs/2405.21034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_21034.OrthogonalCutDisjoint

import Mathlib.Data.Finset.Sort
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Geometry.Polygon.Simple
import TauCeti.Topology.FilledHull

/-!
# Essential-Cut Separation and Canonical Boundary Order (Section 3)

This module proves that open segments along one essential cut with endpoints in the reachable/cut
side of another remain in the reachable side, and constructs the canonical strict boundary ordering
`essentialCutOrd` around `∂P \ {s}`.

## Main results
* `openSegment_subset_cutReachable_of_essentialCuts`: open segments of one cut avoiding another's
  pocket stay strictly in its reachable region.
* `essentialCutOrd`: canonical boundary ordering of `essentialCuts P s` around `∂P \ {s}`.
-/

namespace Papers.arxiv_2405_21034

open Set Metric Filter Topology TauCeti
open scoped ENNReal unitInterval

public section

private lemma not_both_sides_cutReachable_of_halfBall {P : SimplePolygon ℝ ℂ}
    [NeZero P.numVertices] (hP : IsOrthogonalPolygon P) {s : ℂ}
    {c₂ : Fin P.numVertices × Bool} (hc₂ : c₂ ∈ essentialCuts P s)
    {d₁ : ℂ} (hd₁ : (d₁.re = 0 ∧ |d₁.im| = 1) ∨ (|d₁.re| = 1 ∧ d₁.im = 0))
    (horth : dot2 d₁ (cutDir P c₂.1 c₂.2) = 0)
    {z : ℂ} {t_z : ℝ} (ht_z : t_z ∈ Icc 0 (cutMaxParam P c₂.1 c₂.2))
    (hz_eq : z = cutStart P c₂.1 c₂.2 + t_z • cutDir P c₂.1 c₂.2)
    {δ₀ r sgn0 : ℝ} (hδ₀ : 0 < δ₀) (hr : 0 < r) (hsgn0 : sgn0 = 1 ∨ sgn0 = -1)
    (hreach : ∀ τ ∈ Ioo 0 δ₀,
      z + τ • d₁ ∈ cutReachable P s (cutSegment P c₂.1 c₂.2) ∧
      z - τ • d₁ ∈ cutReachable P s (cutSegment P c₂.1 c₂.2))
    (hhalf : { q ∈ ball z r | 0 < sgn0 * dot2 (cutDir P c₂.1 c₂.2) (q - z) } ⊆ polygonInterior P)
    (hneg_pos : sgn0 = -1 → 0 < t_z) : False := by
  have hess₂ := isEssentialCut_of_mem_essentialCuts hc₂
  obtain ⟨hf₂, hfl₂, _, _, _, _, hC₂_sub, _⟩ := cutSegment_properties hP s c₂.1 c₂.2 hess₂.1.1
  let v₂ := cutStart P c₂.1 c₂.2
  let d₂ := cutDir P c₂.1 c₂.2
  let M₂ := cutMaxParam P c₂.1 c₂.2
  have hM₂ : 0 < M₂ := lt_of_lt_of_le hf₂ hfl₂
  have hd₂_ax := cutDir_axis_unit hP c₂.1 c₂.2
  have hd₂_norm : ‖d₂‖ = 1 := cutDir_norm_eq_one hP c₂.1 c₂.2
  have hd₁_norm : ‖d₁‖ = 1 := by
    have hsq : ‖d₁‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      rcases hd₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, zero_mul, zero_add, ← sq, ← sq_abs, h2, one_pow]
      · rw [h2, zero_mul, add_zero, ← sq, ← sq_abs, h1, one_pow]
    nlinarith [norm_nonneg d₁]
  obtain ⟨hd11, hd22, _, hdot_le⟩ := dot2_ortho_basis hd₁ hd₂_ax horth
  have hparam : ∀ w : ℂ, w ∈ cutSegment P c₂.1 c₂.2 ↔
      ∃ t ∈ Icc 0 M₂, w = v₂ + t • d₂ := fun w ↦ by
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨b * M₂, ⟨mul_nonneg hb hM₂.le, by nlinarith⟩, ?_⟩
      change a • v₂ + b • (v₂ + M₂ • d₂) = _
      simp only [Complex.real_smul]; push_cast
      linear_combination v₂ * (by exact_mod_cast hab : (a : ℂ) + (b : ℂ) = 1)
    · rintro ⟨t, ht, rfl⟩
      let b := t / M₂
      refine ⟨1 - b, b, sub_nonneg.mpr ((div_le_one hM₂).mpr ht.2), div_nonneg ht.1 hM₂.le, by ring,
        ?_⟩
      change (1 - b) • v₂ + b • (v₂ + M₂ • d₂) = _
      dsimp only [b]; simp only [Complex.real_smul]; push_cast; field_simp [hM₂.ne']; ring
  have hsgn0_sq : sgn0 * sgn0 = 1 := by rcases hsgn0 with rfl | rfl <;> norm_num
  have hsgn0_abs : |sgn0| = 1 := by rcases hsgn0 with rfl | rfl <;> norm_num
  have hroom : ∃ η > 0, t_z + sgn0 * η ∈ Icc 0 M₂ := by
    rcases hsgn0 with rfl | rfl
    · have ht_lt : t_z < M₂ := by
        by_contra hge
        have hteq : t_z = M₂ := le_antisymm ht_z.2 (not_lt.mp hge)
        have hle := le_cutMaxParam hP c₂.1 c₂.2 (show 0 ≤ M₂ + r / 2 by linarith) (fun τ hτ ↦ by
          rcases le_or_gt τ M₂ with h1 | h2
          · exact hC₂_sub ((hparam _).mpr ⟨τ, ⟨hτ.1, h1⟩, rfl⟩)
          · have hpt : v₂ + τ • d₂ = z + (τ - M₂) • d₂ := by
              rw [hz_eq, hteq]; simp only [Complex.real_smul]; push_cast; ring
            rw [hpt]; apply polygonInterior_subset_polygonRegion P; apply hhalf
            refine ⟨?_, ?_⟩
            · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                abs_of_pos (by linarith), hd₂_norm, mul_one]; linarith [hτ.2]
            · rw [one_mul, add_sub_cancel_left]
              have : dot2 d₂ ((τ - M₂) • d₂) = (τ - M₂) * dot2 d₂ d₂ := by
                simp only [dot2_eq_re_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
                  Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
              rw [this, hd22, mul_one]; linarith)
        linarith
      exact ⟨(M₂ - t_z) / 2, by linarith, by linarith [ht_z.1], by linarith⟩
    · have hpos_tz := hneg_pos rfl
      exact ⟨t_z / 2, by linarith, by linarith, by linarith [ht_z.2]⟩
  obtain ⟨η, hη, hη_mem⟩ := hroom
  let ε : ℝ := min η (min (r / 4) δ₀)
  have hε : 0 < ε := lt_min hη (lt_min (by linarith) hδ₀)
  have hε_η : ε ≤ η := min_le_left _ _
  have hε_r : ε ≤ r / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_δ : ε ≤ δ₀ := (min_le_right _ _).trans (min_le_right _ _)
  let w₀ : ℂ := z + (sgn0 * ε) • d₂
  have hw₀_c : w₀ ∈ cutSegment P c₂.1 c₂.2 := by
    refine (hparam w₀).mpr ⟨t_z + sgn0 * ε, ?_, ?_⟩
    · rcases hsgn0 with rfl | rfl
      · exact ⟨by linarith [ht_z.1], by linarith [hη_mem.2]⟩
      · exact ⟨by linarith [hη_mem.1], by linarith [ht_z.2]⟩
    · dsimp only [w₀]; rw [hz_eq]; simp only [Complex.real_smul]; push_cast; ring
  have hball_int : ball w₀ (ε / 2) ⊆ polygonInterior P := fun q hq ↦ by
    apply hhalf
    have hq_dist : ‖q - w₀‖ < ε / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hq
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      calc ‖q - z‖ = ‖(q - w₀) + (sgn0 * ε) • d₂‖ := by congr 1; dsimp only [w₀]; ring
        _ ≤ ‖q - w₀‖ + ‖(sgn0 * ε) • d₂‖ := norm_add_le _ _
        _ < ε / 2 + ε := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, hsgn0_abs, one_mul, abs_of_pos hε, hd₂_norm,
            mul_one]; linarith
        _ < r := by linarith
    · have hsub : q - z = (q - w₀) + (sgn0 * ε) • d₂ := by dsimp only [w₀]; ring
      have hdot : dot2 d₂ (q - z) = dot2 d₂ (q - w₀) + sgn0 * ε * dot2 d₂ d₂ := by
        rw [hsub]
        simp only [dot2_eq_re_im, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      have habs : |sgn0 * dot2 d₂ (q - w₀)| < ε / 2 := by
        rw [abs_mul, hsgn0_abs, one_mul]
        exact (hdot_le (q - w₀)).2.trans_lt hq_dist
      rw [hdot, hd22, mul_one, mul_add]
      have hmul : sgn0 * (sgn0 * ε) = ε := by rw [← mul_assoc, hsgn0_sq, one_mul]
      rw [hmul]; linarith [(abs_lt.mp habs).1]
  have hw₀_int : w₀ ∈ polygonInterior P := hball_int (Metric.mem_ball_self (half_pos hε))
  have hshift_reach : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      z + (sgn * (ε / 4)) • d₁ ∈ cutReachable P s (cutSegment P c₂.1 c₂.2) →
      w₀ + (sgn * (ε / 4)) • d₁ ∈ cutReachable P s (cutSegment P c₂.1 c₂.2) := by
    intro sgn hsgn hzr
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    let a := z + (sgn * (ε / 4)) • d₁
    let b := w₀ + (sgn * (ε / 4)) • d₁
    have hpath_sub : ∀ τ : I, (1 - (τ : ℝ)) • a + (τ : ℝ) • b ∈
        polygonRegion P \ cutSegment P c₂.1 c₂.2 := fun τ ↦ by
      have hpt : (1 - (τ : ℝ)) • a + (τ : ℝ) • b =
          z + (sgn * (ε / 4)) • d₁ + ((τ : ℝ) * sgn0 * ε) • d₂ := by
        dsimp only [a, b, w₀]; simp only [Complex.real_smul]; push_cast; ring
      rcases eq_or_lt_of_le τ.2.1 with h0 | hpos
      · have hτ0 : (τ : ℝ) = 0 := h0.symm
        simpa [a, hτ0] using hzr.1
      · refine ⟨polygonInterior_subset_polygonRegion P (hhalf ⟨?_, ?_⟩), fun hmemC ↦ ?_⟩
        · rw [hpt, Metric.mem_ball, dist_eq_norm]
          have hsub : z + (sgn * (ε / 4)) • d₁ + ((τ : ℝ) * sgn0 * ε) • d₂ - z =
              (sgn * (ε / 4)) • d₁ + ((τ : ℝ) * sgn0 * ε) • d₂ := by ring
          rw [hsub]
          calc ‖(sgn * (ε / 4)) • d₁ + ((τ : ℝ) * sgn0 * ε) • d₂‖
              ≤ ‖(sgn * (ε / 4)) • d₁‖ + ‖((τ : ℝ) * sgn0 * ε) • d₂‖ := norm_add_le _ _
            _ = ε / 4 + (τ : ℝ) * ε := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hsgn_abs,
                one_mul, abs_of_pos (by linarith), hd₁_norm, mul_one, abs_mul, abs_mul,
                abs_of_pos hpos, hsgn0_abs, mul_one, abs_of_pos hε, hd₂_norm, mul_one]
            _ ≤ ε / 4 + ε := by nlinarith [τ.2.2]
            _ < r := by linarith
        · rw [hpt]
          have hsub : z + (sgn * (ε / 4)) • d₁ + ((τ : ℝ) * sgn0 * ε) • d₂ - z =
              (sgn * (ε / 4)) • d₁ + ((τ : ℝ) * sgn0 * ε) • d₂ := by ring
          rw [hsub]
          have hdot : dot2 d₂ ((sgn * (ε / 4)) • d₁ + ((τ : ℝ) * sgn0 * ε) • d₂) =
              (sgn * (ε / 4)) * dot2 d₁ d₂ + ((τ : ℝ) * sgn0 * ε) * dot2 d₂ d₂ := by
            simp only [dot2_eq_re_im, Complex.add_re, Complex.add_im, Complex.real_smul,
              Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
              sub_zero, add_zero]
            ring
          rw [hdot, horth, mul_zero, zero_add, hd22, mul_one]
          have hmul : sgn0 * ((τ : ℝ) * sgn0 * ε) = (τ : ℝ) * ε * (sgn0 * sgn0) := by ring
          rw [hmul, hsgn0_sq, mul_one]; positivity
        · obtain ⟨t, _, hq_eq⟩ := (hparam _).mp hmemC
          have hsub : z + (sgn * (ε / 4)) • d₁ + ((τ : ℝ) * sgn0 * ε) • d₂ - z =
            (t - t_z) • d₂ := by
            rw [← hpt, hq_eq, hz_eq]; simp only [Complex.real_smul]; push_cast; ring
          have hdot1 : dot2 d₁ (z + (sgn * (ε / 4)) • d₁ + ((τ : ℝ) * sgn0 * ε) • d₂ - z) =
              sgn * (ε / 4) := by
            have h1 : z + (sgn * (ε / 4)) • d₁ + ((τ : ℝ) * sgn0 * ε) • d₂ - z =
                (sgn * (ε / 4)) • d₁ + ((τ : ℝ) * sgn0 * ε) • d₂ := by ring
            rw [h1]
            have h2 : dot2 d₁ ((sgn * (ε / 4)) • d₁ + ((τ : ℝ) * sgn0 * ε) • d₂) =
                (sgn * (ε / 4)) * dot2 d₁ d₁ + ((τ : ℝ) * sgn0 * ε) * dot2 d₁ d₂ := by
              simp only [dot2_eq_re_im, Complex.add_re, Complex.add_im, Complex.real_smul,
                Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
                sub_zero, add_zero]
              ring
            rw [h2, hd11, mul_one, horth, mul_zero, add_zero]
          have hdot2 : dot2 d₁ ((t - t_z) • d₂) = 0 := by
            have h2 : dot2 d₁ ((t - t_z) • d₂) = (t - t_z) * dot2 d₁ d₂ := by
              simp only [dot2_eq_re_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
                Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
            rw [h2, horth, mul_zero]
          rw [hsub, hdot2] at hdot1
          rcases hsgn with rfl | rfl <;> linarith
    refine ⟨by simpa [b] using hpath_sub 1, hzr.2.trans ⟨{
      toFun := fun τ ↦ (1 - (τ : ℝ)) • a + (τ : ℝ) • b
      continuous_toFun := by fun_prop
      source' := by simp [a]
      target' := by simp [b] }, hpath_sub⟩⟩
  have hq := hreach (ε / 4) ⟨by linarith, by linarith⟩
  have hpos_r : w₀ + ((ε / 2) / 2) • d₁ ∈ cutReachable P s (cutSegment P c₂.1 c₂.2) := by
    have h1 := hshift_reach 1 (Or.inl rfl) (by simpa using hq.1)
    simpa [show (ε / 2) / 2 = ε / 4 by ring] using h1
  have hneg_r : w₀ - ((ε / 2) / 2) • d₁ ∈ cutReachable P s (cutSegment P c₂.1 c₂.2) := by
    have h1 := hshift_reach (-1) (Or.inr rfl) (by
      have : z + (-1 * (ε / 4)) • d₁ = z - (ε / 4) • d₁ := by
        simp only [neg_one_mul, neg_smul, sub_eq_add_neg]
      rw [this]; exact hq.2)
    have h2 : w₀ + (-1 * (ε / 4)) • d₁ = w₀ - ((ε / 2) / 2) • d₁ := by
      simp only [neg_one_mul, neg_smul, sub_eq_add_neg, show (ε / 2) / 2 = ε / 4 by ring]
    rwa [h2] at h1
  exact not_both_sides_cutReachable_of_mem_interior hP hc₂ hd₁ horth hw₀_c hw₀_int
    (half_pos hε) hball_int hpos_r hneg_r

/-- If `c₁ ≠ c₂` are distinct essential cuts, `u ∈ c₁ ∩ cutReachable c₂`, and
`v ∈ c₁ ∩ (cutReachable c₂ ∪ c₂)`, then `openSegment ℝ u v ⊆ cutReachable c₂`. -/
theorem openSegment_subset_cutReachable_of_essentialCuts {P : SimplePolygon ℝ ℂ}
    [NeZero P.numVertices] (hP : IsOrthogonalPolygon P) {s : ℂ}
    {c₁ c₂ : Fin P.numVertices × Bool}
    (hc₁ : c₁ ∈ essentialCuts P s) (hc₂ : c₂ ∈ essentialCuts P s) (hne : c₁ ≠ c₂)
    {u v : ℂ} (hu₁ : u ∈ cutSegment P c₁.1 c₁.2) (hv₁ : v ∈ cutSegment P c₁.1 c₁.2)
    (hu₂ : u ∈ cutReachable P s (cutSegment P c₂.1 c₂.2))
    (hv₂ : v ∈ cutReachable P s (cutSegment P c₂.1 c₂.2) ∪ cutSegment P c₂.1 c₂.2) :
    openSegment ℝ u v ⊆ cutReachable P s (cutSegment P c₂.1 c₂.2) := by
  have hess₁ := isEssentialCut_of_mem_essentialCuts hc₁
  have hess₂ := isEssentialCut_of_mem_essentialCuts hc₂
  have hC₁_sub : cutSegment P c₁.1 c₁.2 ⊆ polygonRegion P :=
    (cutSegment_properties hP s c₁.1 c₁.2 hess₁.1.1).2.2.2.2.2.2.1
  obtain ⟨ε₂, hε₂, henter₂⟩ := hess₂.1.1
  obtain ⟨hf₂, hfl₂, _, _, _, _, _, _⟩ := cutSegment_properties hP s c₂.1 c₂.2 hess₂.1.1
  have hM₂ : 0 < cutMaxParam P c₂.1 c₂.2 := lt_of_lt_of_le hf₂ hfl₂
  have hseg_sub : segment ℝ u v ⊆ cutSegment P c₁.1 c₁.2 :=
    (convex_segment _ _).segment_subset hu₁ hv₁
  have hreach_union := segment_subset_cutReachable_union_of_endpoints (convex_segment _ _)
    (hseg_sub.trans hC₁_sub) (Or.inl hu₂) hv₂
  intro z hz
  rcases hreach_union (openSegment_subset_segment ℝ u v hz) with hzR | hzC₂
  · exact hzR
  · exfalso
    have hsub := essentialCuts_inter_subsingleton hP hc₁ hc₂ hne
    have hzC₁ : z ∈ cutSegment P c₁.1 c₁.2 := hseg_sub (openSegment_subset_segment ℝ u v hz)
    have hne_uv : u ≠ v := fun heq ↦ by
      rcases hz with ⟨a, b, _, _, hab, rfl⟩
      rw [heq, ← add_smul, hab, one_smul] at hzC₂; exact hu₂.1.2 (heq.symm ▸ hzC₂)
    have hzv : z ≠ v := fun heq ↦ by
      rcases hz with ⟨a, b, ha, _, hab, hzeq⟩
      have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      have h0 : a • (u - v) = 0 := by
        simp only [Complex.real_smul] at hzeq ⊢
        linear_combination hzeq + heq - v * hab_c
      rcases smul_eq_zero.mp h0 with h | h
      · exact ha.ne' h
      · exact hne_uv (sub_eq_zero.mp h)
    have hzu : z ≠ u := fun heq ↦ hu₂.1.2 (heq ▸ hzC₂)
    have hv_notC₂ : v ∉ cutSegment P c₂.1 c₂.2 := fun hvC₂ ↦ hzv (hsub ⟨hzC₁, hzC₂⟩ ⟨hv₁, hvC₂⟩)
    have hvR : v ∈ cutReachable P s (cutSegment P c₂.1 c₂.2) := hv₂.resolve_right hv_notC₂
    let d₁ := cutDir P c₁.1 c₁.2
    let d₂ := cutDir P c₂.1 c₂.2
    have hd₁_ax := cutDir_axis_unit hP c₁.1 c₁.2
    have hd₂_ax := cutDir_axis_unit hP c₂.1 c₂.2
    have hd₁_norm : ‖d₁‖ = 1 := cutDir_norm_eq_one hP c₁.1 c₁.2
    have hd₂_norm : ‖d₂‖ = 1 := cutDir_norm_eq_one hP c₂.1 c₂.2
    have horth : dot2 d₁ d₂ = 0 := by
      have hnot_par : ¬ (d₂ = d₁ ∨ d₂ = -d₁) := fun hp ↦
        Set.disjoint_left.mp (not_collinear_inter_of_essentialCuts hP hc₁ hc₂ hne hp) hzC₁ hzC₂
      rcases hd₁_ax with ⟨h1r, h1i⟩ | ⟨h1r, h1i⟩ <;> rcases hd₂_ax with ⟨h2r, h2i⟩ | ⟨h2r, h2i⟩
      · exfalso; apply hnot_par; dsimp only [d₁, d₂]
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h1i with h1v | h1v <;>
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h2i with h2v | h2v
        · left; exact Complex.ext (by rw [h2r, h1r]) (by rw [h2v, h1v])
        · right; exact Complex.ext (by simp [h2r, h1r]) (by simp [h2v, h1v])
        · right; exact Complex.ext (by simp [h2r, h1r]) (by simp [h2v, h1v])
        · left; exact Complex.ext (by rw [h2r, h1r]) (by rw [h2v, h1v])
      · rw [dot2_eq_re_im]; rw [h1r, h2i, zero_mul, mul_zero, add_zero]
      · rw [dot2_eq_re_im]; rw [h1i, h2r, zero_mul, mul_zero, add_zero]
      · exfalso; apply hnot_par; dsimp only [d₁, d₂]
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h1r with h1v | h1v <;>
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h2r with h2v | h2v
        · left; exact Complex.ext (by rw [h2v, h1v]) (by rw [h2i, h1i])
        · right; exact Complex.ext (by simp [h2v, h1v]) (by simp [h2i, h1i])
        · right; exact Complex.ext (by simp [h2v, h1v]) (by simp [h2i, h1i])
        · left; exact Complex.ext (by rw [h2v, h1v]) (by rw [h2i, h1i])
    -- Express `z = cutStart c₂ + t_z • d₂` and obtain `δ₀ > 0` with `z ± τ • d₁ ∈ cutReachable c₂`.
    obtain ⟨a₂, b₂, _, hb₂, hab₂, hz₂_eq⟩ := show z ∈ cutSegment P c₂.1 c₂.2 from hzC₂
    let t_z := b₂ * cutMaxParam P c₂.1 c₂.2
    have ht_z : t_z ∈ Icc 0 (cutMaxParam P c₂.1 c₂.2) :=
      ⟨mul_nonneg hb₂ hM₂.le, by nlinarith⟩
    have hz_eq : z = cutStart P c₂.1 c₂.2 + t_z • d₂ := by
      rw [← hz₂_eq]; change a₂ • cutStart P c₂.1 c₂.2 + b₂ • (cutStart P c₂.1 c₂.2 +
        cutMaxParam P c₂.1 c₂.2 • d₂) = _
      dsimp only [t_z]; simp only [Complex.real_smul]; push_cast
      linear_combination cutStart P c₂.1 c₂.2 * (by exact_mod_cast hab₂ : (a₂ : ℂ) + (b₂ : ℂ) = 1)
    have hM₁ : 0 < cutMaxParam P c₁.1 c₁.2 := by
      obtain ⟨hf₁, hfl₁, _⟩ := cutSegment_properties hP s c₁.1 c₁.2 hess₁.1.1
      exact lt_of_lt_of_le hf₁ hfl₁
    have hparam₁ : ∀ w ∈ cutSegment P c₁.1 c₁.2, ∃ t : ℝ, w = cutStart P c₁.1 c₁.2 + t • d₁ := by
      rintro w ⟨a, b, _, _, hab, rfl⟩
      refine ⟨b * cutMaxParam P c₁.1 c₁.2, ?_⟩
      change a • cutStart P c₁.1 c₁.2 + b • (cutStart P c₁.1 c₁.2 + cutMaxParam P c₁.1 c₁.2 • d₁) =
        _
      simp only [Complex.real_smul]; push_cast
      linear_combination cutStart P c₁.1 c₁.2 * (by exact_mod_cast hab : (a : ℂ) + (b : ℂ) = 1)
    obtain ⟨tu, htu⟩ := hparam₁ u hu₁
    obtain ⟨tv, htv⟩ := hparam₁ v hv₁
    obtain ⟨au, bv, hau, hbv, hab_uv, hz_uv⟩ := hz
    let tz₁ := au * tu + bv * tv
    have htz₁ : z = cutStart P c₁.1 c₁.2 + tz₁ • d₁ := by
      rw [← hz_uv, htu, htv]; dsimp only [tz₁]; simp only [Complex.real_smul]; push_cast
      linear_combination cutStart P c₁.1 c₁.2 * (by exact_mod_cast hab_uv : (au : ℂ) + (bv : ℂ) = 1)
    have hne_tuv : tu ≠ tv := fun h ↦ hne_uv (by rw [htu, htv, h])
    let δ₀ : ℝ := min |tu - tz₁| |tv - tz₁|
    have hδ₀ : 0 < δ₀ := by
      have h1 : tu - tz₁ = bv * (tu - tv) := by dsimp only [tz₁]; linear_combination -tu * hab_uv
      have h2 : tv - tz₁ = au * (tv - tu) := by dsimp only [tz₁]; linear_combination -tv * hab_uv
      refine lt_min (abs_pos.mpr ?_) (abs_pos.mpr ?_)
      · rw [h1]; exact mul_ne_zero hbv.ne' (sub_ne_zero.mpr hne_tuv)
      · rw [h2]; exact mul_ne_zero hau.ne' (sub_ne_zero.mpr hne_tuv.symm)
    have hseg_reach : ∀ {q : ℂ}, q ∈ openSegment ℝ u z ∨ q ∈ openSegment ℝ z v →
        q ∈ cutReachable P s (cutSegment P c₂.1 c₂.2) := by
      intro q hq
      have hq_ne_z : q ≠ z := by
        rcases hq with ⟨a, b, ha, _, hab, rfl⟩ | ⟨a, b, _, hb, hab, rfl⟩
        · intro heq
          have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
          have h0 : a • (u - z) = 0 := by
            simp only [Complex.real_smul] at heq ⊢
            linear_combination heq - z * hab_c
          rcases smul_eq_zero.mp h0 with h | h
          · exact ha.ne' h
          · exact hzu (sub_eq_zero.mp h).symm
        · intro heq
          have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
          have h0 : b • (v - z) = 0 := by
            simp only [Complex.real_smul] at heq ⊢
            linear_combination heq - z * hab_c
          rcases smul_eq_zero.mp h0 with h | h
          · exact hb.ne' h
          · exact hzv (sub_eq_zero.mp h).symm
      rcases hq with hq_uz | hq_zv
      · have hq_not_c₂ : q ∉ cutSegment P c₂.1 c₂.2 := fun hmem ↦
          hq_ne_z (hsub ⟨(convex_segment _ _).segment_subset hu₁ hzC₁
            (openSegment_subset_segment ℝ u z hq_uz), hmem⟩
            ⟨hzC₁, hzC₂⟩)
        have hseg_avoid : segment ℝ u q ⊆ polygonRegion P \ cutSegment P c₂.1 c₂.2 := by
          intro w hw
          have hw_seg : w ∈ segment ℝ u z :=
            (convex_segment u z).segment_subset (left_mem_segment ℝ u z)
              (openSegment_subset_segment ℝ u z hq_uz) hw
          refine ⟨hC₁_sub ((convex_segment _ _).segment_subset hu₁ hzC₁ hw_seg), fun hwC₂ ↦ ?_⟩
          have hwz : w = z :=
            hsub ⟨(convex_segment _ _).segment_subset hu₁ hzC₁ hw_seg, hwC₂⟩ ⟨hzC₁, hzC₂⟩
          subst w
          obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, hq_eq⟩ := hq_uz
          obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, hw_eq⟩ := hw
          have hab₁_c : (a₁ : ℂ) + (b₁ : ℂ) = 1 := by exact_mod_cast hab₁
          have hab₂_c : (a₂ : ℂ) + (b₂ : ℂ) = 1 := by exact_mod_cast hab₂
          have h0 : (a₂ + b₂ * a₁) • (u - z) = 0 := by
            simp only [Complex.real_smul] at hq_eq hw_eq ⊢; push_cast
            linear_combination hw_eq + (b₂ : ℂ) * hq_eq - z * hab₂_c - (b₂ : ℂ) * z * hab₁_c
          rcases smul_eq_zero.mp h0 with h | h
          · nlinarith
          · exact hzu (sub_eq_zero.mp h).symm
        exact ⟨hseg_avoid (right_mem_segment ℝ u q), hu₂.2.trans ⟨{
          toFun := fun τ ↦ (1 - (τ : ℝ)) • u + (τ : ℝ) • q
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp }, fun τ ↦ hseg_avoid ⟨1 -
            (τ : ℝ), (τ : ℝ), sub_nonneg.mpr τ.2.2, τ.2.1, by ring, rfl⟩⟩⟩
      · have hseg_avoid : segment ℝ v q ⊆ polygonRegion P \ cutSegment P c₂.1 c₂.2 := by
          intro w hw
          have hw_seg : w ∈ segment ℝ z v :=
            (convex_segment z v).segment_subset (right_mem_segment ℝ z v)
              (openSegment_subset_segment ℝ z v hq_zv) hw
          refine ⟨hC₁_sub ((convex_segment _ _).segment_subset hzC₁ hv₁ hw_seg), fun hwC₂ ↦ ?_⟩
          have hwz : w = z :=
            hsub ⟨(convex_segment _ _).segment_subset hzC₁ hv₁ hw_seg, hwC₂⟩ ⟨hzC₁, hzC₂⟩
          subst w
          obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, hq_eq⟩ := hq_zv
          obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, hw_eq⟩ := hw
          have hab₁_c : (a₁ : ℂ) + (b₁ : ℂ) = 1 := by exact_mod_cast hab₁
          have hab₂_c : (a₂ : ℂ) + (b₂ : ℂ) = 1 := by exact_mod_cast hab₂
          have h0 : (a₂ + b₂ * b₁) • (v - z) = 0 := by
            simp only [Complex.real_smul] at hq_eq hw_eq ⊢; push_cast
            linear_combination hw_eq + (b₂ : ℂ) * hq_eq - z * hab₂_c - (b₂ : ℂ) * z * hab₁_c
          rcases smul_eq_zero.mp h0 with h | h
          · nlinarith
          · exact hzv (sub_eq_zero.mp h).symm
        exact ⟨hseg_avoid (right_mem_segment ℝ v q), hvR.2.trans ⟨{
          toFun := fun τ ↦ (1 - (τ : ℝ)) • v + (τ : ℝ) • q
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp }, fun τ ↦ hseg_avoid ⟨1 -
            (τ : ℝ), (τ : ℝ), sub_nonneg.mpr τ.2.2, τ.2.1, by ring, rfl⟩⟩⟩
    have hreach : ∀ τ ∈ Ioo 0 δ₀,
        z + τ • d₁ ∈ cutReachable P s (cutSegment P c₂.1 c₂.2) ∧
        z - τ • d₁ ∈ cutReachable P s (cutSegment P c₂.1 c₂.2) := by
      intro τ hτ
      have hτ_u : τ < |tu - tz₁| := lt_of_lt_of_le hτ.2 (min_le_left _ _)
      have hτ_v : τ < |tv - tz₁| := lt_of_lt_of_le hτ.2 (min_le_right _ _)
      have hmem_open : ∀ (p : ℂ) (tp : ℝ) (s_val : ℝ),
          p = cutStart P c₁.1 c₁.2 + tp • d₁ →
          (tz₁ < tp → 0 < s_val → s_val < tp - tz₁ → z + s_val • d₁ ∈ openSegment ℝ z p) ∧
          (tp < tz₁ → s_val < 0 → tp - tz₁ < s_val → z + s_val • d₁ ∈ openSegment ℝ p z) := by
        intro p tp s_val hp
        constructor
        · intro hlt hs0 hslt
          let b := s_val / (tp - tz₁)
          refine ⟨1 - b, b, sub_pos.mpr ((div_lt_one (by linarith)).mpr hslt),
            div_pos hs0 (by linarith), by ring, ?_⟩
          rw [htz₁, hp]; dsimp only [b]; simp only [Complex.real_smul]; push_cast
          have hne_c : (tp : ℂ) - (tz₁ : ℂ) ≠ 0 := by
            exact_mod_cast (show tp - tz₁ ≠ 0 by linarith)
          field_simp [hne_c]; ring
        · intro hlt hs0 hsgt
          let a := (-s_val) / (tz₁ - tp)
          refine ⟨a, 1 - a, div_pos (by linarith) (by linarith),
            sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith)), by ring, ?_⟩
          rw [htz₁, hp]; dsimp only [a]; simp only [Complex.real_smul]; push_cast
          have hne_c : (tz₁ : ℂ) - (tp : ℂ) ≠ 0 := by
            exact_mod_cast (show tz₁ - tp ≠ 0 by linarith)
          field_simp [hne_c]; ring
      rcases lt_or_gt_of_ne hne_tuv with hlt | hgt
      · have htu_lt : tu < tz₁ := by
          have : tz₁ - tu = bv * (tv - tu) := by dsimp only [tz₁]; linear_combination tu * hab_uv
          nlinarith
        have htz_lt : tz₁ < tv := by
          have : tv - tz₁ = au * (tv - tu) := by dsimp only [tz₁]; linear_combination -tv * hab_uv
          nlinarith
        rw [abs_of_neg (by linarith)] at hτ_u
        rw [abs_of_pos (by linarith)] at hτ_v
        exact ⟨hseg_reach (Or.inr ((hmem_open v tv τ htv).1 htz_lt hτ.1 (by linarith))),
          by rw [sub_eq_add_neg, ← neg_smul]
             exact hseg_reach (Or.inl ((hmem_open u tu (-τ) htu).2 htu_lt (by linarith [hτ.1])
               (by linarith)))⟩
      · have htv_lt : tv < tz₁ := by
          have : tz₁ - tv = au * (tu - tv) := by dsimp only [tz₁]; linear_combination tv * hab_uv
          nlinarith
        have htz_lt : tz₁ < tu := by
          have : tu - tz₁ = bv * (tu - tv) := by dsimp only [tz₁]; linear_combination -tu * hab_uv
          nlinarith
        rw [abs_of_pos (by linarith)] at hτ_u
        rw [abs_of_neg (by linarith)] at hτ_v
        refine ⟨hseg_reach (Or.inl ?_), by
          rw [sub_eq_add_neg, ← neg_smul]
          have h1 := (hmem_open v tv (-τ) htv).2 htv_lt (by linarith [hτ.1]) (by linarith)
          exact hseg_reach (Or.inr (openSegment_symm ℝ v z ▸ h1))⟩
        have h1 := (hmem_open u tu τ htu).1 htz_lt hτ.1 (by linarith)
        exact openSegment_symm ℝ z u ▸ h1
    -- Split into Case 1 (`z ∈ polygonInterior P`), Case 2 (`z` in open edge), Case 3 (`z` vertex).
    by_cases hz_int : z ∈ polygonInterior P
    · obtain ⟨ρ0, hρ0, hball0⟩ := Metric.isOpen_iff.mp (isOpen_polygonInterior P) z hz_int
      let ρ := min ρ0 δ₀
      have hρ : 0 < ρ := lt_min hρ0 hδ₀
      have hq := hreach (ρ / 2) ⟨half_pos hρ, by linarith [min_le_right ρ0 δ₀]⟩
      exact not_both_sides_cutReachable_of_mem_interior hP hc₂ hd₁_ax horth hzC₂ hz_int hρ
        ((Metric.ball_subset_ball (min_le_left _ _)).trans hball0) hq.1 hq.2
    · have hz_bd : z ∈ polygonBoundary P := by
        by_contra hnot
        exact hz_int ((polygonInterior_eq_sdiff P).symm ▸ ⟨hC₁_sub hzC₁, hnot⟩)
      -- Either `z` is a vertex of `P`, or `z` lies in the open interior of an edge `k`.
      by_cases hvtx : ∃ k : Fin P.numVertices, z = P.toPolygon k
      · -- Case 3: `z = P.toPolygon k` is an orthogonal vertex!
        obtain ⟨k, hzk⟩ := hvtx
        obtain ⟨sx, sy, hsx, hsy, r, hr, hbd_rays, hquad⟩ :=
          orthogonal_vertex_quadrant_classification hP k
        rw [← hzk] at hbd_rays hquad
        rcases hquad with ⟨_, hdisj_conv⟩ | ⟨_, hint_ref⟩
        · -- Convex corner: one of `z ± τ • d₁` falls in the exterior region!
          let τ := min (δ₀ / 2) (r / 2)
          have hτ : 0 < τ := lt_min (half_pos hδ₀) (half_pos hr)
          have hq := hreach τ ⟨hτ, by linarith [min_le_left (δ₀ / 2) (r / 2)]⟩
          have hball_pos : z + τ • d₁ ∈ ball z r := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_pos hτ, hd₁_norm, mul_one]; linarith [min_le_right (δ₀ / 2) (r / 2)]
          have hball_neg : z - τ • d₁ ∈ ball z r := by
            rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
              Real.norm_eq_abs, abs_of_pos hτ, hd₁_norm, mul_one]
            linarith [min_le_right (δ₀ / 2) (r / 2)]
          rcases hd₁_ax with ⟨h1r, h1i⟩ | ⟨h1r, h1i⟩
          · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h1i with h1v | h1v <;>
            rcases hsy with hsyv | hsyv
            · exact Set.disjoint_left.mp hdisj_conv
                ⟨hball_neg, Or.inr (by simp [Complex.real_smul, d₁, hsyv, h1v]; linarith)⟩ hq.2.1.1
            · exact Set.disjoint_left.mp hdisj_conv
                ⟨hball_pos, Or.inr (by simp [Complex.real_smul, d₁, hsyv, h1v]; linarith)⟩ hq.1.1.1
            · exact Set.disjoint_left.mp hdisj_conv
                ⟨hball_pos, Or.inr (by simp [Complex.real_smul, d₁, hsyv, h1v]; linarith)⟩ hq.1.1.1
            · exact Set.disjoint_left.mp hdisj_conv
                ⟨hball_neg, Or.inr (by simp [Complex.real_smul, d₁, hsyv, h1v]; linarith)⟩ hq.2.1.1
          · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h1r with h1v | h1v <;>
            rcases hsx with hsxv | hsxv
            · exact Set.disjoint_left.mp hdisj_conv
                ⟨hball_neg, Or.inl (by simp [Complex.real_smul, d₁, hsxv, h1v]; linarith)⟩ hq.2.1.1
            · exact Set.disjoint_left.mp hdisj_conv
                ⟨hball_pos, Or.inl (by simp [Complex.real_smul, d₁, hsxv, h1v]; linarith)⟩ hq.1.1.1
            · exact Set.disjoint_left.mp hdisj_conv
                ⟨hball_pos, Or.inl (by simp [Complex.real_smul, d₁, hsxv, h1v]; linarith)⟩ hq.1.1.1
            · exact Set.disjoint_left.mp hdisj_conv
                ⟨hball_neg, Or.inl (by simp [Complex.real_smul, d₁, hsxv, h1v]; linarith)⟩ hq.2.1.1
        · -- Reflex corner: pick `sgn0 ∈ {1, -1}` along `d₂` pointing away from `Q_ext`!
          have hchoose : ∃ sgn0 : ℝ, (sgn0 = 1 ∨ sgn0 = -1) ∧
              ({ q ∈ ball z r | 0 < sgn0 * dot2 d₂ (q - z) } ⊆ polygonInterior P) ∧
              (sgn0 = -1 → 0 < t_z) := by
            rcases hd₂_ax with ⟨h2r, h2i⟩ | ⟨h2r, h2i⟩
            · -- `d₂` vertical: pick `sgn0 := -sy * d₂.im`
              refine ⟨-(sy * d₂.im), ?_, fun q hq ↦ hint_ref ⟨hq.1, Or.inr ?_⟩, fun hneg ↦ ?_⟩
              · rcases hsy with hsyv | hsyv <;>
                rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h2i with h2v | h2v <;>
                simp [d₂, hsyv, h2v]
              · have hdot : dot2 d₂ (q - z) = d₂.im * (q.im - z.im) := by
                  rw [dot2_eq_re_im]; simp [d₂, h2r]
                have h2sq : d₂.im * d₂.im = 1 := by
                  dsimp only [d₂]; nlinarith [sq_abs (cutDir P c₂.1 c₂.2).im, h2i]
                have hmul : -(sy * d₂.im) * dot2 d₂ (q - z) = -(sy * (q.im - z.im)) := by
                  rw [hdot]; linear_combination -(sy * (q.im - z.im)) * h2sq
                linarith [hq.2]
              · by_contra hle
                have ht0 : t_z = 0 := le_antisymm (not_lt.mp hle) ht_z.1
                let t := min (r / 2) (ε₂ / 2)
                have ht : 0 < t := lt_min (half_pos hr) (half_pos hε₂)
                have hpt_int : z + t • d₂ ∈ polygonInterior P := by
                  rw [hz_eq, ht0, zero_smul, add_zero]
                  exact henter₂ t ⟨ht, lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₂)⟩
                have hd2_eq_sy : d₂.im = sy := by
                  have hsy_sq : sy * sy = 1 := by rcases hsy with h | h <;> simp [h]
                  linear_combination -sy * hneg - d₂.im * hsy_sq
                have hpt_bd : z + t • d₂ ∈ polygonBoundary P := by
                  have heq : z + t • d₂ = (⟨z.re, z.im + t * sy⟩ : ℂ) :=
                    Complex.ext (by simp [d₂, h2r]) (by simp [hd2_eq_sy])
                  rw [heq]; exact (hbd_rays t ⟨ht,
                    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)⟩).2
                exact (polygonInterior_eq_sdiff P ▸ hpt_int).2 hpt_bd
            · -- `d₂` horizontal: pick `sgn0 := -sx * d₂.re`
              refine ⟨-(sx * d₂.re), ?_, fun q hq ↦ hint_ref ⟨hq.1, Or.inl ?_⟩, fun hneg ↦ ?_⟩
              · rcases hsx with hsxv | hsxv <;>
                rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h2r with h2v | h2v <;>
                simp [d₂, hsxv, h2v]
              · have hdot : dot2 d₂ (q - z) = d₂.re * (q.re - z.re) := by
                  rw [dot2_eq_re_im]; simp [d₂, h2i]
                have h2sq : d₂.re * d₂.re = 1 := by
                  dsimp only [d₂]; nlinarith [sq_abs (cutDir P c₂.1 c₂.2).re, h2r]
                have hmul : -(sx * d₂.re) * dot2 d₂ (q - z) = -(sx * (q.re - z.re)) := by
                  rw [hdot]; linear_combination -(sx * (q.re - z.re)) * h2sq
                linarith [hq.2]
              · by_contra hle
                have ht0 : t_z = 0 := le_antisymm (not_lt.mp hle) ht_z.1
                let t := min (r / 2) (ε₂ / 2)
                have ht : 0 < t := lt_min (half_pos hr) (half_pos hε₂)
                have hpt_int : z + t • d₂ ∈ polygonInterior P := by
                  rw [hz_eq, ht0, zero_smul, add_zero]
                  exact henter₂ t ⟨ht, lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₂)⟩
                have hd2_eq_sx : d₂.re = sx := by
                  have hsx_sq : sx * sx = 1 := by rcases hsx with h | h <;> simp [h]
                  linear_combination -sx * hneg - d₂.re * hsx_sq
                have hpt_bd : z + t • d₂ ∈ polygonBoundary P := by
                  have heq : z + t • d₂ = (⟨z.re + t * sx, z.im⟩ : ℂ) :=
                    Complex.ext (by simp [hd2_eq_sx]) (by simp [d₂, h2i])
                  rw [heq]; exact (hbd_rays t ⟨ht,
                    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)⟩).1
                exact (polygonInterior_eq_sdiff P ▸ hpt_int).2 hpt_bd
          obtain ⟨sgn0, hsgn0, hhalf, hneg_pos⟩ := hchoose
          exact not_both_sides_cutReachable_of_halfBall hP hc₂ hd₁_ax horth ht_z hz_eq hδ₀ hr hsgn0
            hreach hhalf hneg_pos
      · -- Case 2: `z` lies in the open interior of an edge `k` of `P`!
        obtain ⟨k, hk_seg⟩ := mem_polygonBoundary_iff_exists_edge.mp hz_bd
        have hz_open : z ∈ openSegment ℝ (P.toPolygon k) (P.toPolygon (finRotate P.numVertices k))
          := by
          obtain ⟨a, b, ha, hb, hab, hz_k⟩ := hk_seg
          refine ⟨a, b, lt_of_le_of_ne ha (fun ha0 ↦ hvtx ⟨finRotate P.numVertices k, ?_⟩),
            lt_of_le_of_ne hb (fun hb0 ↦ hvtx ⟨k, ?_⟩), hab, hz_k⟩
          · rw [← hz_k, ← ha0, zero_smul, zero_add, show b = 1 by linarith, one_smul]
          · rw [← hz_k, ← hb0, zero_smul, add_zero, show a = 1 by linarith, one_smul]
        rcases hP.edge_axisAligned k with hk_re | hk_im
        · -- Vertical edge `k` (`u.re = v.re`):
          obtain ⟨r, hr, hside⟩ := vertical_edge_side_dichotomy k hk_re hz_open
          rcases hd₂_ax with ⟨h2r, _⟩ | ⟨h2r, h2i⟩
          · -- `d₂` is vertical (parallel to edge `k`), so `d₁` is horizontal (crosses edge `k`)!
            have h1_horiz : |d₁.re| = 1 ∧ d₁.im = 0 := by
              rcases hd₁_ax with ⟨h1r, _⟩ | h
              · exfalso; rw [dot2_eq_re_im] at horth; rw [h1r, h2r, zero_mul, zero_add] at horth
                have h2i := (cutDir_axis_unit hP c₂.1 c₂.2).resolve_right (fun h ↦ by
                  rw [h2r, abs_zero] at h; norm_num at h) |>.2
                have h1i := (cutDir_axis_unit hP c₁.1 c₁.2).resolve_right (fun h ↦ by
                  rw [h1r, abs_zero] at h; norm_num at h) |>.2
                have := congrArg abs horth; rw [abs_mul, h1i, h2i, mul_one, abs_zero] at this
                norm_num at this
              · exact h
            let τ := min (δ₀ / 2) (r / 2)
            have hτ : 0 < τ := lt_min (half_pos hδ₀) (half_pos hr)
            have hq := hreach τ ⟨hτ, by linarith [min_le_left (δ₀ / 2) (r / 2)]⟩
            have hbp : z + τ • d₁ ∈ ball z r := by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                abs_of_pos hτ, hd₁_norm, mul_one]; linarith [min_le_right (δ₀ / 2) (r / 2)]
            have hbn : z - τ • d₁ ∈ ball z r := by
              rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
                Real.norm_eq_abs, abs_of_pos hτ, hd₁_norm,
                  mul_one]; linarith [min_le_right (δ₀ / 2) (r / 2)]
            rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h1_horiz.1 with h1v | h1v <;>
            rcases hside with ⟨_, hdisj⟩ | ⟨_, hdisj⟩
            · exact Set.disjoint_left.mp hdisj ⟨hbn, by
                simp [Complex.real_smul, h1v]; linarith⟩ hq.2.1.1
            · exact Set.disjoint_left.mp hdisj ⟨hbp, by
                simp [Complex.real_smul, h1v]; linarith⟩ hq.1.1.1
            · exact Set.disjoint_left.mp hdisj ⟨hbp, by
                simp [Complex.real_smul, h1v]; linarith⟩ hq.1.1.1
            · exact Set.disjoint_left.mp hdisj ⟨hbn, by
                simp [Complex.real_smul, h1v]; linarith⟩ hq.2.1.1
          · -- `d₂` is horizontal (perpendicular to vertical edge `k`): half-ball shifts into `int
            -- P`!
            have hchoose : ∃ sgn0 : ℝ, (sgn0 = 1 ∨ sgn0 = -1) ∧
                ({ q ∈ ball z r | 0 < sgn0 * dot2 d₂ (q - z) } ⊆ polygonInterior P) ∧
                (sgn0 = -1 → 0 < t_z) := by
              rcases hside with ⟨hint, hdisj⟩ | ⟨hint, hdisj⟩ <;>
              rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h2r with h2v | h2v
              · refine ⟨1, Or.inl rfl, fun q hq ↦ hint ⟨hq.1, ?_⟩, fun h ↦ by norm_num at h⟩
                have hdot : dot2 d₂ (q - z) = q.re - z.re := by
                  rw [dot2_eq_re_im]; simp [d₂, h2v, h2i]
                linarith [hq.2]
              · refine ⟨-1, Or.inr rfl, fun q hq ↦ hint ⟨hq.1, ?_⟩, fun _ ↦ ?_⟩
                · have hdot : dot2 d₂ (q - z) = -(q.re - z.re) := by
                    rw [dot2_eq_re_im]; simp [d₂, h2v, h2i]
                  linarith [hq.2]
                · by_contra hle; have ht0 : t_z = 0 := le_antisymm (not_lt.mp hle) ht_z.1
                  let t := min (r / 2) (ε₂ / 2)
                  have ht : 0 < t := lt_min (half_pos hr) (half_pos hε₂)
                  have hpt : z + t • d₂ ∈ polygonInterior P := by
                    rw [hz_eq, ht0, zero_smul, add_zero]
                    exact henter₂ t ⟨ht, lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₂)⟩
                  exact Set.disjoint_left.mp hdisj ⟨by
                    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                      Real.norm_eq_abs, abs_of_pos ht, hd₂_norm, mul_one]
                    linarith [min_le_left (r / 2) (ε₂ / 2)],
                    by
                      simp [Complex.real_smul, d₂, h2v]
                      linarith⟩ (polygonInterior_subset_polygonRegion P hpt)
              · refine ⟨-1, Or.inr rfl, fun q hq ↦ hint ⟨hq.1, ?_⟩, fun _ ↦ ?_⟩
                · have hdot : dot2 d₂ (q - z) = q.re - z.re := by
                    rw [dot2_eq_re_im]; simp [d₂, h2v, h2i]
                  linarith [hq.2]
                · by_contra hle; have ht0 : t_z = 0 := le_antisymm (not_lt.mp hle) ht_z.1
                  let t := min (r / 2) (ε₂ / 2)
                  have ht : 0 < t := lt_min (half_pos hr) (half_pos hε₂)
                  have hpt : z + t • d₂ ∈ polygonInterior P := by
                    rw [hz_eq, ht0, zero_smul, add_zero]
                    exact henter₂ t ⟨ht, lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₂)⟩
                  exact Set.disjoint_left.mp hdisj ⟨by
                    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                      Real.norm_eq_abs, abs_of_pos ht, hd₂_norm, mul_one]
                    linarith [min_le_left (r / 2) (ε₂ / 2)],
                    by
                      simp [Complex.real_smul, d₂, h2v]
                      linarith⟩ (polygonInterior_subset_polygonRegion P hpt)
              · refine ⟨1, Or.inl rfl, fun q hq ↦ hint ⟨hq.1, ?_⟩, fun h ↦ by norm_num at h⟩
                have hdot : dot2 d₂ (q - z) = -(q.re - z.re) := by
                  rw [dot2_eq_re_im]; simp [d₂, h2v, h2i]
                linarith [hq.2]
            obtain ⟨sgn0, hsgn0, hhalf, hneg_pos⟩ := hchoose
            exact
              not_both_sides_cutReachable_of_halfBall hP hc₂ hd₁_ax horth ht_z hz_eq hδ₀ hr hsgn0
              hreach hhalf hneg_pos
        · -- Horizontal edge `k` (`u.im = v.im`):
          obtain ⟨r, hr, hside⟩ := horizontal_edge_side_dichotomy k hk_im hz_open
          rcases hd₂_ax with ⟨h2r, h2i⟩ | ⟨_, h2i⟩
          · -- `d₂` is vertical (perpendicular to horizontal edge `k`): half-ball shifts into `int
            -- P`!
            have hchoose : ∃ sgn0 : ℝ, (sgn0 = 1 ∨ sgn0 = -1) ∧
                ({ q ∈ ball z r | 0 < sgn0 * dot2 d₂ (q - z) } ⊆ polygonInterior P) ∧
                (sgn0 = -1 → 0 < t_z) := by
              rcases hside with ⟨hint, hdisj⟩ | ⟨hint, hdisj⟩ <;>
              rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h2i with h2v | h2v
              · refine ⟨1, Or.inl rfl, fun q hq ↦ hint ⟨hq.1, ?_⟩, fun h ↦ by norm_num at h⟩
                have hdot : dot2 d₂ (q - z) = q.im - z.im := by
                  rw [dot2_eq_re_im]; simp [d₂, h2r, h2v]
                linarith [hq.2]
              · refine ⟨-1, Or.inr rfl, fun q hq ↦ hint ⟨hq.1, ?_⟩, fun _ ↦ ?_⟩
                · have hdot : dot2 d₂ (q - z) = -(q.im - z.im) := by
                    rw [dot2_eq_re_im]; simp [d₂, h2r, h2v]
                  linarith [hq.2]
                · by_contra hle; have ht0 : t_z = 0 := le_antisymm (not_lt.mp hle) ht_z.1
                  let t := min (r / 2) (ε₂ / 2)
                  have ht : 0 < t := lt_min (half_pos hr) (half_pos hε₂)
                  have hpt : z + t • d₂ ∈ polygonInterior P := by
                    rw [hz_eq, ht0, zero_smul, add_zero]
                    exact henter₂ t ⟨ht, lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₂)⟩
                  exact Set.disjoint_left.mp hdisj ⟨by
                    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                      Real.norm_eq_abs, abs_of_pos ht, hd₂_norm, mul_one]
                    linarith [min_le_left (r / 2) (ε₂ / 2)],
                    by
                      simp [Complex.real_smul, d₂, h2v]
                      linarith⟩ (polygonInterior_subset_polygonRegion P hpt)
              · refine ⟨-1, Or.inr rfl, fun q hq ↦ hint ⟨hq.1, ?_⟩, fun _ ↦ ?_⟩
                · have hdot : dot2 d₂ (q - z) = q.im - z.im := by
                    rw [dot2_eq_re_im]; simp [d₂, h2r, h2v]
                  linarith [hq.2]
                · by_contra hle; have ht0 : t_z = 0 := le_antisymm (not_lt.mp hle) ht_z.1
                  let t := min (r / 2) (ε₂ / 2)
                  have ht : 0 < t := lt_min (half_pos hr) (half_pos hε₂)
                  have hpt : z + t • d₂ ∈ polygonInterior P := by
                    rw [hz_eq, ht0, zero_smul, add_zero]
                    exact henter₂ t ⟨ht, lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₂)⟩
                  exact Set.disjoint_left.mp hdisj ⟨by
                    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                      Real.norm_eq_abs, abs_of_pos ht, hd₂_norm, mul_one]
                    linarith [min_le_left (r / 2) (ε₂ / 2)],
                    by
                      simp [Complex.real_smul, d₂, h2v]
                      linarith⟩ (polygonInterior_subset_polygonRegion P hpt)
              · refine ⟨1, Or.inl rfl, fun q hq ↦ hint ⟨hq.1, ?_⟩, fun h ↦ by norm_num at h⟩
                have hdot : dot2 d₂ (q - z) = -(q.im - z.im) := by
                  rw [dot2_eq_re_im]; simp [d₂, h2r, h2v]
                linarith [hq.2]
            obtain ⟨sgn0, hsgn0, hhalf, hneg_pos⟩ := hchoose
            exact
              not_both_sides_cutReachable_of_halfBall hP hc₂ hd₁_ax horth ht_z hz_eq hδ₀ hr hsgn0
              hreach hhalf hneg_pos
          · -- `d₂` is horizontal (parallel to edge `k`), so `d₁` is vertical (crosses edge `k`)!
            have h1_vert : d₁.re = 0 ∧ |d₁.im| = 1 := by
              rcases hd₁_ax with h | ⟨_, h1i⟩
              · exact h
              · exfalso; rw [dot2_eq_re_im] at horth; rw [h1i, h2i, zero_mul, add_zero] at horth
                have h2r := (cutDir_axis_unit hP c₂.1 c₂.2).resolve_left (fun h ↦ by
                  rw [h2i, abs_zero] at h; norm_num at h) |>.1
                have h1r := (cutDir_axis_unit hP c₁.1 c₁.2).resolve_left (fun h ↦ by
                  rw [h1i, abs_zero] at h; norm_num at h) |>.1
                have := congrArg abs horth; rw [abs_mul, h1r, h2r, mul_one, abs_zero] at this
                norm_num at this
            let τ := min (δ₀ / 2) (r / 2)
            have hτ : 0 < τ := lt_min (half_pos hδ₀) (half_pos hr)
            have hq := hreach τ ⟨hτ, by linarith [min_le_left (δ₀ / 2) (r / 2)]⟩
            have hbp : z + τ • d₁ ∈ ball z r := by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                abs_of_pos hτ, hd₁_norm, mul_one]; linarith [min_le_right (δ₀ / 2) (r / 2)]
            have hbn : z - τ • d₁ ∈ ball z r := by
              rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
                Real.norm_eq_abs, abs_of_pos hτ, hd₁_norm,
                  mul_one]; linarith [min_le_right (δ₀ / 2) (r / 2)]
            rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h1_vert.2 with h1v | h1v <;>
            rcases hside with ⟨_, hdisj⟩ | ⟨_, hdisj⟩
            · exact Set.disjoint_left.mp hdisj ⟨hbn, by
                simp [Complex.real_smul, h1v]; linarith⟩ hq.2.1.1
            · exact Set.disjoint_left.mp hdisj ⟨hbp, by
                simp [Complex.real_smul, h1v]; linarith⟩ hq.1.1.1
            · exact Set.disjoint_left.mp hdisj ⟨hbp, by
                simp [Complex.real_smul, h1v]; linarith⟩ hq.1.1.1
            · exact Set.disjoint_left.mp hdisj ⟨hbn, by
                simp [Complex.real_smul, h1v]; linarith⟩ hq.2.1.1

/-- Auxiliary linear order on `essentialCuts P s` pulled back from `cutBoundaryStart`. -/
@[instance_reducible]
private noncomputable def essentialCutLinearOrder (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P) :
    LinearOrder { c // c ∈ essentialCuts P s } :=
  LinearOrder.lift' (fun c : { c // c ∈ essentialCuts P s } ↦ cutBoundaryStart P s hs_bd c.1)
    fun a b h ↦ Subtype.ext (by_contra fun hne ↦
      (cutBoundaryStart_lt_iff_end_lt hP hs_bd a.2 b.2 hne).1 h)

/-- Canonical boundary ordering of `essentialCuts P s` around `∂P \ {s}`, sorted strictly by
increasing `cutBoundaryStart` (equivalently, strictly by increasing `cutBoundaryEnd`). -/
noncomputable def essentialCutOrd (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P) :
    Fin (essentialCuts P s).card ≃ { c // c ∈ essentialCuts P s } :=
  let lo := essentialCutLinearOrder P hP hs_bd
  let e := @Finset.orderIsoOfFin _ lo Finset.univ (essentialCuts P s).card (by simp)
  e.toEquiv.trans (Equiv.subtypeUnivEquiv fun _ ↦ Finset.mem_univ _)

/-- `essentialCutOrd` orders essential cuts strictly by increasing `cutBoundaryStart`. -/
theorem essentialCutOrd_strictMono_start {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P) :
    StrictMono (fun k : Fin (essentialCuts P s).card ↦
      cutBoundaryStart P s hs_bd (essentialCutOrd P hP hs_bd k).1) := by
  intro i j hij
  let lo := essentialCutLinearOrder P hP hs_bd
  let e := @Finset.orderIsoOfFin _ lo Finset.univ (essentialCuts P s).card (by simp)
  have hlt : @LT.lt _ (@Subtype.instLT _ lo.toLT _) (e i) (e j) :=
    @OrderIso.strictMono _ _ _ (@Subtype.preorder _ lo.toPreorder _) e i j hij
  exact hlt

/-- `essentialCutOrd` also orders essential cuts strictly by increasing `cutBoundaryEnd`. -/
theorem essentialCutOrd_strictMono_end {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P) :
    StrictMono (fun k : Fin (essentialCuts P s).card ↦
      cutBoundaryEnd P s hs_bd (essentialCutOrd P hP hs_bd k).1) := fun i j hij ↦
  (cutBoundaryStart_lt_iff_end_lt hP hs_bd (essentialCutOrd P hP hs_bd i).2
    (essentialCutOrd P hP hs_bd j).2
    (fun h ↦ hij.ne ((essentialCutOrd P hP hs_bd).injective (Subtype.ext h)))).2.2.mp
    (essentialCutOrd_strictMono_start hP hs_bd hij)

end

end Papers.arxiv_2405_21034
