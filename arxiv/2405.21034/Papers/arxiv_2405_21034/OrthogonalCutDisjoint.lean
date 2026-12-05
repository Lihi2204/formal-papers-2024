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

public import Papers.arxiv_2405_21034.OrthogonalOrder

import Mathlib.Data.Finset.Sort
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Geometry.Polygon.Simple
import TauCeti.Topology.FilledHull

/-!
# Essential-Cut Non-Collinearity and Interior Separation (Section 3)

This module proves that distinct intersecting essential cuts in a simple orthogonal polygon are
perpendicular, that open segments along one essential cut with endpoints in the reachable/cut side
of another remain in the reachable side, and constructs the canonical strict boundary ordering
`essentialCutOrd` around `∂P \ {s}`.

## Main results
* `not_collinear_inter_of_essentialCuts`: distinct intersecting essential cuts cannot be parallel.
* `essentialCuts_inter_subsingleton`: distinct essential cuts meet in at most one point.
* `cutBoundaryStart_lt_iff_end_lt`: strict non-nesting of essential-cut boundary intervals.
* `openSegment_subset_cutReachable_of_essentialCuts`: open segments of one cut avoiding another's
  pocket stay strictly in its reachable region.
* `essentialCutOrd`: canonical boundary ordering of `essentialCuts P s` around `∂P \ {s}`.
-/

namespace Papers.arxiv_2405_21034

open Set Metric Filter Topology TauCeti
open scoped ENNReal unitInterval

public section

/-- Helper: unit-norm property of `cutDir`. -/
theorem cutDir_norm_eq_one {P : SimplePolygon ℝ ℂ}
    (hP : IsOrthogonalPolygon P) (i : Fin P.numVertices) (b : Bool) :
    ‖cutDir P i b‖ = 1 := by
  rcases cutDir_axis_unit hP i b with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hsq : ‖cutDir P i b‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, h1, zero_mul, zero_add, ← sq, ← sq_abs,
        h2]; norm_num
    nlinarith [norm_nonneg (cutDir P i b)]
  · have hsq : ‖cutDir P i b‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, h2, zero_mul, add_zero, ← sq, ← sq_abs,
        h1]; norm_num
    nlinarith [norm_nonneg (cutDir P i b)]

/-- Helper: upper bound for `cutMaxParam` when a ray segment stays inside `polygonRegion P`. -/
theorem le_cutMaxParam {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) (i : Fin P.numVertices) (b : Bool) {T : ℝ}
    (hT : 0 ≤ T) (hmem : ∀ τ ∈ Icc 0 T, cutStart P i b + τ • cutDir P i b ∈ polygonRegion P) :
    T ≤ cutMaxParam P i b := by
  rw [cutMaxParam_eq_sSup]
  refine le_csSup ?_ ⟨hT, hmem⟩
  obtain ⟨R, hR⟩ := (isBounded_polygonRegion P).subset_closedBall (cutStart P i b)
  refine ⟨max R 0, fun t ht ↦ ?_⟩
  have hm := Metric.mem_closedBall.mp (hR (ht.2 t ⟨ht.1, le_rfl⟩))
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1,
    cutDir_norm_eq_one hP i b, mul_one] at hm
  exact hm.trans (le_max_left R 0)

/-- **Non-Collinearity of Intersecting Essential Cuts**: two distinct essential cuts in
`essentialCuts P s` cannot be parallel (`cutDir c₂ = ±cutDir c₁`) and intersecting. -/
theorem not_collinear_inter_of_essentialCuts {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ}
    {c₁ c₂ : Fin P.numVertices × Bool}
    (hc₁ : c₁ ∈ essentialCuts P s) (hc₂ : c₂ ∈ essentialCuts P s) (hne : c₁ ≠ c₂)
    (hpar : cutDir P c₂.1 c₂.2 = cutDir P c₁.1 c₁.2 ∨ cutDir P c₂.1 c₂.2 = -cutDir P c₁.1 c₁.2) :
    Disjoint (cutSegment P c₁.1 c₁.2) (cutSegment P c₂.1 c₂.2) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  have hess₁ := isEssentialCut_of_mem_essentialCuts hc₁
  have hess₂ := isEssentialCut_of_mem_essentialCuts hc₂
  obtain ⟨hf₁, hfl₁, _, _, _, _, hC₁_sub, _⟩ := cutSegment_properties hP s c₁.1 c₁.2 hess₁.1.1
  obtain ⟨hf₂, hfl₂, _, _, _, _, hC₂_sub, _⟩ := cutSegment_properties hP s c₂.1 c₂.2 hess₂.1.1
  let d := cutDir P c₁.1 c₁.2
  let v₁ := cutStart P c₁.1 c₁.2
  let v₂ := cutStart P c₂.1 c₂.2
  let M₁ := cutMaxParam P c₁.1 c₁.2
  let M₂ := cutMaxParam P c₂.1 c₂.2
  have hM₁ : 0 < M₁ := lt_of_lt_of_le hf₁ hfl₁
  have hM₂ : 0 < M₂ := lt_of_lt_of_le hf₂ hfl₂
  have hdn : ‖d‖ = 1 := cutDir_norm_eq_one hP c₁.1 c₁.2
  have hparam : ∀ (c : Fin P.numVertices × Bool) (hM : 0 < cutMaxParam P c.1 c.2) (w : ℂ),
      w ∈ cutSegment P c.1 c.2 ↔ ∃ t ∈ Icc 0 (cutMaxParam P c.1 c.2),
        w = cutStart P c.1 c.2 + t • cutDir P c.1 c.2 := fun c hM w ↦ by
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      have ha_eq : a = 1 - b := by linarith
      subst ha_eq
      refine ⟨b * cutMaxParam P c.1 c.2, ⟨mul_nonneg hb hM.le, by nlinarith⟩, ?_⟩
      change (1 - b) • cutStart P c.1 c.2 + b • (cutStart P c.1 c.2 +
        cutMaxParam P c.1 c.2 • cutDir P c.1 c.2) = _
      simp only [Complex.real_smul]; push_cast; ring
    · rintro ⟨t, ht, rfl⟩
      let b := t / cutMaxParam P c.1 c.2
      refine ⟨1 - b, b, sub_nonneg.mpr ((div_le_one hM).mpr ht.2), div_nonneg ht.1 hM.le, by ring,
        ?_⟩
      change (1 - b) • cutStart P c.1 c.2 + b • (cutStart P c.1 c.2 +
        cutMaxParam P c.1 c.2 • cutDir P c.1 c.2) = _
      dsimp only [b]; simp only [Complex.real_smul]; push_cast; field_simp [hM.ne']; ring
  obtain ⟨t₁, ht₁, hz₁_eq⟩ := (hparam c₁ hM₁ z).mp hz₁
  obtain ⟨t₂, ht₂, hz₂_eq⟩ := (hparam c₂ hM₂ z).mp hz₂
  rcases hpar with hsame | hopp
  · -- Same direction `cutDir c₂ = d`: one cut is a subset of the other!
    have hv₂_eq : v₂ = v₁ + (t₁ - t₂) • d := by
      have : v₂ + t₂ • d = v₁ + t₁ • d := by
        dsimp only [v₁, v₂, d]; rw [← hz₁_eq, hz₂_eq, hsame]
      have hsub := eq_sub_of_add_eq this
      rw [hsub]; simp only [Complex.real_smul]; push_cast; ring
    rcases le_total 0 (t₁ - t₂) with hge | hle
    · -- `0 ≤ t₁ - t₂ ≤ M₁`, so `[0, (t₁ - t₂) + M₂] ⊆ P`, hence `c₂ ⊆ c₁`!
      have hM₂_le : (t₁ - t₂) + M₂ ≤ M₁ := by
        apply le_cutMaxParam hP c₁.1 c₁.2 (by linarith)
        intro τ hτ
        rcases le_or_gt τ (t₁ - t₂) with h1 | h2
        · exact hC₁_sub ((hparam c₁ hM₁ _).mpr ⟨τ, ⟨hτ.1, h1.trans (by linarith [ht₁.2, ht₂.1])⟩,
          rfl⟩)
        · have hpt : v₁ + τ • d = v₂ + (τ - (t₁ - t₂)) • cutDir P c₂.1 c₂.2 := by
            rw [hsame, hv₂_eq]; simp only [Complex.real_smul]; push_cast; ring
          rw [hpt]
          exact hC₂_sub ((hparam c₂ hM₂ _).mpr ⟨τ - (t₁ -
            t₂), ⟨by linarith, by linarith [hτ.2]⟩, rfl⟩)
      have hsub : cutSegment P c₂.1 c₂.2 ⊆ cutSegment P c₁.1 c₁.2 := fun w hw ↦ by
        obtain ⟨u, hu, rfl⟩ := (hparam c₂ hM₂ w).mp hw
        refine (hparam c₁ hM₁ _).mpr ⟨(t₁ - t₂) + u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
        change v₂ + u • cutDir P c₂.1 c₂.2 = v₁ + ((t₁ - t₂) + u) • d
        rw [hsame, hv₂_eq]; simp only [Complex.real_smul]; push_cast; ring
      have hp_sub : cutPocket P s (cutSegment P c₂.1 c₂.2) ⊆ cutPocket P s (cutSegment P c₁.1 c₁.2)
        :=
        (cutPocket_subset_of_endpoints_mem_cutPocket (convex_segment _ _) hC₂_sub
          (subset_cutPocket hC₁_sub (hsub (left_mem_segment ℝ _ _)))
          (subset_cutPocket hC₁_sub (hsub (right_mem_segment ℝ _ _)))).2
      exact hne (essentialCuts_pockets_inj hc₁ hc₂ (hess₁.2 c₂.1 c₂.2 hess₂.1 hp_sub).symm)
    · -- `t₁ - t₂ ≤ 0`, symmetric: `c₁ ⊆ c₂`!
      have hv₁_eq : v₁ = v₂ + (t₂ - t₁) • cutDir P c₂.1 c₂.2 := by
        rw [hsame, hv₂_eq]; simp only [Complex.real_smul]; push_cast; ring
      have hM₁_le : (t₂ - t₁) + M₁ ≤ M₂ := by
        apply le_cutMaxParam hP c₂.1 c₂.2 (by linarith)
        intro τ hτ
        rcases le_or_gt τ (t₂ - t₁) with h1 | h2
        · exact hC₂_sub ((hparam c₂ hM₂ _).mpr ⟨τ, ⟨hτ.1, h1.trans (by linarith [ht₂.2, ht₁.1])⟩,
          rfl⟩)
        · have hpt : v₂ + τ • cutDir P c₂.1 c₂.2 = v₁ + (τ - (t₂ - t₁)) • d := by
            rw [hv₁_eq, hsame]; simp only [Complex.real_smul]; push_cast; ring
          rw [hpt]
          exact hC₁_sub ((hparam c₁ hM₁ _).mpr ⟨τ - (t₂ -
            t₁), ⟨by linarith, by linarith [hτ.2]⟩, rfl⟩)
      have hsub : cutSegment P c₁.1 c₁.2 ⊆ cutSegment P c₂.1 c₂.2 := fun w hw ↦ by
        obtain ⟨u, hu, rfl⟩ := (hparam c₁ hM₁ w).mp hw
        refine (hparam c₂ hM₂ _).mpr ⟨(t₂ - t₁) + u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
        change v₁ + u • d = v₂ + ((t₂ - t₁) + u) • cutDir P c₂.1 c₂.2
        rw [hv₁_eq, hsame]; simp only [Complex.real_smul]; push_cast; ring
      have hp_sub : cutPocket P s (cutSegment P c₁.1 c₁.2) ⊆ cutPocket P s (cutSegment P c₂.1 c₂.2)
        :=
        (cutPocket_subset_of_endpoints_mem_cutPocket (convex_segment _ _) hC₁_sub
          (subset_cutPocket hC₂_sub (hsub (left_mem_segment ℝ _ _)))
          (subset_cutPocket hC₂_sub (hsub (right_mem_segment ℝ _ _)))).2
      exact hne (essentialCuts_pockets_inj hc₁ hc₂ (hess₂.2 c₁.1 c₁.2 hess₁.1 hp_sub))
  · -- Opposite direction `cutDir c₂ = -d`: `cutMid c₁ ∈ c₂` and every `q ∈ c₂ \ c₁` joins to
    -- `cutMid c₁` inside `c₂ \ c₁`, forcing `cutPocket c₂ ⊆ cutPocket c₁`!
    have hv₂_eq : v₂ = v₁ + (t₁ + t₂) • d := by
      have : v₂ + t₂ • (-d) = v₁ + t₁ • d := by
        dsimp only [v₁, v₂, d]; rw [← hopp, ← hz₂_eq, hz₁_eq]
      have hsub := eq_sub_of_add_eq this
      rw [hsub]; simp only [Complex.real_smul]; push_cast; ring
    have hM₁_ge : t₁ + t₂ ≤ M₁ := by
      apply le_cutMaxParam hP c₁.1 c₁.2 (by linarith [ht₁.1, ht₂.1])
      intro τ hτ
      rcases le_or_gt τ t₁ with h1 | h2
      · exact hC₁_sub ((hparam c₁ hM₁ _).mpr ⟨τ, ⟨hτ.1, h1.trans ht₁.2⟩, rfl⟩)
      · have hpt : v₁ + τ • d = v₂ + (t₁ + t₂ - τ) • cutDir P c₂.1 c₂.2 := by
          rw [hopp, hv₂_eq]; simp only [Complex.real_smul]; push_cast; ring
        rw [hpt]
        exact hC₂_sub ((hparam c₂ hM₂ _).mpr ⟨t₁ +
          t₂ - τ, ⟨by linarith [hτ.2], by linarith [ht₂.2]⟩, rfl⟩)
    let p₁ := cutPrev P c₁.1 c₁.2
    have hne_e : v₁ ≠ p₁ := by
      simp only [v₁, p₁, cutStart_eq_ite, cutPrev_eq_ite]
      split_ifs
      · exact (polygon_edge_endpoints_ne P c₁.1).symm
      · exact polygon_edge_endpoints_ne P c₁.1
    have hlen_e : 0 < ‖v₁ - p₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_e)
    have hp₁_eq : p₁ = v₁ - ‖v₁ - p₁‖ • d := by
      have hm : v₁ - p₁ = ‖v₁ - p₁‖ • d := by
        simpa [Complex.real_smul, d, cutDir_eq_div, v₁, p₁] using
          (mul_div_cancel₀ (v₁ - p₁) (Complex.ofReal_ne_zero.mpr hlen_e.ne')).symm
      have h := sub_eq_iff_eq_add.mp hm; linear_combination -h
    have hedge_sub : segment ℝ p₁ v₁ ⊆ polygonRegion P := by
      have hseg_eq : segment ℝ p₁ v₁ =
          segment ℝ (P.toPolygon c₁.1) (P.toPolygon (finRotate P.numVertices c₁.1)) := by
        simp only [p₁, v₁, cutPrev_eq_ite, cutStart_eq_ite]
        split_ifs
        · rfl
        · rw [segment_symm]
      rw [hseg_eq]
      exact
        (edge_segment_subset_polygonBoundary P c₁.1).trans (polygonBoundary_subset_polygonRegion P)
    have hM₂_ge : t₁ + t₂ + ‖v₁ - p₁‖ ≤ M₂ := by
      apply le_cutMaxParam hP c₂.1 c₂.2 (by linarith [ht₁.1, ht₂.1])
      intro τ hτ
      rcases le_or_gt τ (t₁ + t₂) with h1 | h2
      · have hpt : v₂ + τ • cutDir P c₂.1 c₂.2 = v₁ + (t₁ + t₂ - τ) • d := by
          rw [hopp, hv₂_eq]; simp only [Complex.real_smul]; push_cast; ring
        rw [hpt]
        exact hC₁_sub ((hparam c₁ hM₁ _).mpr
          ⟨t₁ + t₂ - τ, ⟨by linarith, by dsimp only [M₁] at hM₁_ge; linarith [hτ.1, hM₁_ge]⟩, rfl⟩)
      · let α := (τ - (t₁ + t₂)) / ‖v₁ - p₁‖
        have hα0 : 0 ≤ α := div_nonneg (by linarith) hlen_e.le
        have hα1 : α ≤ 1 := (div_le_one hlen_e).mpr (by linarith [hτ.2])
        apply hedge_sub
        refine ⟨α, 1 - α, hα0, by linarith, by ring, ?_⟩
        change α • p₁ + (1 - α) • v₁ = v₂ + τ • cutDir P c₂.1 c₂.2
        rw [hp₁_eq, hopp, hv₂_eq]; dsimp only [α]; simp only [Complex.real_smul]; push_cast
        have hne_c : (‖v₁ - p₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlen_e.ne'
        field_simp [hne_c]; ring
    have hmid_eq : cutMid P c₁.1 = v₁ + (-(‖v₁ - p₁‖ / 2)) • d := by
      have hm : cutMid P c₁.1 = (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • p₁ := by
        simp only [cutMid_eq_midpoint, v₁, p₁, cutStart_eq_ite, cutPrev_eq_ite]
        split_ifs
        · rw [add_comm]
        · rfl
      rw [hm]; conv_lhs => rw [hp₁_eq]
      simp only [Complex.real_smul]; push_cast; ring
    have hmid_c₂ : cutMid P c₁.1 ∈ cutSegment P c₂.1 c₂.2 := by
      refine (hparam c₂ hM₂ _).mpr ⟨t₁ + t₂ +
        ‖v₁ - p₁‖ / 2, ⟨by linarith [ht₁.1, ht₂.1], by linarith⟩, ?_⟩
      change cutMid P c₁.1 = v₂ + (t₁ + t₂ + ‖v₁ - p₁‖ / 2) • cutDir P c₂.1 c₂.2
      rw [hmid_eq, hopp, hv₂_eq]; simp only [Complex.real_smul]; push_cast; ring
    have hreach_disj : Disjoint (cutReachable P s (cutSegment P c₁.1 c₁.2)) (cutSegment P c₂.1 c₂.2)
      := by
      rw [Set.disjoint_left]
      intro q hq_reach hq_c₂
      obtain ⟨u, hu, hq_eq⟩ := (hparam c₂ hM₂ q).mp hq_c₂
      have hq_coord : q = v₁ + (t₁ + t₂ - u) • d := by
        have hq_eq' : q = v₂ + u • cutDir P c₂.1 c₂.2 := hq_eq
        rw [hq_eq', hopp, hv₂_eq]; simp only [Complex.real_smul]; push_cast; ring
      have hu_gt : t₁ + t₂ < u := by
        by_contra hle; push Not at hle
        exact hq_reach.1.2 ((hparam c₁ hM₁ q).mpr ⟨t₁ +
          t₂ - u, ⟨by linarith, by linarith [hu.1]⟩, hq_coord⟩)
      have hseg_disj : segment ℝ q (cutMid P c₁.1) ⊆ polygonRegion P \ cutSegment P c₁.1 c₁.2 := by
        intro w hw
        refine ⟨((convex_segment _ _).segment_subset hq_c₂ hmid_c₂).trans hC₂_sub hw, fun hw₁ ↦ ?_⟩
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
        obtain ⟨r, hr, hr_eq⟩ := (hparam c₁ hM₁ _).mp hw₁
        have hlhs : a • q + b • cutMid P c₁.1 =
            v₁ + (a * (t₁ + t₂ - u) + b * (-(‖v₁ - p₁‖ / 2))) • d := by
          rw [hq_coord, hmid_eq]; simp only [Complex.real_smul]; push_cast
          linear_combination v₁ * (by exact_mod_cast hab : (a : ℂ) + (b : ℂ) = 1)
        have hdiff : (r - (a * (t₁ + t₂ - u) + b * (-(‖v₁ - p₁‖ / 2)))) • d = 0 := by
          have := hr_eq.symm.trans hlhs
          have h0 : r • d - (a * (t₁ + t₂ - u) + b * (-(‖v₁ - p₁‖ / 2))) • d = 0 := by
            linear_combination this
          rwa [← sub_smul] at h0
        rcases smul_eq_zero.mp hdiff with hzero | hd0
        · have hneg : a * (t₁ + t₂ - u) + b * (-(‖v₁ - p₁‖ / 2)) < 0 := by
            rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
          linarith [hr.1]
        · rw [hd0, norm_zero] at hdn; norm_num at hdn
      have hjoin : JoinedIn (polygonRegion P \ cutSegment P c₁.1 c₁.2) q (cutMid P c₁.1) :=
        ⟨{ toFun := fun τ ↦ (1 - (τ : ℝ)) • q + (τ : ℝ) • cutMid P c₁.1
           continuous_toFun := by fun_prop
           source' := by simp
           target' := by simp },
          fun τ ↦ hseg_disj ⟨1 - (τ : ℝ), (τ : ℝ), sub_nonneg.mpr τ.2.2, τ.2.1, by ring, rfl⟩⟩
      exact hess₁.1.2.2.2 ⟨hseg_disj (right_mem_segment ℝ _ _), hq_reach.2.trans hjoin⟩
    have hp_sub : cutPocket P s (cutSegment P c₂.1 c₂.2) ⊆ cutPocket P s (cutSegment P c₁.1 c₁.2)
      := by
      intro x hx
      refine ⟨hx.1, fun hx_reach ↦ hx.2 ?_⟩
      obtain ⟨α, hα⟩ := hx_reach.2
      have hα_disj : ∀ τ : I, α τ ∉ cutSegment P c₂.1 c₂.2 := fun τ hmem ↦ by
        have hτ_r : α τ ∈ cutReachable P s (cutSegment P c₁.1 c₁.2) :=
          ⟨hα τ, ⟨{ toFun := fun t ↦ α ⟨(t : ℝ) * (τ : ℝ),
                      ⟨mul_nonneg t.2.1 τ.2.1,
                        (mul_le_mul t.2.2 τ.2.2 τ.2.1 zero_le_one).trans (by norm_num)⟩⟩
                    continuous_toFun := α.continuous.comp
                      (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _)
                    source' := by simp [α.source]
                    target' := by simp }, fun t ↦ hα _⟩⟩
        exact Set.disjoint_left.mp hreach_disj hτ_r hmem
      exact ⟨⟨hx.1, fun hmem ↦ hα_disj 1 (α.target.symm ▸ hmem)⟩,
        ⟨α, fun τ ↦ ⟨(hα τ).1, hα_disj τ⟩⟩⟩
    exact hne (essentialCuts_pockets_inj hc₁ hc₂ (hess₁.2 c₂.1 c₂.2 hess₂.1 hp_sub).symm)

/-- For two distinct essential cuts `c₁ ≠ c₂`, their segments meet in at most one point. -/
theorem essentialCuts_inter_subsingleton {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ}
    {c₁ c₂ : Fin P.numVertices × Bool}
    (hc₁ : c₁ ∈ essentialCuts P s) (hc₂ : c₂ ∈ essentialCuts P s) (hne : c₁ ≠ c₂) :
    (cutSegment P c₁.1 c₁.2 ∩ cutSegment P c₂.1 c₂.2).Subsingleton := by
  intro x hx y hy
  have h1 := cutDir_axis_unit hP c₁.1 c₁.2
  have h2 := cutDir_axis_unit hP c₂.1 c₂.2
  have hpar_contra : ¬ (cutDir P c₂.1 c₂.2 = cutDir P c₁.1 c₁.2 ∨
      cutDir P c₂.1 c₂.2 = -cutDir P c₁.1 c₁.2) := fun hpar ↦
    Set.disjoint_left.mp (not_collinear_inter_of_essentialCuts hP hc₁ hc₂ hne hpar) hx.1 hx.2
  have hcoord : ∀ (c : Fin P.numVertices × Bool) (p q : ℂ),
      p ∈ cutSegment P c.1 c.2 → q ∈ cutSegment P c.1 c.2 →
      ((cutDir P c.1 c.2).re = 0 → p.re = q.re) ∧ ((cutDir P c.1 c.2).im = 0 → p.im = q.im) := by
    intro c p q hp hq
    have hpt : ∀ z ∈ cutSegment P c.1 c.2,
        ((cutDir P c.1 c.2).re = 0 → z.re = (cutStart P c.1 c.2).re) ∧
        ((cutDir P c.1 c.2).im = 0 → z.im = (cutStart P c.1 c.2).im) := by
      rintro z ⟨a, b, _, _, hab, rfl⟩
      rw [cutEnd_eq_add]; constructor <;> intro h0
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, h0, mul_zero, zero_mul, sub_zero, add_zero]
        linear_combination (cutStart P c.1 c.2).re * hab
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, h0, mul_zero, zero_mul, add_zero]
        linear_combination (cutStart P c.1 c.2).im * hab
    exact ⟨fun h0 ↦ (hpt p hp).1 h0 |>.trans ((hpt q hq).1 h0).symm,
      fun h0 ↦ (hpt p hp).2 h0 |>.trans ((hpt q hq).2 h0).symm⟩
  rcases h1 with ⟨h1re, h1im⟩ | ⟨h1re, h1im⟩ <;> rcases h2 with ⟨h2re, h2im⟩ | ⟨h2re, h2im⟩
  · exfalso; apply hpar_contra
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h1im with h1v | h1v <;>
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h2im with h2v | h2v
    · left; exact Complex.ext (by rw [h2re, h1re]) (by rw [h2v, h1v])
    · right; exact Complex.ext (by simp [h2re, h1re]) (by simp [h2v, h1v])
    · right; exact Complex.ext (by simp [h2re, h1re]) (by simp [h2v, h1v])
    · left; exact Complex.ext (by rw [h2re, h1re]) (by rw [h2v, h1v])
  · exact Complex.ext ((hcoord c₁ x y hx.1 hy.1).1 h1re) ((hcoord c₂ x y hx.2 hy.2).2 h2im)
  · exact Complex.ext ((hcoord c₂ x y hx.2 hy.2).1 h2re) ((hcoord c₁ x y hx.1 hy.1).2 h1im)
  · exfalso; apply hpar_contra
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h1re with h1v | h1v <;>
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h2re with h2v | h2v
    · left; exact Complex.ext (by rw [h2v, h1v]) (by rw [h2im, h1im])
    · right; exact Complex.ext (by simp [h2v, h1v]) (by simp [h2im, h1im])
    · right; exact Complex.ext (by simp [h2v, h1v]) (by simp [h2im, h1im])
    · left; exact Complex.ext (by rw [h2v, h1v]) (by rw [h2im, h1im])

/-- **Strict Non-Nesting of Essential-Cut Boundary Intervals**: for any two distinct essential cuts
`c₁ ≠ c₂` in `essentialCuts P s`, their boundary intervals `[a(c₁), b(c₁)]` and `[a(c₂), b(c₂)]`
cannot be nested, hence `a(c₁) ≠ a(c₂)`, `b(c₁) ≠ b(c₂)`, and `a(c₁) < a(c₂) ↔ b(c₁) < b(c₂)`. -/
theorem cutBoundaryStart_lt_iff_end_lt {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    {c₁ c₂ : Fin P.numVertices × Bool}
    (hc₁ : c₁ ∈ essentialCuts P s) (hc₂ : c₂ ∈ essentialCuts P s) (hne : c₁ ≠ c₂) :
    cutBoundaryStart P s hs_bd c₁ ≠ cutBoundaryStart P s hs_bd c₂ ∧
    cutBoundaryEnd P s hs_bd c₁ ≠ cutBoundaryEnd P s hs_bd c₂ ∧
    (cutBoundaryStart P s hs_bd c₁ < cutBoundaryStart P s hs_bd c₂ ↔
      cutBoundaryEnd P s hs_bd c₁ < cutBoundaryEnd P s hs_bd c₂) := by
  have hnot_nest : ∀ {d₁ d₂ : Fin P.numVertices × Bool},
      d₁ ∈ essentialCuts P s → d₂ ∈ essentialCuts P s → d₁ ≠ d₂ →
      ¬ (cutBoundaryStart P s hs_bd d₂ ≤ cutBoundaryStart P s hs_bd d₁ ∧
        cutBoundaryEnd P s hs_bd d₁ ≤ cutBoundaryEnd P s hs_bd d₂) := by
    intro d₁ d₂ hd₁ hd₂ hdne ⟨hle1, hle2⟩
    have hess₁ := isEssentialCut_of_mem_essentialCuts hd₁
    have hess₂ := isEssentialCut_of_mem_essentialCuts hd₂
    obtain ⟨_, _, _, hend_bd, _, _, hC₁_sub, _⟩ := cutSegment_properties hP s d₁.1 d₁.2 hess₁.1.1
    have hstart_bd : cutStart P d₁.1 d₁.2 ∈ polygonBoundary P := by
      have hmem : cutStart P d₁.1 d₁.2 ∈ segment ℝ (P.toPolygon d₁.1)
        (P.toPolygon (finRotate P.numVertices d₁.1)) := by
        cases d₁.2
        · exact left_mem_segment ℝ _ _
        · exact right_mem_segment ℝ _ _
      exact edge_segment_subset_polygonBoundary P d₁.1 hmem
    have hmem_p2 : ∀ z ∈ cutSegment P d₁.1 d₁.2, z ∈ polygonBoundary P →
        z ∈ cutPocket P s (cutSegment P d₂.1 d₂.2) := by
      intro z hzC hzbd
      obtain ⟨t, ht, rfl⟩ := exists_mem_Ico_boundaryArcFrom_eq hs_bd hzbd
      have htIcc : t ∈ Icc 0 (P.numVertices : ℝ) := ⟨ht.1, ht.2.le⟩
      have ht_in_1 : t ∈ Icc (cutBoundaryStart P s hs_bd d₁) (cutBoundaryEnd P s hs_bd d₁) :=
        (mem_cutPocket_boundaryArcFrom_iff hP hs_bd hess₁.1 htIcc).mp
          (subset_cutPocket hC₁_sub hzC)
      exact (mem_cutPocket_boundaryArcFrom_iff hP hs_bd hess₂.1 htIcc).mpr
        ⟨hle1.trans ht_in_1.1, ht_in_1.2.trans hle2⟩
    have hp_sub : cutPocket P s (cutSegment P d₁.1 d₁.2) ⊆ cutPocket P s (cutSegment P d₂.1 d₂.2) :=
      (cutPocket_subset_of_endpoints_mem_cutPocket (convex_segment _ _) hC₁_sub
        (hmem_p2 _ (left_mem_segment ℝ _ _) hstart_bd)
        (hmem_p2 _ (right_mem_segment ℝ _ _) hend_bd)).2
    exact hdne (essentialCuts_pockets_inj hd₁ hd₂ (hess₂.2 d₁.1 d₁.2 hess₁.1 hp_sub))
  have h1 := hnot_nest hc₁ hc₂ hne
  have h2 := hnot_nest hc₂ hc₁ hne.symm
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩⟩
  · rcases le_total (cutBoundaryEnd P s hs_bd c₁) (cutBoundaryEnd P s hs_bd c₂) with h | h
    · exact h1 ⟨heq.ge, h⟩
    · exact h2 ⟨heq.le, h⟩
  · rcases le_total (cutBoundaryStart P s hs_bd c₁) (cutBoundaryStart P s hs_bd c₂) with h | h
    · exact h2 ⟨h, heq.ge⟩
    · exact h1 ⟨h, heq.le⟩
  · by_contra hge; exact h2 ⟨hlt.le, not_lt.mp hge⟩
  · by_contra hge; exact h1 ⟨not_lt.mp hge, hlt.le⟩

/-- Helper: 2D real dot product on `ℂ`. -/
def dot2 (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

/-- Coordinate formula for `dot2`. -/
theorem dot2_eq_re_im (u v : ℂ) : dot2 u v = u.re * v.re + u.im * v.im := by rfl

/-- Orthonormality and coordinate expansion for two orthogonal axis-aligned unit vectors. -/
theorem dot2_ortho_basis {d₁ d₂ : ℂ}
    (h1 : (d₁.re = 0 ∧ |d₁.im| = 1) ∨ (|d₁.re| = 1 ∧ d₁.im = 0))
    (h2 : (d₂.re = 0 ∧ |d₂.im| = 1) ∨ (|d₂.re| = 1 ∧ d₂.im = 0))
    (horth : dot2 d₁ d₂ = 0) :
    dot2 d₁ d₁ = 1 ∧ dot2 d₂ d₂ = 1 ∧
    (∀ x : ℂ, x = (dot2 d₁ x) • d₁ + (dot2 d₂ x) • d₂) ∧
    (∀ x : ℂ, |dot2 d₁ x| ≤ ‖x‖ ∧ |dot2 d₂ x| ≤ ‖x‖) := by
  have h1sq : d₁.re ^ 2 + d₁.im ^ 2 = 1 := by
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, zero_pow two_ne_zero, zero_add, ← sq_abs, hb, one_pow]
    · rw [hb, zero_pow two_ne_zero, add_zero, ← sq_abs, ha, one_pow]
  have h2sq : d₂.re ^ 2 + d₂.im ^ 2 = 1 := by
    rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, zero_pow two_ne_zero, zero_add, ← sq_abs, hb, one_pow]
    · rw [hb, zero_pow two_ne_zero, add_zero, ← sq_abs, ha, one_pow]
  refine ⟨by unfold dot2; nlinarith, by unfold dot2; nlinarith, fun x ↦ ?_, fun x ↦ ?_⟩
  · rcases h1 with ⟨h1r, h1i⟩ | ⟨h1r, h1i⟩ <;> rcases h2 with ⟨h2r, h2i⟩ | ⟨h2r, h2i⟩
    · exfalso; unfold dot2 at horth
      rw [h1r, h2r, zero_mul, zero_add] at horth
      have := congrArg abs horth; rw [abs_mul, h1i, h2i, mul_one,
        abs_zero] at this; norm_num at this
    · have h1isq : d₁.im ^ 2 = 1 := by rw [← sq_abs, h1i, one_pow]
      have h2rsq : d₂.re ^ 2 = 1 := by rw [← sq_abs, h2r, one_pow]
      apply Complex.ext <;>
      · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, dot2, h1r, h2i]
        ring_nf; simp [h1isq, h2rsq]
    · have h1rsq : d₁.re ^ 2 = 1 := by rw [← sq_abs, h1r, one_pow]
      have h2isq : d₂.im ^ 2 = 1 := by rw [← sq_abs, h2i, one_pow]
      apply Complex.ext <;>
      · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, dot2, h1i, h2r]
        ring_nf; simp [h1rsq, h2isq]
    · exfalso; unfold dot2 at horth
      rw [h1i, h2i, zero_mul, add_zero] at horth
      have := congrArg abs horth; rw [abs_mul, h1r, h2r, mul_one,
        abs_zero] at this; norm_num at this
  · constructor
    · rcases h1 with ⟨h1r, h1i⟩ | ⟨h1r, h1i⟩
      · simp only [dot2, h1r, zero_mul, zero_add, abs_mul, h1i,
        one_mul]; exact Complex.abs_im_le_norm x
      · simp only [dot2, h1i, zero_mul, add_zero, abs_mul, h1r,
        one_mul]; exact Complex.abs_re_le_norm x
    · rcases h2 with ⟨h2r, h2i⟩ | ⟨h2r, h2i⟩
      · simp only [dot2, h2r, zero_mul, zero_add, abs_mul, h2i,
        one_mul]; exact Complex.abs_im_le_norm x
      · simp only [dot2, h2i, zero_mul, add_zero, abs_mul, h2r,
        one_mul]; exact Complex.abs_re_le_norm x

/-- Helper: an interior point `w₀` of an essential cut `c₂` cannot have opposite perpendicular
neighbors `w₀ ± (ρ / 2) • d₁` inside `ball w₀ ρ ⊆ polygonInterior P` both lying in
`cutReachable P s c₂`. -/
theorem not_both_sides_cutReachable_of_mem_interior {P : SimplePolygon ℝ ℂ}
    [NeZero P.numVertices] (hP : IsOrthogonalPolygon P) {s : ℂ}
    {c₂ : Fin P.numVertices × Bool} (hc₂ : c₂ ∈ essentialCuts P s)
    {d₁ : ℂ} (hd₁ : (d₁.re = 0 ∧ |d₁.im| = 1) ∨ (|d₁.re| = 1 ∧ d₁.im = 0))
    (horth : dot2 d₁ (cutDir P c₂.1 c₂.2) = 0)
    {w₀ : ℂ} (hw₀_c : w₀ ∈ cutSegment P c₂.1 c₂.2) (hw₀_int : w₀ ∈ polygonInterior P)
    {ρ : ℝ} (hρ : 0 < ρ) (hball : ball w₀ ρ ⊆ polygonInterior P)
    (hpos : w₀ + (ρ / 2) • d₁ ∈ cutReachable P s (cutSegment P c₂.1 c₂.2))
    (hneg : w₀ - (ρ / 2) • d₁ ∈ cutReachable P s (cutSegment P c₂.1 c₂.2)) : False := by
  have hess₂ := isEssentialCut_of_mem_essentialCuts hc₂
  obtain ⟨hf₂, hfl₂, _, hend_bd, _, _, hC₂_sub, _⟩ := cutSegment_properties hP s c₂.1 c₂.2 hess₂.1.1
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
  obtain ⟨hd11, hd22, hdecomp, _⟩ := dot2_ortho_basis hd₁ hd₂_ax horth
  have hv₂_bd : v₂ ∈ polygonBoundary P := cutStart_mem_polygonBoundary P c₂.1 c₂.2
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
  obtain ⟨t₀, ht₀, hw₀_eq⟩ := (hparam w₀).mp hw₀_c
  let SL : Set ℝ := { t ∈ Icc 0 t₀ | v₂ + t • d₂ ∈ polygonBoundary P }
  let SR : Set ℝ := { t ∈ Icc t₀ M₂ | v₂ + t • d₂ ∈ polygonBoundary P }
  have hSL_ne : SL.Nonempty := ⟨0, ⟨le_rfl, ht₀.1⟩, by simpa using hv₂_bd⟩
  have hSR_ne : SR.Nonempty := ⟨M₂, ⟨ht₀.2, le_rfl⟩, hend_bd⟩
  have hSL_closed : IsClosed SL :=
    isClosed_Icc.inter ((isJordanCurve_polygonBoundary P).isClosed.preimage (by fun_prop))
  have hSR_closed : IsClosed SR :=
    isClosed_Icc.inter ((isJordanCurve_polygonBoundary P).isClosed.preimage (by fun_prop))
  let tL := sSup SL
  let tR := sInf SR
  have htL_mem : tL ∈ SL := hSL_closed.csSup_mem hSL_ne ⟨t₀, fun t ht ↦ ht.1.2⟩
  have htR_mem : tR ∈ SR := hSR_closed.csInf_mem hSR_ne ⟨t₀, fun t ht ↦ ht.1.1⟩
  have hw₀_not_bd : w₀ ∉ polygonBoundary P := (polygonInterior_eq_sdiff P ▸ hw₀_int).2
  have htL_lt : tL < t₀ := lt_of_le_of_ne htL_mem.1.2 (fun h ↦ hw₀_not_bd (hw₀_eq ▸ h ▸ htL_mem.2))
  have htR_gt : t₀ < tR :=
    lt_of_le_of_ne htR_mem.1.1 (fun h ↦ hw₀_not_bd (hw₀_eq ▸ h.symm ▸ htR_mem.2))
  let pL := v₂ + tL • d₂
  let pR := v₂ + tR • d₂
  have hpL_ne_pR : pL ≠ pR := fun h ↦ by
    have h0 : (tR - tL) • d₂ = 0 := by
      have : pR - pL = 0 := sub_eq_zero.mpr h.symm
      simpa [pL, pR, sub_smul, Complex.real_smul] using this
    rcases smul_eq_zero.mp h0 with h1 | h2
    · linarith
    · rw [h2, norm_zero] at hd₂_norm; norm_num at hd₂_norm
  have hW_sub_c₂ : segment ℝ pL pR ⊆ cutSegment P c₂.1 c₂.2 :=
    (convex_segment _ _).segment_subset
      ((hparam pL).mpr ⟨tL, ⟨htL_mem.1.1, htL_lt.le.trans ht₀.2⟩, rfl⟩)
      ((hparam pR).mpr ⟨tR, ⟨ht₀.1.trans htR_gt.le, htR_mem.1.2⟩, rfl⟩)
  have hopen_int : openSegment ℝ pL pR ⊆ polygonInterior P := by
    rintro q ⟨a, b, ha, hb, hab, rfl⟩
    let t := a * tL + b * tR
    have hq_eq : a • pL + b • pR = v₂ + t • d₂ := by
      dsimp only [pL, pR, t]; simp only [Complex.real_smul]; push_cast
      linear_combination v₂ * (by exact_mod_cast hab : (a : ℂ) + (b : ℂ) = 1)
    have ht_gt : tL < t := by
      have : t - tL = b * (tR - tL) := by dsimp only [t]; linear_combination tL * hab
      nlinarith
    have ht_lt : t < tR := by
      have : tR - t = a * (tR - tL) := by dsimp only [t]; linear_combination -tR * hab
      nlinarith
    have hq_reg : v₂ + t • d₂ ∈ polygonRegion P :=
      hC₂_sub ((hparam _).mpr ⟨t, ⟨htL_mem.1.1.trans ht_gt.le, ht_lt.le.trans htR_mem.1.2⟩, rfl⟩)
    have hq_not_bd : v₂ + t • d₂ ∉ polygonBoundary P := by
      intro hbd
      rcases le_or_gt t t₀ with hle | hgt
      · exact not_lt.mpr (le_csSup (s := SL) ⟨t₀, fun x hx ↦ hx.1.2⟩
          ⟨⟨htL_mem.1.1.trans ht_gt.le, hle⟩, hbd⟩) ht_gt
      · exact not_lt.mpr (csInf_le (s := SR) ⟨t₀, fun x hx ↦ hx.1.1⟩
          ⟨⟨hgt.le, ht_lt.le.trans htR_mem.1.2⟩, hbd⟩) ht_lt
    rw [hq_eq, polygonInterior_eq_sdiff]
    exact ⟨hq_reg, hq_not_bd⟩
  obtain ⟨R₁, R₂, hR₁_cl, hR₂_cl, hR_union, hR_inter, _, _,
    ⟨J₁, J₂, hJ₁, hJ₂, hR₁_eq, hR₂_eq, hW_J₁, hW_J₂⟩⟩ :=
    crosscut_split_polygonRegion hpL_ne_pR htL_mem.2 htR_mem.2 hopen_int
  let Hpos : Set ℂ := { q ∈ ball w₀ ρ | 0 < dot2 d₁ (q - w₀) }
  let Hneg : Set ℂ := { q ∈ ball w₀ ρ | dot2 d₁ (q - w₀) < 0 }
  have hH_disj : ∀ q ∈ ball w₀ ρ, q ∈ segment ℝ pL pR ↔ dot2 d₁ (q - w₀) = 0 := by
    intro q hq_ball
    constructor
    · intro hqW
      obtain ⟨t, _, hq_eq⟩ := (hparam q).mp (hW_sub_c₂ hqW)
      have hsub : q - w₀ = (t - t₀) • d₂ := by
        rw [hq_eq, hw₀_eq]; simp only [Complex.real_smul]; push_cast; ring
      rw [hsub]; unfold dot2 at horth ⊢
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      linear_combination (t - t₀) * horth
    · intro hzero
      have hsub := hdecomp (q - w₀)
      rw [hzero, zero_smul, zero_add] at hsub
      let δ := dot2 d₂ (q - w₀)
      have hq_eq : q = v₂ + (t₀ + δ) • d₂ := by
        have : q = w₀ + δ • d₂ := eq_add_of_sub_eq' hsub
        rw [this, hw₀_eq]; simp only [Complex.real_smul]; push_cast; ring
      have hδ_lt : |δ| < ρ := by
        have hn : ‖q - w₀‖ = |δ| := by
          rw [hsub, norm_smul, Real.norm_eq_abs, hd₂_norm, mul_one]
        simpa [Metric.mem_ball, dist_eq_norm, hn] using hq_ball
      have htL_dist : ρ ≤ t₀ - tL := by
        have hnot : pL ∉ ball w₀ ρ := fun hm ↦
          (polygonInterior_eq_sdiff P ▸ hball hm).2 htL_mem.2
        rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
        have hsubL : pL - w₀ = (tL - t₀) • d₂ := by
          dsimp only [pL]; rw [hw₀_eq]; simp only [Complex.real_smul]; push_cast; ring
        rw [hsubL, norm_smul, Real.norm_eq_abs, hd₂_norm, mul_one, abs_of_neg (by linarith)] at hnot
        linarith
      have htR_dist : ρ ≤ tR - t₀ := by
        have hnot : pR ∉ ball w₀ ρ := fun hm ↦
          (polygonInterior_eq_sdiff P ▸ hball hm).2 htR_mem.2
        rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
        have hsubR : pR - w₀ = (tR - t₀) • d₂ := by
          dsimp only [pR]; rw [hw₀_eq]; simp only [Complex.real_smul]; push_cast; ring
        rw [hsubR, norm_smul, Real.norm_eq_abs, hd₂_norm, mul_one, abs_of_pos (by linarith)] at hnot
        linarith
      have hlo : tL < t₀ + δ := by linarith [(abs_lt.mp hδ_lt).1]
      have hhi : t₀ + δ < tR := by linarith [(abs_lt.mp hδ_lt).2]
      let b := (t₀ + δ - tL) / (tR - tL)
      refine ⟨1 - b, b, sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith)),
        div_nonneg (by linarith) (by linarith), by ring, ?_⟩
      rw [hq_eq]; dsimp only [pL, pR, b]; simp only [Complex.real_smul]; push_cast
      have hne_c : (tR : ℂ) - (tL : ℂ) ≠ 0 := by exact_mod_cast (show tR - tL ≠ 0 by linarith)
      field_simp [hne_c]; ring
  have hqpos_mem : w₀ + (ρ / 2) • d₁ ∈ Hpos := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hρ), hd₁_norm, mul_one]; linarith
    · rw [add_sub_cancel_left]
      have hdot : dot2 d₁ ((ρ / 2) • d₁) = (ρ / 2) * dot2 d₁ d₁ := by
        unfold dot2
        simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      rw [hdot, hd11, mul_one]; linarith
  have hqneg_mem : w₀ - (ρ / 2) • d₁ ∈ Hneg := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hρ), hd₁_norm, mul_one]; linarith
    · rw [sub_sub_cancel_left]
      have hdot : dot2 d₁ (-((ρ / 2) • d₁)) = -(ρ / 2) * dot2 d₁ d₁ := by
        unfold dot2
        simp only [Complex.neg_re, Complex.neg_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      rw [hdot, hd11, mul_one]; linarith
  have hHpos_conn : IsConnected Hpos := by
    have heq : Hpos = ball w₀ ρ ∩ { q : ℂ | 0 < dot2 d₁ (q - w₀) } := rfl
    rw [heq]
    refine Convex.isConnected ((convex_ball w₀ ρ).inter ?_) ⟨_, hqpos_mem⟩
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, dot2] at hx hy ⊢
    have hre : (a • x + b • y - w₀).re = a * (x - w₀).re + b * (y - w₀).re := by
      simp only [Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      linear_combination w₀.re * hab
    have him : (a • x + b • y - w₀).im = a * (x - w₀).im + b * (y - w₀).im := by
      simp only [Complex.sub_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      linear_combination w₀.im * hab
    rw [hre, him]
    have hlin : d₁.re * (a * (x - w₀).re + b * (y - w₀).re) +
        d₁.im * (a * (x - w₀).im + b * (y - w₀).im) =
        a * (d₁.re * (x - w₀).re + d₁.im * (x - w₀).im) +
        b * (d₁.re * (y - w₀).re + d₁.im * (y - w₀).im) := by ring
    rw [hlin]; rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  have hHneg_conn : IsConnected Hneg := by
    have heq : Hneg = ball w₀ ρ ∩ { q : ℂ | dot2 d₁ (q - w₀) < 0 } := rfl
    rw [heq]
    refine Convex.isConnected ((convex_ball w₀ ρ).inter ?_) ⟨_, hqneg_mem⟩
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, dot2] at hx hy ⊢
    have hre : (a • x + b • y - w₀).re = a * (x - w₀).re + b * (y - w₀).re := by
      simp only [Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      linear_combination w₀.re * hab
    have him : (a • x + b • y - w₀).im = a * (x - w₀).im + b * (y - w₀).im := by
      simp only [Complex.sub_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      linear_combination w₀.im * hab
    rw [hre, him]
    have hlin : d₁.re * (a * (x - w₀).re + b * (y - w₀).re) +
        d₁.im * (a * (x - w₀).im + b * (y - w₀).im) =
        a * (d₁.re * (x - w₀).re + d₁.im * (x - w₀).im) +
        b * (d₁.re * (y - w₀).re + d₁.im * (y - w₀).im) := by ring
    rw [hlin]; rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  have hHpos_side : Hpos ⊆ R₁ ∨ Hpos ⊆ R₂ :=
    connected_subset_left_or_right_of_disjoint_inter hR₁_cl hR₂_cl hHpos_conn
      (fun q hq ↦ hR_union.symm ▸ polygonInterior_subset_polygonRegion P (hball hq.1))
      (Set.disjoint_left.mpr fun q hq hqI ↦ by
        rw [hR_inter] at hqI; exact hq.2.ne' ((hH_disj q hq.1).mp hqI))
  have hHneg_side : Hneg ⊆ R₁ ∨ Hneg ⊆ R₂ :=
    connected_subset_left_or_right_of_disjoint_inter hR₁_cl hR₂_cl hHneg_conn
      (fun q hq ↦ hR_union.symm ▸ polygonInterior_subset_polygonRegion P (hball hq.1))
      (Set.disjoint_left.mpr fun q hq hqI ↦ by
        rw [hR_inter] at hqI; exact hq.2.ne ((hH_disj q hq.1).mp hqI))
  have hw₀_W : w₀ ∈ segment ℝ pL pR := (hH_disj w₀ (Metric.mem_ball_self hρ)).mpr (by simp [dot2])
  have hhit_R₁ : ∃ q ∈ ball w₀ ρ, q ∈ R₁ ∧ q ∉ segment ℝ pL pR := by
    have hw₀_cl : w₀ ∈ closure (filledHull J₁ \ J₁) := by
      rw [hJ₁.closure_filledHull_sdiff, ← hR₁_eq]; exact (hR_inter ▸ hw₀_W).1
    obtain ⟨q, hq_int, hq_dist⟩ := Metric.mem_closure_iff.mp hw₀_cl ρ hρ
    exact ⟨q, by simpa [Metric.mem_ball, dist_comm] using hq_dist, hR₁_eq ▸ hq_int.1,
      fun hW ↦ hq_int.2 (hW_J₁ hW)⟩
  have hhit_R₂ : ∃ q ∈ ball w₀ ρ, q ∈ R₂ ∧ q ∉ segment ℝ pL pR := by
    have hw₀_cl : w₀ ∈ closure (filledHull J₂ \ J₂) := by
      rw [hJ₂.closure_filledHull_sdiff, ← hR₂_eq]; exact (hR_inter ▸ hw₀_W).2
    obtain ⟨q, hq_int, hq_dist⟩ := Metric.mem_closure_iff.mp hw₀_cl ρ hρ
    exact ⟨q, by simpa [Metric.mem_ball, dist_comm] using hq_dist, hR₂_eq ▸ hq_int.1,
      fun hW ↦ hq_int.2 (hW_J₂ hW)⟩
  have hnot_both_1 : ¬ (Hpos ⊆ R₁ ∧ Hneg ⊆ R₁) := fun ⟨h1, h2⟩ ↦ by
    obtain ⟨q, hqb, hqR₂, hqnotW⟩ := hhit_R₂
    have hqne0 : dot2 d₁ (q - w₀) ≠ 0 := fun h0 ↦ hqnotW ((hH_disj q hqb).mpr h0)
    have hqR₁ : q ∈ R₁ := by
      rcases lt_or_gt_of_ne hqne0 with hlt | hgt
      · exact h2 ⟨hqb, hlt⟩
      · exact h1 ⟨hqb, hgt⟩
    exact hqnotW (hR_inter ▸ ⟨hqR₁, hqR₂⟩)
  have hnot_both_2 : ¬ (Hpos ⊆ R₂ ∧ Hneg ⊆ R₂) := fun ⟨h1, h2⟩ ↦ by
    obtain ⟨q, hqb, hqR₁, hqnotW⟩ := hhit_R₁
    have hqne0 : dot2 d₁ (q - w₀) ≠ 0 := fun h0 ↦ hqnotW ((hH_disj q hqb).mpr h0)
    have hqR₂ : q ∈ R₂ := by
      rcases lt_or_gt_of_ne hqne0 with hlt | hgt
      · exact h2 ⟨hqb, hlt⟩
      · exact h1 ⟨hqb, hgt⟩
    exact hqnotW (hR_inter ▸ ⟨hqR₁, hqR₂⟩)
  obtain ⟨η, hη⟩ := hpos.2.symm.trans hneg.2
  have hη_avoid : ∀ t : I, η t ∉ R₁ ∩ R₂ := fun t hmem ↦
    (hη t).2 (hW_sub_c₂ (hR_inter ▸ hmem))
  have hη_union : ∀ t : I, η t ∈ R₁ ∪ R₂ := fun t ↦ hR_union.symm ▸ (hη t).1
  rcases hHpos_side with h1 | h1 <;> rcases hHneg_side with h2 | h2
  · exact hnot_both_1 ⟨h1, h2⟩
  · obtain ⟨t, ht⟩ := path_hits_inter_of_closed_cover hR₁_cl hR₂_cl
      (h1 hqpos_mem) (h2 hqneg_mem) η hη_union
    exact hη_avoid t ht
  · obtain ⟨t, ht⟩ := path_hits_inter_of_closed_cover hR₁_cl hR₂_cl
      (h2 hqneg_mem) (h1 hqpos_mem) η.symm (fun t ↦ hη_union _)
    exact hη_avoid _ ht
  · exact hnot_both_2 ⟨h1, h2⟩

end

end Papers.arxiv_2405_21034
