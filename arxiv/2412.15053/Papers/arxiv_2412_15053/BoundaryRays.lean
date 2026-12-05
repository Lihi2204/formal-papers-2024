module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Joseph S. B.
   Mitchell, Saeed Odak, Valentin Polishchuk, Thomas Shermer, "Contiguous Boundary Guarding",
   arXiv:2412.15053, https://arxiv.org/abs/2412.15053. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15053.VisibilityCovering

import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary Rays of Maximal Guards and Farthest Point Characterization

Proves Lemma 4 (`on_ray_lemma`, `main.tex:376-382`: every boundary ray of a maximal guard in a
non-star-shaped simple CCW polygon passes through at least one reflex vertex) and the full
geometric statement of Lemma 3 (`farthest_point_exists_and_characterized`, `main.tex:297-307`).

## Main results

* `Papers.arxiv_2412_15053.exists_reflex_on_segment_of_not_sees_edge_dir`
* `Papers.arxiv_2412_15053.reflex_vertex_on_maximal_ccw_ray`
* `Papers.arxiv_2412_15053.reflex_vertex_on_maximal_cw_ray`
* `Papers.arxiv_2412_15053.on_ray_lemma`
* `Papers.arxiv_2412_15053.farthest_point_exists_and_characterized`
-/

public section

namespace Papers.arxiv_2412_15053

open Set Topology

private theorem segment_subset_edgeSet {n : ℕ} (poly : Polygon ℂ n) (e : Fin n) :
    segment ℝ (poly e) (poly (nextVertex e)) ⊆ poly.edgeSet ℝ e := by
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  rw [Polygon.edgeSet_eq_image_edgePath]
  refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
  have hl : poly.edgePath ℝ e b = (1 - b) • poly e + b • poly (nextVertex e) :=
    AffineMap.lineMap_apply_module _ _ _
  rw [hl, show a = 1 - b by linarith]

private theorem edgePath_mem_segment {n : ℕ} (poly : Polygon ℂ n) (e : Fin n)
    {s : ℝ} (hsI : s ∈ Icc (0 : ℝ) 1) :
    poly.edgePath ℝ e s ∈ segment ℝ (poly e) (poly (nextVertex e)) := by
  have hl : poly.edgePath ℝ e s = (1 - s) • poly e + s • poly (nextVertex e) :=
    AffineMap.lineMap_apply_module _ _ _
  rw [hl]; exact ⟨1 - s, s, sub_nonneg.mpr hsI.2, hsI.1, by ring, rfl⟩

/-- **Unified ray-reflex obstruction lemma**: if `g` sees a point `x = poly.edgePath ℝ e s₀` on
edge `e`, and fails to see points immediately past `x` along edge `e` in direction `dir`
(`true` = CCW toward `nextVertex e`, `false` = CW toward `e`), then `x ≠ g` and some reflex vertex
`poly r ≠ g` lies on `segment ℝ g x`. -/
theorem exists_reflex_on_segment_of_not_sees_edge_dir {n : ℕ} [NeZero n]
    {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {g : ℂ} (e : Fin n) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    {dir : Bool} (hdir : if dir then s₀ < 1 else 0 < s₀)
    (hsees : Sees poly g (poly.edgePath ℝ e s₀))
    (hblocked : ∃ η₀ > 0, ∀ η ∈ Ioo (0 : ℝ) η₀,
      (if dir then s₀ + η ≤ 1 else 0 ≤ s₀ - η) →
      ¬ Sees poly g (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η))) :
    poly.edgePath ℝ e s₀ ≠ g ∧
      ∃ r : Fin n, IsReflexVertex poly r ∧ poly r ≠ g ∧
        poly r ∈ segment ℝ g (poly.edgePath ℝ e s₀) := by
  set x := poly.edgePath ℝ e s₀
  set u := poly (nextVertex e) - poly e
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges e).symm
  have hedge_eq : ∀ s : ℝ, poly.edgePath ℝ e s = poly e + s • u := fun s => by
    have hl : poly.edgePath ℝ e s = (1 - s) • poly e + s • poly (nextVertex e) :=
      AffineMap.lineMap_apply_module _ _ _
    rw [hl]; dsimp only [u]; module
  have hx_eq : x = poly e + s₀ • u := hedge_eq s₀
  set sgn : ℝ := if dir then 1 else -1
  have hsgn_ne : sgn ≠ 0 := by cases dir <;> norm_num [sgn]
  have hsgn_sq : sgn * sgn = 1 := by cases dir <;> norm_num [sgn]
  have hη_bound : 0 < (if dir then 1 - s₀ else s₀) := by
    cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdir ⊢ <;>
      linarith
  obtain ⟨η₀, hη₀, hblk⟩ := hblocked
  -- Step 1: `x ≠ g` (otherwise `g` sees the entire edge `e`).
  have hxg_ne : x ≠ g := by
    intro heq
    set η := min (η₀ / 2) ((if dir then 1 - s₀ else s₀) / 2)
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    have hη_lt : η < η₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hη_ok : if dir then s₀ + η ≤ 1 else 0 ≤ s₀ - η := by
      have h2 : η ≤ (if dir then 1 - s₀ else s₀) / 2 := min_le_right _ _
      cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢ <;>
        linarith
    have hmem_Icc : (if dir then s₀ + η else s₀ - η) ∈ Icc (0 : ℝ) 1 := by
      cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at hη_ok ⊢ <;>
        exact ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
    refine hblk η ⟨hη_pos, hη_lt⟩ hη_ok ?_
    rw [← heq]
    have hsub_edge : segment ℝ (poly e) (poly (nextVertex e)) ⊆ polyRegion poly :=
      (segment_subset_edgeSet poly e).trans (edgeSet_subset_polyRegion poly e)
    have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
        poly.edgePath ℝ e s ∈ segment ℝ (poly e) (poly (nextVertex e)) :=
      fun _ hsI => edgePath_mem_segment poly e hsI
    exact sees_iff.mpr (((convex_segment (poly e) (poly (nextVertex e))).segment_subset
      (hpt s₀ hs₀) (hpt _ hmem_Icc)).trans hsub_edge)
  refine ⟨hxg_ne, ?_⟩
  -- Step 2: Case split on `cross u (g - x)`.
  rcases lt_trichotomy (cross u (g - x)) 0 with hneg | hzero | hpos
  · -- Case `cross u (g - x) < 0`: `x` must be a reflex endpoint of edge `e`!
    have hs₀_end : s₀ = 0 ∨ s₀ = 1 := by
      by_contra hnot; push Not at hnot
      have hs0 : 0 < s₀ := lt_of_le_of_ne hs₀.1 (Ne.symm hnot.1)
      have hs1 : s₀ < 1 := lt_of_le_of_ne hs₀.2 hnot.2
      have htIoo : (e.val : ℝ) + s₀ ∈ Ioo (e.val : ℝ) ((e.val : ℝ) + 1) :=
        ⟨by linarith, by linarith⟩
      have hbp : poly.boundaryParam ((e.val : ℝ) + s₀) = x :=
        poly.boundaryParam_natCast_add e hs₀
      have hge := sees_edgeInterior_implies_cross_nonneg hs hccw e htIoo (hbp ▸ hsees)
      have hsame : cross u (g - poly e) = cross u (g - x) := by
        have : g - poly e = (g - x) + s₀ • u := by rw [hx_eq]; module
        rw [this, cross_add_right, cross_smul_right, cross_self, mul_zero, add_zero]
      linarith
    rcases hs₀_end with rfl | rfl
    · have hx_v : x = poly e := by rw [hx_eq, zero_smul, add_zero]
      refine ⟨e, ?_, hx_v ▸ hxg_ne, hx_v ▸ right_mem_segment ℝ g x⟩
      by_contra hnonref
      obtain ⟨r, hr, hcone⟩ := exists_ball_nonReflex_vertex_cone hs hccw e hnonref
      have hgn : 0 < ‖g - poly e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hx_v ▸ hxg_ne).symm)
      set τ := min (1 / 2 : ℝ) (r / (2 * ‖g - poly e‖))
      have hτ : 0 < τ := lt_min (by norm_num) (div_pos hr (mul_pos two_pos hgn))
      have hmem : poly e + τ • (g - poly e) ∈ polyRegion poly :=
        hsees.segment_subset (by
          rw [hx_v, segment_symm, segment_eq_image']
          exact ⟨τ, ⟨hτ.le, le_trans (min_le_left _ _) (by norm_num)⟩, rfl⟩)
      have hball : poly e + τ • (g - poly e) ∈ Metric.ball (poly e) r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos hτ]
        have h1 : τ ≤ r / (2 * ‖g - poly e‖) := min_le_right _ _
        have hmul : r / (2 * ‖g - poly e‖) * ‖g - poly e‖ = r / 2 := by field_simp [hgn.ne']
        have h2 := (mul_le_mul_of_nonneg_right h1 hgn.le).trans hmul.le
        linarith
      refine hcone _ hball (Or.inr ?_) hmem
      rw [add_sub_cancel_left, cross_smul_right]
      exact mul_neg_of_pos_of_neg hτ (by rwa [hx_v] at hneg)
    · have hx_v : x = poly (nextVertex e) := by rw [hx_eq, one_smul]; dsimp only [u]; abel
      refine ⟨nextVertex e, ?_, hx_v ▸ hxg_ne, hx_v ▸ right_mem_segment ℝ g x⟩
      by_contra hnonref
      obtain ⟨r, hr, hcone⟩ := exists_ball_nonReflex_vertex_cone hs hccw (nextVertex e) hnonref
      have hgn : 0 < ‖g - poly (nextVertex e)‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (hx_v ▸ hxg_ne).symm)
      set τ := min (1 / 2 : ℝ) (r / (2 * ‖g - poly (nextVertex e)‖))
      have hτ : 0 < τ := lt_min (by norm_num) (div_pos hr (mul_pos two_pos hgn))
      have hmem : poly (nextVertex e) + τ • (g - poly (nextVertex e)) ∈ polyRegion poly :=
        hsees.segment_subset (by
          rw [hx_v, segment_symm, segment_eq_image']
          exact ⟨τ, ⟨hτ.le, le_trans (min_le_left _ _) (by norm_num)⟩, rfl⟩)
      have hball : poly (nextVertex e) + τ • (g - poly (nextVertex e)) ∈
          Metric.ball (poly (nextVertex e)) r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos hτ]
        have h1 : τ ≤ r / (2 * ‖g - poly (nextVertex e)‖) := min_le_right _ _
        have hmul : r / (2 * ‖g - poly (nextVertex e)‖) * ‖g - poly (nextVertex e)‖ = r / 2 := by
          field_simp [hgn.ne']
        have h2 := (mul_le_mul_of_nonneg_right h1 hgn.le).trans hmul.le
        linarith
      refine hcone _ hball (Or.inl ?_) hmem
      rw [prevVertex_nextVertex, add_sub_cancel_left, cross_smul_right]
      exact mul_neg_of_pos_of_neg hτ (by rwa [hx_v] at hneg)
  · -- Case `cross u (g - x) = 0`: `g, x, x_η` are collinear, so `Sees poly g x_η` directly!
    exfalso
    set η := min (η₀ / 2) ((if dir then 1 - s₀ else s₀) / 2)
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    have hη_lt : η < η₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hη_ok : if dir then s₀ + η ≤ 1 else 0 ≤ s₀ - η := by
      have h2 : η ≤ (if dir then 1 - s₀ else s₀) / 2 := min_le_right _ _
      cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢ <;>
        linarith
    have hmem_Icc : (if dir then s₀ + η else s₀ - η) ∈ Icc (0 : ℝ) 1 := by
      cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at hη_ok ⊢ <;>
        exact ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
    set xη := poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η)
    have hxη_eq : xη - x = (sgn * η) • u := by
      dsimp only [xη]; rw [hedge_eq, hx_eq]
      cases dir <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] <;> module
    have hcol : ∃ lam : ℝ, g - x = lam • u := by
      by_cases hre : u.re ≠ 0
      · refine ⟨(g - x).re / u.re, Complex.ext ?_ ?_⟩
        · simp only [Complex.smul_re, smul_eq_mul]; exact (div_mul_cancel₀ _ hre).symm
        · simp only [Complex.smul_im, smul_eq_mul]
          simp only [cross_eq_re_im] at hzero
          have : u.re * (g - x).im = u.im * (g - x).re := by linarith
          field_simp [hre]; linarith
      · push Not at hre
        have him : u.im ≠ 0 := fun him => hu_ne (Complex.ext hre him)
        refine ⟨(g - x).im / u.im, Complex.ext ?_ ?_⟩
        · simp only [Complex.smul_re, smul_eq_mul, hre, mul_zero]
          simp only [cross_eq_re_im] at hzero
          rw [hre, zero_mul, zero_sub, neg_eq_zero] at hzero
          exact (mul_eq_zero.mp hzero).resolve_left him
        · simp only [Complex.smul_im, smul_eq_mul]; exact (div_mul_cancel₀ _ him).symm
    obtain ⟨lam, hlam⟩ := hcol
    have hxη_edge : segment ℝ x xη ⊆ polyRegion poly := by
      have hsub_edge : segment ℝ (poly e) (poly (nextVertex e)) ⊆ polyRegion poly :=
        (segment_subset_edgeSet poly e).trans (edgeSet_subset_polyRegion poly e)
      have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
          poly.edgePath ℝ e s ∈ segment ℝ (poly e) (poly (nextVertex e)) :=
        fun _ hsI => edgePath_mem_segment poly e hsI
      exact ((convex_segment (poly e) (poly (nextVertex e))).segment_subset
        (hpt s₀ hs₀) (hpt _ hmem_Icc)).trans hsub_edge
    refine hblk η ⟨hη_pos, hη_lt⟩ hη_ok (sees_iff.mpr fun z hz => ?_)
    rw [segment_eq_image'] at hz; obtain ⟨t, ht, rfl⟩ := hz
    dsimp only
    have hg_eq : g = x + lam • u := by rw [← hlam]; abel
    have hxη_pt : xη = x + (sgn * η) • u := by rw [← hxη_eq]; abel
    have hz_eq : g + t • (xη - g) = x + ((1 - t) * lam + t * (sgn * η)) • u := by
      rw [hg_eq, hxη_pt]; module
    rw [hz_eq]
    set μ := (1 - t) * lam + t * (sgn * η)
    by_cases h1 : (0 ≤ lam ∧ 0 ≤ μ ∧ μ ≤ lam) ∨ (lam ≤ 0 ∧ lam ≤ μ ∧ μ ≤ 0)
    · -- Lies on `segment ℝ x g ⊆ polyRegion poly`.
      have hmem_xg : x + μ • u ∈ segment ℝ g x := by
        rcases eq_or_ne lam 0 with rfl | hlam_ne
        · have hμ0 : μ = 0 := by rcases h1 with ⟨_, h1a, h1b⟩ | ⟨_, h1a, h1b⟩ <;> linarith
          rw [hμ0, zero_smul, add_zero]; exact right_mem_segment ℝ g x
        · rw [segment_symm, segment_eq_image']
          refine ⟨μ / lam, ⟨?_, ?_⟩, ?_⟩
          · rcases h1 with ⟨hl, hμ1, _⟩ | ⟨hl, _, hμ2⟩
            · exact div_nonneg hμ1 hl
            · exact div_nonneg_of_nonpos hμ2 hl
          · rcases h1 with ⟨hl, _, hμ2⟩ | ⟨hl, hμ1, _⟩
            · exact (div_le_one (lt_of_le_of_ne hl (Ne.symm hlam_ne))).mpr hμ2
            · exact (div_le_one_of_neg (lt_of_le_of_ne hl hlam_ne)).mpr hμ1
          · dsimp only; rw [hlam, smul_smul, div_mul_cancel₀ _ hlam_ne]
      exact hsees.segment_subset hmem_xg
    · -- Otherwise lies on `segment ℝ x xη ⊆ polyRegion poly`!
      have hmem_xxη : x + μ • u ∈ segment ℝ x xη := by
        rw [segment_eq_image']
        have hsn_ne : sgn * η ≠ 0 := mul_ne_zero hsgn_ne hη_pos.ne'
        refine ⟨μ / (sgn * η), ⟨?_, ?_⟩, ?_⟩
        · cases dir <;> simp only [μ, sgn, Bool.false_eq_true, ↓reduceIte,
              one_mul] at h1 ⊢
          · by_cases hlam0 : lam ≤ 0
            · exact div_nonneg_of_nonpos (by nlinarith [ht.1, ht.2]) (by linarith)
            · have : (1 - t) * lam + t * (-1 * η) ≤ 0 := by
                by_contra hμ; push Not at hμ
                exact h1 (Or.inl ⟨by linarith, hμ.le, by nlinarith [ht.1, ht.2]⟩)
              exact div_nonneg_of_nonpos this (by linarith)
          · by_cases hlam0 : 0 ≤ lam
            · exact div_nonneg (by nlinarith [ht.1, ht.2]) hη_pos.le
            · have : 0 ≤ (1 - t) * lam + t * η := by
                by_contra hμ; push Not at hμ
                exact h1 (Or.inr ⟨by linarith, by nlinarith [ht.1, ht.2], hμ.le⟩)
              exact div_nonneg this hη_pos.le
        · cases dir <;> simp only [μ, sgn, Bool.false_eq_true, ↓reduceIte,
              one_mul] at h1 ⊢
          · rw [div_le_one_of_neg (by linarith)]
            by_cases hlam_ge : -η ≤ lam
            · nlinarith [ht.1, ht.2]
            · exfalso; exact h1 (Or.inr ⟨by linarith, by nlinarith [ht.1, ht.2],
                by nlinarith [ht.1, ht.2]⟩)
          · rw [div_le_one hη_pos]
            by_cases hlam_le : lam ≤ η
            · nlinarith [ht.1, ht.2]
            · exfalso; exact h1 (Or.inl ⟨by linarith, by nlinarith [ht.1, ht.2],
                by nlinarith [ht.1, ht.2]⟩)
        · dsimp only; rw [hxη_eq, smul_smul, div_mul_cancel₀ _ hsn_ne]
      exact hxη_edge hmem_xxη
  · -- Case `0 < cross u (g - x)`: skinny-triangle argument!
    by_contra hno_ref
    push Not at hno_ref
    -- For every edge `j`, find a threshold `η_j > 0` such that `interior (△ g x x_η)` misses `E_j`.
    have hmiss_edge : ∀ j : Fin n, ∃ ηj > 0, ∀ η ∈ Ioo (0 : ℝ) ηj,
        (if dir then s₀ + η ≤ 1 else 0 ≤ s₀ - η) →
        Disjoint (interior (convexHull ℝ ({g, x,
          poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η)} : Set ℂ))) (poly.edgeSet ℝ j) := by
      intro j
      -- Helper formula for `orient g x xη`:
      have horient_gxxη : ∀ η : ℝ,
          orient g x (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η)) =
            sgn * η * cross u (g - x) := fun η => by
        have hstep : poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η) - x = (sgn * η) • u := by
          rw [hedge_eq, hx_eq]
          cases dir <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] <;>
            module
        simp only [orient_eq_cross]
        have h1 : poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η) - g =
            (x - g) + (sgn * η) • u := by rw [← hstep]; abel
        rw [h1, cross_add_right, cross_self, zero_add, cross_smul_right,
          cross_antisymm (x - g) u]
        have : -(x - g) = g - x := by abel
        rw [← cross_neg_right, this]
      -- Subcase A: `E_j` lies on the line through `g` and `x`.
      by_cases hcol_j : orient g x (poly j) = 0 ∧ orient g x (poly (nextVertex j)) = 0
      · refine ⟨1, one_pos, fun η hη _ => Set.disjoint_left.mpr fun z hzT hzE => ?_⟩
        have hdet : orient g x (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η)) ≠ 0 := by
          rw [horient_gxxη]; exact mul_ne_zero (mul_ne_zero hsgn_ne hη.1.ne') hpos.ne'
        obtain ⟨_, _, h3⟩ := (mem_interior_convexHull_triple_iff hdet).mp hzT
        rw [Polygon.edgeSet_eq_image_edgePath] at hzE
        obtain ⟨s, _, rfl⟩ := hzE
        have hl : poly.edgePath ℝ j s = (1 - s) • poly j + s • poly (nextVertex j) :=
          AffineMap.lineMap_apply_module _ _ _
        have h0 : orient g x (poly.edgePath ℝ j s) = 0 := by
          rw [hl]; simp only [orient_eq_cross, cross_eq_re_im] at hcol_j ⊢
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hcol_j ⊢
          linear_combination (1 - s) * hcol_j.1 + s * hcol_j.2
        rw [h0, zero_div] at h3; linarith
      -- Subcase B: `E_j` is disjoint from `segment ℝ g x`.
      by_cases hdisj_gx : Disjoint (poly.edgeSet ℝ j) (segment ℝ g x)
      · have hEj_comp : IsCompact (poly.edgeSet ℝ j) := by
          rw [Polygon.edgeSet_eq_image_edgePath]
          have hcont : Continuous (poly.edgePath ℝ j) := by
            have hlin : (poly.edgePath ℝ j : ℝ → ℂ) =
                fun s => (1 - s) • poly j + s • poly (nextVertex j) := by
              funext s; exact AffineMap.lineMap_apply_module _ _ _
            rw [hlin]; fun_prop
          exact isCompact_Icc.image hcont
        have hEj_ne : (poly.edgeSet ℝ j).Nonempty := ⟨poly j, poly.apply_mem_edgeSet_self ℝ j⟩
        have hseg_ne : (segment ℝ g x).Nonempty := ⟨g, left_mem_segment ℝ g x⟩
        have hseg_comp : IsCompact (segment ℝ g x) := by
          rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
        obtain ⟨⟨a, b⟩, ⟨haE, hbS⟩, hmin⟩ :=
          (hEj_comp.prod hseg_comp).exists_isMinOn (hEj_ne.prod hseg_ne)
            (continuous_fst.dist continuous_snd).continuousOn
        have hd_pos : 0 < dist a b := dist_pos.mpr fun heq =>
          Set.disjoint_left.mp hdisj_gx haE (heq ▸ hbS)
        set ηj := dist a b / (2 * ‖u‖)
        have hηj : 0 < ηj := div_pos hd_pos (mul_pos two_pos (norm_pos_iff.mpr hu_ne))
        refine ⟨ηj, hηj, fun η hη _ => Set.disjoint_left.mpr fun z hzT hzE => ?_⟩
        have hdet : orient g x (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η)) ≠ 0 := by
          rw [horient_gxxη]; exact mul_ne_zero (mul_ne_zero hsgn_ne hη.1.ne') hpos.ne'
        obtain ⟨lg, lx, lη, hlg, hlx, hlη, hsum, hcomb⟩ :=
          exists_barycentric_of_mem_convexHull_triple hdet (interior_subset hzT)
        set w := lg • g + (lx + lη) • x
        have hw_seg : w ∈ segment ℝ g x := ⟨lg, lx + lη, hlg, add_nonneg hlx hlη, by linarith, rfl⟩
        have hdist_le : dist z w ≤ η * ‖u‖ := by
          rw [dist_eq_norm, ← hcomb]
          have hstep : poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η) - x = (sgn * η) • u := by
            rw [hedge_eq, hx_eq]
            cases dir <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] <;>
              module
          have hsub : lg • g + lx • x + lη • poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η) -
              w = (lη * (sgn * η)) • u := by
            dsimp only [w]
            have : lη • poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η) - lη • x =
                lη • ((sgn * η) • u) := by rw [← smul_sub, hstep]
            calc lg • g + lx • x + lη • poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η) -
                  (lg • g + (lx + lη) • x)
                = lη • poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η) - lη • x := by module
              _ = lη • ((sgn * η) • u) := this
              _ = (lη * (sgn * η)) • u := smul_smul _ _ _
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hlη,
            abs_of_pos hη.1]
          have hsgn_abs : |sgn| = 1 := by cases dir <;> norm_num [sgn]
          rw [hsgn_abs, one_mul]
          have : lη * η ≤ 1 * η := mul_le_mul_of_nonneg_right (by linarith) hη.1.le
          have := mul_le_mul_of_nonneg_right this (norm_nonneg u)
          linarith
        have hmin_zw : dist a b ≤ dist z w :=
          hmin (show (z, w) ∈ poly.edgeSet ℝ j ×ˢ segment ℝ g x from ⟨hzE, hw_seg⟩)
        have hηu : η * ‖u‖ < dist a b / 2 := by
          have h1 := mul_lt_mul_of_pos_right hη.2 (norm_pos_iff.mpr hu_ne)
          have hmul : dist a b / (2 * ‖u‖) * ‖u‖ = dist a b / 2 := by
            field_simp [(norm_pos_iff.mpr hu_ne).ne']
          linarith
        linarith
      -- Subcase C: `E_j` meets `segment ℝ g x`, and is NOT collinear with `g - x`.
      -- First show `E_j` CANNOT meet `openSegment ℝ g x`!
      have hnot_open : ∀ w ∈ poly.edgeSet ℝ j, w ∉ openSegment ℝ g x := by
        intro w hwE hwO
        by_cases hwv : w = poly j ∨ w = poly (nextVertex j)
        · rcases hwv with rfl | rfl
          · have hnr : ¬ IsReflexVertex poly j := fun hr =>
              hno_ref j hr (fun heq => by
                obtain ⟨α, β, hα, hβ, hαβ, hcomb⟩ := hwO
                have : β • (x - g) = 0 := by
                  have h1 : α • g + β • x - g = β • (x - g) := by
                    have hα1 : α = 1 - β := by linarith
                    rw [hα1]; module
                  have h2 := congrArg (· - g) (hcomb.trans heq)
                  rwa [sub_self, h1] at h2
                rcases smul_eq_zero.mp this with hβ0 | h0
                · linarith
                · exact hxg_ne (sub_eq_zero.mp h0))
                (openSegment_subset_segment ℝ g x hwO)
            have hcol := nonReflex_notMem_openSegment_sees_unless_collinear hs hccw hsees j hnr hwO
            have h0j : orient g x (poly j) = 0 := by
              obtain ⟨α, β, _, _, hαβ, hcomb⟩ := hwO
              rw [← hcomb]; simp only [orient_eq_cross, cross_eq_re_im]
              simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
                Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, add_zero]
              have hα1 : α = 1 - β := by linarith
              rw [hα1]; ring
            exact hcol_j ⟨h0j, hcol.2⟩
          · have hnr : ¬ IsReflexVertex poly (nextVertex j) := fun hr =>
              hno_ref (nextVertex j) hr (fun heq => by
                obtain ⟨α, β, hα, hβ, hαβ, hcomb⟩ := hwO
                have : β • (x - g) = 0 := by
                  have h1 : α • g + β • x - g = β • (x - g) := by
                    have hα1 : α = 1 - β := by linarith
                    rw [hα1]; module
                  have h2 := congrArg (· - g) (hcomb.trans heq)
                  rwa [sub_self, h1] at h2
                rcases smul_eq_zero.mp this with hβ0 | h0
                · linarith
                · exact hxg_ne (sub_eq_zero.mp h0))
                (openSegment_subset_segment ℝ g x hwO)
            have hcol := nonReflex_notMem_openSegment_sees_unless_collinear hs hccw hsees
              (nextVertex j) hnr hwO
            rw [prevVertex_nextVertex] at hcol
            have h0j : orient g x (poly (nextVertex j)) = 0 := by
              obtain ⟨α, β, _, _, hαβ, hcomb⟩ := hwO
              rw [← hcomb]; simp only [orient_eq_cross, cross_eq_re_im]
              simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
                Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, add_zero]
              have hα1 : α = 1 - β := by linarith
              rw [hα1]; ring
            exact hcol_j ⟨hcol.1, h0j⟩
        · -- `w` is an interior point of edge `j`: `Sees poly g x` forces `g, x` on line of `E_j`!
          push Not at hwv
          rw [Polygon.edgeSet_eq_image_edgePath] at hwE
          obtain ⟨sj, hsjI, rfl⟩ := hwE
          have hsj0 : 0 < sj := lt_of_le_of_ne hsjI.1 fun h0 =>
            hwv.1 (by rw [← h0]; simp [Polygon.edgePath])
          have hsj1 : sj < 1 := lt_of_le_of_ne hsjI.2 fun h1 =>
            hwv.2 (by rw [h1]; simp [Polygon.edgePath, nextVertex_eq_finRotate])
          have htjIoo : (j.val : ℝ) + sj ∈ Ioo (j.val : ℝ) ((j.val : ℝ) + 1) :=
            ⟨by linarith, by linarith⟩
          have hbpj : poly.boundaryParam ((j.val : ℝ) + sj) = poly.edgePath ℝ j sj :=
            poly.boundaryParam_natCast_add j hsjI
          have hgw : Sees poly g (poly.edgePath ℝ j sj) :=
            sees_iff.mpr (((convex_segment g x).segment_subset (left_mem_segment ℝ g x)
              (openSegment_subset_segment ℝ g x hwO)).trans hsees.segment_subset)
          have hxw : Sees poly x (poly.edgePath ℝ j sj) :=
            sees_iff.mpr (((convex_segment g x).segment_subset (right_mem_segment ℝ g x)
              (openSegment_subset_segment ℝ g x hwO)).trans hsees.segment_subset)
          have hcg := sees_edgeInterior_implies_cross_nonneg hs hccw j htjIoo (hbpj ▸ hgw)
          have hcx := sees_edgeInterior_implies_cross_nonneg hs hccw j htjIoo (hbpj ▸ hxw)
          obtain ⟨α, β, hα, hβ, hαβ, hcomb⟩ := hwO
          have hcw : cross (poly (nextVertex j) - poly j) (poly.edgePath ℝ j sj - poly j) = 0 := by
            have hl : poly.edgePath ℝ j sj = (1 - sj) • poly j + sj • poly (nextVertex j) :=
              AffineMap.lineMap_apply_module _ _ _
            rw [hl]
            have : (1 - sj) • poly j + sj • poly (nextVertex j) - poly j =
                sj • (poly (nextVertex j) - poly j) := by module
            rw [this, cross_smul_right, cross_self, mul_zero]
          have hlin : α * cross (poly (nextVertex j) - poly j) (g - poly j) +
              β * cross (poly (nextVertex j) - poly j) (x - poly j) = 0 := by
            have hsub : poly.edgePath ℝ j sj - poly j =
                α • (g - poly j) + β • (x - poly j) := by
              rw [← hcomb]
              have hpe : α • g + β • x - poly j = α • g + β • x - (α + β) • poly j := by
                rw [hαβ, one_smul]
              rw [hpe]; module
            rw [hsub, cross_add_right, cross_smul_right, cross_smul_right] at hcw
            exact hcw
          have hcg0 : cross (poly (nextVertex j) - poly j) (g - poly j) = 0 := by nlinarith
          have hcx0 : cross (poly (nextVertex j) - poly j) (x - poly j) = 0 := by nlinarith
          have hgj_line : orient g x (poly j) = 0 ∧ orient g x (poly (nextVertex j)) = 0 := by
            have hdiff : cross (poly (nextVertex j) - poly j) (x - g) = 0 := by
              have : x - g = (x - poly j) - (g - poly j) := by abel
              rw [this, cross_sub_right, hcx0, hcg0, sub_zero]
            have hdj_ne : poly (nextVertex j) - poly j ≠ 0 :=
              sub_ne_zero.mpr (hs.hasNondegenerateEdges j).symm
            -- Both `g - poly j` and `x - poly j` are parallel to `d_j ≠ 0`, so `orient g x`
            -- vanishes!
            simp only [orient_eq_cross, cross_eq_re_im] at hcg0 hcx0 hdiff ⊢
            set dj := poly (nextVertex j) - poly j
            have hgx_par : ∀ p : ℂ, cross dj (p - poly j) = 0 →
                cross (x - g) (p - g) = 0 := fun p hp => by
              have h0p : dj.re * (p - poly j).im - dj.im * (p - poly j).re = 0 := hp
              have h0g : dj.re * (g - poly j).im - dj.im * (g - poly j).re = 0 := hcg0
              have h0x : dj.re * (x - poly j).im - dj.im * (x - poly j).re = 0 := hcx0
              by_cases hre : dj.re ≠ 0
              · apply mul_left_cancel₀ hre
                simp only [cross_eq_re_im, Complex.sub_re, Complex.sub_im,
                  mul_zero] at h0p h0g h0x ⊢
                linear_combination (x.re - g.re) * (h0p - h0g) - (p.re - g.re) * (h0x - h0g)
              · push Not at hre
                have him : dj.im ≠ 0 := fun him => hdj_ne (Complex.ext hre him)
                apply mul_left_cancel₀ him
                simp only [cross_eq_re_im, Complex.sub_re, Complex.sub_im,
                  mul_zero] at h0p h0g h0x ⊢
                linear_combination (x.im - g.im) * (h0p - h0g) - (p.im - g.im) * (h0x - h0g)
            exact ⟨hgx_par (poly j) (by simp), hgx_par (poly (nextVertex j)) (by simp [dj])⟩
          exact hcol_j hgj_line
      -- Now `E_j` meets `segment ℝ g x` at `g` or `x` (and not at both, else collinear!).
      have hmeet_gx : g ∈ poly.edgeSet ℝ j ∨ x ∈ poly.edgeSet ℝ j := by
        rw [Set.not_disjoint_iff] at hdisj_gx
        obtain ⟨w, hwE, hwS⟩ := hdisj_gx
        rcases (show w ∈ openSegment ℝ g x ∨ w = g ∨ w = x by
          obtain ⟨a, b, ha, hb, hab, rfl⟩ := hwS
          rcases eq_or_lt_of_le ha with rfl | ha'
          · right; right
            have hb1 : b = 1 := by linarith
            rw [hb1]; simp
          rcases eq_or_lt_of_le hb with rfl | hb'
          · right; left
            have ha1 : a = 1 := by linarith
            rw [ha1]; simp
          left; exact ⟨a, b, ha', hb', hab, rfl⟩) with hopen | rfl | rfl
        · exact False.elim (hnot_open w hwE hopen)
        · exact Or.inl hwE
        · exact Or.inr hwE
      rcases hmeet_gx with hgE | hxE
      · -- Subcase C1: `g ∈ E_j`, not collinear with `g - x`.
        -- Every point `z ∈ E_j` is `g + t • d_j` (`t ∈ ℝ`) with `cross (x - g) d_j ≠ 0`!
        set dj := poly (nextVertex j) - poly j
        have hcross_ne : cross (x - g) dj ≠ 0 := by
          intro h0
          apply hcol_j
          rw [Polygon.edgeSet_eq_image_edgePath] at hgE
          obtain ⟨sg, _, hsg⟩ := hgE
          have hl : poly.edgePath ℝ j sg = poly j + sg • dj := by
            have := AffineMap.lineMap_apply_module (poly j) (poly (nextVertex j)) sg
            change poly.edgePath ℝ j sg = _ at this ⊢; rw [this]; dsimp only [dj]; module
          have hg_eq : g = poly j + sg • dj := (hl.symm.trans hsg).symm
          constructor
          · simp only [orient_eq_cross]
            have : poly j - g = (-sg) • dj := by rw [hg_eq]; module
            rw [this, cross_smul_right, h0, mul_zero]
          · simp only [orient_eq_cross]
            have : poly (nextVertex j) - g = (1 - sg) • dj := by
              rw [hg_eq]; dsimp only [dj]; module
            rw [this, cross_smul_right, h0, mul_zero]
        set ηj := |cross (x - g) dj| / (|cross dj u| + 1)
        have hηj : 0 < ηj := div_pos (abs_pos.mpr hcross_ne) (by positivity)
        refine ⟨ηj, hηj, fun η hη _ => Set.disjoint_left.mpr fun z hzT hzE => ?_⟩
        have hdet : orient g x (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η)) ≠ 0 := by
          rw [horient_gxxη]; exact mul_ne_zero (mul_ne_zero hsgn_ne hη.1.ne') hpos.ne'
        obtain ⟨_, h2, h3⟩ := (mem_interior_convexHull_triple_iff hdet).mp hzT
        -- Write `z - g = t • dj` for some `t : ℝ`.
        rw [Polygon.edgeSet_eq_image_edgePath] at hgE hzE
        obtain ⟨sg, _, hsg⟩ := hgE
        obtain ⟨sz, _, hsz⟩ := hzE
        have hz_g : z - g = (sz - sg) • dj := by
          have hl : ∀ s : ℝ, poly.edgePath ℝ j s = poly j + s • dj := fun s => by
            have := AffineMap.lineMap_apply_module (poly j) (poly (nextVertex j)) s
            change poly.edgePath ℝ j s = _ at this ⊢; rw [this]; dsimp only [dj]; module
          rw [← hsz, ← hsg, hl sz, hl sg]; module
        have hdet_sgn : 0 < sgn * orient g x (poly.edgePath ℝ e
            (if dir then s₀ + η else s₀ - η)) := by
          rw [horient_gxxη, ← mul_assoc, ← mul_assoc, hsgn_sq, one_mul]
          exact mul_pos hη.1 hpos
        have h3_pos : 0 < sgn * orient g x z := by
          have h1 : 0 < (orient g x z / orient g x (poly.edgePath ℝ e
              (if dir then s₀ + η else s₀ - η))) *
              (sgn * orient g x (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η))) :=
            mul_pos h3 hdet_sgn
          have hsimp : orient g x z / orient g x (poly.edgePath ℝ e
              (if dir then s₀ + η else s₀ - η)) *
              (sgn * orient g x (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η))) =
              sgn * orient g x z := by field_simp [hdet]
          linarith
        have h2_pos : 0 < sgn * orient g z
            (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η)) := by
          have h1 : 0 < (orient g z (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η)) /
              orient g x (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η))) *
              (sgn * orient g x (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η))) :=
            mul_pos h2 hdet_sgn
          have hsimp : orient g z (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η)) /
              orient g x (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η)) *
              (sgn * orient g x (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η))) =
              sgn * orient g z (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η)) := by
            field_simp [hdet]
          linarith
        have h3_eval : sgn * orient g x z = (sz - sg) * (sgn * cross (x - g) dj) := by
          simp only [orient_eq_cross]; rw [hz_g, cross_smul_right]; ring
        have h2_eval : sgn * orient g z (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η)) =
            (sz - sg) * (-(sgn * cross (x - g) dj) + η * cross dj u) := by
          have hstep : poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η) - g =
              (x - g) + (sgn * η) • u := by
            rw [hedge_eq, hx_eq]
            cases dir <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] <;>
              module
          simp only [orient_eq_cross]
          rw [hz_g, hstep, cross_smul_left, cross_add_right, cross_smul_right,
            cross_antisymm dj (x - g)]
          have : sgn * (sgn * η) = η := by rw [← mul_assoc, hsgn_sq, one_mul]
          calc sgn * ((sz - sg) * (-cross (x - g) dj + sgn * η * cross dj u))
              = (sz - sg) * (-(sgn * cross (x - g) dj) + sgn * (sgn * η) * cross dj u) := by ring
            _ = (sz - sg) * (-(sgn * cross (x - g) dj) + η * cross dj u) := by rw [this]
        rw [h3_eval] at h3_pos
        rw [h2_eval] at h2_pos
        have hbound : |η * cross dj u| < |sgn * cross (x - g) dj| := by
          have hsgn_abs : |sgn| = 1 := by cases dir <;> norm_num [sgn]
          rw [abs_mul, abs_of_pos hη.1, abs_mul, hsgn_abs, one_mul]
          have hlt := mul_lt_mul_of_pos_right hη.2 (show 0 < |cross dj u| + 1 by positivity)
          have hmul : ηj * (|cross dj u| + 1) = |cross (x - g) dj| := by
            dsimp only [ηj]; field_simp [(show (|cross dj u| + 1 : ℝ) ≠ 0 by positivity)]
          nlinarith [abs_nonneg (cross dj u)]
        have hlt_abs : η * cross dj u ≤ |η * cross dj u| := le_abs_self _
        have hgt_abs : -|η * cross dj u| ≤ η * cross dj u := neg_abs_le _
        rcases lt_or_gt_of_ne (show sz - sg ≠ 0 by intro h0; rw [h0, zero_mul] at h3_pos; linarith)
          with hlt_sz | hgt_sz
        · have hc_neg : sgn * cross (x - g) dj < 0 := by nlinarith
          have habs_eq : |sgn * cross (x - g) dj| = -(sgn * cross (x - g) dj) :=
            abs_of_neg hc_neg
          have hpos_br : 0 < -(sgn * cross (x - g) dj) + η * cross dj u := by linarith
          nlinarith
        · have hc_pos : 0 < sgn * cross (x - g) dj := by nlinarith
          have habs_eq : |sgn * cross (x - g) dj| = sgn * cross (x - g) dj :=
            abs_of_pos hc_pos
          have hneg_br : -(sgn * cross (x - g) dj) + η * cross dj u < 0 := by linarith
          nlinarith
      · -- Subcase C2: `x ∈ E_j`.
        refine ⟨1, one_pos, fun η hη hη_ok => Set.disjoint_left.mpr fun z hzT hzE => ?_⟩
        have hdet : orient g x (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η)) ≠ 0 := by
          rw [horient_gxxη]; exact mul_ne_zero (mul_ne_zero hsgn_ne hη.1.ne') hpos.ne'
        -- If `j = e`, `E_e` lies on the line `x - xη`, disjoint from `interior T_η`.
        by_cases hje : j = e
        · subst hje
          obtain ⟨h1, _, _⟩ := (mem_interior_convexHull_triple_iff hdet).mp hzT
          rw [Polygon.edgeSet_eq_image_edgePath] at hzE
          obtain ⟨sz, _, rfl⟩ := hzE
          have h0 : orient (poly.edgePath ℝ j sz) x
              (poly.edgePath ℝ j (if dir then s₀ + η else s₀ - η)) = 0 := by
            have hstep : poly.edgePath ℝ j (if dir then s₀ + η else s₀ - η) - x =
              (sgn * η) • u := by
              rw [hedge_eq, hx_eq]
              cases dir <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] <;>
                module
            have hzx : x - poly.edgePath ℝ j sz = (s₀ - sz) • u := by
              rw [hx_eq, hedge_eq]; module
            simp only [orient_eq_cross]
            have h2 : poly.edgePath ℝ j (if dir then s₀ + η else s₀ - η) -
                poly.edgePath ℝ j sz = (s₀ - sz + sgn * η) • u := by
              rw [hedge_eq, hedge_eq]
              cases dir <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] <;>
                module
            rw [hzx, h2, cross_smul_left, cross_smul_right, cross_self, mul_zero, mul_zero]
          rw [h0, zero_div] at h1; linarith
        -- Otherwise `j ≠ e`, so by `IsSimple`, `x` is the shared vertex of `j` and `e`!
        have hx_ee : x ∈ poly.edgeSet ℝ e := poly.edgePath_mem_edgeSet e hs₀
        rcases hs.eq_vertex_of_mem_edgeSet hje hxE hx_ee with ⟨hrot, hxv⟩ | ⟨hrot, hxv⟩
        · -- `finRotate n j = e` (so `j = prevVertex e`) and `x = poly e` (`s₀ = 0`, `dir = true`).
          have hj_prev : j = prevVertex e := by
            have := congrArg (finRotate n).symm hrot.symm
            simpa [prevVertex_eq_finRotate_symm] using this
          subst hj_prev
          have hnr : ¬ IsReflexVertex poly e := fun hr =>
            hno_ref e hr (hxv ▸ hxg_ne) (hxv ▸ right_mem_segment ℝ g x)
          set d₁ := poly e - poly (prevVertex e)
          have hd₁u : 0 ≤ cross d₁ u := by
            simpa [isReflexVertex_iff, d₁, u] using hnr
          have hs₀_zero : s₀ = 0 := by
            have h1 : s₀ • u = 0 := by
              have := congrArg (· - poly e) (hx_eq.symm.trans hxv)
              simpa [add_sub_cancel_left] using this
            exact (smul_eq_zero.mp h1).resolve_right hu_ne
          have hdir_true : dir = true := by
            cases dir with
            | false => simp [hs₀_zero] at hdir
            | true => rfl
          -- Every `z ∈ interior T_η` has `0 < cross d₁ (z - poly e)`!
          obtain ⟨r, hr, hcone⟩ := exists_ball_nonReflex_vertex_cone hs hccw e hnr
          have hcg_nn : 0 ≤ cross d₁ (g - poly e) := by
            by_contra hlt; push Not at hlt
            have hgn : 0 < ‖g - poly e‖ :=
              norm_pos_iff.mpr (sub_ne_zero.mpr (hxv ▸ hxg_ne).symm)
            set τ := min (1 / 2 : ℝ) (r / (2 * ‖g - poly e‖))
            have hτ : 0 < τ := lt_min (by norm_num) (div_pos hr (mul_pos two_pos hgn))
            have hmem : poly e + τ • (g - poly e) ∈ polyRegion poly :=
              hsees.segment_subset (by
                rw [hxv, segment_symm, segment_eq_image']
                exact ⟨τ, ⟨hτ.le, le_trans (min_le_left _ _) (by norm_num)⟩, rfl⟩)
            have hball : poly e + τ • (g - poly e) ∈ Metric.ball (poly e) r := by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_eq_abs, abs_of_pos hτ]
              have h1 : τ ≤ r / (2 * ‖g - poly e‖) := min_le_right _ _
              have hmul : r / (2 * ‖g - poly e‖) * ‖g - poly e‖ = r / 2 := by
                field_simp [hgn.ne']
              have h2 := (mul_le_mul_of_nonneg_right h1 hgn.le).trans hmul.le
              linarith
            refine hcone _ hball (Or.inl ?_) hmem
            rw [add_sub_cancel_left, cross_smul_right]; exact mul_neg_of_pos_of_neg hτ hlt
          -- Note `cross d₁ (g - poly e)` and `cross d₁ u` cannot both be 0 (else `cross u (g - poly
          -- e) = 0`).
          have hpos_sum : 0 < cross d₁ (g - poly e) ∨ 0 < cross d₁ u := by
            by_contra hboth; push Not at hboth
            have h1 : cross d₁ (g - poly e) = 0 := le_antisymm hboth.1 hcg_nn
            have h2 : cross d₁ u = 0 := le_antisymm hboth.2 hd₁u
            have hd₁_ne : d₁ ≠ 0 := by
              have := hs.hasNondegenerateEdges (prevVertex e)
              change poly (prevVertex e) ≠ poly (nextVertex (prevVertex e)) at this
              rw [nextVertex_prevVertex] at this; exact sub_ne_zero.mpr this.symm
            have h0 : cross u (g - poly e) = 0 := by
              by_cases hre : d₁.re ≠ 0
              · apply mul_left_cancel₀ hre
                simp only [cross_eq_re_im] at h1 h2 ⊢; rw [mul_zero]
                linear_combination u.re * h1 - (g - poly e).re * h2
              · push Not at hre
                have him : d₁.im ≠ 0 := fun him => hd₁_ne (Complex.ext hre him)
                apply mul_left_cancel₀ him
                simp only [cross_eq_re_im] at h1 h2 ⊢; rw [mul_zero]
                linear_combination u.im * h1 - (g - poly e).im * h2
            rw [hxv] at hpos; linarith
          obtain ⟨hlg_pos, _, hlη_pos⟩ := (mem_interior_convexHull_triple_iff hdet).mp hzT
          -- Compute `cross d₁ (z - poly e)` directly using `barycentric_of_mem_convexHull_triple`!
          obtain ⟨_, _, _, hsum_e, hcomb_e⟩ :=
            barycentric_of_mem_convexHull_triple hdet (interior_subset hzT)
          set c1 := orient z x (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η)) /
            orient g x (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η))
          set c2 := orient g z (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η)) /
            orient g x (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η))
          set c3 := orient g x z /
            orient g x (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η))
          have hze_sub : z - poly e = c1 • (g - poly e) + (c3 * η) • u := by
            have hxη_e : poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η) =
                poly e + η • u := by rw [hdir_true, hs₀_zero]; simp [hedge_eq]
            rw [← hcomb_e, hxv, hxη_e]
            have hpe : c1 • g + c2 • poly e + c3 • (poly e + η • u) - poly e =
                c1 • g + c2 • poly e + c3 • (poly e + η • u) - (c1 + c2 + c3) • poly e := by
              rw [hsum_e, one_smul]
            rw [hpe]; module
          have hcz_pos : 0 < cross d₁ (z - poly e) := by
            rw [hze_sub, cross_add_right, cross_smul_right, cross_smul_right]
            rcases hpos_sum with h1 | h2
            · exact add_pos_of_pos_of_nonneg (mul_pos hlg_pos h1)
                (mul_nonneg (mul_nonneg hlη_pos.le hη.1.le) hd₁u)
            · exact add_pos_of_nonneg_of_pos (mul_nonneg hlg_pos.le hcg_nn)
                (mul_pos (mul_pos hlη_pos hη.1) h2)
          rw [Polygon.edgeSet_eq_image_edgePath] at hzE
          obtain ⟨sz, _, rfl⟩ := hzE
          have hcz_zero : cross d₁ (poly.edgePath ℝ (prevVertex e) sz - poly e) = 0 := by
            have hl : poly.edgePath ℝ (prevVertex e) sz =
                (1 - sz) • poly (prevVertex e) + sz • poly e := by
              have := AffineMap.lineMap_apply_module (poly (prevVertex e))
                (poly (nextVertex (prevVertex e))) sz
              change poly.edgePath ℝ (prevVertex e) sz = _ at this
              rwa [nextVertex_prevVertex] at this
            rw [hl]
            have : (1 - sz) • poly (prevVertex e) + sz • poly e - poly e = -(1 - sz) • d₁ := by
              dsimp only [d₁]; module
            rw [this, cross_smul_right, cross_self, mul_zero]
          linarith
        · -- `finRotate n e = j` (`j = nextVertex e`) and `x = poly (nextVertex e)`
          -- (`s₀ = 1`, `dir = false`).
          have hj_next : j = nextVertex e := hrot
          subst hj_next
          have hnr : ¬ IsReflexVertex poly (nextVertex e) := fun hr =>
            hno_ref (nextVertex e) hr (hxv ▸ hxg_ne) (hxv ▸ right_mem_segment ℝ g x)
          set d₂ := poly (nextVertex (nextVertex e)) - poly (nextVertex e)
          have hud₂ : 0 ≤ cross u d₂ := by
            simpa [isReflexVertex_iff, prevVertex_nextVertex, u, d₂] using hnr
          have hs₀_one : s₀ = 1 := by
            have h1 : (s₀ - 1) • u = 0 := by
              have := congrArg (· - poly (nextVertex e)) (hx_eq.symm.trans hxv)
              have hcalc : poly e + s₀ • u - poly (nextVertex e) = (s₀ - 1) • u := by
                dsimp only [u]; module
              rwa [hcalc, sub_self] at this
            have := (smul_eq_zero.mp h1).resolve_right hu_ne
            linarith
          have hdir_false : dir = false := by
            cases dir with
            | true => simp [hs₀_one] at hdir
            | false => rfl
          obtain ⟨r, hr, hcone⟩ := exists_ball_nonReflex_vertex_cone hs hccw (nextVertex e) hnr
          have hcg_nn : 0 ≤ cross d₂ (g - poly (nextVertex e)) := by
            by_contra hlt; push Not at hlt
            have hgn : 0 < ‖g - poly (nextVertex e)‖ :=
              norm_pos_iff.mpr (sub_ne_zero.mpr (hxv ▸ hxg_ne).symm)
            set τ := min (1 / 2 : ℝ) (r / (2 * ‖g - poly (nextVertex e)‖))
            have hτ : 0 < τ := lt_min (by norm_num) (div_pos hr (mul_pos two_pos hgn))
            have hmem : poly (nextVertex e) + τ • (g - poly (nextVertex e)) ∈ polyRegion poly :=
              hsees.segment_subset (by
                rw [hxv, segment_symm, segment_eq_image']
                exact ⟨τ, ⟨hτ.le, le_trans (min_le_left _ _) (by norm_num)⟩, rfl⟩)
            have hball : poly (nextVertex e) + τ • (g - poly (nextVertex e)) ∈
                Metric.ball (poly (nextVertex e)) r := by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_eq_abs, abs_of_pos hτ]
              have h1 : τ ≤ r / (2 * ‖g - poly (nextVertex e)‖) := min_le_right _ _
              have hmul : r / (2 * ‖g - poly (nextVertex e)‖) *
                  ‖g - poly (nextVertex e)‖ = r / 2 := by field_simp [hgn.ne']
              have h2 := (mul_le_mul_of_nonneg_right h1 hgn.le).trans hmul.le
              linarith
            refine hcone _ hball (Or.inr ?_) hmem
            rw [add_sub_cancel_left, cross_smul_right]; exact mul_neg_of_pos_of_neg hτ hlt
          have hpos_sum : 0 < cross d₂ (g - poly (nextVertex e)) ∨ 0 < cross u d₂ := by
            by_contra hboth; push Not at hboth
            have h1 : cross d₂ (g - poly (nextVertex e)) = 0 := le_antisymm hboth.1 hcg_nn
            have h2 : cross u d₂ = 0 := le_antisymm hboth.2 hud₂
            have hd₂_ne : d₂ ≠ 0 :=
              sub_ne_zero.mpr (hs.hasNondegenerateEdges (nextVertex e)).symm
            have h0 : cross u (g - poly (nextVertex e)) = 0 := by
              by_cases hre : d₂.re ≠ 0
              · apply mul_left_cancel₀ hre
                simp only [cross_eq_re_im] at h1 h2 ⊢; rw [mul_zero]
                linear_combination u.re * h1 + (g - poly (nextVertex e)).re * h2
              · push Not at hre
                have him : d₂.im ≠ 0 := fun him => hd₂_ne (Complex.ext hre him)
                apply mul_left_cancel₀ him
                simp only [cross_eq_re_im] at h1 h2 ⊢; rw [mul_zero]
                linear_combination u.im * h1 + (g - poly (nextVertex e)).im * h2
            rw [hxv] at hpos; linarith
          obtain ⟨hlg_pos, _, hlη_pos⟩ := (mem_interior_convexHull_triple_iff hdet).mp hzT
          obtain ⟨_, _, _, hsum_e, hcomb_e⟩ :=
            barycentric_of_mem_convexHull_triple hdet (interior_subset hzT)
          set c1 := orient z x (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η)) /
            orient g x (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η))
          set c2 := orient g z (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η)) /
            orient g x (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η))
          set c3 := orient g x z /
            orient g x (poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η))
          have hze_sub : z - poly (nextVertex e) =
              c1 • (g - poly (nextVertex e)) + (-(c3 * η)) • u := by
            have hxη_e : poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η) =
                poly (nextVertex e) - η • u := by
              rw [hdir_false, hs₀_one]; simp only [Bool.false_eq_true, ↓reduceIte, hedge_eq]
              dsimp only [u]; module
            rw [← hcomb_e, hxv, hxη_e]
            have hpe : c1 • g + c2 • poly (nextVertex e) + c3 • (poly (nextVertex e) - η • u) -
                  poly (nextVertex e) =
                c1 • g + c2 • poly (nextVertex e) + c3 • (poly (nextVertex e) - η • u) -
                  (c1 + c2 + c3) • poly (nextVertex e) := by rw [hsum_e, one_smul]
            rw [hpe]; module
          have hcz_pos : 0 < cross d₂ (z - poly (nextVertex e)) := by
            rw [hze_sub, cross_add_right, cross_smul_right, cross_smul_right, cross_antisymm d₂ u]
            have hneg_mul : -(c3 * η) * -cross u d₂ = c3 * η * cross u d₂ := by ring
            rw [hneg_mul]
            rcases hpos_sum with h1 | h2
            · exact add_pos_of_pos_of_nonneg (mul_pos hlg_pos h1)
                (mul_nonneg (mul_nonneg hlη_pos.le hη.1.le) hud₂)
            · exact add_pos_of_nonneg_of_pos (mul_nonneg hlg_pos.le hcg_nn)
                (mul_pos (mul_pos hlη_pos hη.1) h2)
          rw [Polygon.edgeSet_eq_image_edgePath] at hzE
          obtain ⟨sz, _, rfl⟩ := hzE
          have hcz_zero : cross d₂ (poly.edgePath ℝ (nextVertex e) sz - poly (nextVertex e)) =
            0 := by
            have hl : poly.edgePath ℝ (nextVertex e) sz =
                (1 - sz) • poly (nextVertex e) + sz • poly (nextVertex (nextVertex e)) :=
              AffineMap.lineMap_apply_module _ _ _
            rw [hl]
            have : (1 - sz) • poly (nextVertex e) + sz • poly (nextVertex (nextVertex e)) -
                poly (nextVertex e) = sz • d₂ := by dsimp only [d₂]; module
            rw [this, cross_smul_right, cross_self, mul_zero]
          linarith
    -- Pick a single small `η > 0` below `η₀`, edge margin, and every `η_j`.
    choose ηfun hηfun_pos hηfun_disj using hmiss_edge
    let ηmin := (Finset.univ : Finset (Fin n)).inf' Finset.univ_nonempty ηfun
    have hηmin_pos : 0 < ηmin := by
      rw [Finset.lt_inf'_iff]; exact fun j _ => hηfun_pos j
    set η := min (min (η₀ / 2) ((if dir then 1 - s₀ else s₀) / 2)) (ηmin / 2)
    have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
    have hη_lt₀ : η < η₀ :=
      lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
    have hη_ok : if dir then s₀ + η ≤ 1 else 0 ≤ s₀ - η := by
      have h2 : η ≤ (if dir then 1 - s₀ else s₀) / 2 :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢ <;>
        linarith
    set xη := poly.edgePath ℝ e (if dir then s₀ + η else s₀ - η)
    have hdet : orient g x xη ≠ 0 := by
      have hstep : xη - x = (sgn * η) • u := by
        dsimp only [xη]; rw [hedge_eq, hx_eq]
        cases dir <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] <;> module
      simp only [orient_eq_cross]
      have h1 : xη - g = (x - g) + (sgn * η) • u := by rw [← hstep]; abel
      rw [h1, cross_add_right, cross_self, zero_add, cross_smul_right, cross_antisymm (x - g) u]
      have : -(x - g) = g - x := by abel
      rw [← cross_neg_right, this]
      have : sgn * η * cross u (g - x) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hsgn_ne hη_pos.ne') hpos.ne'
      exact this
    have hT_disj : Disjoint (interior (convexHull ℝ ({g, x, xη} : Set ℂ))) (poly.boundary ℝ) := by
      rw [Set.disjoint_left]
      intro z hzT hzbd
      obtain ⟨j, hj⟩ := mem_iUnion.mp hzbd
      have hη_ltj : η < ηfun j :=
        lt_of_le_of_lt (min_le_right _ _) (by linarith [Finset.inf'_le ηfun (Finset.mem_univ j)])
      exact Set.disjoint_left.mp (hηfun_disj j η ⟨hη_pos, hη_ltj⟩ hη_ok) hzT hj
    -- Exhibit a point in `interior (△ g x xη) ∩ polyInterior poly` near the midpoint of `[x, xη]`.
    set smid : ℝ := if dir then s₀ + η / 2 else s₀ - η / 2
    have hsmid_Ioo : smid ∈ Ioo (0 : ℝ) 1 := by
      cases dir <;> simp only [smid, Bool.false_eq_true,
        ↓reduceIte] at hη_ok ⊢ <;>
        exact ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
    have htmid_Ioo : (e.val : ℝ) + smid ∈ Ioo (e.val : ℝ) ((e.val : ℝ) + 1) :=
      ⟨by linarith [hsmid_Ioo.1], by linarith [hsmid_Ioo.2]⟩
    obtain ⟨ρ, hρ, hleft, _⟩ := exists_ball_edge_halfdisks hs hccw e htmid_Ioo
    have hbp_mid : poly.boundaryParam ((e.val : ℝ) + smid) =
      (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • xη := by
      rw [poly.boundaryParam_natCast_add e (Ioo_subset_Icc_self hsmid_Ioo), hedge_eq, hx_eq]
      dsimp only [xη, smid]; rw [hedge_eq]
      cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> module
    rw [hbp_mid] at hleft
    set mpt := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • xη
    have hgm_ne : g - mpt ≠ 0 := by
      intro h0
      have hgm : g = mpt := sub_eq_zero.mp h0
      have h0c : cross u (g - x) = 0 := by
        rw [hgm]; dsimp only [mpt, xη]; rw [hx_eq, hedge_eq]
        have hsub : (1 / 2 : ℝ) • (poly e + s₀ • u) +
            (1 / 2 : ℝ) • (poly e + (if dir then s₀ + η else s₀ - η) • u) -
            (poly e + s₀ • u) = (sgn * (η / 2)) • u := by
          cases dir <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] <;>
            module
        rw [hsub, cross_smul_right, cross_self, mul_zero]
      linarith
    set τ := min (1 / 2 : ℝ) (ρ / (2 * ‖g - mpt‖))
    have hτ : 0 < τ := lt_min (by norm_num) (div_pos hρ (mul_pos two_pos (norm_pos_iff.mpr hgm_ne)))
    set z₀ := τ • g + ((1 - τ) / 2) • x + ((1 - τ) / 2) • xη
    have hz₀_int : z₀ ∈ interior (convexHull ℝ ({g, x, xη} : Set ℂ)) := by
      rw [mem_interior_convexHull_triple_iff hdet]
      have hz_re : z₀ = τ • g + ((1 - τ) / 2) • x + ((1 - τ) / 2) • xη := rfl
      have ho1 : orient z₀ x xη = τ * orient g x xη := by
        rw [hz_re]; simp only [orient_eq_cross, cross_eq_re_im]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      have ho2 : orient g z₀ xη = ((1 - τ) / 2) * orient g x xη := by
        rw [hz_re]; simp only [orient_eq_cross, cross_eq_re_im]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      have ho3 : orient g x z₀ = ((1 - τ) / 2) * orient g x xη := by
        rw [hz_re]; simp only [orient_eq_cross, cross_eq_re_im]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      have hτlt1 : τ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      rw [ho1, ho2, ho3, mul_div_cancel_right₀ _ hdet, mul_div_cancel_right₀ _ hdet]
      exact ⟨hτ, by linarith, by linarith⟩
    have hz₀_ball : z₀ ∈ Metric.ball mpt ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z₀ - mpt = τ • (g - mpt) := by dsimp only [z₀, mpt]; module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
      have h1 : τ ≤ ρ / (2 * ‖g - mpt‖) := min_le_right _ _
      have hnp : 0 < ‖g - mpt‖ := norm_pos_iff.mpr hgm_ne
      have hmul : ρ / (2 * ‖g - mpt‖) * ‖g - mpt‖ = ρ / 2 := by field_simp [hnp.ne']
      have h2 := (mul_le_mul_of_nonneg_right h1 hnp.le).trans hmul.le
      linarith
    have hz₀_left : 0 < cross u (z₀ - poly e) := by
      have hsub : z₀ - poly e = τ • (g - x) + (s₀ + (1 - τ) * sgn * (η / 2)) • u := by
        dsimp only [z₀, xη]; rw [hx_eq, hedge_eq]
        cases dir <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] <;> module
      rw [hsub, cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero,
        add_zero]
      exact mul_pos hτ hpos
    have hz₀_in : z₀ ∈ polyRegion poly := by
      have hint := hleft ⟨hz₀_ball, hz₀_left⟩
      rw [polyInterior_eq] at hint; exact interior_subset hint
    have hint_sub : interior (convexHull ℝ ({g, x, xη} : Set ℂ)) ⊆ polyRegion poly := by
      rw [polyRegion_eq]
      exact (convex_convexHull ℝ _).interior.isPreconnected.subset_filledHull hT_disj
        ⟨z₀, hz₀_int, by rwa [← polyRegion_eq]⟩
    have htri_sub : convexHull ℝ ({g, x, xη} : Set ℂ) ⊆ polyRegion poly :=
      (convexHull_triple_subset_closure_interior hdet).trans
        ((isClosed_polyRegion hs).closure_subset_iff.mpr hint_sub)
    have hsees_xη : Sees poly g xη :=
      sees_iff.mpr (((convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))).trans htri_sub)
    exact hblk η ⟨hη_pos, hη_lt₀⟩ hη_ok hsees_xη

/-- Right-maximal (CCW) ray-reflex obstruction for a contiguous guard in a non-star-shaped simple
CCW polygon. -/
theorem reflex_vertex_on_maximal_ccw_ray {n : ℕ} [NeZero n]
    {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    (hnotStar : ¬ IsStarShaped poly) (g : ContiguousGuard poly)
    (hrmax : ∀ b' > g.endParam, b' - g.startParam ≤ n →
      ¬ ∀ t ∈ Icc g.startParam b', Sees poly g.pos (poly.boundaryParam t)) :
    g.lastEndpoint ≠ g.pos ∧
      ∃ r : Fin n, IsReflexVertex poly r ∧ poly r ≠ g.pos ∧
        poly r ∈ segment ℝ g.pos g.lastEndpoint := by
  have hspan_lt : g.endParam - g.startParam < (n : ℝ) := by
    refine lt_of_le_of_ne g.span_le fun heq => hnotStar ?_
    rw [isStarShaped_iff_sees_boundary hs]
    refine ⟨g.pos, g.pos_mem, fun x hx => ?_⟩
    rw [← boundaryArc_full_eq_boundary poly g.startParam] at hx
    obtain ⟨t, ht, rfl⟩ := mem_boundaryArc_iff.mp hx
    exact g.covers t ⟨ht.1, by linarith [heq, ht.2]⟩
  set k : ℤ := ⌊g.endParam⌋
  set e : Fin n := (ZMod.finEquiv n).symm k
  set s₀ : ℝ := g.endParam - (k : ℝ)
  have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le _),
    by linarith [Int.lt_floor_add_one g.endParam]⟩
  have hs₀_lt1 : s₀ < 1 := by linarith [Int.lt_floor_add_one g.endParam]
  have hbp : g.lastEndpoint = poly.edgePath ℝ e s₀ := by
    rw [ContiguousGuard.lastEndpoint_eq]
    exact poly.boundaryParam_eq_edgePath k ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  have hbp' : poly.boundaryParam g.endParam = poly.edgePath ℝ e s₀ :=
    (ContiguousGuard.lastEndpoint_eq g).symm.trans hbp
  rw [hbp]
  refine exists_reflex_on_segment_of_not_sees_edge_dir hs hccw e hs₀ (dir := true) hs₀_lt1
    (hbp' ▸ g.covers g.endParam ⟨g.param_le, le_rfl⟩) ?_
  set η₀ := min (1 - s₀) (g.startParam + (n : ℝ) - g.endParam)
  have hη₀ : 0 < η₀ := lt_min (by linarith) (by linarith)
  refine ⟨η₀, hη₀, fun η hη hle hsees_η => ?_⟩
  simp only [↓reduceIte] at hle
  have hb'_span : g.endParam + η - g.startParam ≤ (n : ℝ) := by
    have : η ≤ g.startParam + (n : ℝ) - g.endParam := le_trans hη.2.le (min_le_right _ _)
    linarith
  refine hrmax (g.endParam + η) (by linarith [hη.1]) hb'_span fun t ht => ?_
  rcases le_total t g.endParam with hle_end | hge_end
  · exact g.covers t ⟨ht.1, hle_end⟩
  · -- `t ∈ [g.endParam, g.endParam + η]` lies on the same edge `e` between `s₀` and `s₀ + η`!
    have ht_Icc : t ∈ Icc (k : ℝ) ((k : ℝ) + 1) :=
      ⟨le_trans (Int.floor_le _) hge_end, by dsimp only [s₀] at hle; linarith [ht.2]⟩
    have hbp_t : poly.boundaryParam t = poly.edgePath ℝ e (t - (k : ℝ)) :=
      poly.boundaryParam_eq_edgePath k ht_Icc
    have hsub_seg : segment ℝ (poly.edgePath ℝ e s₀) (poly.edgePath ℝ e (s₀ + η)) ⊆
        poly.boundary ℝ := by
      have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
          poly.edgePath ℝ e s ∈ segment ℝ (poly e) (poly (nextVertex e)) :=
        fun _ hsI => edgePath_mem_segment poly e hsI
      have hseg_edge : segment ℝ (poly e) (poly (nextVertex e)) ⊆ poly.edgeSet ℝ e :=
        segment_subset_edgeSet poly e
      exact (((convex_segment (poly e) (poly (nextVertex e))).segment_subset
        (hpt s₀ hs₀) (hpt (s₀ + η) ⟨by linarith [hs₀.1, hη.1], hle⟩)).trans hseg_edge).trans
        (Set.subset_iUnion (poly.edgeSet ℝ) e)
    have ht_seg : poly.boundaryParam t ∈
        segment ℝ (poly.edgePath ℝ e s₀) (poly.edgePath ℝ e (s₀ + η)) := by
      rw [hbp_t]
      have hl : ∀ s : ℝ, poly.edgePath ℝ e s =
          poly e + s • (poly (nextVertex e) - poly e) := fun s => by
        have := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) s
        change poly.edgePath ℝ e s = _ at this ⊢; rw [this]; module
      refine ⟨(g.endParam + η - t) / η, (t - g.endParam) / η,
        div_nonneg (by linarith [ht.2]) hη.1.le, div_nonneg (by linarith) hη.1.le,
        by field_simp [hη.1.ne']; ring, ?_⟩
      rw [hl s₀, hl (s₀ + η), hl (t - (k : ℝ))]
      dsimp only [s₀]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]; field_simp [hη.1.ne']; ring
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]; field_simp [hη.1.ne']; ring
    exact ((edge_covering_endpoints_obs_boundary hsub_seg).mpr
      ⟨hbp' ▸ g.covers g.endParam ⟨g.param_le, le_rfl⟩, hsees_η⟩) _ ht_seg

/-- Left-maximal (CW) ray-reflex obstruction for a contiguous guard in a non-star-shaped simple
CCW polygon. -/
theorem reflex_vertex_on_maximal_cw_ray {n : ℕ} [NeZero n]
    {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    (hnotStar : ¬ IsStarShaped poly) (g : ContiguousGuard poly)
    (hlmax : ∀ a' < g.startParam, g.endParam - a' ≤ n →
      ¬ ∀ t ∈ Icc a' g.endParam, Sees poly g.pos (poly.boundaryParam t)) :
    g.firstEndpoint ≠ g.pos ∧
      ∃ r : Fin n, IsReflexVertex poly r ∧ poly r ≠ g.pos ∧
        poly r ∈ segment ℝ g.pos g.firstEndpoint := by
  have hspan_lt : g.endParam - g.startParam < (n : ℝ) := by
    refine lt_of_le_of_ne g.span_le fun heq => hnotStar ?_
    rw [isStarShaped_iff_sees_boundary hs]
    refine ⟨g.pos, g.pos_mem, fun x hx => ?_⟩
    rw [← boundaryArc_full_eq_boundary poly g.startParam] at hx
    obtain ⟨t, ht, rfl⟩ := mem_boundaryArc_iff.mp hx
    exact g.covers t ⟨ht.1, by linarith [heq, ht.2]⟩
  set k : ℤ := ⌈g.startParam⌉ - 1
  set e : Fin n := (ZMod.finEquiv n).symm k
  set s₀ : ℝ := g.startParam - (k : ℝ)
  have hs₀_pos : 0 < s₀ := by
    dsimp only [s₀, k]; push_cast; linarith [Int.ceil_lt_add_one g.startParam]
  have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 := ⟨hs₀_pos.le, by
    dsimp only [s₀, k]; push_cast; linarith [Int.le_ceil g.startParam]⟩
  have hbp : g.firstEndpoint = poly.edgePath ℝ e s₀ := by
    rw [ContiguousGuard.firstEndpoint_eq]
    exact poly.boundaryParam_eq_edgePath k ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
  have hbp' : poly.boundaryParam g.startParam = poly.edgePath ℝ e s₀ :=
    (ContiguousGuard.firstEndpoint_eq g).symm.trans hbp
  rw [hbp]
  refine exists_reflex_on_segment_of_not_sees_edge_dir hs hccw e hs₀ (dir := false) hs₀_pos
    (hbp' ▸ g.covers g.startParam ⟨le_rfl, g.param_le⟩) ?_
  set η₀ := min s₀ (g.startParam + (n : ℝ) - g.endParam)
  have hη₀ : 0 < η₀ := lt_min hs₀_pos (by linarith)
  refine ⟨η₀, hη₀, fun η hη hle hsees_η => ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at hle
  have ha'_span : g.endParam - (g.startParam - η) ≤ (n : ℝ) := by
    have : η ≤ g.startParam + (n : ℝ) - g.endParam := le_trans hη.2.le (min_le_right _ _)
    linarith
  refine hlmax (g.startParam - η) (by linarith [hη.1]) ha'_span fun t ht => ?_
  rcases le_total g.startParam t with hge_start | hle_start
  · exact g.covers t ⟨hge_start, ht.2⟩
  · have ht_Icc : t ∈ Icc (k : ℝ) ((k : ℝ) + 1) :=
      ⟨by dsimp only [s₀] at hle; linarith [ht.1], by dsimp only [s₀] at hs₀; linarith [hs₀.2]⟩
    have hbp_t : poly.boundaryParam t = poly.edgePath ℝ e (t - (k : ℝ)) :=
      poly.boundaryParam_eq_edgePath k ht_Icc
    have hsub_seg : segment ℝ (poly.edgePath ℝ e (s₀ - η)) (poly.edgePath ℝ e s₀) ⊆
        poly.boundary ℝ := by
      have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
          poly.edgePath ℝ e s ∈ segment ℝ (poly e) (poly (nextVertex e)) :=
        fun _ hsI => edgePath_mem_segment poly e hsI
      have hseg_edge : segment ℝ (poly e) (poly (nextVertex e)) ⊆ poly.edgeSet ℝ e :=
        segment_subset_edgeSet poly e
      exact (((convex_segment (poly e) (poly (nextVertex e))).segment_subset
        (hpt (s₀ - η) ⟨hle, by linarith [hs₀.2, hη.1]⟩) (hpt s₀ hs₀)).trans hseg_edge).trans
        (Set.subset_iUnion (poly.edgeSet ℝ) e)
    have ht_seg : poly.boundaryParam t ∈
        segment ℝ (poly.edgePath ℝ e (s₀ - η)) (poly.edgePath ℝ e s₀) := by
      rw [hbp_t]
      have hl : ∀ s : ℝ, poly.edgePath ℝ e s =
          poly e + s • (poly (nextVertex e) - poly e) := fun s => by
        have := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) s
        change poly.edgePath ℝ e s = _ at this ⊢; rw [this]; module
      refine ⟨(g.startParam - t) / η, (t - (g.startParam - η)) / η,
        div_nonneg (by linarith) hη.1.le, div_nonneg (by linarith [ht.1]) hη.1.le,
        by field_simp [hη.1.ne']; ring, ?_⟩
      rw [hl (s₀ - η), hl s₀, hl (t - (k : ℝ))]
      dsimp only [s₀]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]; field_simp [hη.1.ne']; ring
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]; field_simp [hη.1.ne']; ring
    exact ((edge_covering_endpoints_obs_boundary hsub_seg).mpr
      ⟨hsees_η, hbp' ▸ g.covers g.startParam ⟨le_rfl, g.param_le⟩⟩) _ ht_seg

/-- **Lemma 4 (`on-ray-lemma`, `main.tex:376-382`)**: for any maximal contiguous guard `g` in a
non-star-shaped simple CCW polygon `poly`, each boundary ray of the covering wedge `w(g)` (toward
`g.firstEndpoint` and toward `g.lastEndpoint`) passes through at least one reflex vertex of `poly`
distinct from `g.pos` (and lying on the closed visibility segment from `g.pos` to the endpoint). -/
theorem on_ray_lemma {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (hnotStar : ¬ IsStarShaped poly)
    (g : ContiguousGuard poly) (hmax : g.IsMaximal) :
    (g.firstEndpoint ≠ g.pos ∧
      ∃ r₁ : Fin n, IsReflexVertex poly r₁ ∧ poly r₁ ≠ g.pos ∧
        poly r₁ ∈ segment ℝ g.pos g.firstEndpoint ∧
        poly r₁ ∈ openRay g.pos g.firstEndpoint) ∧
    (g.lastEndpoint ≠ g.pos ∧
      ∃ r₂ : Fin n, IsReflexVertex poly r₂ ∧ poly r₂ ≠ g.pos ∧
        poly r₂ ∈ segment ℝ g.pos g.lastEndpoint ∧
        poly r₂ ∈ openRay g.pos g.lastEndpoint) := by
  have hmem_openRay : ∀ {a b x : ℂ}, x ≠ a → x ∈ segment ℝ a b → x ∈ openRay a b := by
    intro a b x hxa hx
    rw [segment_eq_image'] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h0 =>
      hxa (by dsimp only; rw [← h0, zero_smul, add_zero])
    exact mem_openRay_iff.mpr ⟨t, ht_pos, rfl⟩
  obtain ⟨hlmax, hrmax⟩ := ContiguousGuard.isMaximal_iff.mp hmax
  obtain ⟨hf_ne, r₁, hr₁_ref, hr₁_ne, hr₁_seg⟩ :=
    reflex_vertex_on_maximal_cw_ray hs hccw hnotStar g hlmax
  obtain ⟨hl_ne, r₂, hr₂_ref, hr₂_ne, hr₂_seg⟩ :=
    reflex_vertex_on_maximal_ccw_ray hs hccw hnotStar g hrmax
  exact ⟨⟨hf_ne, r₁, hr₁_ref, hr₁_ne, hr₁_seg, hmem_openRay hr₁_ne hr₁_seg⟩,
    ⟨hl_ne, r₂, hr₂_ref, hr₂_ne, hr₂_seg, hmem_openRay hr₂_ne hr₂_seg⟩⟩

/-- **Lemma 3 (`farthest-lemma`, `main.tex:297-307`, geometric statement)**: for any boundary
parameter `p` of a simple CCW polygon `poly`:
1. The farthest CCW parameter `q = farthestCCWParam poly p` lies in `(p, p + n]`, is attained by
   some guard `g ∈ C(P, ∂(p, q))`, and is maximal (`∀ q' ∈ (q, p + n], C(P, ∂(p, q')) = ∅`);
   moreover, when `poly` is not star-shaped, every guard `g ∈ C(P, ∂(p, q))` has a reflex vertex
   `poly r ≠ g` on `segment ℝ g (poly.boundaryParam q)`.
2. Symmetrically for the farthest CW parameter `q' = farthestCWParam poly p ∈ [p - n, p)`. -/
theorem farthest_point_exists_and_characterized {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (p : ℝ) :
    let qCCW := farthestCCWParam poly p
    let qCW := farthestCWParam poly p
    (p < qCCW ∧ qCCW ≤ p + (n : ℝ) ∧
      (coveringRegion poly (boundaryArc poly p qCCW)).Nonempty ∧
      (∀ q' > qCCW, q' ≤ p + (n : ℝ) → coveringRegion poly (boundaryArc poly p q') = ∅) ∧
      (¬ IsStarShaped poly → ∀ g ∈ coveringRegion poly (boundaryArc poly p qCCW),
        poly.boundaryParam qCCW ≠ g ∧
        ∃ r : Fin n, IsReflexVertex poly r ∧ poly r ≠ g ∧
          poly r ∈ segment ℝ g (poly.boundaryParam qCCW))) ∧
    (p - (n : ℝ) ≤ qCW ∧ qCW < p ∧
      (coveringRegion poly (boundaryArc poly qCW p)).Nonempty ∧
      (∀ q' < qCW, p - (n : ℝ) ≤ q' → coveringRegion poly (boundaryArc poly q' p) = ∅) ∧
      (¬ IsStarShaped poly → ∀ g ∈ coveringRegion poly (boundaryArc poly qCW p),
        poly.boundaryParam qCW ≠ g ∧
        ∃ r : Fin n, IsReflexVertex poly r ∧ poly r ≠ g ∧
          poly r ∈ segment ℝ g (poly.boundaryParam qCW))) := by
  have hmCCW := farthestCCWParam_mem hs p
  have hmCW := farthestCWParam_mem hs p
  refine ⟨⟨farthestCCWParam_gt p, hmCCW.2.1, hmCCW.2.2, fun q' hq' hle => ?_,
    fun hnotStar g hg => ?_⟩,
    ⟨hmCW.1, farthestCWParam_lt p, hmCW.2.2, fun q' hq' hge => ?_,
    fun hnotStar g hg => ?_⟩⟩
  · by_contra hne
    have := farthestCCWParam_ge_of_nonempty (by linarith [hmCCW.1]) hle
      (Set.nonempty_iff_ne_empty.mpr hne)
    linarith
  · let gd : ContiguousGuard poly :=
      { pos := g
        startParam := p
        endParam := farthestCCWParam poly p
        param_le := hmCCW.1
        span_le := by linarith [hmCCW.2.1]
        pos_mem := (mem_coveringRegion_iff.mp hg).1
        covers := fun t ht =>
          (mem_coveringRegion_iff.mp hg).2 _ (mem_boundaryArc_iff.mpr ⟨t, ht, rfl⟩) }
    simpa only [ContiguousGuard.lastEndpoint_eq] using
      reflex_vertex_on_maximal_ccw_ray hs hccw hnotStar gd fun b' hb' hspan hcov => by
        have hne : (coveringRegion poly (boundaryArc poly p b')).Nonempty :=
          ⟨g, mem_coveringRegion_iff.mpr ⟨gd.pos_mem, fun _ hx => by
            obtain ⟨t, ht, rfl⟩ := mem_boundaryArc_iff.mp hx; exact hcov t ht⟩⟩
        have := farthestCCWParam_ge_of_nonempty (by linarith [hmCCW.1]) (by linarith) hne
        linarith
  · by_contra hne
    have := farthestCWParam_le_of_nonempty hge (by linarith [hmCW.2.1])
      (Set.nonempty_iff_ne_empty.mpr hne)
    linarith
  · let gd : ContiguousGuard poly :=
      { pos := g
        startParam := farthestCWParam poly p
        endParam := p
        param_le := hmCW.2.1
        span_le := by linarith [hmCW.1]
        pos_mem := (mem_coveringRegion_iff.mp hg).1
        covers := fun t ht =>
          (mem_coveringRegion_iff.mp hg).2 _ (mem_boundaryArc_iff.mpr ⟨t, ht, rfl⟩) }
    simpa only [ContiguousGuard.firstEndpoint_eq] using
      reflex_vertex_on_maximal_cw_ray hs hccw hnotStar gd fun a' ha' hspan hcov => by
        have hne : (coveringRegion poly (boundaryArc poly a' p)).Nonempty :=
          ⟨g, mem_coveringRegion_iff.mpr ⟨gd.pos_mem, fun _ hx => by
            obtain ⟨t, ht, rfl⟩ := mem_boundaryArc_iff.mp hx; exact hcov t ht⟩⟩
        have := farthestCWParam_le_of_nonempty (by linarith) (by linarith [hmCW.2.1]) hne
        linarith

end Papers.arxiv_2412_15053
