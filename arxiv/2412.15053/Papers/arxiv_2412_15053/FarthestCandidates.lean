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

public import Papers.arxiv_2412_15053.Defs
public import Papers.arxiv_2412_15053.BoundaryRays
import Papers.arxiv_2412_15053.PlanarGeometry
import Papers.arxiv_2412_15053.VisibilityCovering
import Papers.arxiv_2412_15053.VisibilityPerturbation
import Papers.arxiv_2412_15053.ExtensionGeometry
import Papers.arxiv_2412_15053.PerturbationTools
import Papers.arxiv_2412_15053.ChordTopology
import Mathlib.Tactic

/-!
# Projective Degree-1 Candidate Guard Sets for `farthestCCWParam` and `farthestCWParam`

This module proves that for any simple CCW polygon `poly : Polygon ℂ n` and any boundary parameter
`t : ℝ` (with `p = poly.boundaryParam t`):

1. `coveringRegion poly (boundaryArc poly t (farthestCCWParam poly t))` always contains a guard
   `g ∈ candGuardSet poly p`, where `candGuardSet poly p` consists solely of `p`, the polygon
   vertices `poly i`, non-parallel intersections of pairs of vertex-pair lines `L_P ∩ L_P`, and
   non-parallel intersections of `p`-vertex lines with vertex-pair lines `L_p ∩ L_P`.
2. Symmetrically for `farthestCWParam poly t`.
3. For any guard `g` attaining `q* = farthestCCWParam poly t`, `q*` is either `t + n`, an integer
   vertex parameter `k`, or the unique transverse intersection of a ray `line(g, poly r)` with an
   edge `e` of `poly` (and symmetrically for `farthestCWParam poly t`).

Because every point `g ∈ candGuardSet poly p` has projective degree at most `1` in `t`, the
resulting rational step `t ↦ farthestCCWParam poly t` is a degree-1 fractional linear (Möbius)
transformation of `t` with coefficients polynomial in the polygon vertices, yielding strictly
additive bit-length growth across greedy iterations.

## Main definitions

* `candLinePoly`: predicate that `g` lies on a vertex-pair line or `p`-vertex line parallel to `w`.
* `candGuardSet`: the `O(n⁴)` projective degree-1 candidate guard set `C(p)`.

## Main results

* `exists_guard_mem_candGuardSet_of_farthestCCW`: every farthest-CCW covering region intersects
  `candGuardSet poly (poly.boundaryParam t)`.
* `exists_guard_mem_candGuardSet_of_farthestCW`: every farthest-CW covering region intersects
  `candGuardSet poly (poly.boundaryParam t)`.
* `farthestCCWParam_mem_candParams`: exact endpoint characterization of `farthestCCWParam poly t`.
* `farthestCWParam_mem_candParams`: exact endpoint characterization of `farthestCWParam poly t`.
-/

public section

namespace Papers.arxiv_2412_15053

open Set Metric TauCeti

/-! ### Candidate Lines and Candidate Guard Set `C(p)` -/

/-- `candLinePoly poly p g w` holds when `g` lies on a vertex-pair line `line(poly i, poly j)` or
a `p`-vertex line `line(p, poly r)` parallel to `w`. -/
def candLinePoly {n : ℕ} (poly : Polygon ℂ n) (p g w : ℂ) : Prop :=
  (∃ i j : Fin n, poly i ≠ poly j ∧
    cross (poly j - poly i) (g - poly i) = 0 ∧ cross (poly j - poly i) w = 0) ∨
  (∃ r : Fin n, poly r ≠ p ∧
    cross (poly r - p) (g - p) = 0 ∧ cross (poly r - p) w = 0)

theorem candLinePoly_iff {n : ℕ} {poly : Polygon ℂ n} {p g w : ℂ} :
    candLinePoly poly p g w ↔
      (∃ i j : Fin n, poly i ≠ poly j ∧
        cross (poly j - poly i) (g - poly i) = 0 ∧ cross (poly j - poly i) w = 0) ∨
      (∃ r : Fin n, poly r ≠ p ∧
        cross (poly r - p) (g - p) = 0 ∧ cross (poly r - p) w = 0) := Iff.rfl

/-- The `O(n⁴)` candidate guard set `C(p)` for boundary point `p`:
1. `p` itself,
2. all vertices `poly i`,
3. all unique intersections of two non-parallel vertex-pair lines `L_P ∩ L_P`, and
4. all unique intersections of a `p`-vertex line with a non-parallel vertex-pair line `L_p ∩ L_P`.
-/
def candGuardSet {n : ℕ} (poly : Polygon ℂ n) (p : ℂ) : Set ℂ :=
  {g | g = p ∨
    (∃ i : Fin n, g = poly i) ∨
    (∃ i₁ j₁ i₂ j₂ : Fin n, poly i₁ ≠ poly j₁ ∧ poly i₂ ≠ poly j₂ ∧
      cross (poly j₁ - poly i₁) (poly j₂ - poly i₂) ≠ 0 ∧
      cross (poly j₁ - poly i₁) (g - poly i₁) = 0 ∧
      cross (poly j₂ - poly i₂) (g - poly i₂) = 0) ∨
    (∃ r i₂ j₂ : Fin n, poly r ≠ p ∧ poly i₂ ≠ poly j₂ ∧
      cross (poly r - p) (poly j₂ - poly i₂) ≠ 0 ∧
      cross (poly r - p) (g - p) = 0 ∧
      cross (poly j₂ - poly i₂) (g - poly i₂) = 0)}

theorem mem_candGuardSet_iff {n : ℕ} {poly : Polygon ℂ n} {p g : ℂ} :
    g ∈ candGuardSet poly p ↔
      g = p ∨
      (∃ i : Fin n, g = poly i) ∨
      (∃ i₁ j₁ i₂ j₂ : Fin n, poly i₁ ≠ poly j₁ ∧ poly i₂ ≠ poly j₂ ∧
        cross (poly j₁ - poly i₁) (poly j₂ - poly i₂) ≠ 0 ∧
        cross (poly j₁ - poly i₁) (g - poly i₁) = 0 ∧
        cross (poly j₂ - poly i₂) (g - poly i₂) = 0) ∨
      (∃ r i₂ j₂ : Fin n, poly r ≠ p ∧ poly i₂ ≠ poly j₂ ∧
        cross (poly r - p) (poly j₂ - poly i₂) ≠ 0 ∧
        cross (poly r - p) (g - p) = 0 ∧
        cross (poly j₂ - poly i₂) (g - poly i₂) = 0) := Iff.rfl

private theorem mem_candGuardSet_of_two_lines {n : ℕ} {poly : Polygon ℂ n} {p g w₁ w₂ : ℂ}
    (h1 : candLinePoly poly p g w₁) (h2 : candLinePoly poly p g w₂) (hnc : cross w₁ w₂ ≠ 0) :
    g ∈ candGuardSet poly p := by
  have hcross_par : ∀ {a b u v : ℂ}, a ≠ 0 → b ≠ 0 →
      cross a u = 0 → cross b v = 0 → cross u v ≠ 0 → cross a b ≠ 0 := by
    intro a b u v ha hb hau hbv huv h0
    obtain ⟨c₁, hc₁⟩ := exists_smul_of_cross_eq_zero ha hau
    obtain ⟨c₂, hc₂⟩ := exists_smul_of_cross_eq_zero hb hbv
    rw [hc₁, hc₂, cross_smul_left, cross_smul_right, h0, mul_zero, mul_zero] at huv
    exact huv rfl
  rw [candLinePoly_iff] at h1 h2
  rw [mem_candGuardSet_iff]
  rcases h1 with ⟨i₁, j₁, hne1, hg1, hw1⟩ | ⟨r₁, hne1, hg1, hw1⟩
  · rcases h2 with ⟨i₂, j₂, hne2, hg2, hw2⟩ | ⟨r₂, hne2, hg2, hw2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨i₁, j₁, i₂, j₂, hne1, hne2,
        hcross_par (sub_ne_zero.mpr hne1.symm) (sub_ne_zero.mpr hne2.symm) hw1 hw2 hnc, hg1, hg2⟩))
    · have hcr := hcross_par (sub_ne_zero.mpr hne1.symm) (sub_ne_zero.mpr hne2) hw1 hw2 hnc
      exact Or.inr (Or.inr (Or.inr ⟨r₂, i₁, j₁, hne2, hne1,
        by rw [cross_antisymm]; exact neg_ne_zero.mpr hcr, hg2, hg1⟩))
  · rcases h2 with ⟨i₂, j₂, hne2, hg2, hw2⟩ | ⟨r₂, hne2, hg2, hw2⟩
    · exact Or.inr (Or.inr (Or.inr ⟨r₁, i₂, j₂, hne1, hne2,
        hcross_par (sub_ne_zero.mpr hne1) (sub_ne_zero.mpr hne2.symm) hw1 hw2 hnc, hg1, hg2⟩))
    · left
      have hcr := hcross_par (sub_ne_zero.mpr hne1) (sub_ne_zero.mpr hne2) hw1 hw2 hnc
      obtain ⟨c, hc⟩ := exists_smul_of_cross_eq_zero (sub_ne_zero.mpr hne1) hg1
      rw [hc, cross_smul_right] at hg2
      rcases mul_eq_zero.mp hg2 with hc0 | h0
      · rw [hc0, zero_smul] at hc; exact sub_eq_zero.mp hc
      · exact False.elim (hcr (by rw [cross_antisymm] at h0; linarith))

private theorem candLinePoly_of_onEdgeOrExtLine {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {p g v : ℂ} (hg_nv : ∀ k : Fin n, g ≠ poly k)
    (hline : OnEdgeOrExtLine poly g v) : candLinePoly poly p g v := by
  rw [candLinePoly_iff]
  rcases hline with ⟨k, hgk, hcr⟩ | ⟨S, hS, hgS, hlS⟩
  · left
    refine ⟨k, nextVertex k, hs.hasNondegenerateEdges k, ?_,
      by rw [cross_antisymm, hcr, neg_zero]⟩
    rw [Polygon.edgeSet_eq_image_edgePath] at hgk
    obtain ⟨s, _, hs_eq⟩ := hgk
    have hl := AffineMap.lineMap_apply_module (poly k) (poly (nextVertex k)) s
    change poly.edgePath ℝ k s = _ at hl
    have : g - poly k = s • (poly (nextVertex k) - poly k) := by rw [← hs_eq, hl]; module
    rw [this, cross_smul_right, cross_self, mul_zero]
  · left
    rw [mem_allExtensions_iff] at hS
    rcases hS with ⟨r, dir, _, rfl⟩ | ⟨r₁, r₂, hne, _, _, _, rfl⟩
    · set uIdx := if dir then prevVertex r else nextVertex r
      have hne_ur : poly uIdx ≠ poly r := by
        dsimp only [uIdx]; split_ifs
        · have hnd := hs.hasNondegenerateEdges (prevVertex r)
          change poly (prevVertex r) ≠ poly (nextVertex (prevVertex r)) at hnd
          rwa [nextVertex_prevVertex] at hnd
        · exact (hs.hasNondegenerateEdges r).symm
      set t := rayExtent poly (poly r) (poly r - poly uIdx)
      have hs_eq : edgeExtensionSeg poly r dir =
          segment ℝ (poly r) (poly r + t • (poly r - poly uIdx)) := by
        rw [edgeExtensionSeg_eq, rayExtensionSeg_eq]; dsimp only [uIdx, t]; split_ifs <;> rfl
      rw [hs_eq, segment_eq_image'] at hgS
      have hg_ne_r : g ≠ poly r := hg_nv r
      obtain ⟨θ, hθ, hgeq⟩ := hgS
      dsimp only at hgeq
      have hg_diff : g - poly r = (θ * t) • (poly r - poly uIdx) := by rw [← hgeq]; module
      have hθt_ne : θ * t ≠ 0 := fun h0 => hg_ne_r (by
        rw [h0, zero_smul] at hg_diff; exact sub_eq_zero.mp hg_diff)
      have hcr_g : cross (poly r - poly uIdx) (g - poly uIdx) = 0 := by
        have : g - poly uIdx = (1 + θ * t) • (poly r - poly uIdx) := by
          have h1 : g - poly uIdx = (g - poly r) + (poly r - poly uIdx) := by abel
          rw [h1, hg_diff]; module
        rw [this, cross_smul_right, cross_self, mul_zero]
      have hcr_v : cross (poly r - poly uIdx) v = 0 := by
        have hpr_mem : poly r ∈ edgeExtensionSeg poly r dir := by
          rw [hs_eq]; exact left_mem_segment ℝ _ _
        have h0 := hlS (poly r) hpr_mem
        have : poly r - g = (-(θ * t)) • (poly r - poly uIdx) := by
          have : poly r - g = -(g - poly r) := by abel
          rw [this, hg_diff]; module
        rw [this, cross_smul_right] at h0
        have hcr0 : cross v (poly r - poly uIdx) = 0 :=
          (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr hθt_ne)
        rw [cross_antisymm, hcr0, neg_zero]
      exact ⟨uIdx, r, hne_ur, hcr_g, hcr_v⟩
    · have hne_12 : poly r₁ ≠ poly r₂ := fun heq => by
        have h1 : poly.boundaryParam (r₁.val : ℝ) = poly.boundaryParam (r₂.val : ℝ) := by
          rw [poly.boundaryParam_natCast, poly.boundaryParam_natCast]; exact heq
        have := hs.injOn_boundaryParam
          (show (r₁.val : ℝ) ∈ Ico 0 (n : ℝ) from ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr r₁.isLt⟩)
          (show (r₂.val : ℝ) ∈ Ico 0 (n : ℝ) from ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr r₂.isLt⟩) h1
        exact hne (Fin.ext (by exact_mod_cast this))
      set d := poly r₂ - poly r₁
      set t₁ := rayExtent poly (poly r₁) (-d)
      set t₂ := rayExtent poly (poly r₂) d
      have hs_eq : vertexExtensionSeg poly r₁ r₂ =
          segment ℝ (poly r₁ + t₁ • (-d)) (poly r₂ + t₂ • d) := vertexExtensionSeg_eq poly r₁ r₂
      rw [hs_eq, segment_eq_image'] at hgS
      obtain ⟨θ, _, hgeq⟩ := hgS
      dsimp only at hgeq
      have hg_diff : g - poly r₁ = (-t₁ + θ * (1 + t₁ + t₂)) • d := by
        rw [← hgeq]; dsimp only [d]; module
      have hcr_g : cross d (g - poly r₁) = 0 := by
        rw [hg_diff, cross_smul_right, cross_self, mul_zero]
      have hcr_v : cross d v = 0 := by
        have hleft_mem : poly r₁ + t₁ • (-d) ∈ vertexExtensionSeg poly r₁ r₂ := by
          rw [hs_eq]; exact left_mem_segment ℝ _ _
        have hright_mem : poly r₂ + t₂ • d ∈ vertexExtensionSeg poly r₁ r₂ := by
          rw [hs_eq]; exact right_mem_segment ℝ _ _
        have h0L := hlS _ hleft_mem
        have h0R := hlS _ hright_mem
        have hdiff : (poly r₂ + t₂ • d - g) - (poly r₁ + t₁ • (-d) - g) =
            (1 + t₁ + t₂) • d := by dsimp only [d]; module
        have hsub0 : cross v ((1 + t₁ + t₂) • d) = 0 := by
          rw [← hdiff, cross_sub_right, h0R, h0L, sub_self]
        have ht₁_nn : 0 ≤ t₁ := by
          dsimp only [t₁]; rw [rayExtent_eq]
          have h0 : (0 : ℝ) ∈ {s : ℝ | 0 ≤ s ∧ Sees poly (poly r₁) (poly r₁ + s • (-d))} :=
            ⟨le_rfl, by
              rw [zero_smul, add_zero, sees_iff, segment_same]
              exact singleton_subset_iff.mpr (vertex_mem_polyRegion poly r₁)⟩
          have hbdd : BddAbove {s : ℝ | 0 ≤ s ∧ Sees poly (poly r₁) (poly r₁ + s • (-d))} := by
            have hb : Bornology.IsBounded (polyRegion poly) := by
              rw [polyRegion_eq]
              exact TauCeti.isBounded_filledHull.mpr hs.isJordanCurve_boundary.isCompact.isBounded
            obtain ⟨R, hR⟩ := hb.subset_closedBall (poly r₁)
            refine ⟨R / ‖-d‖, fun s hs' => ?_⟩
            have hd' := mem_closedBall.mp (hR (sees_iff.mp hs'.2 (right_mem_segment ℝ _ _)))
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs'.1] at hd'
            have hdn : 0 < ‖-d‖ :=
              norm_pos_iff.mpr (neg_ne_zero.mpr (sub_ne_zero.mpr hne_12.symm))
            exact (le_div_iff₀ hdn).mpr hd'
          exact le_csSup hbdd h0
        have ht₂_nn : 0 ≤ t₂ := by
          dsimp only [t₂]; rw [rayExtent_eq]
          have h0 : (0 : ℝ) ∈ {s : ℝ | 0 ≤ s ∧ Sees poly (poly r₂) (poly r₂ + s • d)} :=
            ⟨le_rfl, by
              rw [zero_smul, add_zero, sees_iff, segment_same]
              exact singleton_subset_iff.mpr (vertex_mem_polyRegion poly r₂)⟩
          have hbdd : BddAbove {s : ℝ | 0 ≤ s ∧ Sees poly (poly r₂) (poly r₂ + s • d)} := by
            have hb : Bornology.IsBounded (polyRegion poly) := by
              rw [polyRegion_eq]
              exact TauCeti.isBounded_filledHull.mpr hs.isJordanCurve_boundary.isCompact.isBounded
            obtain ⟨R, hR⟩ := hb.subset_closedBall (poly r₂)
            refine ⟨R / ‖d‖, fun s hs' => ?_⟩
            have hd' := mem_closedBall.mp (hR (sees_iff.mp hs'.2 (right_mem_segment ℝ _ _)))
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs'.1] at hd'
            exact (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne_12.symm))).mpr hd'
          exact le_csSup hbdd h0
        rw [cross_smul_right] at hsub0
        have hcr0 : cross v d = 0 := (mul_eq_zero.mp hsub0).resolve_left (by linarith)
        rw [cross_antisymm, hcr0, neg_zero]
      exact ⟨r₁, r₂, hne_12, hcr_g, hcr_v⟩

private theorem eventually_mem_polyRegion_of_candLine {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {p g w : ℂ} (hgP : g ∈ polyRegion poly)
    (hg_notC : g ∉ candGuardSet poly p) (hw : w ≠ 0) (hline : candLinePoly poly p g w) :
    ∃ τ₀ > 0, ∀ τ ∈ Icc (0 : ℝ) τ₀, g + τ • w ∈ polyRegion poly := by
  by_cases hbd : g ∈ poly.boundary ℝ
  · rw [Polygon.boundary, mem_iUnion] at hbd
    obtain ⟨e, hge⟩ := hbd
    set de := poly (nextVertex e) - poly e
    have hde_ne : de ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges e).symm
    have hg_nv : ∀ k : Fin n, g ≠ poly k := fun k hk =>
      hg_notC (mem_candGuardSet_iff.mpr (Or.inr (Or.inl ⟨k, hk⟩)))
    have hpar : cross de w = 0 := by
      by_contra hne
      have hle : candLinePoly poly p g de := by
        rw [candLinePoly_iff]; left
        refine ⟨e, nextVertex e, hs.hasNondegenerateEdges e, ?_, cross_self de⟩
        rw [Polygon.edgeSet_eq_image_edgePath] at hge
        obtain ⟨s, _, hs_eq⟩ := hge
        have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) s
        change poly.edgePath ℝ e s = _ at hl
        have : g - poly e = s • de := by rw [← hs_eq, hl]; dsimp only [de]; module
        rw [this, cross_smul_right, cross_self, mul_zero]
      exact hg_notC (mem_candGuardSet_of_two_lines hle hline hne)
    rw [Polygon.edgeSet_eq_image_edgePath] at hge
    obtain ⟨s, hsI, hs_eq⟩ := hge
    have hs_pos : 0 < s := lt_of_le_of_ne hsI.1 fun h0 =>
      hg_nv e (by rw [← hs_eq, ← h0]; simp [Polygon.edgePath])
    have hs_lt1 : s < 1 := lt_of_le_of_ne hsI.2 fun h1 =>
      hg_nv (nextVertex e) (by
        have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) (1 : ℝ)
        change poly.edgePath ℝ e 1 = _ at hl; rw [← hs_eq, h1, hl]; simp)
    obtain ⟨lam, hlam⟩ := exists_smul_of_cross_eq_zero hde_ne hpar
    have hlam_ne : lam ≠ 0 := fun h0 => hw (by rw [hlam, h0, zero_smul])
    set τ₀ := min (s / (2 * |lam|)) ((1 - s) / (2 * |lam|))
    have hτ₀ : 0 < τ₀ := lt_min
      (div_pos hs_pos (mul_pos two_pos (abs_pos.mpr hlam_ne)))
      (div_pos (by linarith) (mul_pos two_pos (abs_pos.mpr hlam_ne)))
    refine ⟨τ₀, hτ₀, fun τ hτ => ?_⟩
    apply boundary_subset_polyRegion poly
    rw [Polygon.boundary, mem_iUnion]
    refine ⟨e, ?_⟩
    rw [Polygon.edgeSet_eq_image_edgePath]
    have hbd_lam : |τ * lam| ≤ min (s / 2) ((1 - s) / 2) := by
      rw [abs_mul, abs_of_nonneg hτ.1]
      refine le_min ?_ ?_
      · have hle : τ ≤ s / (2 * |lam|) := le_trans hτ.2 (min_le_left _ _)
        have hmul := mul_le_mul_of_nonneg_right hle (abs_nonneg lam)
        have hEq : s / (2 * |lam|) * |lam| = s / 2 := by field_simp [(abs_pos.mpr hlam_ne).ne']
        linarith
      · have hle : τ ≤ (1 - s) / (2 * |lam|) := le_trans hτ.2 (min_le_right _ _)
        have hmul := mul_le_mul_of_nonneg_right hle (abs_nonneg lam)
        have hEq : (1 - s) / (2 * |lam|) * |lam| = (1 - s) / 2 := by
          field_simp [(abs_pos.mpr hlam_ne).ne']
        linarith
    have habs := abs_le.mp hbd_lam
    refine ⟨s + τ * lam, ⟨by linarith [min_le_left (s / 2) ((1 - s) / 2)],
      by linarith [min_le_right (s / 2) ((1 - s) / 2)]⟩, ?_⟩
    have hl1 := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) (s + τ * lam)
    have hl0 := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) s
    change poly.edgePath ℝ e (s + τ * lam) = _ at hl1
    change poly.edgePath ℝ e s = _ at hl0
    rw [hl1, ← hs_eq, hl0, hlam]; dsimp only [de]; module
  · have hg_int : g ∈ polyInterior poly := by
      rw [polyInterior_eq_sdiff hs]; exact ⟨hgP, hbd⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_polyInterior poly) g hg_int
    set τ₀ := r / (2 * ‖w‖)
    have hτ₀ : 0 < τ₀ := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hw))
    refine ⟨τ₀, hτ₀, fun τ hτ => polyInterior_subset_polyRegion poly (hball ?_)⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
    have hmul := mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg w)
    have hEq : τ₀ * ‖w‖ = r / 2 := by dsimp only [τ₀]; field_simp [(norm_pos_iff.mpr hw).ne']
    linarith

/-- **Pigeonhole Ray Bomb**: if `q*` is a non-vertex endpoint with a reflex vertex on every guard
segment `segment ℝ (g + τ • d) (poly.boundaryParam q*)` (`τ ∈ [0, τ₁]`), then `d` must be
collinear with `poly.boundaryParam q* - g`. -/
private theorem cross_eq_zero_of_ray_reflex_pigeonhole {n : ℕ} {poly : Polygon ℂ n}
    {g d x : ℂ} {τ₁ : ℝ} (hτ₁ : 0 < τ₁) (hx_nv : ∀ k : Fin n, x ≠ poly k)
    (href_ray : ∀ τ ∈ Ioo (0 : ℝ) τ₁, ∃ r : Fin n, poly r ∈ segment ℝ (g + τ • d) x) :
    cross (x - g) d = 0 := by
  let τ : Fin (n + 1) → ℝ := fun k => τ₁ / ((k.val : ℝ) + 2)
  have hτ_Ioo : ∀ k : Fin (n + 1), τ k ∈ Ioo (0 : ℝ) τ₁ := fun k => by
    dsimp only [τ]
    refine ⟨div_pos hτ₁ (by positivity), ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have hk : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hex : ∀ k : Fin (n + 1), ∃ r : Fin n, poly r ∈ segment ℝ (g + τ k • d) x :=
    fun k => href_ray (τ k) (hτ_Ioo k)
  choose rf hrf using hex
  have hlt : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨k₁, k₂, hne, hreq⟩ := Fintype.exists_ne_map_eq_of_card_lt rf hlt
  set r := rf k₁
  have hseg1 : poly r ∈ segment ℝ (g + τ k₁ • d) x := hrf k₁
  have hseg2 : poly r ∈ segment ℝ (g + τ k₂ • d) x := hreq ▸ hrf k₂
  rw [segment_symm, segment_eq_image'] at hseg1 hseg2
  obtain ⟨s₁, hs₁, heq1⟩ := hseg1
  obtain ⟨s₂, hs₂, heq2⟩ := hseg2
  dsimp only at heq1 heq2
  have hs₁_ne : s₁ ≠ 0 := fun h0 => hx_nv r (by rw [h0, zero_smul, add_zero] at heq1; exact heq1)
  have hs₂_ne : s₂ ≠ 0 := fun h0 => hx_nv r (by rw [h0, zero_smul, add_zero] at heq2; exact heq2)
  have hv1 : g + τ k₁ • d - x = (1 / s₁) • (poly r - x) := by
    have : poly r - x = s₁ • (g + τ k₁ • d - x) := by rw [← heq1]; abel
    rw [this, smul_smul, one_div_mul_cancel hs₁_ne, one_smul]
  have hv2 : g + τ k₂ • d - x = (1 / s₂) • (poly r - x) := by
    have : poly r - x = s₂ • (g + τ k₂ • d - x) := by rw [← heq2]; abel
    rw [this, smul_smul, one_div_mul_cancel hs₂_ne, one_smul]
  have hcr0 : cross (g + τ k₁ • d - x) (g + τ k₂ • d - x) = 0 := by
    rw [hv1, hv2, cross_smul_left, cross_smul_right, cross_self, mul_zero, mul_zero]
  have hexp : cross (g + τ k₁ • d - x) (g + τ k₂ • d - x) = (τ k₁ - τ k₂) * cross (x - g) d := by
    have h1 : g + τ k₁ • d - x = -(x - g) + τ k₁ • d := by abel
    have h2 : g + τ k₂ • d - x = -(x - g) + τ k₂ • d := by abel
    rw [h1, h2, cross_add_left, cross_add_right, cross_add_right, cross_neg_left, cross_neg_right,
      cross_self, neg_zero, neg_zero, zero_add, cross_neg_left, cross_smul_right,
      cross_smul_left, cross_neg_right, cross_smul_left, cross_smul_right, cross_self, mul_zero,
      mul_zero, add_zero, cross_antisymm d (x - g)]
    ring
  rw [hexp] at hcr0
  have hτ_ne : τ k₁ - τ k₂ ≠ 0 := by
    intro h0
    have heq : τ k₁ = τ k₂ := sub_eq_zero.mp h0
    dsimp only [τ] at heq
    have hden : (k₁.val : ℝ) + 2 = (k₂.val : ℝ) + 2 := by
      have h1 : τ₁ * ((k₂.val : ℝ) + 2) = τ₁ * ((k₁.val : ℝ) + 2) := by
        have := (div_eq_div_iff (by positivity) (by positivity)).mp heq
        linarith
      have h2 := mul_left_cancel₀ hτ₁.ne' h1
      linarith
    have : k₁.val = k₂.val := by exact_mod_cast (show (k₁.val : ℝ) = (k₂.val : ℝ) by linarith)
    exact hne (Fin.ext this)
  exact (mul_eq_zero.mp hcr0).resolve_left hτ_ne

/-- Local transparent finite checkpoint set `{a, b} ∪ ([⌈a⌉, ⌊b⌋] ∩ ℤ)` for `[a, b]`. -/
private noncomputable def localCheckpoints (a b : ℝ) : Finset ℝ :=
  insert a (insert b ((Finset.Icc ⌈a⌉ ⌊b⌋).image (fun k : ℤ => (k : ℝ))))

private theorem localCheckpoints_subset_Icc {a b : ℝ} (hab : a ≤ b) :
    ∀ t ∈ localCheckpoints a b, t ∈ Icc a b := by
  intro t ht
  dsimp only [localCheckpoints] at ht
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at ht
  rcases ht with rfl | rfl | ⟨k, ⟨h1, h2⟩, rfl⟩
  · exact ⟨le_rfl, hab⟩
  · exact ⟨hab, le_rfl⟩
  · exact ⟨le_trans (Int.le_ceil a) (by exact_mod_cast h1),
      le_trans (by exact_mod_cast h2) (Int.floor_le b)⟩

private theorem forall_sees_Icc_iff_localCheckpoints {n : ℕ} [NeZero n] (poly : Polygon ℂ n)
    {p : ℂ} {a b : ℝ} (hab : a ≤ b) :
    (∀ t ∈ Icc a b, Sees poly p (poly.boundaryParam t)) ↔
      (∀ t ∈ localCheckpoints a b, Sees poly p (poly.boundaryParam t)) := by
  refine ⟨fun h t ht => h t (localCheckpoints_subset_Icc hab t ht), fun h t ht => ?_⟩
  set k : ℤ := ⌊t⌋
  set u := max a (k : ℝ)
  set v := min b ((k : ℝ) + 1)
  have hu_mem : u ∈ localCheckpoints a b := by
    dsimp only [localCheckpoints]
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
    rcases le_total a (k : ℝ) with h1 | h1
    · right; right
      refine ⟨k, ⟨Int.ceil_le.mpr h1, Int.le_floor.mpr (le_trans (Int.floor_le t) ht.2)⟩,
        (max_eq_right h1).symm⟩
    · left; exact max_eq_left h1
  have hv_mem : v ∈ localCheckpoints a b := by
    dsimp only [localCheckpoints]
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
    rcases le_total ((k : ℝ) + 1) b with h1 | h1
    · right; right
      refine ⟨k + 1, ⟨Int.ceil_le.mpr (by push_cast; linarith [ht.1, Int.lt_floor_add_one t]),
        Int.le_floor.mpr (by push_cast; exact h1)⟩, by push_cast; exact (min_eq_right h1).symm⟩
    · right; left; exact min_eq_left h1
  have hku : (k : ℝ) ≤ u := le_max_right _ _
  have hut : u ≤ t := max_le ht.1 (Int.floor_le t)
  have htv : t ≤ v := le_min ht.2 (Int.lt_floor_add_one t).le
  have hvk : v ≤ (k : ℝ) + 1 := min_le_right _ _
  set e : Fin n := (ZMod.finEquiv n).symm k
  set ue := poly (nextVertex e) - poly e
  have hedge : ∀ s ∈ Icc (k : ℝ) ((k : ℝ) + 1),
      poly.boundaryParam s = poly e + (s - (k : ℝ)) • ue := fun s hs => by
    rw [poly.boundaryParam_eq_edgePath k hs]
    have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) (s - (k : ℝ))
    change poly.edgePath ℝ e _ = _ at hl; rw [hl]; dsimp only [ue]; module
  have hsubE : segment ℝ (poly e) (poly (nextVertex e)) ⊆ polyRegion poly := by
    refine Subset.trans ?_ (edgeSet_subset_polyRegion poly e)
    rintro z ⟨α, β, hα, hβ, hαβ, rfl⟩
    rw [Polygon.edgeSet_eq_image_edgePath]
    refine ⟨β, ⟨hβ, by linarith⟩, ?_⟩
    have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) β
    change poly.edgePath ℝ e β = _ at hl; rw [hl, show α = 1 - β by linarith]
  have hpt : ∀ s ∈ Icc (k : ℝ) ((k : ℝ) + 1),
      poly.boundaryParam s ∈ segment ℝ (poly e) (poly (nextVertex e)) := fun s hs => by
    rw [hedge s hs]
    refine ⟨1 - (s - (k : ℝ)), s - (k : ℝ), by linarith [hs.2], by linarith [hs.1], by ring, ?_⟩
    dsimp only [ue]; module
  have hseg_sub : segment ℝ (poly.boundaryParam u) (poly.boundaryParam v) ⊆ polyRegion poly :=
    ((convex_segment (poly e) (poly (nextVertex e))).segment_subset
      (hpt u ⟨hku, le_trans (le_trans hut htv) hvk⟩)
      (hpt v ⟨le_trans hku (le_trans hut htv), hvk⟩)).trans hsubE
  have ht_seg : poly.boundaryParam t ∈ segment ℝ (poly.boundaryParam u) (poly.boundaryParam v) := by
    rcases eq_or_lt_of_le (le_trans hut htv) with heq | hlt
    · rw [le_antisymm (by linarith) hut]; exact left_mem_segment ℝ _ _
    · set lam := (t - u) / (v - u)
      refine ⟨1 - lam, lam, sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith)),
        div_nonneg (by linarith) (by linarith), by ring, ?_⟩
      rw [hedge u ⟨hku, le_trans (le_trans hut htv) hvk⟩,
        hedge v ⟨le_trans hku (le_trans hut htv), hvk⟩,
        hedge t ⟨le_trans hku hut, le_trans htv hvk⟩]
      have hcalc : (1 - lam) • (poly e + (u - (k : ℝ)) • ue) +
          lam • (poly e + (v - (k : ℝ)) • ue) =
          poly e + (u - (k : ℝ) + lam * (v - u)) • ue := by module
      rw [hcalc, div_mul_cancel₀ _ (by linarith)]; congr 1; congr 1; ring
  exact (edge_covering_endpoints_obs hseg_sub).mpr ⟨h u hu_mem, h v hv_mem⟩ _ ht_seg

/-- Checkpoints of `localCheckpoints a b` map to `poly.boundaryParam a`, `poly.boundaryParam b`,
or polygon vertices `poly k`. -/
private theorem checkpoint_cases {n : ℕ} [NeZero n] (poly : Polygon ℂ n) {a b c : ℝ}
    (hc : c ∈ localCheckpoints a b) :
    poly.boundaryParam c = poly.boundaryParam a ∨
    poly.boundaryParam c = poly.boundaryParam b ∨
    ∃ k : Fin n, poly.boundaryParam c = poly k := by
  by_cases hca : c = a
  · exact Or.inl (congrArg poly.boundaryParam hca)
  by_cases hcb : c = b
  · exact Or.inr (Or.inl (congrArg poly.boundaryParam hcb))
  right; right
  have hint : ∃ k : ℤ, c = (k : ℝ) := by
    dsimp only [localCheckpoints] at hc
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at hc
    rcases hc with rfl | rfl | ⟨k, _, rfl⟩
    · exact False.elim (hca rfl)
    · exact False.elim (hcb rfl)
    · exact ⟨k, rfl⟩
  obtain ⟨k, rfl⟩ := hint
  refine ⟨(ZMod.finEquiv n).symm (k : ZMod n), ?_⟩
  rw [poly.boundaryParam_eq_edgePath k ⟨le_rfl, by linarith⟩, sub_self]
  simp [Polygon.edgePath]

/-- Core geometric engine: for any compact nonempty covering region `R = coveringRegion poly
(boundaryArc poly a b)` whose free endpoint `endPt` (`b` if `isCCW`, `a` if `!isCCW`) satisfies the
farthest-endpoint reflex-ray characterization whenever `endPt` is not a vertex and not equal to
`anchorPt`, `R` intersects `candGuardSet poly anchorPt`. -/
private theorem exists_guard_mem_candGuardSet_core {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) {a b : ℝ} (hab : a < b)
    (anchorPt endPt : ℂ) (hanchor_end :
      (anchorPt = poly.boundaryParam a ∧ endPt = poly.boundaryParam b) ∨
      (anchorPt = poly.boundaryParam b ∧ endPt = poly.boundaryParam a))
    (hR_ne : (coveringRegion poly (boundaryArc poly a b)).Nonempty)
    (hfar_ref : (∀ k : Fin n, endPt ≠ poly k) → endPt ≠ anchorPt →
      ∀ g ∈ coveringRegion poly (boundaryArc poly a b),
        endPt ≠ g ∧ ∃ r : Fin n, IsReflexVertex poly r ∧ poly r ≠ g ∧
          poly r ∈ segment ℝ g endPt)
    (hside_end : ∀ {g : ℂ} {r : Fin n},
      g ∈ coveringRegion poly (boundaryArc poly a b) →
      (∀ k : Fin n, g ≠ poly k) → g ≠ endPt →
      IsReflexVertex poly r → poly r ∈ openSegment ℝ g endPt →
      OnEdgeOrExtLine poly g (endPt - g) ∨
        (0 ≤ cross (endPt - g) (poly (prevVertex r) - poly r) ∧
         0 ≤ cross (endPt - g) (poly (nextVertex r) - poly r)) ∨
        (cross (endPt - g) (poly (prevVertex r) - poly r) ≤ 0 ∧
         cross (endPt - g) (poly (nextVertex r) - poly r) ≤ 0))
    (hside_uniform : ∀ {g : ℂ} {r₁ r₂ : Fin n},
      g ∈ coveringRegion poly (boundaryArc poly a b) →
      (∀ k : Fin n, g ≠ poly k) → g ≠ endPt →
      IsReflexVertex poly r₁ → poly r₁ ∈ openSegment ℝ g endPt →
      IsReflexVertex poly r₂ → poly r₂ ∈ openSegment ℝ g endPt →
      ¬ OnEdgeOrExtLine poly g (endPt - g) →
      (0 ≤ cross (endPt - g) (poly (prevVertex r₁) - poly r₁) ∧
       0 ≤ cross (endPt - g) (poly (nextVertex r₁) - poly r₁) ∧
       0 ≤ cross (endPt - g) (poly (prevVertex r₂) - poly r₂) ∧
       0 ≤ cross (endPt - g) (poly (nextVertex r₂) - poly r₂)) ∨
      (cross (endPt - g) (poly (prevVertex r₁) - poly r₁) ≤ 0 ∧
       cross (endPt - g) (poly (nextVertex r₁) - poly r₁) ≤ 0 ∧
       cross (endPt - g) (poly (prevVertex r₂) - poly r₂) ≤ 0 ∧
       cross (endPt - g) (poly (nextVertex r₂) - poly r₂) ≤ 0)) :
    ∃ g ∈ coveringRegion poly (boundaryArc poly a b), g ∈ candGuardSet poly anchorPt := by
  set R := coveringRegion poly (boundaryArc poly a b)
  have hR_cl : IsClosed R := isClosed_coveringRegion hs _
  have hR_bdd : Bornology.IsBounded R := by
    have hb : Bornology.IsBounded (polyRegion poly) := by
      rw [polyRegion_eq]
      exact TauCeti.isBounded_filledHull.mpr hs.isJordanCurve_boundary.isCompact.isBounded
    exact hb.subset fun z hz => (mem_coveringRegion_iff.mp hz).1
  have hR_cpt : IsCompact R := Metric.isCompact_of_isClosed_isBounded hR_cl hR_bdd
  -- Helper: from `q ∈ polyRegion` and `q` seeing all checkpoints `localCheckpoints a b`,
  -- deduce `q ∈ R`.
  have hmem_R_of_chk : ∀ {q : ℂ}, q ∈ polyRegion poly →
      (∀ c ∈ localCheckpoints a b, Sees poly q (poly.boundaryParam c)) → q ∈ R := by
    intro q hqP hchk
    rw [mem_coveringRegion_iff]
    refine ⟨hqP, fun x hx => ?_⟩
    rw [mem_boundaryArc_iff] at hx
    obtain ⟨τ, hτ, rfl⟩ := hx
    exact (forall_sees_Icc_iff_localCheckpoints poly hab.le).mpr hchk τ hτ
  -- Helper: if `g ∈ R` has `g ∉ candGuardSet poly anchorPt`, then any `c ∈ localCheckpoints a b`
  -- with `poly.boundaryParam c ≠ endPt` has `poly.boundaryParam c ∈ {anchorPt} ∪ {poly k}`, so
  -- a reflex vertex `r` on `openSegment g (bp c)` puts `g` on `candLinePoly`.
  have hchk_line : ∀ {g : ℂ} {c : ℝ} {r : Fin n},
      (∀ k : Fin n, g ≠ poly k) →
      c ∈ localCheckpoints a b → poly.boundaryParam c ≠ endPt →
      poly r ∈ openSegment ℝ g (poly.boundaryParam c) →
      candLinePoly poly anchorPt g (poly.boundaryParam c - g) := by
    intro g c r hg_nv hc hne_end hr_open
    obtain ⟨s₁, s₂, hs₁, _, hs12, hcomb⟩ := hr_open
    have hdiff : poly r - poly.boundaryParam c = s₁ • (g - poly.boundaryParam c) := by
      rw [← hcomb, show s₂ = 1 - s₁ by linarith]; module
    have hne_rc : poly r ≠ poly.boundaryParam c := fun h0 => by
      rw [h0, sub_self] at hdiff
      have hgc : g = poly.boundaryParam c :=
        sub_eq_zero.mp ((smul_eq_zero.mp hdiff.symm).resolve_left hs₁.ne')
      exact hg_nv r (hgc.trans h0.symm)
    have hcr_g : cross (poly r - poly.boundaryParam c) (g - poly.boundaryParam c) = 0 := by
      rw [hdiff, cross_smul_left, cross_self, mul_zero]
    have hcr_v : cross (poly r - poly.boundaryParam c) (poly.boundaryParam c - g) = 0 := by
      have : poly.boundaryParam c - g = -(g - poly.boundaryParam c) := by abel
      rw [this, cross_neg_right, hcr_g, neg_zero]
    rcases checkpoint_cases poly hc with hca | hcb | ⟨k, hck⟩
    · have hca' : poly.boundaryParam c = anchorPt := by
        rcases hanchor_end with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hca.trans h1.symm
        · exact False.elim (hne_end (hca.trans h2.symm))
      rw [hca'] at hne_rc hcr_g hcr_v ⊢
      exact candLinePoly_iff.mpr (Or.inr ⟨r, hne_rc, hcr_g, hcr_v⟩)
    · have hcb' : poly.boundaryParam c = anchorPt := by
        rcases hanchor_end with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact False.elim (hne_end (hcb.trans h2.symm))
        · exact hcb.trans h1.symm
      rw [hcb'] at hne_rc hcr_g hcr_v ⊢
      exact candLinePoly_iff.mpr (Or.inr ⟨r, hne_rc, hcr_g, hcr_v⟩)
    · rw [hck] at hne_rc hcr_g hcr_v ⊢
      exact candLinePoly_iff.mpr (Or.inl ⟨k, r, hne_rc.symm, hcr_g, hcr_v⟩)
  -- Step B: Find `g₁ ∈ R` lying on some line `candLinePoly poly anchorPt g₁ w₁` (`w₁ ≠ 0`).
  have hex_line : ∃ g₁ ∈ R, ∃ w₁ : ℂ, w₁ ≠ 0 ∧ candLinePoly poly anchorPt g₁ w₁ := by
    obtain ⟨g₁, hg₁_R, hg₁_max⟩ :=
      hR_cpt.exists_isMaxOn hR_ne Complex.continuous_re.continuousOn
    by_cases hC : g₁ ∈ candGuardSet poly anchorPt
    · -- Already in `candGuardSet`, so take any line through `g₁`!
      rw [mem_candGuardSet_iff] at hC
      rcases hC with hg1_eq | ⟨i, rfl⟩ | ⟨i₁, j₁, _, _, hne1, _, _, hg1, _⟩ |
        ⟨r, _, _, hne1, _, _, hg1, _⟩
      · -- `g₁ = anchorPt`: pick a vertex `poly i ≠ anchorPt` (since `n ≥ 2` for simple polygon).
        have hex_v : ∃ i : Fin n, poly i ≠ anchorPt := by
          by_contra hnot; push Not at hnot
          exact hs.hasNondegenerateEdges 0 ((hnot 0).trans (hnot (nextVertex 0)).symm)
        obtain ⟨i, hi⟩ := hex_v
        rw [hg1_eq] at hg₁_R
        exact ⟨anchorPt, hg₁_R, poly i - anchorPt, sub_ne_zero.mpr hi,
          candLinePoly_iff.mpr (Or.inr ⟨i, hi, by simp, cross_self _⟩)⟩
      · exact ⟨poly i, hg₁_R, poly (nextVertex i) - poly i,
          sub_ne_zero.mpr (hs.hasNondegenerateEdges i).symm,
          candLinePoly_iff.mpr (Or.inl ⟨i, nextVertex i, hs.hasNondegenerateEdges i,
            by simp, cross_self _⟩)⟩
      · exact ⟨g₁, hg₁_R, poly j₁ - poly i₁, sub_ne_zero.mpr hne1.symm,
          candLinePoly_iff.mpr (Or.inl ⟨i₁, j₁, hne1, hg1, cross_self _⟩)⟩
      · exact ⟨g₁, hg₁_R, poly r - anchorPt, sub_ne_zero.mpr hne1,
          candLinePoly_iff.mpr (Or.inr ⟨r, hne1, hg1, cross_self _⟩)⟩
    · -- Suppose for contradiction `g₁` lies on NO line of `candLinePoly`.
      by_contra hno_line; push Not at hno_line
      have hg₁_nv : ∀ k : Fin n, g₁ ≠ poly k := fun k hk =>
        hC (mem_candGuardSet_iff.mpr (Or.inr (Or.inl ⟨k, hk⟩)))
      have hg₁_int : g₁ ∈ polyInterior poly := by
        rw [polyInterior_eq_sdiff hs]
        refine ⟨(mem_coveringRegion_iff.mp hg₁_R).1, fun hbd => ?_⟩
        rw [Polygon.boundary, mem_iUnion] at hbd
        obtain ⟨e, hge⟩ := hbd
        apply hno_line g₁ hg₁_R (poly (nextVertex e) - poly e)
          (sub_ne_zero.mpr (hs.hasNondegenerateEdges e).symm)
        rw [candLinePoly_iff]; left
        refine ⟨e, nextVertex e, hs.hasNondegenerateEdges e, ?_, cross_self _⟩
        rw [Polygon.edgeSet_eq_image_edgePath] at hge
        obtain ⟨s, _, hs_eq⟩ := hge
        have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) s
        change poly.edgePath ℝ e s = _ at hl
        have : g₁ - poly e = s • (poly (nextVertex e) - poly e) := by rw [← hs_eq, hl]; module
        rw [this, cross_smul_right, cross_self, mul_zero]
      obtain ⟨r_ball, hr_ball, hball⟩ := Metric.isOpen_iff.mp (isOpen_polyInterior poly) g₁ hg₁_int
      have hray_any : ∀ d : ℂ, d ≠ 0 → ∃ τ₀ > 0, ∀ τ ∈ Icc (0 : ℝ) τ₀,
          g₁ + τ • d ∈ polyRegion poly := fun d hd => by
        refine ⟨r_ball / (2 * ‖d‖), div_pos hr_ball (mul_pos two_pos (norm_pos_iff.mpr hd)),
          fun τ hτ => polyInterior_subset_polyRegion poly (hball ?_)⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
        have hmul := mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg d)
        have hEq : r_ball / (2 * ‖d‖) * ‖d‖ = r_ball / 2 := by
          field_simp [(norm_pos_iff.mpr hd).ne']
        linarith
      -- Choose a safe perturbation direction `d`!
      by_cases hend_spec : (∀ k : Fin n, endPt ≠ poly k) ∧ endPt ≠ anchorPt
      · obtain ⟨hend_ne_g1, r₂, hr₂_ref, hr₂_ne, hr₂_seg⟩ :=
          hfar_ref hend_spec.1 hend_spec.2 g₁ hg₁_R
        have hr₂_open : poly r₂ ∈ openSegment ℝ g₁ endPt := by
          obtain ⟨s₁, s₂, hs₁, hs₂, hs12, hcomb⟩ := hr₂_seg
          refine ⟨s₁, s₂, lt_of_le_of_ne hs₁ fun h0 => hend_spec.1 r₂ ?_,
            lt_of_le_of_ne hs₂ fun h0 => hr₂_ne ?_, hs12, hcomb⟩
          · have : s₂ = 1 := by linarith
            rw [← h0, this, zero_smul, one_smul, zero_add] at hcomb; exact hcomb
          · have : s₁ = 1 := by linarith
            rw [← h0, this, zero_smul, one_smul, add_zero] at hcomb; exact hcomb.symm
        set v := endPt - g₁
        have hv_ne : v ≠ 0 := sub_ne_zero.mpr hend_ne_g1
        have hnot_ext : ¬ OnEdgeOrExtLine poly g₁ v := fun hlin =>
          hno_line g₁ hg₁_R v hv_ne (candLinePoly_of_onEdgeOrExtLine hs hg₁_nv hlin)
        -- Pick `d = ± Complex.I * v` opposite to the side of `r₂`'s incident edges!
        have hside :=
          (hside_end hg₁_R hg₁_nv hend_ne_g1.symm hr₂_ref hr₂_open).resolve_left hnot_ext
        have hI_v : cross v (Complex.I * v) = ‖v‖ ^ 2 := by
          simp only [cross_eq_re_im]; simp only [Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.mul_im,
            zero_mul, one_mul, zero_sub, zero_add]
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have hpick_d : ∃ d : ℂ, d ≠ 0 ∧ cross v d ≠ 0 ∧
            ∀ r : Fin n, IsReflexVertex poly r → poly r ∈ openSegment ℝ g₁ endPt →
              cross v d * cross v (poly (prevVertex r) - poly r) ≤ 0 ∧
              cross v d * cross v (poly (nextVertex r) - poly r) ≤ 0 := by
          have hvsq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
          have hcol_absurd : cross v (poly (prevVertex r₂) - poly r₂) = 0 → False := fun h0p => by
            have hnd := hs.hasNondegenerateEdges (prevVertex r₂)
            change poly (prevVertex r₂) ≠ poly (nextVertex (prevVertex r₂)) at hnd
            rw [nextVertex_prevVertex] at hnd
            have hneg2 : poly r₂ - poly (prevVertex r₂) =
                -(poly (prevVertex r₂) - poly r₂) := by abel
            have hcr_g :
                cross (poly r₂ - poly (prevVertex r₂)) (g₁ - poly (prevVertex r₂)) = 0 := by
              obtain ⟨s₁, s₂, _, _, hs12, hcomb⟩ := hr₂_open
              have hgv : g₁ - poly r₂ = (-s₂) • v := by
                rw [← hcomb, show s₁ = 1 - s₂ by linarith]; dsimp only [v]; module
              have h1 : g₁ - poly (prevVertex r₂) =
                  (g₁ - poly r₂) + (poly r₂ - poly (prevVertex r₂)) := by abel
              rw [h1, cross_add_right, cross_self, add_zero, hgv, cross_smul_right, hneg2,
                cross_neg_left, cross_antisymm, h0p, neg_zero, neg_zero, mul_zero]
            have hcr_v : cross (poly r₂ - poly (prevVertex r₂)) v = 0 := by
              rw [hneg2, cross_neg_left, cross_antisymm, h0p, neg_zero, neg_zero]
            exact hno_line g₁ hg₁_R v hv_ne (candLinePoly_iff.mpr (Or.inl ⟨prevVertex r₂, r₂,
              hnd, hcr_g, hcr_v⟩))
          rcases hside with ⟨hp_nn, hn_nn⟩ | ⟨hp_np, hn_np⟩
          · refine ⟨-(Complex.I * v), neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero hv_ne),
              by rw [cross_neg_right, hI_v]; exact neg_ne_zero.mpr hvsq.ne',
              fun r hr_ref hr_op => ?_⟩
            have hcr_neg : cross v (-(Complex.I * v)) < 0 := by
              rw [cross_neg_right, hI_v]; exact neg_neg_of_pos hvsq
            rcases hside_uniform hg₁_R hg₁_nv hend_ne_g1.symm hr₂_ref hr₂_open hr_ref hr_op hnot_ext
              with ⟨_, _, hp', hn'⟩ | ⟨hp2', _, _, _⟩
            · exact ⟨mul_nonpos_of_nonpos_of_nonneg hcr_neg.le hp',
                     mul_nonpos_of_nonpos_of_nonneg hcr_neg.le hn'⟩
            · exact False.elim (hcol_absurd (le_antisymm hp2' hp_nn))
          · refine ⟨Complex.I * v, mul_ne_zero Complex.I_ne_zero hv_ne,
              by rw [hI_v]; exact hvsq.ne',
              fun r hr_ref hr_op => ?_⟩
            have hcr_pos : 0 < cross v (Complex.I * v) := by rw [hI_v]; exact hvsq
            rcases hside_uniform hg₁_R hg₁_nv hend_ne_g1.symm hr₂_ref hr₂_open hr_ref hr_op hnot_ext
              with ⟨hp2', _, _, _⟩ | ⟨_, _, hp', hn'⟩
            · exact False.elim (hcol_absurd (le_antisymm hp_np hp2'))
            · exact ⟨mul_nonpos_of_nonneg_of_nonpos hcr_pos.le hp',
                     mul_nonpos_of_nonneg_of_nonpos hcr_pos.le hn'⟩
        obtain ⟨d, hd_ne, hd_cr, hd_no_end⟩ := hpick_d
        obtain ⟨τ₀, hτ₀, hray⟩ := hray_any d hd_ne
        obtain ⟨τ₁, hτ₁, hτ₁_le, hτ₁_sees⟩ :=
          eventually_sees_finset_ray_of_no_blocking_reflex hs hccw hg₁_nv hτ₀ hray
            ((localCheckpoints a b).image poly.boundaryParam)
            (fun x hx => by
              obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
              exact (mem_coveringRegion_iff.mp hg₁_R).2 _
                (mem_boundaryArc_iff.mpr ⟨c, localCheckpoints_subset_Icc hab.le c hc, rfl⟩))
            (fun x hx hgx hcr_x r href hr_op => by
              by_cases hxe : x = endPt
              · subst hxe; exact hd_no_end r href hr_op
              · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
                exact False.elim (hno_line g₁ hg₁_R (poly.boundaryParam c - g₁)
                  (sub_ne_zero.mpr (Ne.symm hgx)) (hchk_line hg₁_nv hc hxe hr_op)))
        have hray_R : ∀ τ ∈ Ioo (0 : ℝ) τ₁, g₁ + τ • d ∈ R := fun τ hτ =>
          hmem_R_of_chk (hray τ ⟨hτ.1.le, le_trans hτ.2.le hτ₁_le⟩) fun c hc =>
            hτ₁_sees τ ⟨hτ.1.le, hτ.2.le⟩ _ (Finset.mem_image_of_mem _ hc)
        exact hd_cr (cross_eq_zero_of_ray_reflex_pigeonhole hτ₁ hend_spec.1 fun τ hτ => by
          obtain ⟨_, r, _, _, hseg⟩ := hfar_ref hend_spec.1 hend_spec.2 _ (hray_R τ hτ)
          exact ⟨r, hseg⟩)
      · -- `endPt` is a vertex or equals `anchorPt`: every checkpoint lies in `{anchorPt} ∪ V`.
        -- Moving in direction `+1` stays in `R` for small `τ > 0`, contradicting `hg₁_max`!
        obtain ⟨τ₀, hτ₀, hray⟩ := hray_any 1 one_ne_zero
        obtain ⟨τ₁, hτ₁, hτ₁_le, hτ₁_sees⟩ :=
          eventually_sees_finset_ray_of_no_blocking_reflex hs hccw hg₁_nv hτ₀ hray
            ((localCheckpoints a b).image poly.boundaryParam)
            (fun x hx => by
              obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
              exact (mem_coveringRegion_iff.mp hg₁_R).2 _
                (mem_boundaryArc_iff.mpr ⟨c, localCheckpoints_subset_Icc hab.le c hc, rfl⟩))
            (fun x hx hgx _ r _ hr_op => by
              obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
              exfalso; apply hno_line g₁ hg₁_R (poly.boundaryParam c - g₁)
                (sub_ne_zero.mpr (Ne.symm hgx))
              by_cases hxe : poly.boundaryParam c = endPt
              · push Not at hend_spec
                by_cases hv_ex : ∃ k : Fin n, endPt = poly k
                · obtain ⟨k, hk⟩ := hv_ex
                  have hck : poly.boundaryParam c = poly k := hxe.trans hk
                  obtain ⟨s₁, s₂, hs₁, _, hs12, hcomb⟩ := hr_op
                  have hdiff : poly r - poly k = s₁ • (g₁ - poly k) := by
                    rw [hck] at hcomb; rw [← hcomb, show s₂ = 1 - s₁ by linarith]; module
                  have hne_rk : poly k ≠ poly r := fun h0 => by
                    rw [← h0, sub_self] at hdiff
                    exact hg₁_nv k
                      (sub_eq_zero.mp ((smul_eq_zero.mp hdiff.symm).resolve_left hs₁.ne'))
                  rw [candLinePoly_iff]; left
                  refine ⟨k, r, hne_rk, by rw [hdiff, cross_smul_left, cross_self, mul_zero], ?_⟩
                  rw [hck, show poly k - g₁ = -(g₁ - poly k) by abel, cross_neg_right,
                    hdiff, cross_smul_left, cross_self, mul_zero, neg_zero]
                · push Not at hv_ex
                  have hea : endPt = anchorPt := hend_spec hv_ex
                  have hca : poly.boundaryParam c = anchorPt := hxe.trans hea
                  obtain ⟨s₁, s₂, hs₁, _, hs12, hcomb⟩ := hr_op
                  have hdiff : poly r - anchorPt = s₁ • (g₁ - anchorPt) := by
                    rw [hca] at hcomb; rw [← hcomb, show s₂ = 1 - s₁ by linarith]; module
                  have hne_ra : poly r ≠ anchorPt := fun h0 => by
                    rw [h0, sub_self] at hdiff
                    have : g₁ = anchorPt :=
                      sub_eq_zero.mp ((smul_eq_zero.mp hdiff.symm).resolve_left hs₁.ne')
                    exact hC (mem_candGuardSet_iff.mpr (Or.inl this))
                  rw [candLinePoly_iff]; right
                  refine ⟨r, hne_ra, by rw [hdiff, cross_smul_left, cross_self, mul_zero], ?_⟩
                  rw [hca, show anchorPt - g₁ = -(g₁ - anchorPt) by abel, cross_neg_right,
                    hdiff, cross_smul_left, cross_self, mul_zero, neg_zero]
              · exact hchk_line hg₁_nv hc hxe hr_op)
        have hmem_new : g₁ + τ₁ • (1 : ℂ) ∈ R :=
          hmem_R_of_chk (hray τ₁ ⟨hτ₁.le, hτ₁_le⟩) fun c hc =>
            hτ₁_sees τ₁ ⟨hτ₁.le, le_rfl⟩ _ (Finset.mem_image_of_mem _ hc)
        have hle_re : (g₁ + τ₁ • (1 : ℂ)).re ≤ g₁.re := hg₁_max hmem_new
        simp only [Complex.add_re, Complex.real_smul, mul_one, Complex.ofReal_re] at hle_re
        linarith
  -- Step C: Given `g₁ ∈ R` on line `L₁ = {z | cross w₁ (z - g₁) = 0}` (`candLinePoly`), maximize
  -- the signed coordinate along `w₁` in `R ∩ L₁` to land in `candGuardSet poly anchorPt`.
  obtain ⟨g₁, hg₁_R, w₁, hw₁_ne, hline₁⟩ := hex_line
  let L₁ : Set ℂ := {z : ℂ | cross w₁ (z - g₁) = 0}
  have hL₁_cl : IsClosed L₁ :=
    isClosed_eq (show Continuous (fun z : ℂ => cross w₁ (z -
      g₁)) by simp only [cross_eq_re_im]; fun_prop)
      continuous_const
  have hRL₁_cpt : IsCompact (R ∩ L₁) := hR_cpt.inter_right hL₁_cl
  have hRL₁_ne : (R ∩ L₁).Nonempty := ⟨g₁, hg₁_R, by dsimp only [L₁]; simp⟩
  let coord : ℂ → ℝ := fun z => z.re * w₁.re + z.im * w₁.im
  obtain ⟨g₂, hg₂_mem, hg₂_max⟩ := hRL₁_cpt.exists_isMaxOn hRL₁_ne
    (show Continuous coord by dsimp only [coord]; fun_prop).continuousOn
  have hg₂_R : g₂ ∈ R := hg₂_mem.1
  have hg₂_L₁ : cross w₁ (g₂ - g₁) = 0 := hg₂_mem.2
  -- Show `candLinePoly poly anchorPt g₂ w₁` holds (since `g₂` lies on the same line `L₁` as `g₁`).
  have hline₂ : candLinePoly poly anchorPt g₂ w₁ := by
    obtain ⟨t_g, ht_g⟩ := exists_smul_of_cross_eq_zero hw₁_ne hg₂_L₁
    rw [candLinePoly_iff] at hline₁ ⊢
    rcases hline₁ with ⟨i, j, hne, hgi, hwi⟩ | ⟨r, hne, hgr, hwr⟩
    · left; refine ⟨i, j, hne, ?_, hwi⟩
      have : g₂ - poly i = (g₁ - poly i) + t_g • w₁ := by rw [← ht_g]; abel
      rw [this, cross_add_right, hgi, zero_add, cross_smul_right, hwi, mul_zero]
    · right; refine ⟨r, hne, ?_, hwr⟩
      have : g₂ - anchorPt = (g₁ - anchorPt) + t_g • w₁ := by rw [← ht_g]; abel
      rw [this, cross_add_right, hgr, zero_add, cross_smul_right, hwr, mul_zero]
  refine ⟨g₂, hg₂_R, ?_⟩
  by_contra hg₂_notC
  have hg₂_nv : ∀ k : Fin n, g₂ ≠ poly k := fun k hk =>
    hg₂_notC (mem_candGuardSet_iff.mpr (Or.inr (Or.inl ⟨k, hk⟩)))
  have hline₂_neg : candLinePoly poly anchorPt g₂ (-w₁) := by
    rw [candLinePoly_iff] at hline₂ ⊢
    rcases hline₂ with ⟨i, j, hne, hgi, hwi⟩ | ⟨r, hne, hgr, hwr⟩
    · exact Or.inl ⟨i, j, hne, hgi, by rw [cross_neg_right, hwi, neg_zero]⟩
    · exact Or.inr ⟨r, hne, hgr, by rw [cross_neg_right, hwr, neg_zero]⟩
  obtain ⟨τp, hτp, hrayp⟩ := eventually_mem_polyRegion_of_candLine hs
    (mem_coveringRegion_iff.mp hg₂_R).1 hg₂_notC hw₁_ne hline₂
  obtain ⟨τm, hτm, hraym⟩ := eventually_mem_polyRegion_of_candLine hs
    (mem_coveringRegion_iff.mp hg₂_R).1 hg₂_notC (neg_ne_zero.mpr hw₁_ne) hline₂_neg
  -- Along `+w₁`, `g₂ + τ • w₁` leaves `R` for every `τ > 0` (by maximality of `coord g₂`).
  have hnot_stay_p : ∀ ε > 0, ∃ τ ∈ Ioo (0 : ℝ) ε, g₂ + τ • w₁ ∉ R := fun ε hε => by
    refine ⟨min (ε / 2) τp, ⟨lt_min (half_pos hε) hτp,
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)⟩, fun hmemR => ?_⟩
    set τ := min (ε / 2) τp
    have hτ_pos : 0 < τ := lt_min (half_pos hε) hτp
    have hmemL : g₂ + τ • w₁ ∈ L₁ := by
      change cross w₁ (g₂ + τ • w₁ - g₁) = 0
      rw [show g₂ + τ • w₁ - g₁ = (g₂ - g₁) + τ • w₁ by abel, cross_add_right, hg₂_L₁, zero_add,
        cross_smul_right, cross_self, mul_zero]
    have hle : coord (g₂ + τ • w₁) ≤ coord g₂ := hg₂_max ⟨hmemR, hmemL⟩
    have hdiff : coord (g₂ + τ • w₁) - coord g₂ = τ * (w₁.re ^ 2 + w₁.im ^ 2) := by
      dsimp only [coord]
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    have hsq : 0 < w₁.re ^ 2 + w₁.im ^ 2 := by
      have := Complex.normSq_pos.mpr hw₁_ne; rw [Complex.normSq_apply] at this; nlinarith
    nlinarith
  -- Some checkpoint `c ∈ localCheckpoints a b` must be blocked along `+w₁`.
  have hex_blk : ∃ c ∈ localCheckpoints a b,
      ∀ ε > 0, ∃ τ ∈ Ioo (0 : ℝ) ε, ¬ Sees poly (g₂ + τ • w₁) (poly.boundaryParam c) := by
    by_contra hnot; push Not at hnot
    choose εfun hεpos hεsees using hnot
    set ε := if hne : (localCheckpoints a b).Nonempty then
      min τp ((localCheckpoints a b).inf' hne
        (fun c => if h : c ∈ localCheckpoints a b then εfun c h else 1))
      else τp
    have hε_pos : 0 < ε := by
      dsimp only [ε]; split_ifs with hne
      · refine lt_min hτp ?_
        rw [Finset.lt_inf'_iff]; intro c hc; simp only [hc, ↓reduceDIte]; exact hεpos c hc
      · exact hτp
    have hε_le : ε ≤ τp := by
      dsimp only [ε]; split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    obtain ⟨τ, hτI, hnotR⟩ := hnot_stay_p ε hε_pos
    apply hnotR
    refine hmem_R_of_chk (hrayp τ ⟨hτI.1.le, le_trans hτI.2.le hε_le⟩) fun c hc => ?_
    have hne : (localCheckpoints a b).Nonempty := ⟨c, hc⟩
    have hε_eq : ε = min τp ((localCheckpoints a b).inf' hne
        (fun c => if h : c ∈ localCheckpoints a b then εfun c h else 1)) := by
      dsimp only [ε]; split_ifs; rfl
    have hle_inf := Finset.inf'_le (f := fun c =>
      if h : c ∈ localCheckpoints a b then εfun c h else 1) hc
    simp only [hc, ↓reduceDIte] at hle_inf
    exact hεsees c hc τ ⟨hτI.1,
      lt_of_lt_of_le hτI.2 (by rw [hε_eq]; exact le_trans (min_le_right _ _) hle_inf)⟩
  obtain ⟨c_b, hcb_mem, hcb_blk⟩ := hex_blk
  have hcb_sees : Sees poly g₂ (poly.boundaryParam c_b) :=
    (mem_coveringRegion_iff.mp hg₂_R).2 _
      (mem_boundaryArc_iff.mpr ⟨c_b, localCheckpoints_subset_Icc hab.le c_b hcb_mem, rfl⟩)
  have hcb_ne_g2 : g₂ ≠ poly.boundaryParam c_b := fun heq => by
    obtain ⟨τ, hτ, hns⟩ := hcb_blk τp hτp
    apply hns; rw [← heq]
    refine sees_iff.mpr fun z hz => ?_
    rw [segment_symm, segment_eq_image'] at hz; obtain ⟨s, hsI, rfl⟩ := hz; dsimp only
    have : g₂ + s • (g₂ + τ • w₁ - g₂) = g₂ + (s * τ) • w₁ := by module
    rw [this]; exact hrayp (s * τ) ⟨mul_nonneg hsI.1 hτ.1.le,
      le_trans (mul_le_of_le_one_left hτ.1.le hsI.2) hτ.2.le⟩
  obtain ⟨hcb_cr, r_b, hrb_ref, hrb_open, hrb_side⟩ :=
    exists_blocking_reflex_on_openSegment_of_not_sees_ray hs hccw hcb_sees hcb_ne_g2 hw₁_ne
      hg₂_nv hτp hrayp hcb_blk
  -- If `poly.boundaryParam c_b ≠ endPt`, or if `endPt` is a vertex / equals `anchorPt`, then
  -- `g₂` lies on a second line non-parallel to `w₁`, contradicting `hg₂_notC`!
  have hcb_eq_end : poly.boundaryParam c_b = endPt := by
    by_contra hne_end
    exact hg₂_notC (mem_candGuardSet_of_two_lines (hchk_line hg₂_nv hcb_mem hne_end hrb_open)
      hline₂ hcb_cr)
  have hend_spec : (∀ k : Fin n, endPt ≠ poly k) ∧ endPt ≠ anchorPt := by
    refine ⟨fun k hk => ?_, fun ha => ?_⟩
    · have hck : poly.boundaryParam c_b = poly k := hcb_eq_end.trans hk
      obtain ⟨s₁, s₂, hs₁, _, hs12, hcomb⟩ := hrb_open
      have hdiff : poly r_b - poly k = s₁ • (g₂ - poly k) := by
        rw [hck] at hcomb; rw [← hcomb, show s₂ = 1 - s₁ by linarith]; module
      have hne_rk : poly k ≠ poly r_b := fun h0 => by
        rw [← h0, sub_self] at hdiff
        exact hg₂_nv k (sub_eq_zero.mp ((smul_eq_zero.mp hdiff.symm).resolve_left hs₁.ne'))
      have hl_b : candLinePoly poly anchorPt g₂ (poly.boundaryParam c_b - g₂) := by
        rw [candLinePoly_iff]; left
        refine ⟨k, r_b, hne_rk, by rw [hdiff, cross_smul_left, cross_self, mul_zero], ?_⟩
        rw [hck, show poly k - g₂ = -(g₂ - poly k) by abel, cross_neg_right,
          hdiff, cross_smul_left, cross_self, mul_zero, neg_zero]
      exact hg₂_notC (mem_candGuardSet_of_two_lines hl_b hline₂ hcb_cr)
    · have hca : poly.boundaryParam c_b = anchorPt := hcb_eq_end.trans ha
      obtain ⟨s₁, s₂, hs₁, _, hs12, hcomb⟩ := hrb_open
      have hdiff : poly r_b - anchorPt = s₁ • (g₂ - anchorPt) := by
        rw [hca] at hcomb; rw [← hcomb, show s₂ = 1 - s₁ by linarith]; module
      have hne_ra : poly r_b ≠ anchorPt := fun h0 => by
        rw [h0, sub_self] at hdiff
        exact hg₂_notC (mem_candGuardSet_iff.mpr (Or.inl
          (sub_eq_zero.mp ((smul_eq_zero.mp hdiff.symm).resolve_left hs₁.ne'))))
      have hl_b : candLinePoly poly anchorPt g₂ (poly.boundaryParam c_b - g₂) := by
        rw [candLinePoly_iff]; right
        refine ⟨r_b, hne_ra, by rw [hdiff, cross_smul_left, cross_self, mul_zero], ?_⟩
        rw [hca, show anchorPt - g₂ = -(g₂ - anchorPt) by abel, cross_neg_right,
          hdiff, cross_smul_left, cross_self, mul_zero, neg_zero]
      exact hg₂_notC (mem_candGuardSet_of_two_lines hl_b hline₂ hcb_cr)
  -- Now `poly.boundaryParam c_b = endPt` is non-vertex and `≠ anchorPt`, and `r_b` blocks `+w₁`.
  -- Therefore moving in the OPPOSITE direction `-w₁` stays in `R` for small `τ > 0`!
  rw [hcb_eq_end] at hcb_ne_g2 hcb_cr hrb_open hrb_side
  set v := endPt - g₂
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hcb_ne_g2.symm
  have hnot_ext : ¬ OnEdgeOrExtLine poly g₂ v := fun hlin =>
    hg₂_notC (mem_candGuardSet_of_two_lines (candLinePoly_of_onEdgeOrExtLine hs hg₂_nv hlin)
      hline₂ hcb_cr)
  have hno_neg : ∀ r : Fin n, IsReflexVertex poly r → poly r ∈ openSegment ℝ g₂ endPt →
      cross v (-w₁) * cross v (poly (prevVertex r) - poly r) ≤ 0 ∧
      cross v (-w₁) * cross v (poly (nextVertex r) - poly r) ≤ 0 := by
    intro r hr_ref hr_op
    rcases hside_uniform hg₂_R hg₂_nv hcb_ne_g2 hrb_ref hrb_open hr_ref hr_op hnot_ext
      with ⟨hp_b, hn_b, hp_r, hn_r⟩ | ⟨hp_b, hn_b, hp_r, hn_r⟩
    · have hvw_pos : 0 < cross v w₁ := by
        rcases hrb_side with h1 | h1 <;> nlinarith only [h1, hp_b, hn_b]
      rw [cross_neg_right]
      exact ⟨by nlinarith only [hvw_pos, hp_r], by nlinarith only [hvw_pos, hn_r]⟩
    · have hvw_neg : cross v w₁ < 0 := by
        rcases hrb_side with h1 | h1 <;> nlinarith only [h1, hp_b, hn_b]
      rw [cross_neg_right]
      exact ⟨by nlinarith only [hvw_neg, hp_r], by nlinarith only [hvw_neg, hn_r]⟩
  obtain ⟨τ₁, hτ₁, hτ₁_le, hτ₁_sees⟩ :=
    eventually_sees_finset_ray_of_no_blocking_reflex hs hccw hg₂_nv hτm hraym
      ((localCheckpoints a b).image poly.boundaryParam)
      (fun x hx => by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
        exact (mem_coveringRegion_iff.mp hg₂_R).2 _
          (mem_boundaryArc_iff.mpr ⟨c, localCheckpoints_subset_Icc hab.le c hc, rfl⟩))
      (fun x hx hgx hcr_x r href hr_op => by
        by_cases hxe : x = endPt
        · subst hxe; exact hno_neg r href hr_op
        · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
          exact False.elim (hg₂_notC (mem_candGuardSet_of_two_lines
            (hchk_line hg₂_nv hc hxe hr_op) hline₂_neg hcr_x)))
  have hray_R : ∀ τ ∈ Ioo (0 : ℝ) τ₁, g₂ + τ • (-w₁) ∈ R := fun τ hτ =>
    hmem_R_of_chk (hraym τ ⟨hτ.1.le, le_trans hτ.2.le hτ₁_le⟩) fun c hc =>
      hτ₁_sees τ ⟨hτ.1.le, hτ.2.le⟩ _ (Finset.mem_image_of_mem _ hc)
  have hcr0 := cross_eq_zero_of_ray_reflex_pigeonhole hτ₁ hend_spec.1 fun τ hτ => by
    obtain ⟨_, r, _, _, hseg⟩ := hfar_ref hend_spec.1 hend_spec.2 _ (hray_R τ hτ)
    exact ⟨r, hseg⟩
  rw [cross_neg_right] at hcr0
  exact hcb_cr (neg_eq_zero.mp hcr0)

/-! ### Main Candidate Theorems for `farthestCCWParam` and `farthestCWParam` -/

/-- For every simple CCW polygon `poly` and boundary parameter `t`, the covering region of the
maximal CCW arc `[t, farthestCCWParam poly t]` contains a guard in `candGuardSet poly (bp t)`. -/
theorem exists_guard_mem_candGuardSet_of_farthestCCW {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (t : ℝ) :
    ∃ g ∈ coveringRegion poly (boundaryArc poly t (farthestCCWParam poly t)),
      g ∈ candGuardSet poly (poly.boundaryParam t) := by
  have hfar := (farthest_point_exists_and_characterized hs hccw t).1
  refine exists_guard_mem_candGuardSet_core hs hccw hfar.1
    (poly.boundaryParam t) (poly.boundaryParam (farthestCCWParam poly t))
    (Or.inl ⟨rfl, rfl⟩) hfar.2.2.1 ?_ ?_ ?_
  · intro _ hne_t g hg
    have hnotStar : ¬ IsStarShaped poly := fun hstar => by
      rw [isStarShaped_iff_sees_boundary hs] at hstar
      obtain ⟨q, hqP, hq_cov⟩ := hstar
      have hfull : (coveringRegion poly (boundaryArc poly t (t + (n : ℝ)))).Nonempty := by
        refine ⟨q, mem_coveringRegion_iff.mpr ⟨hqP, fun x hx => ?_⟩⟩
        rw [boundaryArc_full_eq_boundary] at hx; exact hq_cov x hx
      have heq : farthestCCWParam poly t = t + (n : ℝ) :=
        le_antisymm hfar.2.1 (farthestCCWParam_ge_of_nonempty
          (by linarith [Nat.cast_nonneg (α := ℝ) n]) le_rfl hfull)
      exact hne_t (by rw [heq, boundaryParam_add_nat_period poly])
    exact hfar.2.2.2.2 hnotStar g hg
  · intro g r hg hg_nv hgx hr_ref hr_op
    have hcov : ∀ s ∈ Icc t (farthestCCWParam poly t), Sees poly g (poly.boundaryParam s) :=
      fun s hs' => (mem_coveringRegion_iff.mp hg).2 _ (mem_boundaryArc_iff.mpr ⟨s, hs', rfl⟩)
    rcases endpoint_reflex_side_last hs hccw hg_nv hfar.1 hcov hgx hr_ref hr_op with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · intro g r₁ r₂ hg hg_nv hgx hr₁ hr₁_op hr₂ hr₂_op hnot_ext
    have hcov : ∀ s ∈ Icc t (farthestCCWParam poly t), Sees poly g (poly.boundaryParam s) :=
      fun s hs' => (mem_coveringRegion_iff.mp hg).2 _ (mem_boundaryArc_iff.mpr ⟨s, hs', rfl⟩)
    have h1 :=
      (endpoint_reflex_side_last hs hccw hg_nv hfar.1 hcov hgx hr₁ hr₁_op).resolve_left hnot_ext
    have h2 :=
      (endpoint_reflex_side_last hs hccw hg_nv hfar.1 hcov hgx hr₂ hr₂_op).resolve_left hnot_ext
    exact Or.inl ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- For every simple CCW polygon `poly` and boundary parameter `t`, the covering region of the
maximal CW arc `[farthestCWParam poly t, t]` contains a guard in `candGuardSet poly (bp t)`. -/
theorem exists_guard_mem_candGuardSet_of_farthestCW {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (t : ℝ) :
    ∃ g ∈ coveringRegion poly (boundaryArc poly (farthestCWParam poly t) t),
      g ∈ candGuardSet poly (poly.boundaryParam t) := by
  have hfar := (farthest_point_exists_and_characterized hs hccw t).2
  refine exists_guard_mem_candGuardSet_core hs hccw hfar.2.1
    (poly.boundaryParam t) (poly.boundaryParam (farthestCWParam poly t))
    (Or.inr ⟨rfl, rfl⟩) hfar.2.2.1 ?_ ?_ ?_
  · intro _ hne_t g hg
    have hnotStar : ¬ IsStarShaped poly := fun hstar => by
      rw [isStarShaped_iff_sees_boundary hs] at hstar
      obtain ⟨q, hqP, hq_cov⟩ := hstar
      have hfull : (coveringRegion poly (boundaryArc poly (t - (n : ℝ)) t)).Nonempty := by
        refine ⟨q, mem_coveringRegion_iff.mpr ⟨hqP, fun x hx => ?_⟩⟩
        have heq : boundaryArc poly (t - (n : ℝ)) t = poly.boundary ℝ := by
          have := boundaryArc_full_eq_boundary poly (t - (n : ℝ))
          rwa [sub_add_cancel] at this
        rw [heq] at hx; exact hq_cov x hx
      have heq : farthestCWParam poly t = t - (n : ℝ) :=
        le_antisymm (farthestCWParam_le_of_nonempty le_rfl
          (by linarith [Nat.cast_nonneg (α := ℝ) n]) hfull) hfar.1
      exact hne_t (by
        have hbp := boundaryParam_add_nat_period poly (t - (n : ℝ))
        rw [sub_add_cancel] at hbp; rw [heq, hbp])
    exact hfar.2.2.2.2 hnotStar g hg
  · intro g r hg hg_nv hgx hr_ref hr_op
    have hcov : ∀ s ∈ Icc (farthestCWParam poly t) t, Sees poly g (poly.boundaryParam s) :=
      fun s hs' => (mem_coveringRegion_iff.mp hg).2 _ (mem_boundaryArc_iff.mpr ⟨s, hs', rfl⟩)
    rcases endpoint_reflex_side_first hs hccw hg_nv hfar.2.1 hcov hgx hr_ref hr_op with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)
  · intro g r₁ r₂ hg hg_nv hgx hr₁ hr₁_op hr₂ hr₂_op hnot_ext
    have hcov : ∀ s ∈ Icc (farthestCWParam poly t) t, Sees poly g (poly.boundaryParam s) :=
      fun s hs' => (mem_coveringRegion_iff.mp hg).2 _ (mem_boundaryArc_iff.mpr ⟨s, hs', rfl⟩)
    have h1 :=
      (endpoint_reflex_side_first hs hccw hg_nv hfar.2.1 hcov hgx hr₁ hr₁_op).resolve_left hnot_ext
    have h2 :=
      (endpoint_reflex_side_first hs hccw hg_nv hfar.2.1 hcov hgx hr₂ hr₂_op).resolve_left hnot_ext
    exact Or.inr ⟨h1.1, h1.2, h2.1, h2.2⟩

/-! ### Exact Parameter Characterizations of `farthestCCWParam` and `farthestCWParam` -/

/-- For any guard `g ∈ coveringRegion poly (boundaryArc poly t (farthestCCWParam poly t))`,
`q* = farthestCCWParam poly t` is either `t + n`, an integer parameter `k`, or the unique
transverse intersection of a ray `line(g, poly r)` with an edge `e` of `poly`. -/
theorem farthestCCWParam_mem_candParams {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (t : ℝ) {g : ℂ}
    (hg : g ∈ coveringRegion poly (boundaryArc poly t (farthestCCWParam poly t))) :
    let q := farthestCCWParam poly t
    q = t + (n : ℝ) ∨
    (∃ k : ℤ, q = (k : ℝ)) ∨
    ∃ (r : Fin n) (k : ℤ),
      let e : Fin n := (ZMod.finEquiv n).symm (k : ZMod n)
      q ∈ Ioo (k : ℝ) ((k : ℝ) + 1) ∧
      poly r ≠ g ∧
      cross (poly r - g) (poly (nextVertex e) - poly e) ≠ 0 ∧
      cross (poly r - g) (poly.boundaryParam q - g) = 0 := by
  intro q
  have hfar := (farthest_point_exists_and_characterized hs hccw t).1
  by_cases hfull : q = t + (n : ℝ)
  · exact Or.inl hfull
  have hq_lt : q < t + (n : ℝ) := lt_of_le_of_ne hfar.2.1 hfull
  have hnotStar : ¬ IsStarShaped poly := fun hstar => by
    rw [isStarShaped_iff_sees_boundary hs] at hstar
    obtain ⟨p₀, hp₀P, hp₀_cov⟩ := hstar
    have hne : (coveringRegion poly (boundaryArc poly t (t + (n : ℝ)))).Nonempty := by
      refine ⟨p₀, mem_coveringRegion_iff.mpr ⟨hp₀P, fun x hx => ?_⟩⟩
      rw [boundaryArc_full_eq_boundary] at hx; exact hp₀_cov x hx
    exact hfull (le_antisymm hfar.2.1 (farthestCCWParam_ge_of_nonempty
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) le_rfl hne))
  set k : ℤ := ⌊q⌋
  by_cases hint : q = (k : ℝ)
  · exact Or.inr (Or.inl ⟨k, hint⟩)
  right; right
  have hq_Ioo : q ∈ Ioo (k : ℝ) ((k : ℝ) + 1) :=
    ⟨lt_of_le_of_ne (Int.floor_le q) (Ne.symm hint), Int.lt_floor_add_one q⟩
  obtain ⟨_, r, _, hr_ne, hr_seg⟩ := hfar.2.2.2.2 hnotStar g hg
  set e : Fin n := (ZMod.finEquiv n).symm (k : ZMod n)
  set de := poly (nextVertex e) - poly e
  have hde_ne : de ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges e).symm
  have hcr_col : cross (poly r - g) (poly.boundaryParam q - g) = 0 := by
    obtain ⟨s₁, s₂, _, _, hs12, hcomb⟩ := hr_seg
    have : poly r - g = s₂ • (poly.boundaryParam q - g) := by
      rw [← hcomb, show s₁ = 1 - s₂ by linarith]; module
    rw [this, cross_smul_left, cross_self, mul_zero]
  refine ⟨r, k, hq_Ioo, hr_ne, ?_, hcr_col⟩
  -- Rule out `cross (poly r - g) de = 0`: if collinear with edge `e`, then `g` sees `[t, q + δ]`!
  intro hpar
  set δ := min (((k : ℝ) + 1 - q) / 2) ((t + (n : ℝ) - q) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith [hq_Ioo.2]) (by linarith)
  have hq_sees : Sees poly g (poly.boundaryParam q) :=
    (mem_coveringRegion_iff.mp hg).2 _ (mem_boundaryArc_iff.mpr ⟨q, ⟨hfar.1.le, le_rfl⟩, rfl⟩)
  have hbp_edge : ∀ s ∈ Icc (k : ℝ) ((k : ℝ) + 1),
      poly.boundaryParam s = poly e + (s - (k : ℝ)) • de := fun s hs' => by
    rw [poly.boundaryParam_eq_edgePath k hs']
    have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) (s - (k : ℝ))
    change poly.edgePath ℝ e (s - (k : ℝ)) = _ at hl; rw [hl]; dsimp only [de]; module
  -- Both `poly.boundaryParam q` and `poly.boundaryParam (q + δ)` lie on the collinear edge `e`,
  -- hence `segment ℝ g (bp (q + δ)) ⊆ segment ℝ g (bp q) ∪ edge e ⊆ polyRegion poly`!
  have hsees_qδ : Sees poly g (poly.boundaryParam (q + δ)) := by
    have hqδ_Icc : q + δ ∈ Icc (k : ℝ) ((k : ℝ) + 1) :=
      ⟨by linarith [hq_Ioo.1],
       by linarith [min_le_left (((k : ℝ) + 1 - q) / 2) ((t + (n : ℝ) - q) / 2)]⟩
    have hcol_qδ : cross (poly.boundaryParam q - g) de = 0 := by
      obtain ⟨lam, hlam⟩ := exists_smul_of_cross_eq_zero (sub_ne_zero.mpr hr_ne) hcr_col
      rw [hlam, cross_smul_left, hpar, mul_zero]
    obtain ⟨c, hc⟩ :=
      exists_smul_of_cross_eq_zero hde_ne (by rw [cross_antisymm, hcol_qδ, neg_zero])
    have hdiff : poly.boundaryParam (q + δ) - g = (c + δ) • de := by
      have h1 : poly.boundaryParam (q + δ) - poly.boundaryParam q = δ • de := by
        rw [hbp_edge (q + δ) hqδ_Icc, hbp_edge q ⟨hq_Ioo.1.le, hq_Ioo.2.le⟩]; module
      have h2 : poly.boundaryParam (q + δ) - g =
          (poly.boundaryParam q - g) + (poly.boundaryParam (q + δ) - poly.boundaryParam q) := by
        abel
      rw [h2, hc, h1]; module
    refine sees_iff.mpr fun z hz => ?_
    rw [segment_eq_image'] at hz; obtain ⟨θ, hθ, rfl⟩ := hz; dsimp only
    rw [hdiff, smul_smul]
    set u := θ * (c + δ)
    by_cases hbetween : (0 ≤ u ∧ u ≤ c) ∨ (c ≤ u ∧ u ≤ 0)
    · -- `g + u • de ∈ segment ℝ g (bp q) ⊆ polyRegion poly`.
      have hseg_q : g + u • de ∈ segment ℝ g (poly.boundaryParam q) := by
        rcases eq_or_ne c 0 with rfl | hc_ne
        · have hu0 : u = 0 := by rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
          rw [hu0, zero_smul, add_zero]; exact left_mem_segment ℝ _ _
        · set s := u / c
          have hs_nn : 0 ≤ s := by
            dsimp only [s]
            rcases hbetween with ⟨hu0, huc⟩ | ⟨hcu, hu0⟩
            · exact div_nonneg hu0 (le_trans hu0 huc)
            · exact div_nonneg_of_nonpos hu0 (le_trans hcu hu0)
          have hs_le1 : s ≤ 1 := by
            dsimp only [s]
            rcases hbetween with ⟨hu0, huc⟩ | ⟨hcu, hu0⟩
            · exact (div_le_one (lt_of_le_of_ne (le_trans hu0 huc) hc_ne.symm)).mpr huc
            · exact (div_le_one_of_neg (lt_of_le_of_ne (le_trans hcu hu0) hc_ne)).mpr hcu
          refine ⟨1 - s, s, by linarith, hs_nn, by ring, ?_⟩
          have hbq : poly.boundaryParam q = g + c • de := by rw [← hc]; abel
          rw [hbq]; dsimp only [s]
          have hsc : (u / c) * c = u := div_mul_cancel₀ u hc_ne
          have h1 : (1 - u / c) • g + (u / c) • (g + c • de) = g + ((u / c) * c) • de := by module
          rw [h1, hsc]
      exact sees_iff.mp hq_sees hseg_q
    · -- Otherwise `u` lies strictly between `c` and `c + δ`, so `g + u • de ∈ edge e ⊆ polyRegion`.
      have hu_Icc : u ∈ Icc c (c + δ) := by
        push Not at hbetween
        rcases le_or_gt 0 (c + δ) with hcd | hcd
        · have hu_nn : 0 ≤ u := mul_nonneg hθ.1 hcd
          have hu_le : u ≤ c + δ := mul_le_of_le_one_left hcd hθ.2
          exact ⟨(hbetween.1 hu_nn).le, hu_le⟩
        · have hu_np : u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ.1 hcd.le
          have hu_ge : c + δ ≤ u := by nlinarith [hθ.1, hθ.2, hcd]
          have hu_lt : u < c := by linarith [hbetween.2 (by linarith : c ≤ u)]
          linarith
      apply boundary_subset_polyRegion poly
      rw [Polygon.boundary, mem_iUnion]
      refine ⟨e, ?_⟩
      rw [Polygon.edgeSet_eq_image_edgePath]
      have hbq : poly.boundaryParam q = g + c • de := by rw [← hc]; abel
      have hge_q : g + u • de = poly e + ((q - (k : ℝ)) + (u - c)) • de := by
        have h1 : g + u • de = poly.boundaryParam q + (u - c) • de := by rw [hbq]; module
        rw [h1, hbp_edge q ⟨hq_Ioo.1.le, hq_Ioo.2.le⟩]; module
      refine ⟨(q - (k : ℝ)) + (u - c),
        ⟨by linarith [hq_Ioo.1, hu_Icc.1], by linarith [hqδ_Icc.2, hu_Icc.2]⟩, ?_⟩
      have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e))
        ((q - (k : ℝ)) + (u - c))
      change poly.edgePath ℝ e _ = _ at hl
      rw [hl, hge_q]; dsimp only [de]; module
  -- Therefore `g` covers ALL of `boundaryArc poly t (q + δ)`, contradicting maximality of `q`!
  have hcov_ext : g ∈ coveringRegion poly (boundaryArc poly t (q + δ)) := by
    rw [mem_coveringRegion_iff]
    refine ⟨(mem_coveringRegion_iff.mp hg).1, fun x hx => ?_⟩
    rw [mem_boundaryArc_iff] at hx; obtain ⟨s, hsI, rfl⟩ := hx
    rcases le_or_gt s q with hle | hgt
    · exact (mem_coveringRegion_iff.mp hg).2 _ (mem_boundaryArc_iff.mpr ⟨s, ⟨hsI.1, hle⟩, rfl⟩)
    · have hqδ_Icc : q + δ ∈ Icc (k : ℝ) ((k : ℝ) + 1) :=
        ⟨by linarith [hq_Ioo.1],
         by linarith [min_le_left (((k : ℝ) + 1 - q) / 2) ((t + (n : ℝ) - q) / 2)]⟩
      have hs_seg : poly.boundaryParam s ∈ segment ℝ (poly.boundaryParam q)
          (poly.boundaryParam (q + δ)) := by
        refine ⟨(q + δ - s) / δ, (s - q) / δ, div_nonneg (by linarith [hsI.2]) hδ_pos.le,
          div_nonneg (by linarith) hδ_pos.le, by field_simp [hδ_pos.ne']; ring, ?_⟩
        rw [hbp_edge q ⟨hq_Ioo.1.le, hq_Ioo.2.le⟩, hbp_edge (q + δ) hqδ_Icc,
          hbp_edge s ⟨by linarith [hq_Ioo.1], by linarith [hsI.2, hqδ_Icc.2]⟩]
        have hsc : ((q + δ - s) / δ) * (q - (k : ℝ)) + ((s - q) / δ) * (q + δ - (k : ℝ)) =
            s - (k : ℝ) := by field_simp [hδ_pos.ne']; ring
        have h1 : ((q + δ - s) / δ) • (poly e + (q - (k : ℝ)) • de) +
            ((s - q) / δ) • (poly e + (q + δ - (k : ℝ)) • de) =
            ((q + δ - s) / δ + (s - q) / δ) • poly e +
              (((q + δ - s) / δ) * (q - (k : ℝ)) + ((s - q) / δ) * (q + δ - (k : ℝ))) • de := by
          module
        have hsum1 : (q + δ - s) / δ + (s - q) / δ = 1 := by field_simp [hδ_pos.ne']; ring
        rw [h1, hsum1, one_smul, hsc]
      have hseg_bd : segment ℝ (poly.boundaryParam q) (poly.boundaryParam (q + δ)) ⊆
          poly.boundary ℝ := fun w hw => by
        rw [Polygon.boundary, mem_iUnion]
        refine ⟨e, ?_⟩
        have hedge_seg : segment ℝ (poly e) (poly (nextVertex e)) ⊆ poly.edgeSet ℝ e := by
          rintro z ⟨a', b', ha', hb', hab', rfl⟩
          rw [Polygon.edgeSet_eq_image_edgePath]
          refine ⟨b', ⟨hb', by linarith⟩, ?_⟩
          have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) b'
          change poly.edgePath ℝ e b' = _ at hl; rw [hl, show a' = 1 - b' by linarith]
        have hpt : ∀ u ∈ Icc (k : ℝ) ((k : ℝ) + 1),
            poly.boundaryParam u ∈ segment ℝ (poly e) (poly (nextVertex e)) := fun u hu => by
          rw [hbp_edge u hu]
          refine ⟨1 - (u - (k : ℝ)), u - (k : ℝ),
            by linarith [hu.2], by linarith [hu.1], by ring, ?_⟩
          dsimp only [de]; module
        exact hedge_seg ((convex_segment (poly e) (poly (nextVertex e))).segment_subset
          (hpt q ⟨hq_Ioo.1.le, hq_Ioo.2.le⟩) (hpt (q + δ) hqδ_Icc) hw)
      exact ((edge_covering_endpoints_obs_boundary hseg_bd).mpr ⟨hq_sees, hsees_qδ⟩) _ hs_seg
  have hle_ext : q + δ ≤ t + (n : ℝ) := by
    linarith [min_le_right (((k : ℝ) + 1 - q) / 2) ((t + (n : ℝ) - q) / 2)]
  have hemp := hfar.2.2.2.1 (q + δ) (by linarith) hle_ext
  rw [hemp] at hcov_ext; exact hcov_ext

/-- Symmetric exact endpoint characterization of `farthestCWParam poly t`. -/
theorem farthestCWParam_mem_candParams {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (t : ℝ) {g : ℂ}
    (hg : g ∈ coveringRegion poly (boundaryArc poly (farthestCWParam poly t) t)) :
    let q := farthestCWParam poly t
    q = t - (n : ℝ) ∨
    (∃ k : ℤ, q = (k : ℝ)) ∨
    ∃ (r : Fin n) (k : ℤ),
      let e : Fin n := (ZMod.finEquiv n).symm (k : ZMod n)
      q ∈ Ioo (k : ℝ) ((k : ℝ) + 1) ∧
      poly r ≠ g ∧
      cross (poly r - g) (poly (nextVertex e) - poly e) ≠ 0 ∧
      cross (poly r - g) (poly.boundaryParam q - g) = 0 := by
  intro q
  have hfar := (farthest_point_exists_and_characterized hs hccw t).2
  by_cases hfull : q = t - (n : ℝ)
  · exact Or.inl hfull
  have hq_gt : t - (n : ℝ) < q := lt_of_le_of_ne hfar.1 (Ne.symm hfull)
  have hnotStar : ¬ IsStarShaped poly := fun hstar => by
    rw [isStarShaped_iff_sees_boundary hs] at hstar
    obtain ⟨p₀, hp₀P, hp₀_cov⟩ := hstar
    have hne : (coveringRegion poly (boundaryArc poly (t - (n : ℝ)) t)).Nonempty := by
      refine ⟨p₀, mem_coveringRegion_iff.mpr ⟨hp₀P, fun x hx => ?_⟩⟩
      have heq : boundaryArc poly (t - (n : ℝ)) t = poly.boundary ℝ := by
        have := boundaryArc_full_eq_boundary poly (t - (n : ℝ)); rwa [sub_add_cancel] at this
      rw [heq] at hx; exact hp₀_cov x hx
    exact hfull (le_antisymm (farthestCWParam_le_of_nonempty le_rfl
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) hne) hfar.1)
  set k : ℤ := ⌊q⌋
  by_cases hint : q = (k : ℝ)
  · exact Or.inr (Or.inl ⟨k, hint⟩)
  right; right
  have hq_Ioo : q ∈ Ioo (k : ℝ) ((k : ℝ) + 1) :=
    ⟨lt_of_le_of_ne (Int.floor_le q) (Ne.symm hint), Int.lt_floor_add_one q⟩
  obtain ⟨_, r, _, hr_ne, hr_seg⟩ := hfar.2.2.2.2 hnotStar g hg
  set e : Fin n := (ZMod.finEquiv n).symm (k : ZMod n)
  set de := poly (nextVertex e) - poly e
  have hde_ne : de ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges e).symm
  have hcr_col : cross (poly r - g) (poly.boundaryParam q - g) = 0 := by
    obtain ⟨s₁, s₂, _, _, hs12, hcomb⟩ := hr_seg
    have : poly r - g = s₂ • (poly.boundaryParam q - g) := by
      rw [← hcomb, show s₁ = 1 - s₂ by linarith]; module
    rw [this, cross_smul_left, cross_self, mul_zero]
  refine ⟨r, k, hq_Ioo, hr_ne, ?_, hcr_col⟩
  intro hpar
  set δ := min ((q - (k : ℝ)) / 2) ((q - (t - (n : ℝ))) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith [hq_Ioo.1]) (by linarith)
  have hq_sees : Sees poly g (poly.boundaryParam q) :=
    (mem_coveringRegion_iff.mp hg).2 _ (mem_boundaryArc_iff.mpr ⟨q, ⟨le_rfl, hfar.2.1.le⟩, rfl⟩)
  have hbp_edge : ∀ s ∈ Icc (k : ℝ) ((k : ℝ) + 1),
      poly.boundaryParam s = poly e + (s - (k : ℝ)) • de := fun s hs' => by
    rw [poly.boundaryParam_eq_edgePath k hs']
    have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) (s - (k : ℝ))
    change poly.edgePath ℝ e (s - (k : ℝ)) = _ at hl; rw [hl]; dsimp only [de]; module
  have hsees_qδ : Sees poly g (poly.boundaryParam (q - δ)) := by
    have hqδ_Icc : q - δ ∈ Icc (k : ℝ) ((k : ℝ) + 1) :=
      ⟨by linarith [min_le_left ((q - (k : ℝ)) / 2) ((q - (t - (n : ℝ))) / 2)],
       by linarith [hq_Ioo.2]⟩
    have hcol_qδ : cross (poly.boundaryParam q - g) de = 0 := by
      obtain ⟨lam, hlam⟩ := exists_smul_of_cross_eq_zero (sub_ne_zero.mpr hr_ne) hcr_col
      rw [hlam, cross_smul_left, hpar, mul_zero]
    obtain ⟨c, hc⟩ :=
      exists_smul_of_cross_eq_zero hde_ne (by rw [cross_antisymm, hcol_qδ, neg_zero])
    have hdiff : poly.boundaryParam (q - δ) - g = (c - δ) • de := by
      have h1 : poly.boundaryParam (q - δ) - poly.boundaryParam q = (-δ) • de := by
        rw [hbp_edge (q - δ) hqδ_Icc, hbp_edge q ⟨hq_Ioo.1.le, hq_Ioo.2.le⟩]; module
      have h2 : poly.boundaryParam (q - δ) - g =
          (poly.boundaryParam q - g) + (poly.boundaryParam (q - δ) - poly.boundaryParam q) := by
        abel
      rw [h2, hc, h1]; module
    refine sees_iff.mpr fun z hz => ?_
    rw [segment_eq_image'] at hz; obtain ⟨θ, hθ, rfl⟩ := hz; dsimp only
    rw [hdiff, smul_smul]
    set u := θ * (c - δ)
    by_cases hbetween : (0 ≤ u ∧ u ≤ c) ∨ (c ≤ u ∧ u ≤ 0)
    · have hseg_q : g + u • de ∈ segment ℝ g (poly.boundaryParam q) := by
        rcases eq_or_ne c 0 with rfl | hc_ne
        · have hu0 : u = 0 := by rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
          rw [hu0, zero_smul, add_zero]; exact left_mem_segment ℝ _ _
        · set s := u / c
          have hs_nn : 0 ≤ s := by
            dsimp only [s]
            rcases hbetween with ⟨hu0, huc⟩ | ⟨hcu, hu0⟩
            · exact div_nonneg hu0 (le_trans hu0 huc)
            · exact div_nonneg_of_nonpos hu0 (le_trans hcu hu0)
          have hs_le1 : s ≤ 1 := by
            dsimp only [s]
            rcases hbetween with ⟨hu0, huc⟩ | ⟨hcu, hu0⟩
            · exact (div_le_one (lt_of_le_of_ne (le_trans hu0 huc) hc_ne.symm)).mpr huc
            · exact (div_le_one_of_neg (lt_of_le_of_ne (le_trans hcu hu0) hc_ne)).mpr hcu
          refine ⟨1 - s, s, by linarith, hs_nn, by ring, ?_⟩
          have hbq : poly.boundaryParam q = g + c • de := by rw [← hc]; abel
          rw [hbq]; dsimp only [s]
          have hsc : (u / c) * c = u := div_mul_cancel₀ u hc_ne
          have h1 : (1 - u / c) • g + (u / c) • (g + c • de) = g + ((u / c) * c) • de := by module
          rw [h1, hsc]
      exact sees_iff.mp hq_sees hseg_q
    · have hu_Icc : u ∈ Icc (c - δ) c := by
        push Not at hbetween
        rcases le_or_gt (c - δ) 0 with hcd | hcd
        · have hu_np : u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ.1 hcd
          have hu_ge : c - δ ≤ u := by nlinarith [hθ.1, hθ.2, hcd]
          have hcu : ¬ c ≤ u := fun h => by linarith [hbetween.2 h]
          exact ⟨hu_ge, by linarith⟩
        · have hu_nn : 0 ≤ u := mul_nonneg hθ.1 hcd.le
          have hu_le : u ≤ c - δ := mul_le_of_le_one_left hcd.le hθ.2
          linarith [hbetween.1 hu_nn]
      apply boundary_subset_polyRegion poly
      rw [Polygon.boundary, mem_iUnion]
      refine ⟨e, ?_⟩
      rw [Polygon.edgeSet_eq_image_edgePath]
      have hbq : poly.boundaryParam q = g + c • de := by rw [← hc]; abel
      have hge_q : g + u • de = poly e + ((q - (k : ℝ)) + (u - c)) • de := by
        have h1 : g + u • de = poly.boundaryParam q + (u - c) • de := by rw [hbq]; module
        rw [h1, hbp_edge q ⟨hq_Ioo.1.le, hq_Ioo.2.le⟩]; module
      refine ⟨(q - (k : ℝ)) + (u - c),
        ⟨by linarith [hqδ_Icc.1, hu_Icc.1], by linarith [hq_Ioo.2, hu_Icc.2]⟩, ?_⟩
      have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e))
        ((q - (k : ℝ)) + (u - c))
      change poly.edgePath ℝ e _ = _ at hl
      rw [hl, hge_q]; dsimp only [de]; module
  have hcov_ext : g ∈ coveringRegion poly (boundaryArc poly (q - δ) t) := by
    rw [mem_coveringRegion_iff]
    refine ⟨(mem_coveringRegion_iff.mp hg).1, fun x hx => ?_⟩
    rw [mem_boundaryArc_iff] at hx; obtain ⟨s, hsI, rfl⟩ := hx
    rcases le_or_gt q s with hle | hlt
    · exact (mem_coveringRegion_iff.mp hg).2 _ (mem_boundaryArc_iff.mpr ⟨s, ⟨hle, hsI.2⟩, rfl⟩)
    · have hqδ_Icc : q - δ ∈ Icc (k : ℝ) ((k : ℝ) + 1) :=
        ⟨by linarith [min_le_left ((q - (k : ℝ)) / 2) ((q - (t - (n : ℝ))) / 2)],
         by linarith [hq_Ioo.2]⟩
      have hs_seg : poly.boundaryParam s ∈ segment ℝ (poly.boundaryParam (q - δ))
          (poly.boundaryParam q) := by
        refine ⟨(q - s) / δ, (s - (q - δ)) / δ, div_nonneg (by linarith) hδ_pos.le,
          div_nonneg (by linarith [hsI.1]) hδ_pos.le, by field_simp [hδ_pos.ne']; ring, ?_⟩
        rw [hbp_edge (q - δ) hqδ_Icc, hbp_edge q ⟨hq_Ioo.1.le, hq_Ioo.2.le⟩,
          hbp_edge s ⟨by linarith [hsI.1, hqδ_Icc.1], by linarith [hq_Ioo.2]⟩]
        have hsc : ((q - s) / δ) * (q - δ - (k : ℝ)) + ((s - (q - δ)) / δ) * (q - (k : ℝ)) =
            s - (k : ℝ) := by field_simp [hδ_pos.ne']; ring
        have h1 : ((q - s) / δ) • (poly e + (q - δ - (k : ℝ)) • de) +
            ((s - (q - δ)) / δ) • (poly e + (q - (k : ℝ)) • de) =
            ((q - s) / δ + (s - (q - δ)) / δ) • poly e +
              (((q - s) / δ) * (q - δ - (k : ℝ)) + ((s - (q - δ)) / δ) * (q - (k : ℝ))) • de := by
          module
        have hsum1 : (q - s) / δ + (s - (q - δ)) / δ = 1 := by field_simp [hδ_pos.ne']; ring
        rw [h1, hsum1, one_smul, hsc]
      have hseg_bd : segment ℝ (poly.boundaryParam (q - δ)) (poly.boundaryParam q) ⊆
          poly.boundary ℝ := fun w hw => by
        rw [Polygon.boundary, mem_iUnion]
        refine ⟨e, ?_⟩
        have hedge_seg : segment ℝ (poly e) (poly (nextVertex e)) ⊆ poly.edgeSet ℝ e := by
          rintro z ⟨a', b', ha', hb', hab', rfl⟩
          rw [Polygon.edgeSet_eq_image_edgePath]
          refine ⟨b', ⟨hb', by linarith⟩, ?_⟩
          have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) b'
          change poly.edgePath ℝ e b' = _ at hl; rw [hl, show a' = 1 - b' by linarith]
        have hpt : ∀ u ∈ Icc (k : ℝ) ((k : ℝ) + 1),
            poly.boundaryParam u ∈ segment ℝ (poly e) (poly (nextVertex e)) := fun u hu => by
          rw [hbp_edge u hu]
          refine ⟨1 - (u - (k : ℝ)), u - (k : ℝ),
            by linarith [hu.2], by linarith [hu.1], by ring, ?_⟩
          dsimp only [de]; module
        exact hedge_seg ((convex_segment (poly e) (poly (nextVertex e))).segment_subset
          (hpt (q - δ) hqδ_Icc) (hpt q ⟨hq_Ioo.1.le, hq_Ioo.2.le⟩) hw)
      exact ((edge_covering_endpoints_obs_boundary hseg_bd).mpr ⟨hsees_qδ, hq_sees⟩) _ hs_seg
  have hge_ext : t - (n : ℝ) ≤ q - δ := by
    linarith [min_le_right ((q - (k : ℝ)) / 2) ((q - (t - (n : ℝ))) / 2)]
  have hemp := hfar.2.2.2.1 (q - δ) (by linarith) hge_ext
  rw [hemp] at hcov_ext; exact hcov_ext

end Papers.arxiv_2412_15053
